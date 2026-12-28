(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The local routines of the comb basemul p521_jscalarmulbase_alt (also      *)
(* used, as part of its byte-identical copy, by                              *)
(* p521_jscalarmuldouble_VARIABLE_TIME_alt), each about its own literal      *)
(* machine code at any pc, with their correctness and safety theorems: the   *)
(* comb leaves cb_leaf_m, cb_leaf_m0 and cb_leaf_mL (the field               *)
(* multiplications), cb_lform, and cb_lookup, the byte-plane TBL lookup of   *)
(* the four tables of the comb, with the facts about the planes of the       *)
(* precomputed table.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/utils/p521_hybrid_common.ml";;
needs "arm/proofs/utils/p521_comb4_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The comb leaves and cb_lform.                                             *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* Definitions for the comb leaves (cb_leaf_m, cb_leaf_m0, cb_leaf_mL) and   *)
(* cb_lform of the hybrid P-521 code: the L-form of an R-form, the room      *)
(* image of a product, and the extra term in Q0-Q4.                          *)
(* ========================================================================= *)

(* The L-form difference word of lane (i,j,w): w * (word_i - word_j) mod     *)
(* 2^64, word_k = the R-form word of limb k (8 times the limb).              *)

let p521_cb_dword = new_definition
 `p521_cb_dword (a:num) i j w : int64 =
    iword(&w * (&(bigdigit a (p521_hyb_rword i)) -
                &(bigdigit a (p521_hyb_rword j))))`;;

(* The L-form (368 bytes) of the R-form a: its 10 words, then the 18        *)
(* difference vectors, vector t at byte 80 + 16 t, lanes in the order of    *)
(* the code. The room image p521_cb_room a b (720 bytes) is what a leaf     *)
(* writes for the RAW inputs a (the 46 words of its L-form argument, any    *)
(* contents) and b (the 10 words of its R-form argument): the 9 diagonal    *)
(* products (mul, umulh) of word k of a and word k of b, and the 36 signed  *)
(* products (mul, smulh) of a difference word of a and a difference of two  *)
(* words of b, in the code's store order. For a valid L-form a =            *)
(* p521_cb_lform c this is the product of c and b.                          *)

let p521_cb_lform = new_definition
 `p521_cb_lform (a:num) =
    bignum_of_wordlist
     [word(bigdigit a 0);
      word(bigdigit a 1);
      word(bigdigit a 2);
      word(bigdigit a 3);
      word(bigdigit a 4);
      word(bigdigit a 5);
      word(bigdigit a 6);
      word(bigdigit a 7);
      word(bigdigit a 8);
      word(bigdigit a 9);
      p521_cb_dword a 0 1 1;
      p521_cb_dword a 5 6 2;
      p521_cb_dword a 0 2 1;
      p521_cb_dword a 5 7 2;
      p521_cb_dword a 0 3 1;
      p521_cb_dword a 5 8 2;
      p521_cb_dword a 1 2 1;
      p521_cb_dword a 6 7 2;
      p521_cb_dword a 1 3 1;
      p521_cb_dword a 6 8 2;
      p521_cb_dword a 2 3 1;
      p521_cb_dword a 7 8 2;
      p521_cb_dword a 0 4 1;
      p521_cb_dword a 5 4 2;
      p521_cb_dword a 1 4 1;
      p521_cb_dword a 6 4 2;
      p521_cb_dword a 2 4 1;
      p521_cb_dword a 7 4 2;
      p521_cb_dword a 3 4 1;
      p521_cb_dword a 8 4 2;
      p521_cb_dword a 0 6 1;
      p521_cb_dword a 5 1 1;
      p521_cb_dword a 0 7 1;
      p521_cb_dword a 5 2 1;
      p521_cb_dword a 0 8 1;
      p521_cb_dword a 5 3 1;
      p521_cb_dword a 1 7 1;
      p521_cb_dword a 6 2 1;
      p521_cb_dword a 1 8 2;
      p521_cb_dword a 6 3 2;
      p521_cb_dword a 2 8 2;
      p521_cb_dword a 7 3 2;
      p521_cb_dword a 0 5 1;
      p521_cb_dword a 1 6 1;
      p521_cb_dword a 2 7 2;
      p521_cb_dword a 3 8 2]`;;

let p521_cb_room = new_definition
 `p521_cb_room (a:num) (b:num) =
    bignum_of_wordlist
     [word_mul ((word(bigdigit a 0):int64)) ((word(bigdigit b 0):int64));
      word_mul ((word(bigdigit a 1):int64)) ((word(bigdigit b 1):int64));
      word((val((word(bigdigit a 0):int64)) * val((word(bigdigit b 0):int64))) DIV 2 EXP 64);
      word((val((word(bigdigit a 1):int64)) * val((word(bigdigit b 1):int64))) DIV 2 EXP 64);
      word_mul ((word(bigdigit a 2):int64)) ((word(bigdigit b 2):int64));
      word_mul ((word(bigdigit a 3):int64)) ((word(bigdigit b 3):int64));
      word((val((word(bigdigit a 2):int64)) * val((word(bigdigit b 2):int64))) DIV 2 EXP 64);
      word((val((word(bigdigit a 3):int64)) * val((word(bigdigit b 3):int64))) DIV 2 EXP 64);
      word_mul ((word(bigdigit a 4):int64)) ((word(bigdigit b 4):int64));
      word_mul ((word(bigdigit a 5):int64)) ((word(bigdigit b 5):int64));
      word((val((word(bigdigit a 4):int64)) * val((word(bigdigit b 4):int64))) DIV 2 EXP 64);
      word((val((word(bigdigit a 5):int64)) * val((word(bigdigit b 5):int64))) DIV 2 EXP 64);
      word_mul ((word(bigdigit a 6):int64)) ((word(bigdigit b 6):int64));
      word_mul ((word(bigdigit a 7):int64)) ((word(bigdigit b 7):int64));
      word((val((word(bigdigit a 6):int64)) * val((word(bigdigit b 6):int64))) DIV 2 EXP 64);
      word((val((word(bigdigit a 7):int64)) * val((word(bigdigit b 7):int64))) DIV 2 EXP 64);
      word_mul ((word(bigdigit a 8):int64)) ((word(bigdigit b 8):int64));
      word((val((word(bigdigit a 8):int64)) * val((word(bigdigit b 8):int64))) DIV 2 EXP 64);
      word_mul ((word(bigdigit a 10):int64)) (word_sub ((word(bigdigit b 2):int64)) ((word(bigdigit b 0):int64)));
      word_mul ((word(bigdigit a 21):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 5):int64)));
      iword((ival((word(bigdigit a 10):int64)) * ival(word_sub ((word(bigdigit b 2):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 21):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 5):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 23):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 1):int64)));
      word_mul ((word(bigdigit a 20):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 4):int64)));
      iword((ival((word(bigdigit a 23):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 20):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 4):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 22):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 0):int64)));
      word_mul ((word(bigdigit a 15):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 1):int64)));
      iword((ival((word(bigdigit a 22):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 15):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 11):int64)) (word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 1):int64)));
      word_mul ((word(bigdigit a 28):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 6):int64)));
      iword((ival((word(bigdigit a 11):int64)) * ival(word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 28):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 6):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 14):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 0):int64)));
      word_mul ((word(bigdigit a 34):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 0):int64)));
      iword((ival((word(bigdigit a 14):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 34):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 29):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 7):int64)));
      word_mul ((word(bigdigit a 35):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 1):int64)));
      iword((ival((word(bigdigit a 29):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 7):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 35):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 12):int64)) (word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 0):int64)));
      word_mul ((word(bigdigit a 32):int64)) (word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 0):int64)));
      iword((ival((word(bigdigit a 12):int64)) * ival(word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 32):int64)) * ival(word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 27):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 5):int64)));
      word_mul ((word(bigdigit a 33):int64)) (word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 1):int64)));
      iword((ival((word(bigdigit a 27):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 5):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 33):int64)) * ival(word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 25):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 3):int64)));
      word_mul ((word(bigdigit a 26):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 4):int64)));
      iword((ival((word(bigdigit a 25):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 3):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 26):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 4):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 13):int64)) (word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 1):int64)));
      word_mul ((word(bigdigit a 36):int64)) (word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 2):int64)));
      iword((ival((word(bigdigit a 13):int64)) * ival(word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 36):int64)) * ival(word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 16):int64)) (word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 2):int64)));
      word_mul ((word(bigdigit a 37):int64)) (word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 3):int64)));
      iword((ival((word(bigdigit a 16):int64)) * ival(word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 37):int64)) * ival(word_sub ((word(bigdigit b 4):int64)) ((word(bigdigit b 3):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 17):int64)) (word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 3):int64)));
      word_mul ((word(bigdigit a 18):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 2):int64)));
      iword((ival((word(bigdigit a 17):int64)) * ival(word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 3):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 18):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 38):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 2):int64)));
      word_mul ((word(bigdigit a 24):int64)) (word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 2):int64)));
      iword((ival((word(bigdigit a 38):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 24):int64)) * ival(word_sub ((word(bigdigit b 8):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 39):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 3):int64)));
      word_mul ((word(bigdigit a 19):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 3):int64)));
      iword((ival((word(bigdigit a 39):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 3):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 19):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 3):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 40):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 4):int64)));
      word_mul ((word(bigdigit a 30):int64)) (word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 0):int64)));
      iword((ival((word(bigdigit a 40):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 4):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 30):int64)) * ival(word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 41):int64)) (word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 5):int64)));
      word_mul ((word(bigdigit a 31):int64)) (word_sub ((word(bigdigit b 2):int64)) ((word(bigdigit b 1):int64)));
      iword((ival((word(bigdigit a 41):int64)) * ival(word_sub ((word(bigdigit b 6):int64)) ((word(bigdigit b 5):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 31):int64)) * ival(word_sub ((word(bigdigit b 2):int64)) ((word(bigdigit b 1):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 44):int64)) (word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 4):int64)));
      word_mul ((word(bigdigit a 42):int64)) (word_sub ((word(bigdigit b 1):int64)) ((word(bigdigit b 0):int64)));
      iword((ival((word(bigdigit a 44):int64)) * ival(word_sub ((word(bigdigit b 5):int64)) ((word(bigdigit b 4):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 42):int64)) * ival(word_sub ((word(bigdigit b 1):int64)) ((word(bigdigit b 0):int64)))) div &(2 EXP 64));
      word_mul ((word(bigdigit a 45):int64)) (word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 6):int64)));
      word_mul ((word(bigdigit a 43):int64)) (word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 2):int64)));
      iword((ival((word(bigdigit a 45):int64)) * ival(word_sub ((word(bigdigit b 7):int64)) ((word(bigdigit b 6):int64)))) div &(2 EXP 64));
      iword((ival((word(bigdigit a 43):int64)) * ival(word_sub ((word(bigdigit b 3):int64)) ((word(bigdigit b 2):int64)))) div &(2 EXP 64))]`;;

(* The extra term of cb_leaf_m: the R-form number given by Q0-Q4.           *)

let p521_cb_qnum = new_definition
 `p521_cb_qnum (q0:int128) (q1:int128) (q2:int128) (q3:int128) (q4:int128) =
    val q0 + 2 EXP 128 * val q1 + 2 EXP 256 * val q2 + 2 EXP 384 * val q3 +
    2 EXP 512 * val q4`;;

(* Machine code of the comb leaves and cb_lform (literal, from the .o). *)

let p521_cb_bytes_of_words ws =
  let b = Bytes.create (4 * List.length ws) in
  List.iteri (fun i w ->
    for k = 0 to 3 do
      Bytes.set b (4 * i + k) (Char.chr ((w lsr (8 * k)) land 255))
    done) ws;
  b;;

let p521_hyb_cb_leaf_m_mc = define_word_list "p521_hyb_cb_leaf_m_mc"
 (term_of_bytes (p521_cb_bytes_of_words
[
  0xd2760043; (* eor x3, x2, #0x400 *)
  0xa9401825; (* ldp x5, x6, [x1] *)
  0xad749865; (* ldp q5, q6, [x3, #-368] *)
  0xa9412027; (* ldp x7, x8, [x1, #16] *)
  0xad75a067; (* ldp q7, q8, [x3, #-336] *)
  0xa9422829; (* ldp x9, x10, [x1, #32] *)
  0xa943302b; (* ldp x11, x12, [x1, #48] *)
  0xad76a869; (* ldp q9, q10, [x3, #-304] *)
  0xf940202d; (* ldr x13, [x1, #64] *)
  0xa9403c0e; (* ldp x14, x15, [x0] *)
  0xad77b06b; (* ldp q11, q12, [x3, #-272] *)
  0x9b057dd0; (* mul x16, x14, x5 *)
  0x3cd1006d; (* ldur q13, [x3, #-240] *)
  0x9bc57dce; (* umulh x14, x14, x5 *)
  0x9b067df1; (* mul x17, x15, x6 *)
  0x6f7a04a5; (* ushr v5.2d, v5.2d, #6 *)
  0x9bc67def; (* umulh x15, x15, x6 *)
  0x4ee684a5; (* add v5.2d, v5.2d, v6.2d *)
  0xa9294450; (* stp x16, x17, [x2, #-368] *)
  0xa92a3c4e; (* stp x14, x15, [x2, #-352] *)
  0x6f7a04e7; (* ushr v7.2d, v7.2d, #6 *)
  0xa9413c0e; (* ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* mul x16, x14, x7 *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0x9bc77dce; (* umulh x14, x14, x7 *)
  0x6f7a0529; (* ushr v9.2d, v9.2d, #6 *)
  0x9b087df1; (* mul x17, x15, x8 *)
  0x9bc87def; (* umulh x15, x15, x8 *)
  0x4eea8529; (* add v9.2d, v9.2d, v10.2d *)
  0xa92b4450; (* stp x16, x17, [x2, #-336] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa92c3c4e; (* stp x14, x15, [x2, #-320] *)
  0xa9423c0e; (* ldp x14, x15, [x0, #32] *)
  0x4eec856b; (* add v11.2d, v11.2d, v12.2d *)
  0x9b097dd0; (* mul x16, x14, x9 *)
  0x6ef745ae; (* ushl v14.2d, v13.2d, v23.2d *)
  0x9bc97dce; (* umulh x14, x14, x9 *)
  0x9b0a7df1; (* mul x17, x15, x10 *)
  0x4ef9bdce; (* addp v14.2d, v14.2d, v25.2d *)
  0x9bca7def; (* umulh x15, x15, x10 *)
  0xa92d4450; (* stp x16, x17, [x2, #-304] *)
  0x4ed979ad; (* zip2 v13.2d, v13.2d, v25.2d *)
  0xa92e3c4e; (* stp x14, x15, [x2, #-288] *)
  0x4eee856b; (* add v11.2d, v11.2d, v14.2d *)
  0xa9433c0e; (* ldp x14, x15, [x0, #48] *)
  0x9b0b7dd0; (* mul x16, x14, x11 *)
  0x4eeb852f; (* add v15.2d, v9.2d, v11.2d *)
  0x9bcb7dce; (* umulh x14, x14, x11 *)
  0x4ee984e7; (* add v7.2d, v7.2d, v9.2d *)
  0x9b0c7df1; (* mul x17, x15, x12 *)
  0x9bcc7def; (* umulh x15, x15, x12 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0xa92f4450; (* stp x16, x17, [x2, #-272] *)
  0xa9303c4e; (* stp x14, x15, [x2, #-256] *)
  0x4ee784a5; (* add v5.2d, v5.2d, v7.2d *)
  0xf940200e; (* ldr x14, [x0, #64] *)
  0x4ee5bca9; (* addp v9.2d, v5.2d, v5.2d *)
  0x9b0d7dcf; (* mul x15, x14, x13 *)
  0x9bcd7dce; (* umulh x14, x14, x13 *)
  0x6e1940a5; (* ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa931384f; (* stp x15, x14, [x2, #-240] *)
  0x4ee58525; (* add v5.2d, v9.2d, v5.2d *)
  0xa9453c0e; (* ldp x14, x15, [x0, #80] *)
  0xcb0500f0; (* sub x16, x7, x5 *)
  0x4efb84a5; (* add v5.2d, v5.2d, v27.2d *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0x4ee784a7; (* add v7.2d, v5.2d, v7.2d *)
  0xcb060110; (* sub x16, x8, x6 *)
  0x4ee684e6; (* add v6.2d, v7.2d, v6.2d *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0x4eef84a7; (* add v7.2d, v5.2d, v15.2d *)
  0xa94a5010; (* ldp x16, x20, [x0, #160] *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0xcb090175; (* sub x21, x11, x9 *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0x4eeb84a8; (* add v8.2d, v5.2d, v11.2d *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0xcb0a0195; (* sub x21, x12, x10 *)
  0x4eea8508; (* add v8.2d, v8.2d, v10.2d *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x4eee84a9; (* add v9.2d, v5.2d, v14.2d *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0xa9325c51; (* stp x17, x23, [x2, #-224] *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xa933504e; (* stp x14, x20, [x2, #-208] *)
  0x4efa8529; (* add v9.2d, v9.2d, v26.2d *)
  0xa94b440e; (* ldp x14, x17, [x0, #176] *)
  0xcb0501b4; (* sub x20, x13, x5 *)
  0x4ed938a5; (* zip1 v5.2d, v5.2d, v25.2d *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0x4eed84a5; (* add v5.2d, v5.2d, v13.2d *)
  0xcb0601b4; (* sub x20, x13, x6 *)
  0x6f7d1406; (* usra v6.2d, v0.2d, #3 *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x6f7d1427; (* usra v7.2d, v1.2d, #3 *)
  0xa9345857; (* stp x23, x22, [x2, #-192] *)
  0x6f7d1448; (* usra v8.2d, v2.2d, #3 *)
  0xa9354051; (* stp x17, x16, [x2, #-176] *)
  0xa9474410; (* ldp x16, x17, [x0, #112] *)
  0x6f7d1469; (* usra v9.2d, v3.2d, #3 *)
  0xcb050174; (* sub x20, x11, x5 *)
  0x6f7d1485; (* usra v5.2d, v4.2d, #3 *)
  0x9b147e16; (* mul x22, x16, x20 *)
  0x9b547e10; (* smulh x16, x16, x20 *)
  0xad7b2c6a; (* ldp q10, q11, [x3, #-160] *)
  0xcb060194; (* sub x20, x12, x6 *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0xad44346c; (* ldp q12, q13, [x3, #128] *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x6f7a054a; (* ushr v10.2d, v10.2d, #6 *)
  0xa9365c55; (* stp x21, x23, [x2, #-160] *)
  0xa937444e; (* stp x14, x17, [x2, #-144] *)
  0x6f7a158a; (* usra v10.2d, v12.2d, #6 *)
  0xa94e440e; (* ldp x14, x17, [x0, #224] *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0xcb0b01b4; (* sub x20, x13, x11 *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x4eebbd4a; (* addp v10.2d, v10.2d, v11.2d *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0xa9385453; (* stp x19, x21, [x2, #-128] *)
  0xad7a306b; (* ldp q11, q12, [x3, #-192] *)
  0xa939384f; (* stp x15, x14, [x2, #-112] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xcb0c01ae; (* sub x14, x13, x12 *)
  0x9b0e7e2f; (* mul x15, x17, x14 *)
  0xad45386d; (* ldp q13, q14, [x3, #160] *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0x6f7a15ab; (* usra v11.2d, v13.2d, #6 *)
  0xa9514c11; (* ldp x17, x19, [x0, #272] *)
  0xcb050194; (* sub x20, x12, x5 *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0x9b147e35; (* mul x21, x17, x20 *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0xad46346b; (* ldp q11, q13, [x3, #192] *)
  0xa93a5456; (* stp x22, x21, [x2, #-96] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa93b4450; (* stp x16, x17, [x2, #-80] *)
  0xcb060170; (* sub x16, x11, x6 *)
  0xad49406f; (* ldp q15, q16, [x3, #288] *)
  0x9b107e71; (* mul x17, x19, x16 *)
  0x6f7a15eb; (* usra v11.2d, v15.2d, #6 *)
  0x9b507e70; (* smulh x16, x19, x16 *)
  0xa93c444f; (* stp x15, x17, [x2, #-64] *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0xa93d404e; (* stp x14, x16, [x2, #-48] *)
  0xa9463c0e; (* ldp x14, x15, [x0, #96] *)
  0xad793c6b; (* ldp q11, q15, [x3, #-224] *)
  0xcb050130; (* sub x16, x9, x5 *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0xad41446b; (* ldp q11, q17, [x3, #32] *)
  0xcb060150; (* sub x16, x10, x6 *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0xa9505010; (* ldp x16, x20, [x0, #256] *)
  0xcb050155; (* sub x21, x10, x5 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0xad47306b; (* ldp q11, q12, [x3, #224] *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0xa93e5851; (* stp x17, x22, [x2, #-32] *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0xa93f404e; (* stp x14, x16, [x2, #-16] *)
  0xad48386b; (* ldp q11, q14, [x3, #256] *)
  0xcb06012e; (* sub x14, x9, x6 *)
  0x9b0e7e90; (* mul x16, x20, x14 *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0x9b4e7e8e; (* smulh x14, x20, x14 *)
  0x4ef085ab; (* add v11.2d, v13.2d, v16.2d *)
  0xa94d5011; (* ldp x17, x20, [x0, #208] *)
  0xcb0901b5; (* sub x21, x13, x9 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0x9b157e36; (* mul x22, x17, x21 *)
  0x9b557e31; (* smulh x17, x17, x21 *)
  0xad7c346b; (* ldp q11, q13, [x3, #-128] *)
  0xcb0a01b5; (* sub x21, x13, x10 *)
  0x6f7a156f; (* usra v15.2d, v11.2d, #6 *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0xad7f406b; (* ldp q11, q16, [x3, #-32] *)
  0xa9004057; (* stp x23, x16, [x2] *)
  0x6f7a1571; (* usra v17.2d, v11.2d, #6 *)
  0xa9013854; (* stp x20, x14, [x2, #16] *)
  0xa94c400e; (* ldp x14, x16, [x0, #192] *)
  0x4ef185eb; (* add v11.2d, v15.2d, v17.2d *)
  0xcb0701b4; (* sub x20, x13, x7 *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0xad403c6b; (* ldp q11, q15, [x3] *)
  0xcb0801ad; (* sub x13, x13, x8 *)
  0x9b0d7e14; (* mul x20, x16, x13 *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0xad4a446b; (* ldp q11, q17, [x3, #320] *)
  0xa9025854; (* stp x20, x22, [x2, #32] *)
  0xa903444d; (* stp x13, x17, [x2, #48] *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0xa952400d; (* ldp x13, x16, [x0, #288] *)
  0xcb070151; (* sub x17, x10, x7 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0x9b117db4; (* mul x20, x13, x17 *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0x9b517dad; (* smulh x13, x13, x17 *)
  0xa9045053; (* stp x19, x20, [x2, #64] *)
  0xad7d306b; (* ldp q11, q12, [x3, #-96] *)
  0xa905344f; (* stp x15, x13, [x2, #80] *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0xcb08012d; (* sub x13, x9, x8 *)
  0x9b0d7e0f; (* mul x15, x16, x13 *)
  0xad7e386b; (* ldp q11, q14, [x3, #-64] *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0xa9484410; (* ldp x16, x17, [x0, #128] *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0xcb070133; (* sub x19, x9, x7 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x4ef085ac; (* add v12.2d, v13.2d, v16.2d *)
  0xa9063c54; (* stp x20, x15, [x2, #96] *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xa9073450; (* stp x16, x13, [x2, #112] *)
  0xcb08014d; (* sub x13, x10, x8 *)
  0xad42346c; (* ldp q12, q13, [x3, #64] *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0x6f7a158f; (* usra v15.2d, v12.2d, #6 *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0xa9494410; (* ldp x16, x17, [x0, #144] *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0xcb070173; (* sub x19, x11, x7 *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0xad43346c; (* ldp q12, q13, [x3, #96] *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x6f7a1591; (* usra v17.2d, v12.2d, #6 *)
  0xa908504f; (* stp x15, x20, [x2, #128] *)
  0xa909404d; (* stp x13, x16, [x2, #144] *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0xcb08018d; (* sub x13, x12, x8 *)
  0x4ef185ec; (* add v12.2d, v15.2d, v17.2d *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xa9534410; (* ldp x16, x17, [x0, #304] *)
  0xcb070193; (* sub x19, x12, x7 *)
  0x4eca796c; (* zip2 v12.2d, v11.2d, v10.2d *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x6ef8458c; (* ushl v12.2d, v12.2d, v24.2d *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0xa90a5454; (* stp x20, x21, [x2, #160] *)
  0x4eec84c6; (* add v6.2d, v6.2d, v12.2d *)
  0xa90b3850; (* stp x16, x14, [x2, #176] *)
  0x4eea856a; (* add v10.2d, v11.2d, v10.2d *)
  0xcb08016e; (* sub x14, x11, x8 *)
  0x9b0e7e30; (* mul x16, x17, x14 *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0xa90c3c50; (* stp x16, x15, [x2, #192] *)
  0x4e3f1cca; (* and v10.16b, v6.16b, v31.16b *)
  0xa90d344e; (* stp x14, x13, [x2, #208] *)
  0x4e3f1ceb; (* and v11.16b, v7.16b, v31.16b *)
  0xa94f380d; (* ldp x13, x14, [x0, #240] *)
  0xcb05010f; (* sub x15, x8, x5 *)
  0x4e3f1d0c; (* and v12.16b, v8.16b, v31.16b *)
  0x9b0f7db0; (* mul x16, x13, x15 *)
  0x4e3e1d2d; (* and v13.16b, v9.16b, v30.16b *)
  0x9b4f7dad; (* smulh x13, x13, x15 *)
  0xcb0600ef; (* sub x15, x7, x6 *)
  0x4e3d1cae; (* and v14.16b, v5.16b, v29.16b *)
  0x9b0f7dd1; (* mul x17, x14, x15 *)
  0x9b4f7dce; (* smulh x14, x14, x15 *)
  0x6f4604c6; (* ushr v6.2d, v6.2d, #58 *)
  0xa9544c0f; (* ldp x15, x19, [x0, #320] *)
  0x6f4604e7; (* ushr v7.2d, v7.2d, #58 *)
  0xcb090194; (* sub x20, x12, x9 *)
  0x9b147df5; (* mul x21, x15, x20 *)
  0x6f460508; (* ushr v8.2d, v8.2d, #58 *)
  0x9b547def; (* smulh x15, x15, x20 *)
  0x6efc4529; (* ushl v9.2d, v9.2d, v28.2d *)
  0xa90e4055; (* stp x21, x16, [x2, #224] *)
  0xa90f344f; (* stp x15, x13, [x2, #240] *)
  0x6f4604a5; (* ushr v5.2d, v5.2d, #58 *)
  0xcb0a016d; (* sub x13, x11, x10 *)
  0x9b0d7e6f; (* mul x15, x19, x13 *)
  0x6e054125; (* ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b4d7e6d; (* smulh x13, x19, x13 *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0xa910444f; (* stp x15, x17, [x2, #256] *)
  0xa911384d; (* stp x13, x14, [x2, #272] *)
  0x4ee68566; (* add v6.2d, v11.2d, v6.2d *)
  0xa955380d; (* ldp x13, x14, [x0, #336] *)
  0x4ee78587; (* add v7.2d, v12.2d, v7.2d *)
  0xcb0500c5; (* sub x5, x6, x5 *)
  0x9b057da6; (* mul x6, x13, x5 *)
  0x4ee885a8; (* add v8.2d, v13.2d, v8.2d *)
  0x9b457da5; (* smulh x5, x13, x5 *)
  0x4ee985c9; (* add v9.2d, v14.2d, v9.2d *)
  0xcb070107; (* sub x7, x8, x7 *)
  0x9b077dc8; (* mul x8, x14, x7 *)
  0x4f4354a5; (* shl v5.2d, v5.2d, #3 *)
  0x9b477dc7; (* smulh x7, x14, x7 *)
  0xa956380d; (* ldp x13, x14, [x0, #352] *)
  0x4f4354c6; (* shl v6.2d, v6.2d, #3 *)
  0xcb090149; (* sub x9, x10, x9 *)
  0x4f4354e7; (* shl v7.2d, v7.2d, #3 *)
  0x9b097daa; (* mul x10, x13, x9 *)
  0x9b497da9; (* smulh x9, x13, x9 *)
  0x4f435508; (* shl v8.2d, v8.2d, #3 *)
  0xa912184a; (* stp x10, x6, [x2, #288] *)
  0x4f435529; (* shl v9.2d, v9.2d, #3 *)
  0xa9131449; (* stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* sub x5, x12, x11 *)
  0xad001885; (* stp q5, q6, [x4] *)
  0x9b057dc6; (* mul x6, x14, x5 *)
  0x9b457dc5; (* smulh x5, x14, x5 *)
  0xad012087; (* stp q7, q8, [x4, #32] *)
  0xa9142046; (* stp x6, x8, [x2, #320] *)
  0x3d801089; (* str q9, [x4, #64] *)
  0xa9151c45; (* stp x5, x7, [x2, #336] *)
  0xd2760042; (* eor x2, x2, #0x400 *)
  0xd65f03c0  (* ret *)
]));;

let p521_hyb_cb_leaf_m0_mc = define_word_list "p521_hyb_cb_leaf_m0_mc"
 (term_of_bytes (p521_cb_bytes_of_words
[
  0xd2760043; (* eor x3, x2, #0x400 *)
  0xa9401825; (* ldp x5, x6, [x1] *)
  0xad749865; (* ldp q5, q6, [x3, #-368] *)
  0xa9412027; (* ldp x7, x8, [x1, #16] *)
  0xad75a067; (* ldp q7, q8, [x3, #-336] *)
  0xa9422829; (* ldp x9, x10, [x1, #32] *)
  0xa943302b; (* ldp x11, x12, [x1, #48] *)
  0xad76a869; (* ldp q9, q10, [x3, #-304] *)
  0xf940202d; (* ldr x13, [x1, #64] *)
  0xa9403c0e; (* ldp x14, x15, [x0] *)
  0xad77b06b; (* ldp q11, q12, [x3, #-272] *)
  0x9b057dd0; (* mul x16, x14, x5 *)
  0x3cd1006d; (* ldur q13, [x3, #-240] *)
  0x9bc57dce; (* umulh x14, x14, x5 *)
  0x9b067df1; (* mul x17, x15, x6 *)
  0x6f7a04a5; (* ushr v5.2d, v5.2d, #6 *)
  0x9bc67def; (* umulh x15, x15, x6 *)
  0xa9294450; (* stp x16, x17, [x2, #-368] *)
  0x4ee684a5; (* add v5.2d, v5.2d, v6.2d *)
  0xa92a3c4e; (* stp x14, x15, [x2, #-352] *)
  0x6f7a04e7; (* ushr v7.2d, v7.2d, #6 *)
  0xa9413c0e; (* ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* mul x16, x14, x7 *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0x9bc77dce; (* umulh x14, x14, x7 *)
  0x9b087df1; (* mul x17, x15, x8 *)
  0x6f7a0529; (* ushr v9.2d, v9.2d, #6 *)
  0x9bc87def; (* umulh x15, x15, x8 *)
  0x4eea8529; (* add v9.2d, v9.2d, v10.2d *)
  0xa92b4450; (* stp x16, x17, [x2, #-336] *)
  0xa92c3c4e; (* stp x14, x15, [x2, #-320] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa9423c0e; (* ldp x14, x15, [x0, #32] *)
  0x9b097dd0; (* mul x16, x14, x9 *)
  0x4eec856b; (* add v11.2d, v11.2d, v12.2d *)
  0x9bc97dce; (* umulh x14, x14, x9 *)
  0x6ef745ae; (* ushl v14.2d, v13.2d, v23.2d *)
  0x9b0a7df1; (* mul x17, x15, x10 *)
  0x9bca7def; (* umulh x15, x15, x10 *)
  0x4ef9bdce; (* addp v14.2d, v14.2d, v25.2d *)
  0xa92d4450; (* stp x16, x17, [x2, #-304] *)
  0xa92e3c4e; (* stp x14, x15, [x2, #-288] *)
  0x4ed979ad; (* zip2 v13.2d, v13.2d, v25.2d *)
  0xa9433c0e; (* ldp x14, x15, [x0, #48] *)
  0x4eee856b; (* add v11.2d, v11.2d, v14.2d *)
  0x9b0b7dd0; (* mul x16, x14, x11 *)
  0x9bcb7dce; (* umulh x14, x14, x11 *)
  0x4eeb852f; (* add v15.2d, v9.2d, v11.2d *)
  0x9b0c7df1; (* mul x17, x15, x12 *)
  0x9bcc7def; (* umulh x15, x15, x12 *)
  0x4ee984e7; (* add v7.2d, v7.2d, v9.2d *)
  0xa92f4450; (* stp x16, x17, [x2, #-272] *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0xa9303c4e; (* stp x14, x15, [x2, #-256] *)
  0xf940200e; (* ldr x14, [x0, #64] *)
  0x4ee784a5; (* add v5.2d, v5.2d, v7.2d *)
  0x9b0d7dcf; (* mul x15, x14, x13 *)
  0x9bcd7dce; (* umulh x14, x14, x13 *)
  0x4ee5bca9; (* addp v9.2d, v5.2d, v5.2d *)
  0xa931384f; (* stp x15, x14, [x2, #-240] *)
  0x6e1940a5; (* ext v5.16b, v5.16b, v25.16b, #8 *)
  0xa9453c0e; (* ldp x14, x15, [x0, #80] *)
  0xcb0500f0; (* sub x16, x7, x5 *)
  0x4ee58525; (* add v5.2d, v9.2d, v5.2d *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0x4efb84a5; (* add v5.2d, v5.2d, v27.2d *)
  0xcb060110; (* sub x16, x8, x6 *)
  0x4ee784a7; (* add v7.2d, v5.2d, v7.2d *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0x4ee684e6; (* add v6.2d, v7.2d, v6.2d *)
  0xa94a5010; (* ldp x16, x20, [x0, #160] *)
  0xcb090175; (* sub x21, x11, x9 *)
  0x4eef84a7; (* add v7.2d, v5.2d, v15.2d *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0xcb0a0195; (* sub x21, x12, x10 *)
  0x4eeb84a8; (* add v8.2d, v5.2d, v11.2d *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0x4eea8508; (* add v8.2d, v8.2d, v10.2d *)
  0xa9325c51; (* stp x17, x23, [x2, #-224] *)
  0x4eee84a9; (* add v9.2d, v5.2d, v14.2d *)
  0xa933504e; (* stp x14, x20, [x2, #-208] *)
  0xa94b440e; (* ldp x14, x17, [x0, #176] *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xcb0501b4; (* sub x20, x13, x5 *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x4efa8529; (* add v9.2d, v9.2d, v26.2d *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0x4ed938a5; (* zip1 v5.2d, v5.2d, v25.2d *)
  0xcb0601b4; (* sub x20, x13, x6 *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0x4eed84a5; (* add v5.2d, v5.2d, v13.2d *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0xa9345857; (* stp x23, x22, [x2, #-192] *)
  0xad7b2c6a; (* ldp q10, q11, [x3, #-160] *)
  0xa9354051; (* stp x17, x16, [x2, #-176] *)
  0xad44346c; (* ldp q12, q13, [x3, #128] *)
  0xa9474410; (* ldp x16, x17, [x0, #112] *)
  0xcb050174; (* sub x20, x11, x5 *)
  0x6f7a054a; (* ushr v10.2d, v10.2d, #6 *)
  0x9b147e16; (* mul x22, x16, x20 *)
  0x9b547e10; (* smulh x16, x16, x20 *)
  0x6f7a158a; (* usra v10.2d, v12.2d, #6 *)
  0xcb060194; (* sub x20, x12, x6 *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x4eebbd4a; (* addp v10.2d, v10.2d, v11.2d *)
  0xa9365c55; (* stp x21, x23, [x2, #-160] *)
  0xad7a306b; (* ldp q11, q12, [x3, #-192] *)
  0xa937444e; (* stp x14, x17, [x2, #-144] *)
  0xa94e440e; (* ldp x14, x17, [x0, #224] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xcb0b01b4; (* sub x20, x13, x11 *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0xad45386d; (* ldp q13, q14, [x3, #160] *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0x6f7a15ab; (* usra v11.2d, v13.2d, #6 *)
  0xa9385453; (* stp x19, x21, [x2, #-128] *)
  0xa939384f; (* stp x15, x14, [x2, #-112] *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0xcb0c01ae; (* sub x14, x13, x12 *)
  0x9b0e7e2f; (* mul x15, x17, x14 *)
  0xad46346b; (* ldp q11, q13, [x3, #192] *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa9514c11; (* ldp x17, x19, [x0, #272] *)
  0xcb050194; (* sub x20, x12, x5 *)
  0xad49406f; (* ldp q15, q16, [x3, #288] *)
  0x9b147e35; (* mul x21, x17, x20 *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x6f7a15eb; (* usra v11.2d, v15.2d, #6 *)
  0xa93a5456; (* stp x22, x21, [x2, #-96] *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0xa93b4450; (* stp x16, x17, [x2, #-80] *)
  0xcb060170; (* sub x16, x11, x6 *)
  0xad793c6b; (* ldp q11, q15, [x3, #-224] *)
  0x9b107e71; (* mul x17, x19, x16 *)
  0x9b507e70; (* smulh x16, x19, x16 *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0xa93c444f; (* stp x15, x17, [x2, #-64] *)
  0xad41446b; (* ldp q11, q17, [x3, #32] *)
  0xa93d404e; (* stp x14, x16, [x2, #-48] *)
  0xa9463c0e; (* ldp x14, x15, [x0, #96] *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0xcb050130; (* sub x16, x9, x5 *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0xcb060150; (* sub x16, x10, x6 *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0xad47306b; (* ldp q11, q12, [x3, #224] *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0xa9505010; (* ldp x16, x20, [x0, #256] *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0xcb050155; (* sub x21, x10, x5 *)
  0xad48386b; (* ldp q11, q14, [x3, #256] *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0xa93e5851; (* stp x17, x22, [x2, #-32] *)
  0xa93f404e; (* stp x14, x16, [x2, #-16] *)
  0x4ef085ab; (* add v11.2d, v13.2d, v16.2d *)
  0xcb06012e; (* sub x14, x9, x6 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0x9b0e7e90; (* mul x16, x20, x14 *)
  0x9b4e7e8e; (* smulh x14, x20, x14 *)
  0xad7c346b; (* ldp q11, q13, [x3, #-128] *)
  0xa94d5011; (* ldp x17, x20, [x0, #208] *)
  0xcb0901b5; (* sub x21, x13, x9 *)
  0x6f7a156f; (* usra v15.2d, v11.2d, #6 *)
  0x9b157e36; (* mul x22, x17, x21 *)
  0xad7f406b; (* ldp q11, q16, [x3, #-32] *)
  0x9b557e31; (* smulh x17, x17, x21 *)
  0xcb0a01b5; (* sub x21, x13, x10 *)
  0x6f7a1571; (* usra v17.2d, v11.2d, #6 *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0x4ef185eb; (* add v11.2d, v15.2d, v17.2d *)
  0xa9004057; (* stp x23, x16, [x2] *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0xa9013854; (* stp x20, x14, [x2, #16] *)
  0xa94c400e; (* ldp x14, x16, [x0, #192] *)
  0xad403c6b; (* ldp q11, q15, [x3] *)
  0xcb0701b4; (* sub x20, x13, x7 *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0xad4a446b; (* ldp q11, q17, [x3, #320] *)
  0xcb0801ad; (* sub x13, x13, x8 *)
  0x9b0d7e14; (* mul x20, x16, x13 *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0xa9025854; (* stp x20, x22, [x2, #32] *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0xa903444d; (* stp x13, x17, [x2, #48] *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0xa952400d; (* ldp x13, x16, [x0, #288] *)
  0xcb070151; (* sub x17, x10, x7 *)
  0xad7d306b; (* ldp q11, q12, [x3, #-96] *)
  0x9b117db4; (* mul x20, x13, x17 *)
  0x9b517dad; (* smulh x13, x13, x17 *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0xa9045053; (* stp x19, x20, [x2, #64] *)
  0xad7e386b; (* ldp q11, q14, [x3, #-64] *)
  0xa905344f; (* stp x15, x13, [x2, #80] *)
  0xcb08012d; (* sub x13, x9, x8 *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0x9b0d7e0f; (* mul x15, x16, x13 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0xa9484410; (* ldp x16, x17, [x0, #128] *)
  0x4ef085ac; (* add v12.2d, v13.2d, v16.2d *)
  0xcb070133; (* sub x19, x9, x7 *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0xad42346c; (* ldp q12, q13, [x3, #64] *)
  0xa9063c54; (* stp x20, x15, [x2, #96] *)
  0xa9073450; (* stp x16, x13, [x2, #112] *)
  0x6f7a158f; (* usra v15.2d, v12.2d, #6 *)
  0xcb08014d; (* sub x13, x10, x8 *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0xad43346c; (* ldp q12, q13, [x3, #96] *)
  0xa9494410; (* ldp x16, x17, [x0, #144] *)
  0xcb070173; (* sub x19, x11, x7 *)
  0x6f7a1591; (* usra v17.2d, v12.2d, #6 *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0xa908504f; (* stp x15, x20, [x2, #128] *)
  0x4ef185ec; (* add v12.2d, v15.2d, v17.2d *)
  0xa909404d; (* stp x13, x16, [x2, #144] *)
  0xcb08018d; (* sub x13, x12, x8 *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0x4eca796c; (* zip2 v12.2d, v11.2d, v10.2d *)
  0xa9534410; (* ldp x16, x17, [x0, #304] *)
  0x6ef8458c; (* ushl v12.2d, v12.2d, v24.2d *)
  0xcb070193; (* sub x19, x12, x7 *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x4eec84c6; (* add v6.2d, v6.2d, v12.2d *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0xa90a5454; (* stp x20, x21, [x2, #160] *)
  0x4eea856a; (* add v10.2d, v11.2d, v10.2d *)
  0xa90b3850; (* stp x16, x14, [x2, #176] *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0xcb08016e; (* sub x14, x11, x8 *)
  0x9b0e7e30; (* mul x16, x17, x14 *)
  0x4e3f1cca; (* and v10.16b, v6.16b, v31.16b *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0xa90c3c50; (* stp x16, x15, [x2, #192] *)
  0x4e3f1ceb; (* and v11.16b, v7.16b, v31.16b *)
  0xa90d344e; (* stp x14, x13, [x2, #208] *)
  0x4e3f1d0c; (* and v12.16b, v8.16b, v31.16b *)
  0xa94f380d; (* ldp x13, x14, [x0, #240] *)
  0xcb05010f; (* sub x15, x8, x5 *)
  0x4e3e1d2d; (* and v13.16b, v9.16b, v30.16b *)
  0x9b0f7db0; (* mul x16, x13, x15 *)
  0x9b4f7dad; (* smulh x13, x13, x15 *)
  0x4e3d1cae; (* and v14.16b, v5.16b, v29.16b *)
  0xcb0600ef; (* sub x15, x7, x6 *)
  0x6f4604c6; (* ushr v6.2d, v6.2d, #58 *)
  0x9b0f7dd1; (* mul x17, x14, x15 *)
  0x9b4f7dce; (* smulh x14, x14, x15 *)
  0x6f4604e7; (* ushr v7.2d, v7.2d, #58 *)
  0xa9544c0f; (* ldp x15, x19, [x0, #320] *)
  0xcb090194; (* sub x20, x12, x9 *)
  0x6f460508; (* ushr v8.2d, v8.2d, #58 *)
  0x9b147df5; (* mul x21, x15, x20 *)
  0x6efc4529; (* ushl v9.2d, v9.2d, v28.2d *)
  0x9b547def; (* smulh x15, x15, x20 *)
  0xa90e4055; (* stp x21, x16, [x2, #224] *)
  0x6f4604a5; (* ushr v5.2d, v5.2d, #58 *)
  0xa90f344f; (* stp x15, x13, [x2, #240] *)
  0xcb0a016d; (* sub x13, x11, x10 *)
  0x6e054125; (* ext v5.16b, v9.16b, v5.16b, #8 *)
  0x9b0d7e6f; (* mul x15, x19, x13 *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0x9b4d7e6d; (* smulh x13, x19, x13 *)
  0xa910444f; (* stp x15, x17, [x2, #256] *)
  0x4ee68566; (* add v6.2d, v11.2d, v6.2d *)
  0xa911384d; (* stp x13, x14, [x2, #272] *)
  0xa955380d; (* ldp x13, x14, [x0, #336] *)
  0x4ee78587; (* add v7.2d, v12.2d, v7.2d *)
  0xcb0500c5; (* sub x5, x6, x5 *)
  0x4ee885a8; (* add v8.2d, v13.2d, v8.2d *)
  0x9b057da6; (* mul x6, x13, x5 *)
  0x9b457da5; (* smulh x5, x13, x5 *)
  0x4ee985c9; (* add v9.2d, v14.2d, v9.2d *)
  0xcb070107; (* sub x7, x8, x7 *)
  0x9b077dc8; (* mul x8, x14, x7 *)
  0x4f4354a5; (* shl v5.2d, v5.2d, #3 *)
  0x9b477dc7; (* smulh x7, x14, x7 *)
  0x4f4354c6; (* shl v6.2d, v6.2d, #3 *)
  0xa956380d; (* ldp x13, x14, [x0, #352] *)
  0xcb090149; (* sub x9, x10, x9 *)
  0x4f4354e7; (* shl v7.2d, v7.2d, #3 *)
  0x9b097daa; (* mul x10, x13, x9 *)
  0x9b497da9; (* smulh x9, x13, x9 *)
  0x4f435508; (* shl v8.2d, v8.2d, #3 *)
  0xa912184a; (* stp x10, x6, [x2, #288] *)
  0x4f435529; (* shl v9.2d, v9.2d, #3 *)
  0xa9131449; (* stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* sub x5, x12, x11 *)
  0xad001885; (* stp q5, q6, [x4] *)
  0x9b057dc6; (* mul x6, x14, x5 *)
  0x9b457dc5; (* smulh x5, x14, x5 *)
  0xad012087; (* stp q7, q8, [x4, #32] *)
  0xa9142046; (* stp x6, x8, [x2, #320] *)
  0x3d801089; (* str q9, [x4, #64] *)
  0xa9151c45; (* stp x5, x7, [x2, #336] *)
  0xd2760042; (* eor x2, x2, #0x400 *)
  0xd65f03c0  (* ret *)
]));;

let p521_hyb_cb_leaf_mL_mc = define_word_list "p521_hyb_cb_leaf_mL_mc"
 (term_of_bytes (p521_cb_bytes_of_words
[
  0xd2760043; (* eor x3, x2, #0x400 *)
  0xa9401825; (* ldp x5, x6, [x1] *)
  0xa9412027; (* ldp x7, x8, [x1, #16] *)
  0xa9422829; (* ldp x9, x10, [x1, #32] *)
  0xa943302b; (* ldp x11, x12, [x1, #48] *)
  0xf940202d; (* ldr x13, [x1, #64] *)
  0xa9403c0e; (* ldp x14, x15, [x0] *)
  0x9b057dd0; (* mul x16, x14, x5 *)
  0x9bc57dce; (* umulh x14, x14, x5 *)
  0x9b067df1; (* mul x17, x15, x6 *)
  0x9bc67def; (* umulh x15, x15, x6 *)
  0xa9294450; (* stp x16, x17, [x2, #-368] *)
  0xa92a3c4e; (* stp x14, x15, [x2, #-352] *)
  0xa9413c0e; (* ldp x14, x15, [x0, #16] *)
  0x9b077dd0; (* mul x16, x14, x7 *)
  0x9bc77dce; (* umulh x14, x14, x7 *)
  0x9b087df1; (* mul x17, x15, x8 *)
  0x9bc87def; (* umulh x15, x15, x8 *)
  0xa92b4450; (* stp x16, x17, [x2, #-336] *)
  0xa92c3c4e; (* stp x14, x15, [x2, #-320] *)
  0xa9423c0e; (* ldp x14, x15, [x0, #32] *)
  0xad749865; (* ldp q5, q6, [x3, #-368] *)
  0x9b097dd0; (* mul x16, x14, x9 *)
  0xad75a067; (* ldp q7, q8, [x3, #-336] *)
  0x9bc97dce; (* umulh x14, x14, x9 *)
  0xad76a869; (* ldp q9, q10, [x3, #-304] *)
  0x9b0a7df1; (* mul x17, x15, x10 *)
  0xad77b06b; (* ldp q11, q12, [x3, #-272] *)
  0x9bca7def; (* umulh x15, x15, x10 *)
  0x3cd1006d; (* ldur q13, [x3, #-240] *)
  0xa92d4450; (* stp x16, x17, [x2, #-304] *)
  0x6f7a04a5; (* ushr v5.2d, v5.2d, #6 *)
  0xa92e3c4e; (* stp x14, x15, [x2, #-288] *)
  0x4ee684a5; (* add v5.2d, v5.2d, v6.2d *)
  0xa9433c0e; (* ldp x14, x15, [x0, #48] *)
  0x6f7a04e7; (* ushr v7.2d, v7.2d, #6 *)
  0x9b0b7dd0; (* mul x16, x14, x11 *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0x9bcb7dce; (* umulh x14, x14, x11 *)
  0x6f7a0529; (* ushr v9.2d, v9.2d, #6 *)
  0x9b0c7df1; (* mul x17, x15, x12 *)
  0x4eea8529; (* add v9.2d, v9.2d, v10.2d *)
  0x9bcc7def; (* umulh x15, x15, x12 *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa92f4450; (* stp x16, x17, [x2, #-272] *)
  0x4eec856b; (* add v11.2d, v11.2d, v12.2d *)
  0xa9303c4e; (* stp x14, x15, [x2, #-256] *)
  0x6ef745ae; (* ushl v14.2d, v13.2d, v23.2d *)
  0xf940200e; (* ldr x14, [x0, #64] *)
  0x4ef9bdce; (* addp v14.2d, v14.2d, v25.2d *)
  0x9b0d7dcf; (* mul x15, x14, x13 *)
  0x4ed979ad; (* zip2 v13.2d, v13.2d, v25.2d *)
  0x9bcd7dce; (* umulh x14, x14, x13 *)
  0x4eee856b; (* add v11.2d, v11.2d, v14.2d *)
  0xa931384f; (* stp x15, x14, [x2, #-240] *)
  0x4eeb852f; (* add v15.2d, v9.2d, v11.2d *)
  0xa9453c0e; (* ldp x14, x15, [x0, #80] *)
  0x4ee984e7; (* add v7.2d, v7.2d, v9.2d *)
  0xcb0500f0; (* sub x16, x7, x5 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x4ee784a5; (* add v5.2d, v5.2d, v7.2d *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0x4ee5bca9; (* addp v9.2d, v5.2d, v5.2d *)
  0xcb060110; (* sub x16, x8, x6 *)
  0x6e1940a5; (* ext v5.16b, v5.16b, v25.16b, #8 *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0x4ee58525; (* add v5.2d, v9.2d, v5.2d *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0x4efb84a5; (* add v5.2d, v5.2d, v27.2d *)
  0xa94a5010; (* ldp x16, x20, [x0, #160] *)
  0x4ee784a7; (* add v7.2d, v5.2d, v7.2d *)
  0xcb090175; (* sub x21, x11, x9 *)
  0x4ee684e6; (* add v6.2d, v7.2d, v6.2d *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0x4eef84a7; (* add v7.2d, v5.2d, v15.2d *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0x4ee884e7; (* add v7.2d, v7.2d, v8.2d *)
  0xcb0a0195; (* sub x21, x12, x10 *)
  0x4eeb84a8; (* add v8.2d, v5.2d, v11.2d *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x4eea8508; (* add v8.2d, v8.2d, v10.2d *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0x4eee84a9; (* add v9.2d, v5.2d, v14.2d *)
  0xa9325c51; (* stp x17, x23, [x2, #-224] *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xa933504e; (* stp x14, x20, [x2, #-208] *)
  0x4efa8529; (* add v9.2d, v9.2d, v26.2d *)
  0xa94b440e; (* ldp x14, x17, [x0, #176] *)
  0x4ed938a5; (* zip1 v5.2d, v5.2d, v25.2d *)
  0xcb0501b4; (* sub x20, x13, x5 *)
  0x4eed84a5; (* add v5.2d, v5.2d, v13.2d *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0xad7b2c6a; (* ldp q10, q11, [x3, #-160] *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0xad44346c; (* ldp q12, q13, [x3, #128] *)
  0xcb0601b4; (* sub x20, x13, x6 *)
  0x6f7a054a; (* ushr v10.2d, v10.2d, #6 *)
  0x6f7a158a; (* usra v10.2d, v12.2d, #6 *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x4eebbd4a; (* addp v10.2d, v10.2d, v11.2d *)
  0xa9345857; (* stp x23, x22, [x2, #-192] *)
  0xad7a306b; (* ldp q11, q12, [x3, #-192] *)
  0xa9354051; (* stp x17, x16, [x2, #-176] *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0xa9474410; (* ldp x16, x17, [x0, #112] *)
  0xad45386d; (* ldp q13, q14, [x3, #160] *)
  0xcb050174; (* sub x20, x11, x5 *)
  0x6f7a15ab; (* usra v11.2d, v13.2d, #6 *)
  0x9b147e16; (* mul x22, x16, x20 *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0x9b547e10; (* smulh x16, x16, x20 *)
  0xad46346b; (* ldp q11, q13, [x3, #192] *)
  0xcb060194; (* sub x20, x12, x6 *)
  0x6f7a056b; (* ushr v11.2d, v11.2d, #6 *)
  0x9b147e37; (* mul x23, x17, x20 *)
  0xad49406f; (* ldp q15, q16, [x3, #288] *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x6f7a15eb; (* usra v11.2d, v15.2d, #6 *)
  0xa9365c55; (* stp x21, x23, [x2, #-160] *)
  0x4eeb84c6; (* add v6.2d, v6.2d, v11.2d *)
  0xa937444e; (* stp x14, x17, [x2, #-144] *)
  0xad793c6b; (* ldp q11, q15, [x3, #-224] *)
  0xa94e440e; (* ldp x14, x17, [x0, #224] *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0xcb0b01b4; (* sub x20, x13, x11 *)
  0xad41446b; (* ldp q11, q17, [x3, #32] *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0xa9385453; (* stp x19, x21, [x2, #-128] *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0xa939384f; (* stp x15, x14, [x2, #-112] *)
  0xad47306b; (* ldp q11, q12, [x3, #224] *)
  0xcb0c01ae; (* sub x14, x13, x12 *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0x9b0e7e2f; (* mul x15, x17, x14 *)
  0xad48386b; (* ldp q11, q14, [x3, #256] *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0xa9514c11; (* ldp x17, x19, [x0, #272] *)
  0x4ef085ab; (* add v11.2d, v13.2d, v16.2d *)
  0xcb050194; (* sub x20, x12, x5 *)
  0x4eeb84e7; (* add v7.2d, v7.2d, v11.2d *)
  0x9b147e35; (* mul x21, x17, x20 *)
  0xad7c346b; (* ldp q11, q13, [x3, #-128] *)
  0x9b547e31; (* smulh x17, x17, x20 *)
  0x6f7a156f; (* usra v15.2d, v11.2d, #6 *)
  0xa93a5456; (* stp x22, x21, [x2, #-96] *)
  0xad7f406b; (* ldp q11, q16, [x3, #-32] *)
  0xa93b4450; (* stp x16, x17, [x2, #-80] *)
  0x6f7a1571; (* usra v17.2d, v11.2d, #6 *)
  0xcb060170; (* sub x16, x11, x6 *)
  0x4ef185eb; (* add v11.2d, v15.2d, v17.2d *)
  0x9b107e71; (* mul x17, x19, x16 *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0x9b507e70; (* smulh x16, x19, x16 *)
  0xad403c6b; (* ldp q11, q15, [x3] *)
  0xa93c444f; (* stp x15, x17, [x2, #-64] *)
  0x6f7a156c; (* usra v12.2d, v11.2d, #6 *)
  0xa93d404e; (* stp x14, x16, [x2, #-48] *)
  0xad4a446b; (* ldp q11, q17, [x3, #320] *)
  0xa9463c0e; (* ldp x14, x15, [x0, #96] *)
  0x6f7a156e; (* usra v14.2d, v11.2d, #6 *)
  0xcb050130; (* sub x16, x9, x5 *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0x9b107dd1; (* mul x17, x14, x16 *)
  0x4eeb8508; (* add v8.2d, v8.2d, v11.2d *)
  0x9b507dce; (* smulh x14, x14, x16 *)
  0xad7d306b; (* ldp q11, q12, [x3, #-96] *)
  0xcb060150; (* sub x16, x10, x6 *)
  0x6f7a156d; (* usra v13.2d, v11.2d, #6 *)
  0x9b107df3; (* mul x19, x15, x16 *)
  0xad7e386b; (* ldp q11, q14, [x3, #-64] *)
  0x9b507def; (* smulh x15, x15, x16 *)
  0x6f7a1570; (* usra v16.2d, v11.2d, #6 *)
  0xa9505010; (* ldp x16, x20, [x0, #256] *)
  0x4eee858b; (* add v11.2d, v12.2d, v14.2d *)
  0xcb050155; (* sub x21, x10, x5 *)
  0x4ef085ac; (* add v12.2d, v13.2d, v16.2d *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0x9b157e16; (* mul x22, x16, x21 *)
  0xad42346c; (* ldp q12, q13, [x3, #64] *)
  0x9b557e10; (* smulh x16, x16, x21 *)
  0x6f7a158f; (* usra v15.2d, v12.2d, #6 *)
  0xa93e5851; (* stp x17, x22, [x2, #-32] *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0xa93f404e; (* stp x14, x16, [x2, #-16] *)
  0xad43346c; (* ldp q12, q13, [x3, #96] *)
  0xcb06012e; (* sub x14, x9, x6 *)
  0x6f7a1591; (* usra v17.2d, v12.2d, #6 *)
  0x9b0e7e90; (* mul x16, x20, x14 *)
  0x4eed856b; (* add v11.2d, v11.2d, v13.2d *)
  0x9b4e7e8e; (* smulh x14, x20, x14 *)
  0x4ef185ec; (* add v12.2d, v15.2d, v17.2d *)
  0xa94d5011; (* ldp x17, x20, [x0, #208] *)
  0x4eec8529; (* add v9.2d, v9.2d, v12.2d *)
  0xcb0901b5; (* sub x21, x13, x9 *)
  0x4eca796c; (* zip2 v12.2d, v11.2d, v10.2d *)
  0x9b157e36; (* mul x22, x17, x21 *)
  0x6ef8458c; (* ushl v12.2d, v12.2d, v24.2d *)
  0x9b557e31; (* smulh x17, x17, x21 *)
  0x4eec84c6; (* add v6.2d, v6.2d, v12.2d *)
  0xcb0a01b5; (* sub x21, x13, x10 *)
  0x4eea856a; (* add v10.2d, v11.2d, v10.2d *)
  0x9b157e97; (* mul x23, x20, x21 *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0x9b557e94; (* smulh x20, x20, x21 *)
  0x4e3f1cca; (* and v10.16b, v6.16b, v31.16b *)
  0xa9004057; (* stp x23, x16, [x2] *)
  0x4e3f1ceb; (* and v11.16b, v7.16b, v31.16b *)
  0xa9013854; (* stp x20, x14, [x2, #16] *)
  0x4e3f1d0c; (* and v12.16b, v8.16b, v31.16b *)
  0xa94c400e; (* ldp x14, x16, [x0, #192] *)
  0x4e3e1d2d; (* and v13.16b, v9.16b, v30.16b *)
  0xcb0701b4; (* sub x20, x13, x7 *)
  0x4e3d1cae; (* and v14.16b, v5.16b, v29.16b *)
  0x9b147dd5; (* mul x21, x14, x20 *)
  0x6f4604c6; (* ushr v6.2d, v6.2d, #58 *)
  0x9b547dce; (* smulh x14, x14, x20 *)
  0x6f4604e7; (* ushr v7.2d, v7.2d, #58 *)
  0xcb0801ad; (* sub x13, x13, x8 *)
  0x6f460508; (* ushr v8.2d, v8.2d, #58 *)
  0x9b0d7e14; (* mul x20, x16, x13 *)
  0x6efc4529; (* ushl v9.2d, v9.2d, v28.2d *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0x6f4604a5; (* ushr v5.2d, v5.2d, #58 *)
  0xa9025854; (* stp x20, x22, [x2, #32] *)
  0x6e054125; (* ext v5.16b, v9.16b, v5.16b, #8 *)
  0xa903444d; (* stp x13, x17, [x2, #48] *)
  0x4ee58545; (* add v5.2d, v10.2d, v5.2d *)
  0xa952400d; (* ldp x13, x16, [x0, #288] *)
  0x4ee68566; (* add v6.2d, v11.2d, v6.2d *)
  0xcb070151; (* sub x17, x10, x7 *)
  0x4ee78587; (* add v7.2d, v12.2d, v7.2d *)
  0x9b117db4; (* mul x20, x13, x17 *)
  0x4ee885a8; (* add v8.2d, v13.2d, v8.2d *)
  0x9b517dad; (* smulh x13, x13, x17 *)
  0x4ee985c9; (* add v9.2d, v14.2d, v9.2d *)
  0xa9045053; (* stp x19, x20, [x2, #64] *)
  0x4f4354a5; (* shl v5.2d, v5.2d, #3 *)
  0xa905344f; (* stp x15, x13, [x2, #80] *)
  0x4f4354c6; (* shl v6.2d, v6.2d, #3 *)
  0xcb08012d; (* sub x13, x9, x8 *)
  0x4f4354e7; (* shl v7.2d, v7.2d, #3 *)
  0x9b0d7e0f; (* mul x15, x16, x13 *)
  0x4f435508; (* shl v8.2d, v8.2d, #3 *)
  0x9b4d7e0d; (* smulh x13, x16, x13 *)
  0x4f435529; (* shl v9.2d, v9.2d, #3 *)
  0xa9484410; (* ldp x16, x17, [x0, #128] *)
  0xad001885; (* stp q5, q6, [x4] *)
  0xcb070133; (* sub x19, x9, x7 *)
  0xad012087; (* stp q7, q8, [x4, #32] *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x3d801089; (* str q9, [x4, #64] *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x6ef644aa; (* ushl v10.2d, v5.2d, v22.2d *)
  0xa9063c54; (* stp x20, x15, [x2, #96] *)
  0x6ef644cb; (* ushl v11.2d, v6.2d, v22.2d *)
  0xa9073450; (* stp x16, x13, [x2, #112] *)
  0x6ef644ec; (* ushl v12.2d, v7.2d, v22.2d *)
  0xcb08014d; (* sub x13, x10, x8 *)
  0x6ef6450d; (* ushl v13.2d, v8.2d, v22.2d *)
  0x4e080529; (* dup v9.2d, v9.d[0] *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0x6ef64529; (* ushl v9.2d, v9.2d, v22.2d *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0x6eeb854e; (* sub v14.2d, v10.2d, v11.2d *)
  0xa9494410; (* ldp x16, x17, [x0, #144] *)
  0x6eec854f; (* sub v15.2d, v10.2d, v12.2d *)
  0xcb070173; (* sub x19, x11, x7 *)
  0xad02bc8e; (* stp q14, q15, [x4, #80] *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x6eed854e; (* sub v14.2d, v10.2d, v13.2d *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x6eec856f; (* sub v15.2d, v11.2d, v12.2d *)
  0xa908504f; (* stp x15, x20, [x2, #128] *)
  0xad03bc8e; (* stp q14, q15, [x4, #112] *)
  0xa909404d; (* stp x13, x16, [x2, #144] *)
  0x6eed856e; (* sub v14.2d, v11.2d, v13.2d *)
  0xcb08018d; (* sub x13, x12, x8 *)
  0x6eed858f; (* sub v15.2d, v12.2d, v13.2d *)
  0x9b0d7e2f; (* mul x15, x17, x13 *)
  0xad04bc8e; (* stp q14, q15, [x4, #144] *)
  0x9b4d7e2d; (* smulh x13, x17, x13 *)
  0x6ee9854a; (* sub v10.2d, v10.2d, v9.2d *)
  0xa9534410; (* ldp x16, x17, [x0, #304] *)
  0x6ee9856b; (* sub v11.2d, v11.2d, v9.2d *)
  0xcb070193; (* sub x19, x12, x7 *)
  0xad05ac8a; (* stp q10, q11, [x4, #176] *)
  0x9b137e14; (* mul x20, x16, x19 *)
  0x6ee9858a; (* sub v10.2d, v12.2d, v9.2d *)
  0x9b537e10; (* smulh x16, x16, x19 *)
  0x6ee985a9; (* sub v9.2d, v13.2d, v9.2d *)
  0xa90a5454; (* stp x20, x21, [x2, #160] *)
  0xad06a48a; (* stp q10, q9, [x4, #208] *)
  0xa90b3850; (* stp x16, x14, [x2, #176] *)
  0x6e0640c9; (* ext v9.16b, v6.16b, v6.16b, #8 *)
  0xcb08016e; (* sub x14, x11, x8 *)
  0x6ee984a9; (* sub v9.2d, v5.2d, v9.2d *)
  0x9b0e7e30; (* mul x16, x17, x14 *)
  0x6e0740ea; (* ext v10.16b, v7.16b, v7.16b, #8 *)
  0x9b4e7e2e; (* smulh x14, x17, x14 *)
  0x6eea84ab; (* sub v11.2d, v5.2d, v10.2d *)
  0xa90c3c50; (* stp x16, x15, [x2, #192] *)
  0xad07ac89; (* stp q9, q11, [x4, #240] *)
  0xa90d344e; (* stp x14, x13, [x2, #208] *)
  0x6e084109; (* ext v9.16b, v8.16b, v8.16b, #8 *)
  0xa94f380d; (* ldp x13, x14, [x0, #240] *)
  0x6ee984ab; (* sub v11.2d, v5.2d, v9.2d *)
  0xcb05010f; (* sub x15, x8, x5 *)
  0x6eea84ca; (* sub v10.2d, v6.2d, v10.2d *)
  0x9b0f7db0; (* mul x16, x13, x15 *)
  0xad08a88b; (* stp q11, q10, [x4, #272] *)
  0x9b4f7dad; (* smulh x13, x13, x15 *)
  0x6ee984ca; (* sub v10.2d, v6.2d, v9.2d *)
  0xcb0600ef; (* sub x15, x7, x6 *)
  0x4f41554a; (* shl v10.2d, v10.2d, #1 *)
  0x9b0f7dd1; (* mul x17, x14, x15 *)
  0x6ee984e9; (* sub v9.2d, v7.2d, v9.2d *)
  0x9b4f7dce; (* smulh x14, x14, x15 *)
  0x4f415529; (* shl v9.2d, v9.2d, #1 *)
  0xa9544c0f; (* ldp x15, x19, [x0, #320] *)
  0xad09a48a; (* stp q10, q9, [x4, #304] *)
  0xcb090194; (* sub x20, x12, x9 *)
  0x4ec628a9; (* trn1 v9.2d, v5.2d, v6.2d *)
  0x9b147df5; (* mul x21, x15, x20 *)
  0x4ec668a5; (* trn2 v5.2d, v5.2d, v6.2d *)
  0x9b547def; (* smulh x15, x15, x20 *)
  0x6ee58525; (* sub v5.2d, v9.2d, v5.2d *)
  0xa90e4055; (* stp x21, x16, [x2, #224] *)
  0x4ec828e6; (* trn1 v6.2d, v7.2d, v8.2d *)
  0xa90f344f; (* stp x15, x13, [x2, #240] *)
  0x4ec868e7; (* trn2 v7.2d, v7.2d, v8.2d *)
  0xcb0a016d; (* sub x13, x11, x10 *)
  0x6ee784c6; (* sub v6.2d, v6.2d, v7.2d *)
  0x9b0d7e6f; (* mul x15, x19, x13 *)
  0x4f4154c6; (* shl v6.2d, v6.2d, #1 *)
  0x9b4d7e6d; (* smulh x13, x19, x13 *)
  0xad0a9885; (* stp q5, q6, [x4, #336] *)
  0xa910444f; (* stp x15, x17, [x2, #256] *)
  0xa911384d; (* stp x13, x14, [x2, #272] *)
  0xa955380d; (* ldp x13, x14, [x0, #336] *)
  0xcb0500c5; (* sub x5, x6, x5 *)
  0x9b057da6; (* mul x6, x13, x5 *)
  0x9b457da5; (* smulh x5, x13, x5 *)
  0xcb070107; (* sub x7, x8, x7 *)
  0x9b077dc8; (* mul x8, x14, x7 *)
  0x9b477dc7; (* smulh x7, x14, x7 *)
  0xa956380d; (* ldp x13, x14, [x0, #352] *)
  0xcb090149; (* sub x9, x10, x9 *)
  0x9b097daa; (* mul x10, x13, x9 *)
  0x9b497da9; (* smulh x9, x13, x9 *)
  0xa912184a; (* stp x10, x6, [x2, #288] *)
  0xa9131449; (* stp x9, x5, [x2, #304] *)
  0xcb0b0185; (* sub x5, x12, x11 *)
  0x9b057dc6; (* mul x6, x14, x5 *)
  0x9b457dc5; (* smulh x5, x14, x5 *)
  0xa9142046; (* stp x6, x8, [x2, #320] *)
  0xa9151c45; (* stp x5, x7, [x2, #336] *)
  0xd2760042; (* eor x2, x2, #0x400 *)
  0xd65f03c0  (* ret *)
]));;

let p521_hyb_cb_lform_mc = define_word_list "p521_hyb_cb_lform_mc"
 (term_of_bytes (p521_cb_bytes_of_words
[
  0xad4018a5; (* ldp q5, q6, [x5] *)
  0xad4120a7; (* ldp q7, q8, [x5, #32] *)
  0x3dc010a9; (* ldr q9, [x5, #64] *)
  0x6ef644aa; (* ushl v10.2d, v5.2d, v22.2d *)
  0x6ef644cb; (* ushl v11.2d, v6.2d, v22.2d *)
  0x6ef644ec; (* ushl v12.2d, v7.2d, v22.2d *)
  0x6ef6450d; (* ushl v13.2d, v8.2d, v22.2d *)
  0x4e080529; (* dup v9.2d, v9.d[0] *)
  0x6ef64529; (* ushl v9.2d, v9.2d, v22.2d *)
  0x6eeb854e; (* sub v14.2d, v10.2d, v11.2d *)
  0x6eec854f; (* sub v15.2d, v10.2d, v12.2d *)
  0xad02bcae; (* stp q14, q15, [x5, #80] *)
  0x6eed854e; (* sub v14.2d, v10.2d, v13.2d *)
  0x6eec856f; (* sub v15.2d, v11.2d, v12.2d *)
  0xad03bcae; (* stp q14, q15, [x5, #112] *)
  0x6eed856e; (* sub v14.2d, v11.2d, v13.2d *)
  0x6eed858f; (* sub v15.2d, v12.2d, v13.2d *)
  0xad04bcae; (* stp q14, q15, [x5, #144] *)
  0x6ee9854a; (* sub v10.2d, v10.2d, v9.2d *)
  0x6ee9856b; (* sub v11.2d, v11.2d, v9.2d *)
  0xad05acaa; (* stp q10, q11, [x5, #176] *)
  0x6ee9858a; (* sub v10.2d, v12.2d, v9.2d *)
  0x6ee985a9; (* sub v9.2d, v13.2d, v9.2d *)
  0xad06a4aa; (* stp q10, q9, [x5, #208] *)
  0x6e0640c9; (* ext v9.16b, v6.16b, v6.16b, #8 *)
  0x6ee984a9; (* sub v9.2d, v5.2d, v9.2d *)
  0x6e0740ea; (* ext v10.16b, v7.16b, v7.16b, #8 *)
  0x6eea84ab; (* sub v11.2d, v5.2d, v10.2d *)
  0xad07aca9; (* stp q9, q11, [x5, #240] *)
  0x6e084109; (* ext v9.16b, v8.16b, v8.16b, #8 *)
  0x6ee984ab; (* sub v11.2d, v5.2d, v9.2d *)
  0x6eea84ca; (* sub v10.2d, v6.2d, v10.2d *)
  0xad08a8ab; (* stp q11, q10, [x5, #272] *)
  0x6ee984ca; (* sub v10.2d, v6.2d, v9.2d *)
  0x4f41554a; (* shl v10.2d, v10.2d, #1 *)
  0x6ee984e9; (* sub v9.2d, v7.2d, v9.2d *)
  0x4f415529; (* shl v9.2d, v9.2d, #1 *)
  0xad09a4aa; (* stp q10, q9, [x5, #304] *)
  0x4ec628a9; (* trn1 v9.2d, v5.2d, v6.2d *)
  0x4ec668a5; (* trn2 v5.2d, v5.2d, v6.2d *)
  0x6ee58525; (* sub v5.2d, v9.2d, v5.2d *)
  0x4ec828e6; (* trn1 v6.2d, v7.2d, v8.2d *)
  0x4ec868e7; (* trn2 v7.2d, v7.2d, v8.2d *)
  0x6ee784c6; (* sub v6.2d, v6.2d, v7.2d *)
  0x4f4154c6; (* shl v6.2d, v6.2d, #1 *)
  0xad0a98a5; (* stp q5, q6, [x5, #336] *)
  0xd65f03c0  (* ret *)
]));;

let CB_LEAF_M_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_leaf_m_mc;;
let CB_LEAF_M0_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_leaf_m0_mc;;
let CB_LEAF_ML_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_leaf_mL_mc;;
let CB_LFORM_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_lform_mc;;

(* Room address facts: from the 64-bit digit facts of the room                *)
(*   read (memory :> bytes64 (word_add (word_sub q (word 368)) (word 8i))) s = z_i *)
(* derive read (memory :> bytes128 A) s = word_join z_(i+1) z_i for an address  *)
(* term A at byte offset k from q.                                              *)

let cb_mk_addr q k =
  if k < 0 then mk_comb(mk_comb(`word_sub:int64->int64->int64`, q),
                        mk_comb(`word:num->int64`, mk_small_numeral(-k)))
  else if k = 0 then q
  else mk_comb(mk_comb(`word_add:int64->int64->int64`, q),
               mk_comb(`word:num->int64`, mk_small_numeral k));;

let cb_room_word_addr q base i =
  let b = cb_mk_addr q (-base) in
  if i = 0 then b
  else mk_comb(mk_comb(`word_add:int64->int64->int64`, b),
               mk_comb(`word:num->int64`, mk_small_numeral(8 * i)));;

let cb_read64 s addr =
  mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
           mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->(int64->byte,int64)component->(armstate,int64)component`,
                           `memory`),
                   mk_comb(`bytes64`, addr))), s);;

let cb_read128 s addr =
  mk_comb(mk_comb(`read:(armstate,int128)component->armstate->int128`,
           mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->(int64->byte,int128)component->(armstate,int128)component`,
                           `memory`),
                   mk_comb(`bytes128`, addr))), s);;

let cb_find_read_fact asl s addr =
  let pat = cb_read64 s addr in
  snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = pat) asl);;

let CB_ADDR_CONV eq = RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(REWR_CONV eq))));;

let cb_addr_eq a b =
  if a = b then REFL a else
  try WORD_RULE(mk_eq(a, b)) with Failure _ ->
  prove(mk_eq(a, b), CONV_TAC WORD_BLAST);;

(* |- read (memory :> bytes128 atm) s = word_join z_(i+1) z_i *)
let cb_b128_fact asl s q base atm k =
  let i = (k + base) / 8 in
  let th1 = READ_MEMORY_MERGE_CONV 1 (cb_read128 s atm) in
  let hi, lo = dest_binop `word_join:int64->int64->int128` (rand(concl th1)) in
  let addr t = rand(rand(rand(rator t))) in
  let a0 = cb_room_word_addr q base i and a1 = cb_room_word_addr q base (i + 1) in
  let e0 = cb_addr_eq (addr lo) a0 and e1 = cb_addr_eq (addr hi) a1 in
  let th2 = CONV_RULE(RAND_CONV(COMB2_CONV (RAND_CONV(CB_ADDR_CONV e1))
                                           (CB_ADDR_CONV e0))) th1 in
  let f0 = cb_find_read_fact asl s a0 and f1 = cb_find_read_fact asl s a1 in
  CONV_RULE(RAND_CONV(COMB2_CONV (RAND_CONV(REWR_CONV f1)) (REWR_CONV f0))) th2;;

let CB_B128_TAC s q base addrs : tactic = fun (asl,w) ->
  MAP_EVERY (fun (atm,k) -> ASSUME_TAC(cb_b128_fact asl s q base atm k)) addrs (asl,w);;

(* Canonical forms of 128-bit register values: word_join of two 64-bit lane  *)
(* terms with no reducible subwords.                                         *)

let CB_SPLIT128 = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64)
                            (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let CB_ZX128 = prove
 (`!x:int128. (word_zx x:int64) = word_subword x (0,64)`,
  CONV_TAC WORD_BLAST);;

let cb_ty128 = `:int128` and cb_ty64 = `:int64`;;

let cb_redsub u =
  match u with
    Comb(Const("word_zx",_),x) -> type_of x = cb_ty128 && type_of u = cb_ty64
  | Comb(Comb(Const("word_subword",_),x),_) ->
      (match x with
         Comb(Comb(Const(("word_join"|"word_and"|"word_or"|"word_xor"),_),_),_)
           -> true
       | Comb(Const(("word_not"|"word_zx"|"word"),_),_) -> true
       | Comb(Comb(Const("word_subword",_),_),_) -> true
       | _ -> type_of x = cb_ty128)
  | _ -> false;;

let cb_canonical t =
  match t with
    Comb(Comb(Const("word_join",_),h),l) ->
      type_of l = cb_ty64 && not (can (find_term cb_redsub) t)
  | Comb(Const("word",_),n) -> is_numeral n
  | _ -> false;;

let CB_LANE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV CB_ZX128 ORELSEC
    REWR_CONV WORD_SUBWORD_AND ORELSEC REWR_CONV WORD_SUBWORD_OR ORELSEC
    REWR_CONV WORD_SUBWORD_XOR ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let CB_CANON_CONV t =
  match t with
    Comb(Comb(Const("word_join",_),_),l) when type_of l = cb_ty64 ->
      BINOP_CONV CB_LANE_CONV t
  | Comb(Const("word",_),n) when is_numeral n -> REFL t
  | _ -> (REWR_CONV CB_SPLIT128 THENC BINOP_CONV CB_LANE_CONV) t;;

let cb_canon_target s th =
  let c = concl th in
  is_eq c &&
  (match lhs c with
     Comb(Comb(Const("read",_),_),s') ->
       s' = s &&
       (let t = rhs c in
        let ty = type_of t in
        if ty = cb_ty128 then not (cb_canonical t)
        else ty = cb_ty64 && can (find_term cb_redsub) t)
   | _ -> false);;

let CB_CANON_TAC : tactic = fun (asl,w as gl) ->
  let s = rand w in
  if not (exists (fun (_,th) -> cb_canon_target s th) asl) then ALL_TAC gl
  else
    let asl' = map (fun (l,th as a) ->
        if cb_canon_target s th then
          let t = rhs(concl th) in
          let conv = if type_of t = cb_ty128 then CB_CANON_CONV
                     else CB_LANE_CONV in
          l, CONV_RULE (RAND_CONV conv) th
        else a) asl in
    ALL_TAC (asl', w);;

let CB_STEPS_TAC execth snums =
  MAP_EVERY (fun n -> ARM_STEPS_TAC execth [n] THEN CB_CANON_TAC) snums;;

let CB_WORD_MUL = prove
 (`!x y:N word. word_mul x y = word(val x * val y)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_MUL; VAL_WORD]);;

let CB_CARRIED_DIGITS = prove
 (`!c. p521_hyb_carried c
       ==> bigdigit c 0 = 8 * p521_hyb_limb c 0 /\
           bigdigit c 2 = 8 * p521_hyb_limb c 1 /\
           bigdigit c 4 = 8 * p521_hyb_limb c 2 /\
           bigdigit c 6 = 8 * p521_hyb_limb c 3 /\
           bigdigit c 8 = 8 * p521_hyb_limb c 4 /\
           bigdigit c 1 = 8 * p521_hyb_limb c 5 /\
           bigdigit c 3 = 8 * p521_hyb_limb c 6 /\
           bigdigit c 5 = 8 * p521_hyb_limb c 7 /\
           bigdigit c 7 = 8 * p521_hyb_limb c 8 /\
           p521_hyb_limb c 0 < 2 EXP 58 + 128 /\
           p521_hyb_limb c 1 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 2 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 3 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 4 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 5 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 6 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 7 < 2 EXP 58 + 64 /\
           p521_hyb_limb c 8 < 2 EXP 57 + 64`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_carried] THEN
  DISCH_THEN(fun th ->
    let a,b,c,d = match CONJUNCTS th with [a;b;c;d] -> a,b,c,d | _ -> fail() in
    let inst t k =
      REWRITE_RULE[p521_hyb_rword] (CONV_RULE NUM_REDUCE_CONV
       (REWRITE_RULE[p521_hyb_rword] (SPEC (mk_small_numeral k) t))) in
    let ths = map (inst a) (0--8) @ map (inst c) (1--7) in
    MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o
               REWRITE_RULE[p521_hyb_limb; p521_hyb_rword])
              (b::d::map (CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[]) ths)) THEN
  REWRITE_TAC[p521_hyb_limb; p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `x MOD 8 = 0 ==> x = 8 * x DIV 8`) THEN
  ASM_REWRITE_TAC[]);;

let CB_DPROD = prove
 (`!x y:int64 a b.
     val x = 8 * a /\ val y = 8 * b /\ a < 2 EXP 59 /\ b < 2 EXP 59
     ==> (&(val(word_mul x y) DIV 2 EXP 6) +
          &2 pow 58 * &(val(word((val x * val y) DIV 2 EXP 64):int64)):int) =
         &a * &b /\
         val(word((val x * val y) DIV 2 EXP 64):int64) = (a * b) DIV 2 EXP 58`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64; VAL_WORD] THEN
  SUBGOAL_THEN `a * b < 2 EXP 118` MP_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 59 * 2 EXP 59` THEN
    ASM_SIMP_TAC[LT_MULT2] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(8 * a) * (8 * b) = 2 EXP 6 * (a * b)`] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
  SPEC_TAC(`a * b:num`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 6 * 2 EXP 58`] THEN
  SIMP_TAC[DIV_MULT2; MOD_MULT2; EXP_EQ_0; ARITH_EQ] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `n DIV 2 EXP 58 < 2 EXP 6 * 2 EXP 58` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `n DIV 288230376151711744 < 18446744073709551616 <=>
                            n < 288230376151711744 * 18446744073709551616`] THEN
    UNDISCH_TAC `n < 2 EXP 118` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]] THEN
  MP_TAC(SPECL [`n:num`; `2 EXP 58`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;
let CB_XPROD = prove
 (`!x y:int64 X Y.
     ival x = &8 * X /\ ival y = &8 * Y /\ abs(X * Y) < &2 pow 120
     ==> &(val(word_mul x y) DIV 2 EXP 6) +
         &2 pow 58 * ival(iword((ival x * ival y) div &(2 EXP 64)):int64) =
         X * Y /\
         &2 pow 58 * ival(iword((ival x * ival y) div &(2 EXP 64)):int64)
         <= X * Y /\
         X * Y <
         &2 pow 58 * (ival(iword((ival x * ival y) div &(2 EXP 64)):int64) +
                      &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ival(x:int64) * ival(y:int64)`; `&(2 EXP 64):int`]
               INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0; ARITH_EQ; INT_ABS_NUM] THEN
  MAP_EVERY ABBREV_TAC
   [`q = (ival(x:int64) * ival(y:int64)) div &(2 EXP 64)`;
    `r = (ival(x:int64) * ival(y:int64)) rem &(2 EXP 64)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ival(iword q:int64) = q` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `abs(X * Y:int) < &2 pow 120` THEN
    UNDISCH_TAC `ival(x:int64) * ival(y:int64) = q * &(2 EXP 64) + r` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0:int <= r` THEN UNDISCH_TAC `r:int < &(2 EXP 64)` THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(val(word_mul x y:int64)):int = r` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_64; GSYM INT_OF_NUM_REM;
                GSYM INT_OF_NUM_MUL] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[INT_REM_EQ] THEN
    MATCH_MP_TAC INT_CONG_MUL THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
    MESON_TAC[IVAL_VAL_CONG; DIMINDEX_64; INT_CONG_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(val(word_mul x y:int64) DIV 2 EXP 6):int = X * Y - &2 pow 58 * q`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `?m. val(word_mul x y:int64) = 64 * m /\ &m:int = X * Y - &2 pow 58 * q`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `num_of_int(X * Y - &2 pow 58 * q)` THEN
      SUBGOAL_THEN `&0:int <= X * Y - &2 pow 58 * q` ASSUME_TAC THENL
       [UNDISCH_TAC `&0:int <= r` THEN
        UNDISCH_TAC `ival(x:int64) * ival(y:int64) = q * &(2 EXP 64) + r` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT]] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
      UNDISCH_TAC `ival(x:int64) * ival(y:int64) = q * &(2 EXP 64) + r` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ; ARITH_RULE `2 EXP 6 = 64`]];
    ALL_TAC] THEN
  UNDISCH_TAC `&0:int <= r` THEN UNDISCH_TAC `r:int < &(2 EXP 64)` THEN
  UNDISCH_TAC `ival(x:int64) * ival(y:int64) = q * &(2 EXP 64) + r` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Helper lemmas for the NEON-finish lemma. *)

let CB_VAL_WORD_BIGDIGIT = prove
 (`!a i. val(word(bigdigit a i):int64) = bigdigit a i`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MESON_TAC[MOD_LT; BIGDIGIT_BOUND]);;

let CB_LIMB_UB = prove
 (`(!x. x < 2 EXP 58 + 64 ==> x < 2 EXP 58 + 128) /\
   (!x. x < 2 EXP 57 + 64 ==> x < 2 EXP 58 + 128) /\
   (!x. x < 2 EXP 58 + 128 ==> x < 2 EXP 59)`,
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let CB_IVAL_IWORD_DIFF = prove
 (`!w a b. (w = 1 \/ w = 2) /\ a < 2 EXP 59 /\ b < 2 EXP 59
     ==> ival(iword(&w * (&(8 * a) - &(8 * b))):int64) = &8 * (&w * (&a - &b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(MESON[]
   `!x y. x = y /\ ival(iword y:int64) = y ==> ival(iword x:int64) = y`) THEN
  (CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let CB_IVAL_WSUB = prove
 (`!a b. a < 2 EXP 59 /\ b < 2 EXP 59
     ==> ival(word_sub (word(8 * a)) (word(8 * b)):int64) = &8 * (&a - &b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL;
              INT_ARITH `&8 * a - &8 * b:int = &8 * (a - b)`] THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let CB_ABS_LIMB_DIFF = prove
 (`!a b. a < 2 EXP 58 + 128 /\ b < 2 EXP 58 + 128
         ==> abs(&a - &b:int) <= &(2 EXP 58 + 127)`,
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
  INT_ARITH_TAC);;

let CB_ABS_XY = prove
 (`!w D E K. abs D <= &K /\ abs E <= &K ==> abs((&w * D) * E:int) <= &w * &K * &K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM; GSYM INT_MUL_ASSOC] THEN
  MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
  MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS]);;

let CB_FLOOR_BND = prove
 (`!h P M:int. &2 pow 58 * h <= P /\ P < &2 pow 58 * (h + &1) /\ abs P <= M
           ==> &2 pow 58 * h <= M /\ --M < &2 pow 58 * (h + &1)`,
  INT_ARITH_TAC);;

let CB_DHI_LE = prove
 (`!h a b. h = (a * b) DIV 2 EXP 58 /\ a < 2 EXP 58 + 128 /\ b < 2 EXP 58 + 128
           ==> h <= 288230376151711998`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `((2 EXP 58 + 127) * (2 EXP 58 + 127)) DIV 2 EXP 58` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV] THEN
  MATCH_MP_TAC DIV_MONO THEN MATCH_MP_TAC LE_MULT2 THEN
  ASM_ARITH_TAC);;

let CB_LO_BOUND = prove
 (`!z:int64. &0 <= &(val z DIV 2 EXP 6):int /\ &(val z DIV 2 EXP 6):int < &2 pow 58`,
  GEN_TAC THEN REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  MP_TAC(ISPEC `z:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let cb_room_kinds = ["lo"; "lo"; "dhi"; "dhi"; "lo"; "lo"; "dhi"; "dhi"; "lo"; "lo"; "dhi"; "dhi"; "lo"; "lo"; "dhi"; "dhi"; "lo"; "dhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"; "lo"; "lo"; "xhi"; "xhi"];;
let cb_room_prods = [
  ("d", 0, 2, [0; 0]);
  ("d", 1, 3, [1; 5]);
  ("d", 4, 6, [2; 1]);
  ("d", 5, 7, [3; 6]);
  ("d", 8, 10, [4; 2]);
  ("d", 9, 11, [5; 7]);
  ("d", 12, 14, [6; 3]);
  ("d", 13, 15, [7; 8]);
  ("d", 16, 17, [8; 4]);
  ("x", 18, 20, [0; 1; 1; 2; 0; 1; 0]);
  ("x", 19, 21, [7; 8; 2; 7; 5; 8; 7]);
  ("x", 22, 24, [5; 4; 2; 8; 1; 4; 5]);
  ("x", 23, 25, [2; 3; 1; 6; 4; 3; 2]);
  ("x", 26, 28, [0; 4; 1; 8; 0; 4; 0]);
  ("x", 27, 29, [5; 8; 2; 7; 1; 8; 5]);
  ("x", 30, 32, [5; 6; 2; 3; 1; 6; 5]);
  ("x", 31, 33, [3; 4; 1; 8; 6; 4; 3]);
  ("x", 34, 36, [0; 3; 1; 6; 0; 3; 0]);
  ("x", 35, 37, [0; 8; 1; 7; 0; 8; 0]);
  ("x", 38, 40, [8; 4; 2; 8; 7; 4; 8]);
  ("x", 39, 41, [5; 3; 1; 6; 1; 3; 5]);
  ("x", 42, 44, [0; 2; 1; 4; 0; 2; 0]);
  ("x", 43, 45, [0; 7; 1; 5; 0; 7; 0]);
  ("x", 46, 48, [7; 4; 2; 8; 5; 4; 7]);
  ("x", 47, 49, [5; 2; 1; 4; 1; 2; 5]);
  ("x", 50, 52, [6; 4; 2; 8; 3; 4; 6]);
  ("x", 51, 53, [2; 4; 1; 8; 4; 4; 2]);
  ("x", 54, 56, [5; 7; 2; 5; 1; 7; 5]);
  ("x", 55, 57, [1; 7; 1; 5; 2; 7; 1]);
  ("x", 58, 60, [1; 2; 1; 4; 2; 2; 1]);
  ("x", 59, 61, [6; 2; 1; 4; 3; 2; 6]);
  ("x", 62, 64, [6; 7; 2; 5; 3; 7; 6]);
  ("x", 63, 65, [1; 3; 1; 6; 2; 3; 1]);
  ("x", 66, 68, [1; 8; 2; 7; 2; 8; 1]);
  ("x", 67, 69, [1; 4; 1; 8; 2; 4; 1]);
  ("x", 70, 72, [6; 3; 2; 6; 3; 3; 6]);
  ("x", 71, 73, [6; 8; 2; 7; 3; 8; 6]);
  ("x", 74, 76, [2; 8; 2; 7; 4; 8; 2]);
  ("x", 75, 77, [0; 6; 1; 3; 0; 6; 0]);
  ("x", 78, 80, [7; 3; 2; 6; 5; 3; 7]);
  ("x", 79, 81, [5; 1; 1; 2; 1; 1; 5]);
  ("x", 82, 84, [2; 7; 2; 5; 4; 7; 2]);
  ("x", 83, 85, [0; 5; 1; 1; 0; 5; 0]);
  ("x", 86, 88, [3; 8; 2; 7; 6; 8; 3]);
  ("x", 87, 89, [1; 6; 1; 3; 2; 6; 1])];;
let cb_col_0 = `(&2594073385365405687 +
        &e0 +
        &2 * &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        &2 * ival (z_37:int64) +
        &2 * ival (z_41:int64) +
        &2 * ival (z_57:int64) +
        &2 * ival (z_61:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &2 * &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_22:int64) DIV 2 EXP 6) +
        &(val (z_66:int64) DIV 2 EXP 6) +
        &(val (z_70:int64) DIV 2 EXP 6) +
        &(val (z_82:int64) DIV 2 EXP 6)):int`;;
let cb_col_1 = `(&2594073385365405687 +
        &e1 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_24:int64) +
        ival (z_68:int64) +
        ival (z_72:int64) +
        ival (z_84:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_18:int64) DIV 2 EXP 6) +
        &(val (z_50:int64) DIV 2 EXP 6) +
        &(val (z_74:int64) DIV 2 EXP 6) +
        &(val (z_78:int64) DIV 2 EXP 6)):int`;;
let cb_col_2 = `(&2594073385365405687 +
        &e2 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_20:int64) +
        ival (z_52:int64) +
        ival (z_76:int64) +
        ival (z_80:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_30:int64) DIV 2 EXP 6) +
        &(val (z_42:int64) DIV 2 EXP 6) +
        &(val (z_46:int64) DIV 2 EXP 6) +
        &(val (z_86:int64) DIV 2 EXP 6)):int`;;
let cb_col_3 = `(&2594073385365405687 +
        &e3 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_32:int64) +
        ival (z_44:int64) +
        ival (z_48:int64) +
        ival (z_88:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_34:int64) DIV 2 EXP 6) +
        &(val (z_38:int64) DIV 2 EXP 6) +
        &(val (z_54:int64) DIV 2 EXP 6) +
        &(val (z_58:int64) DIV 2 EXP 6)):int`;;
let cb_col_4 = `(&2594073385365405687 +
        &e4 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_36:int64) +
        ival (z_40:int64) +
        ival (z_56:int64) +
        ival (z_60:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_26:int64) DIV 2 EXP 6) +
        &(val (z_27:int64) DIV 2 EXP 6) +
        &(val (z_62:int64) DIV 2 EXP 6) +
        &(val (z_63:int64) DIV 2 EXP 6)):int`;;
let cb_col_5 = `(&2594073385365405687 +
        &e5 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_28:int64) +
        ival (z_29:int64) +
        ival (z_64:int64) +
        ival (z_65:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_23:int64) DIV 2 EXP 6) +
        &(val (z_67:int64) DIV 2 EXP 6) +
        &(val (z_71:int64) DIV 2 EXP 6) +
        &(val (z_83:int64) DIV 2 EXP 6)):int`;;
let cb_col_6 = `(&2594073385365405687 +
        &e6 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_25:int64) +
        ival (z_69:int64) +
        ival (z_73:int64) +
        ival (z_85:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_19:int64) DIV 2 EXP 6) +
        &(val (z_51:int64) DIV 2 EXP 6) +
        &(val (z_75:int64) DIV 2 EXP 6) +
        &(val (z_79:int64) DIV 2 EXP 6)):int`;;
let cb_col_7 = `(&2594073385365405687 +
        &e7 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_21:int64) +
        ival (z_53:int64) +
        ival (z_77:int64) +
        ival (z_81:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_31:int64) DIV 2 EXP 6) +
        &(val (z_43:int64) DIV 2 EXP 6) +
        &(val (z_47:int64) DIV 2 EXP 6) +
        &(val (z_87:int64) DIV 2 EXP 6)):int`;;
let cb_col_8 = `(&1297036692682702839 +
        &e8 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_33:int64) +
        ival (z_45:int64) +
        ival (z_49:int64) +
        ival (z_89:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_35:int64) DIV 2 EXP 6) +
        &(val (z_39:int64) DIV 2 EXP 6) +
        &(val (z_55:int64) DIV 2 EXP 6) +
        &(val (z_59:int64) DIV 2 EXP 6)):int`;;
let cb_cols = [cb_col_0; cb_col_1; cb_col_2; cb_col_3; cb_col_4; cb_col_5; cb_col_6; cb_col_7; cb_col_8];;
let cb_quot = `(&9 +
   --(&2 * &(val (z_10:int64))) +
   --(&2 * &(val (z_11:int64))) +
   --(&2 * &(val (z_14:int64))) +
   --(&2 * &(val (z_15:int64))) +
   --(&2 * &(val (z_17:int64))) +
   --(&2 * &(val (z_2:int64))) +
   --(&2 * &(val (z_3:int64))) +
   --(&2 * ival (z_37:int64)) +
   --(&2 * ival (z_41:int64)) +
   --(&2 * ival (z_57:int64)) +
   --(&2 * &(val (z_6:int64))) +
   --(&2 * ival (z_61:int64)) +
   --(&2 * &(val (z_7:int64))) +
   --(&(n8 DIV 2 EXP 57)) +
   --(&2 * &c1 * &d8) +
   --(&2 * &c2 * &d7) +
   --(&576460752303423488 * &c2 * &d8) +
   --(&2 * &c3 * &d6) +
   --(&576460752303423488 * &c3 * &d7) +
   --(&166153499473114484112975882535043072 * &c3 * &d8) +
   --(&2 * &c4 * &d5) +
   --(&576460752303423488 * &c4 * &d6) +
   --(&166153499473114484112975882535043072 * &c4 * &d7) +
   --(&47890485652059026823698344598447161988085597568237568 * &c4 * &d8) +
   --(&2 * &c5 * &d4) +
   --(&576460752303423488 * &c5 * &d5) +
   --(&166153499473114484112975882535043072 * &c5 * &d6) +
   --(&47890485652059026823698344598447161988085597568237568 * &c5 * &d7) +
   --(&13803492693581127574869511724554050904902217944340773110325048447598592 * &c5 * &d8) +
   --(&2 * &c6 * &d3) +
   --(&576460752303423488 * &c6 * &d4) +
   --(&166153499473114484112975882535043072 * &c6 * &d5) +
   --(&47890485652059026823698344598447161988085597568237568 * &c6 * &d6) +
   --(&13803492693581127574869511724554050904902217944340773110325048447598592 * &c6 * &d7) +
   --(&3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 * &c6 * &d8) +
   --(&2 * &c7 * &d2) +
   --(&576460752303423488 * &c7 * &d3) +
   --(&166153499473114484112975882535043072 * &c7 * &d4) +
   --(&47890485652059026823698344598447161988085597568237568 * &c7 * &d5) +
   --(&13803492693581127574869511724554050904902217944340773110325048447598592 * &c7 * &d6) +
   --(&3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 * &c7 * &d7) +
   --(&1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312 * &c7 * &d8) +
   --(&2 * &c8 * &d1) +
   --(&576460752303423488 * &c8 * &d2) +
   --(&166153499473114484112975882535043072 * &c8 * &d3) +
   --(&47890485652059026823698344598447161988085597568237568 * &c8 * &d4) +
   --(&13803492693581127574869511724554050904902217944340773110325048447598592 * &c8 * &d5) +
   --(&3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 * &c8 * &d6) +
   --(&1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312 * &c8 * &d7) +
   --(&330527984395124299475957654016385519914202341482140609642324397637202895618155672912594605219857642423795606012511679152128 * &c8 * &d8)):int`;;
let cb_finish_tm = `!c d e0 e1 e2 e3 e4 e5 e6 e7 e8 (z_0:int64) (z_1:int64) (z_2:int64) (z_3:int64) (z_4:int64) (z_5:int64) (z_6:int64) (z_7:int64) (z_8:int64) (z_9:int64) (z_10:int64) (z_11:int64) (z_12:int64) (z_13:int64) (z_14:int64) (z_15:int64) (z_16:int64) (z_17:int64) (z_18:int64) (z_19:int64) (z_20:int64) (z_21:int64) (z_22:int64) (z_23:int64) (z_24:int64) (z_25:int64) (z_26:int64) (z_27:int64) (z_28:int64) (z_29:int64) (z_30:int64) (z_31:int64) (z_32:int64) (z_33:int64) (z_34:int64) (z_35:int64) (z_36:int64) (z_37:int64) (z_38:int64) (z_39:int64) (z_40:int64) (z_41:int64) (z_42:int64) (z_43:int64) (z_44:int64) (z_45:int64) (z_46:int64) (z_47:int64) (z_48:int64) (z_49:int64) (z_50:int64) (z_51:int64) (z_52:int64) (z_53:int64) (z_54:int64) (z_55:int64) (z_56:int64) (z_57:int64) (z_58:int64) (z_59:int64) (z_60:int64) (z_61:int64) (z_62:int64) (z_63:int64) (z_64:int64) (z_65:int64) (z_66:int64) (z_67:int64) (z_68:int64) (z_69:int64) (z_70:int64) (z_71:int64) (z_72:int64) (z_73:int64) (z_74:int64) (z_75:int64) (z_76:int64) (z_77:int64) (z_78:int64) (z_79:int64) (z_80:int64) (z_81:int64) (z_82:int64) (z_83:int64) (z_84:int64) (z_85:int64) (z_86:int64) (z_87:int64) (z_88:int64) (z_89:int64).
   p521_hyb_carried c /\
   p521_hyb_carried d /\
   bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5; z_6; z_7; z_8; z_9; z_10; z_11; z_12; z_13; z_14; z_15; z_16; z_17; z_18; z_19; z_20; z_21; z_22; z_23; z_24; z_25; z_26; z_27; z_28; z_29; z_30; z_31; z_32; z_33; z_34; z_35; z_36; z_37; z_38; z_39; z_40; z_41; z_42; z_43; z_44; z_45; z_46; z_47; z_48; z_49; z_50; z_51; z_52; z_53; z_54; z_55; z_56; z_57; z_58; z_59; z_60; z_61; z_62; z_63; z_64; z_65; z_66; z_67; z_68; z_69; z_70; z_71; z_72; z_73; z_74; z_75; z_76; z_77; z_78; z_79; z_80; z_81; z_82; z_83; z_84; z_85; z_86; z_87; z_88; z_89] = p521_cb_room (p521_cb_lform c) d /\
   e0 < 2 EXP 59 /\
   e1 < 2 EXP 59 /\
   e2 < 2 EXP 59 /\
   e3 < 2 EXP 59 /\
   e4 < 2 EXP 59 /\
   e5 < 2 EXP 59 /\
   e6 < 2 EXP 59 /\
   e7 < 2 EXP 59 /\
   e8 < 2 EXP 59
   ==> (&0 <= (&2594073385365405687 +
        &e0 +
        &2 * &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        &2 * ival (z_37:int64) +
        &2 * ival (z_41:int64) +
        &2 * ival (z_57:int64) +
        &2 * ival (z_61:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &2 * &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_22:int64) DIV 2 EXP 6) +
        &(val (z_66:int64) DIV 2 EXP 6) +
        &(val (z_70:int64) DIV 2 EXP 6) +
        &(val (z_82:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e0 +
        &2 * &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        &2 * ival (z_37:int64) +
        &2 * ival (z_41:int64) +
        &2 * ival (z_57:int64) +
        &2 * ival (z_61:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &2 * &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_22:int64) DIV 2 EXP 6) +
        &(val (z_66:int64) DIV 2 EXP 6) +
        &(val (z_70:int64) DIV 2 EXP 6) +
        &(val (z_82:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e1 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_24:int64) +
        ival (z_68:int64) +
        ival (z_72:int64) +
        ival (z_84:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_18:int64) DIV 2 EXP 6) +
        &(val (z_50:int64) DIV 2 EXP 6) +
        &(val (z_74:int64) DIV 2 EXP 6) +
        &(val (z_78:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e1 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_24:int64) +
        ival (z_68:int64) +
        ival (z_72:int64) +
        ival (z_84:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_18:int64) DIV 2 EXP 6) +
        &(val (z_50:int64) DIV 2 EXP 6) +
        &(val (z_74:int64) DIV 2 EXP 6) +
        &(val (z_78:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e2 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_20:int64) +
        ival (z_52:int64) +
        ival (z_76:int64) +
        ival (z_80:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_30:int64) DIV 2 EXP 6) +
        &(val (z_42:int64) DIV 2 EXP 6) +
        &(val (z_46:int64) DIV 2 EXP 6) +
        &(val (z_86:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e2 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_20:int64) +
        ival (z_52:int64) +
        ival (z_76:int64) +
        ival (z_80:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_30:int64) DIV 2 EXP 6) +
        &(val (z_42:int64) DIV 2 EXP 6) +
        &(val (z_46:int64) DIV 2 EXP 6) +
        &(val (z_86:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e3 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_32:int64) +
        ival (z_44:int64) +
        ival (z_48:int64) +
        ival (z_88:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_34:int64) DIV 2 EXP 6) +
        &(val (z_38:int64) DIV 2 EXP 6) +
        &(val (z_54:int64) DIV 2 EXP 6) +
        &(val (z_58:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e3 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_32:int64) +
        ival (z_44:int64) +
        ival (z_48:int64) +
        ival (z_88:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_34:int64) DIV 2 EXP 6) +
        &(val (z_38:int64) DIV 2 EXP 6) +
        &(val (z_54:int64) DIV 2 EXP 6) +
        &(val (z_58:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e4 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_36:int64) +
        ival (z_40:int64) +
        ival (z_56:int64) +
        ival (z_60:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_26:int64) DIV 2 EXP 6) +
        &(val (z_27:int64) DIV 2 EXP 6) +
        &(val (z_62:int64) DIV 2 EXP 6) +
        &(val (z_63:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e4 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_36:int64) +
        ival (z_40:int64) +
        ival (z_56:int64) +
        ival (z_60:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_26:int64) DIV 2 EXP 6) +
        &(val (z_27:int64) DIV 2 EXP 6) +
        &(val (z_62:int64) DIV 2 EXP 6) +
        &(val (z_63:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e5 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_28:int64) +
        ival (z_29:int64) +
        ival (z_64:int64) +
        ival (z_65:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_23:int64) DIV 2 EXP 6) +
        &(val (z_67:int64) DIV 2 EXP 6) +
        &(val (z_71:int64) DIV 2 EXP 6) +
        &(val (z_83:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e5 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_28:int64) +
        ival (z_29:int64) +
        ival (z_64:int64) +
        ival (z_65:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_23:int64) DIV 2 EXP 6) +
        &(val (z_67:int64) DIV 2 EXP 6) +
        &(val (z_71:int64) DIV 2 EXP 6) +
        &(val (z_83:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e6 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_25:int64) +
        ival (z_69:int64) +
        ival (z_73:int64) +
        ival (z_85:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_19:int64) DIV 2 EXP 6) +
        &(val (z_51:int64) DIV 2 EXP 6) +
        &(val (z_75:int64) DIV 2 EXP 6) +
        &(val (z_79:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e6 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_25:int64) +
        ival (z_69:int64) +
        ival (z_73:int64) +
        ival (z_85:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_19:int64) DIV 2 EXP 6) +
        &(val (z_51:int64) DIV 2 EXP 6) +
        &(val (z_75:int64) DIV 2 EXP 6) +
        &(val (z_79:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&2594073385365405687 +
        &e7 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_21:int64) +
        ival (z_53:int64) +
        ival (z_77:int64) +
        ival (z_81:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_31:int64) DIV 2 EXP 6) +
        &(val (z_43:int64) DIV 2 EXP 6) +
        &(val (z_47:int64) DIV 2 EXP 6) +
        &(val (z_87:int64) DIV 2 EXP 6)):int /\ (&2594073385365405687 +
        &e7 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_21:int64) +
        ival (z_53:int64) +
        ival (z_77:int64) +
        ival (z_81:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_31:int64) DIV 2 EXP 6) +
        &(val (z_43:int64) DIV 2 EXP 6) +
        &(val (z_47:int64) DIV 2 EXP 6) +
        &(val (z_87:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (&0 <= (&1297036692682702839 +
        &e8 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_33:int64) +
        ival (z_45:int64) +
        ival (z_49:int64) +
        ival (z_89:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_35:int64) DIV 2 EXP 6) +
        &(val (z_39:int64) DIV 2 EXP 6) +
        &(val (z_55:int64) DIV 2 EXP 6) +
        &(val (z_59:int64) DIV 2 EXP 6)):int /\ (&1297036692682702839 +
        &e8 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_33:int64) +
        ival (z_45:int64) +
        ival (z_49:int64) +
        ival (z_89:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_35:int64) DIV 2 EXP 6) +
        &(val (z_39:int64) DIV 2 EXP 6) +
        &(val (z_55:int64) DIV 2 EXP 6) +
        &(val (z_59:int64) DIV 2 EXP 6)):int < &2 pow 64) /\
   (!n0 n1 n2 n3 n4 n5 n6 n7 n8.
     &n0 = (&2594073385365405687 +
        &e0 +
        &2 * &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        &2 * ival (z_37:int64) +
        &2 * ival (z_41:int64) +
        &2 * ival (z_57:int64) +
        &2 * ival (z_61:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &2 * &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_22:int64) DIV 2 EXP 6) +
        &(val (z_66:int64) DIV 2 EXP 6) +
        &(val (z_70:int64) DIV 2 EXP 6) +
        &(val (z_82:int64) DIV 2 EXP 6)):int /\
     &n1 = (&2594073385365405687 +
        &e1 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &2 * &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_24:int64) +
        ival (z_68:int64) +
        ival (z_72:int64) +
        ival (z_84:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &2 * &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_18:int64) DIV 2 EXP 6) +
        &(val (z_50:int64) DIV 2 EXP 6) +
        &(val (z_74:int64) DIV 2 EXP 6) +
        &(val (z_78:int64) DIV 2 EXP 6)):int /\
     &n2 = (&2594073385365405687 +
        &e2 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &2 * &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_20:int64) +
        ival (z_52:int64) +
        ival (z_76:int64) +
        ival (z_80:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &2 * &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_30:int64) DIV 2 EXP 6) +
        &(val (z_42:int64) DIV 2 EXP 6) +
        &(val (z_46:int64) DIV 2 EXP 6) +
        &(val (z_86:int64) DIV 2 EXP 6)):int /\
     &n3 = (&2594073385365405687 +
        &e3 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &2 * &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_32:int64) +
        ival (z_44:int64) +
        ival (z_48:int64) +
        ival (z_88:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &2 * &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_34:int64) DIV 2 EXP 6) +
        &(val (z_38:int64) DIV 2 EXP 6) +
        &(val (z_54:int64) DIV 2 EXP 6) +
        &(val (z_58:int64) DIV 2 EXP 6)):int /\
     &n4 = (&2594073385365405687 +
        &e4 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &2 * &(val (z_17:int64)) +
        ival (z_36:int64) +
        ival (z_40:int64) +
        ival (z_56:int64) +
        ival (z_60:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &2 * &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_26:int64) DIV 2 EXP 6) +
        &(val (z_27:int64) DIV 2 EXP 6) +
        &(val (z_62:int64) DIV 2 EXP 6) +
        &(val (z_63:int64) DIV 2 EXP 6)):int /\
     &n5 = (&2594073385365405687 +
        &e5 +
        &(val (z_2:int64)) +
        &2 * &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_28:int64) +
        ival (z_29:int64) +
        ival (z_64:int64) +
        ival (z_65:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &2 * &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_23:int64) DIV 2 EXP 6) +
        &(val (z_67:int64) DIV 2 EXP 6) +
        &(val (z_71:int64) DIV 2 EXP 6) +
        &(val (z_83:int64) DIV 2 EXP 6)):int /\
     &n6 = (&2594073385365405687 +
        &e6 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &2 * &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_25:int64) +
        ival (z_69:int64) +
        ival (z_73:int64) +
        ival (z_85:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &2 * &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_19:int64) DIV 2 EXP 6) +
        &(val (z_51:int64) DIV 2 EXP 6) +
        &(val (z_75:int64) DIV 2 EXP 6) +
        &(val (z_79:int64) DIV 2 EXP 6)):int /\
     &n7 = (&2594073385365405687 +
        &e7 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &2 * &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_21:int64) +
        ival (z_53:int64) +
        ival (z_77:int64) +
        ival (z_81:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &2 * &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_31:int64) DIV 2 EXP 6) +
        &(val (z_43:int64) DIV 2 EXP 6) +
        &(val (z_47:int64) DIV 2 EXP 6) +
        &(val (z_87:int64) DIV 2 EXP 6)):int /\
     &n8 = (&1297036692682702839 +
        &e8 +
        &(val (z_2:int64)) +
        &(val (z_3:int64)) +
        &(val (z_6:int64)) +
        &(val (z_7:int64)) +
        &(val (z_10:int64)) +
        &(val (z_11:int64)) +
        &(val (z_14:int64)) +
        &2 * &(val (z_15:int64)) +
        &(val (z_17:int64)) +
        ival (z_33:int64) +
        ival (z_45:int64) +
        ival (z_49:int64) +
        ival (z_89:int64) +
        &(val (z_0:int64) DIV 2 EXP 6) +
        &(val (z_1:int64) DIV 2 EXP 6) +
        &(val (z_4:int64) DIV 2 EXP 6) +
        &(val (z_5:int64) DIV 2 EXP 6) +
        &(val (z_8:int64) DIV 2 EXP 6) +
        &(val (z_9:int64) DIV 2 EXP 6) +
        &(val (z_12:int64) DIV 2 EXP 6) +
        &(val (z_13:int64) DIV 2 EXP 6) +
        &(val (z_16:int64) DIV 2 EXP 6) +
        &(val (z_35:int64) DIV 2 EXP 6) +
        &(val (z_39:int64) DIV 2 EXP 6) +
        &(val (z_55:int64) DIV 2 EXP 6) +
        &(val (z_59:int64) DIV 2 EXP 6)):int
     ==> (&((n0 MOD 2 EXP 58 + n8 DIV 2 EXP 57) +
       2 EXP 58 * (n1 MOD 2 EXP 58 + n0 DIV 2 EXP 58) +
       2 EXP 116 * (n2 MOD 2 EXP 58 + n1 DIV 2 EXP 58) +
       2 EXP 174 * (n3 MOD 2 EXP 58 + n2 DIV 2 EXP 58) +
       2 EXP 232 * (n4 MOD 2 EXP 58 + n3 DIV 2 EXP 58) +
       2 EXP 290 * (n5 MOD 2 EXP 58 + n4 DIV 2 EXP 58) +
       2 EXP 348 * (n6 MOD 2 EXP 58 + n5 DIV 2 EXP 58) +
       2 EXP 406 * (n7 MOD 2 EXP 58 + n6 DIV 2 EXP 58) +
       2 EXP 464 * (n8 MOD 2 EXP 57 + n7 DIV 2 EXP 58)):int ==
          &(p521_hyb_val c) * &(p521_hyb_val d) + &(e0 + 2 EXP 58 * e1 + 2 EXP 116 * e2 + 2 EXP 174 * e3 + 2 EXP 232 * e4 + 2 EXP 290 * e5 + 2 EXP 348 * e6 + 2 EXP 406 * e7 + 2 EXP 464 * e8)) (mod &p_521))`;;

(* ========================================================================= *)
(* The shared NEON-finish lemma P521_CB_FINISH (statement cb_finish_tm):     *)
(* given the old room of the product of carried c and d (as 90 digits z_i)   *)
(* and extra limbs e_k < 2^59, the 9 column sums L_k (integer linear forms   *)
(* in the room atoms and the e_k) are in [0, 2^64), and the carried result   *)
(* of any n_k with &n_k = L_k is congruent to c * d + e modulo p_521.        *)
(* ========================================================================= *)

let CB_ABS_LT = prove
 (`!P:int M. abs P <= &M /\ M < 2 EXP 120 ==> abs P < &2 pow 120`,
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC);;

let CB_MOD_INT = prove
 (`!n k. &(n MOD 2 EXP k):int = &n - &2 pow k * &(n DIV 2 EXP k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `a:int = b - c * d <=> b = c * d + a`] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[DIVISION_SIMP]);;

let CB_SUB_EQ = prove
 (`!a b c:int. a + b = c ==> a = c - b`,
  INT_ARITH_TAC);;

(* The words of the L-form of a: word(bigdigit (p521_cb_lform a) i) is the   *)
(* R-form word i of a (i < 10) or the difference word of lane i - 10.        *)

let CB_LFORM_WORDS =
  let a = `a:num` in
  let ws = dest_list(rand(rhs(snd(strip_forall(concl p521_cb_lform))))) in
  let lhs_i i = mk_comb(`word:num->int64`,
                  list_mk_comb(`bigdigit`, [mk_comb(`p521_cb_lform`, a);
                                            mk_small_numeral i])) in
  let tm = mk_forall(a, list_mk_conj
             (map (fun i -> mk_eq(lhs_i i, el i ws)) (0--(length ws - 1)))) in
  prove(tm,
    GEN_TAC THEN REWRITE_TAC[p521_cb_lform] THEN
    SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_VAL]);;

(* Linear arithmetic / ring normalization with the int atoms (&(non-numeral) *)
(* and ival terms) generalized to variables first: INT_ARITH is very slow on *)
(* the raw atoms.                                                            *)

let cb_int_atoms tm =
  let isatom t =
    type_of t = `:int` &&
    (match t with
       Comb(Const("int_of_num",_),n) -> not (is_numeral n)
     | Comb(Const("ival",_),_) -> true
     | _ -> false) in
  setify (find_terms isatom tm);;

let cb_gen_conv conv tm =
  let ats = cb_int_atoms tm in
  let vs = map (fun i -> mk_var("cbv_" ^ string_of_int i, `:int`))
               (0--(length ats - 1)) in
  INST (zip ats vs) (conv (subst (zip vs ats) tm));;

let cb_rl = [0;5;1;6;2;7;3;8;4];;

let cb_conjs ths = end_itlist CONJ ths;;

let cb_num k = mk_small_numeral k;;

let cb_limb v k = mk_comb(mk_comb(`p521_hyb_limb`, v), cb_num k);;

let cb_wbig v t =
  mk_comb(`word:num->int64`, mk_comb(mk_comb(`bigdigit`, v), cb_num t));;

(* From |- p521_hyb_carried v: digit equations indexed by digit t           *)
(* (bigdigit v t = 8 * p521_hyb_limb v (rl t)), limb bounds < 2^58 + 128     *)
(* and < 2^59 indexed by limb k.                                            *)

let cb_carried_facts cth =
  let ths = CONJUNCTS(MATCH_MP CB_CARRIED_DIGITS cth) in
  let digs = Array.of_list (map (fun t -> el (el t cb_rl) ths) (0--8)) in
  let raw = Array.of_list (map (fun k -> el (9 + k) ths) (0--8)) in
  let ub = Array.init 9 (fun k ->
    if k = 0 then raw.(0)
    else if k = 8 then MATCH_MP (CONJUNCT1(CONJUNCT2 CB_LIMB_UB)) raw.(8)
    else MATCH_MP (CONJUNCT1 CB_LIMB_UB) raw.(k)) in
  let b59 = Array.map (MATCH_MP (CONJUNCT2(CONJUNCT2 CB_LIMB_UB))) ub in
  digs, ub, b59;;

let rec cb_take_conj w n =
  if n = 0 then [], w else
  let a, b = dest_conj w in
  let l, r = cb_take_conj b (n - 1) in a::l, r;;

let cb_var_index pre v =
  let s = fst(dest_var v) and n = String.length pre in
  if String.length s > n && String.sub s 0 n = pre
  then int_of_string (String.sub s n (String.length s - n)) else -1;;

(* The quotient of the final congruence, with the limbs of c and d.         *)

let cb_quot_inst c d =
  let sub v pre = map (fun k -> cb_limb v k, mk_var(pre ^ string_of_int k, `:num`))
                      (0--8) in
  vsubst (sub c "c" @ sub d "d") cb_quot;;

let cb_finish_facts hyp =
  let hs = CONJUNCTS hyp in
  let cc = el 0 hs and cdh = el 1 hs and room = el 2 hs in
  let ehs = Array.of_list (map (fun k -> el (3 + k) hs) (0--8)) in
  let c = rand(concl cc) and d = rand(concl cdh) in
  let cdg, cub, c59 = cb_carried_facts cc
  and ddg, dub, d59 = cb_carried_facts cdh in
  let eqs = Array.of_list
    (CONJUNCTS (REWRITE_RULE[p521_cb_room; BIGNUM_OF_WORDLIST_EQ; CB_LFORM_WORDS]
                            room)) in
  let zvar i = lhs(concl eqs.(i)) in
  let zb = Array.make 90 TRUTH and loeq = ref [] in
  List.iter (fun (kind, lo, hi, args) ->
    if kind = "d" then begin
      let t = el 0 args and k = el 1 args in
      let x = cb_wbig c t and y = cb_wbig d t in
      let vx = TRANS (SPECL [c; cb_num t] CB_VAL_WORD_BIGDIGIT) cdg.(t)
      and vy = TRANS (SPECL [d; cb_num t] CB_VAL_WORD_BIGDIGIT) ddg.(t) in
      let th = MP (SPECL [x; y; cb_limb c k; cb_limb d k] CB_DPROD)
                  (cb_conjs [vx; vy; c59.(k); d59.(k)]) in
      let th' = PURE_REWRITE_RULE [SYM eqs.(lo); SYM eqs.(hi)] th in
      let hb = MATCH_MP CB_DHI_LE (cb_conjs [CONJUNCT2 th'; cub.(k); dub.(k)]) in
      zb.(lo) <- SPEC (zvar lo) CB_LO_BOUND;
      zb.(hi) <- CONJ (SPEC (mk_comb(`val:int64->num`, zvar hi)) INT_POS)
                      (REWRITE_RULE[GSYM INT_OF_NUM_LE] hb);
      loeq := MATCH_MP CB_SUB_EQ (CONJUNCT1 th') :: !loeq
    end else begin
      let ii = el 0 args and jj = el 1 args and wn = el 2 args
      and tm = el 3 args and tn = el 4 args and m = el 5 args and n = el 6 args in
      let x = list_mk_comb(`p521_cb_dword`, [c; cb_num ii; cb_num jj; cb_num wn])
      and y = mk_binop `word_sub:int64->int64->int64` (cb_wbig d tm) (cb_wbig d tn) in
      let wth = prove(mk_disj(mk_eq(cb_num wn, `1`), mk_eq(cb_num wn, `2`)),
                      CONV_TAC NUM_REDUCE_CONV) in
      let ivd = MP (SPECL [cb_num wn; cb_limb c ii; cb_limb c jj] CB_IVAL_IWORD_DIFF)
                   (cb_conjs [wth; c59.(ii); c59.(jj)]) in
      let dwe = (REWRITE_CONV[p521_cb_dword; p521_hyb_rword] THENC
                 NUM_REDUCE_CONV THENC
                 REWRITE_CONV[cdg.(el ii [0;2;4;6;8;1;3;5;7]);
                              cdg.(el jj [0;2;4;6;8;1;3;5;7])]) x in
      let thx = TRANS (AP_TERM `ival:int64->int` dwe) ivd in
      let ywe = MK_COMB(AP_TERM `word_sub:int64->int64->int64`
                                (AP_TERM `word:num->int64` ddg.(tm)),
                        AP_TERM `word:num->int64` ddg.(tn)) in
      let ivs = MP (SPECL [cb_limb d m; cb_limb d n] CB_IVAL_WSUB)
                   (CONJ d59.(m) d59.(n)) in
      let thy = TRANS (AP_TERM `ival:int64->int` ywe) ivs in
      let xx = rand(rand(concl thx)) and yy = rand(rand(concl thy)) in
      let ad = MP (SPECL [cb_limb c ii; cb_limb c jj] CB_ABS_LIMB_DIFF)
                  (CONJ cub.(ii) cub.(jj))
      and ae = MP (SPECL [cb_limb d m; cb_limb d n] CB_ABS_LIMB_DIFF)
                  (CONJ dub.(m) dub.(n)) in
      let axy = MP (SPECL [cb_num wn; rand xx; yy; `2 EXP 58 + 127`] CB_ABS_XY)
                   (CONJ ad ae) in
      let axy' = CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC INT_REDUCE_CONV)) axy in
      let mm = rand(rand(concl axy')) in
      let a120 = MP (SPECL [mk_binop `( * ):int->int->int` xx yy; mm] CB_ABS_LT)
                    (CONJ axy' (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` mm `2 EXP 120`)))) in
      let xp = MP (SPECL [x; y; xx; yy] CB_XPROD) (cb_conjs [thx; thy; a120]) in
      let xp' = PURE_REWRITE_RULE [SYM eqs.(lo); SYM eqs.(hi)] xp in
      let hv = mk_comb(`ival:int64->int`, zvar hi) in
      let fb = MP (SPECL [hv; mk_binop `( * ):int->int->int` xx yy; rand(concl axy')]
                         CB_FLOOR_BND)
                  (cb_conjs [CONJUNCT1(CONJUNCT2 xp'); CONJUNCT2(CONJUNCT2 xp'); axy']) in
      zb.(lo) <- SPEC (zvar lo) CB_LO_BOUND;
      zb.(hi) <- fb;
      loeq := MATCH_MP CB_SUB_EQ (CONJUNCT1 xp') :: !loeq
    end) cb_room_prods;
  let eb = Array.map (fun eh ->
    CONJ (SPEC (lhand(concl eh)) INT_POS)
         (REWRITE_RULE[GSYM INT_OF_NUM_LT] (CONV_RULE NUM_REDUCE_CONV eh))) ehs in
  c, d, zb, eb, !loeq;;

let cb_bound_th zb eb bk =
  let lk = rand(lhand bk) in
  let facts = map (fun v ->
    let i = cb_var_index "z_" v and k = cb_var_index "e" v in
    if i >= 0 then zb.(i) else if k >= 0 then eb.(k)
    else failwith ("cb_bound_th: atom " ^ fst(dest_var v))) (frees lk) in
  let ath = cb_gen_conv INT_ARITH (mk_imp(list_mk_conj(map concl facts), bk)) in
  MP ath (end_itlist CONJ facts);;

let CB_FINISH_CONG_TAC c d loeq =
  REPEAT GEN_TAC THEN DISCH_THEN(fun nh ->
    REWRITE_TAC[p521_hyb_val; p_521; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_POW; CB_MOD_INT] THEN
    REWRITE_TAC(CONJUNCTS nh) THEN REWRITE_TAC loeq THEN
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC (cb_quot_inst c d) THEN
    CONV_TAC(cb_gen_conv INT_RING));;

let CB_FINISH_TAC hyp : tactic = fun (asl,w) ->
  let c, d, zb, eb, loeq = cb_finish_facts hyp in
  let bks, cong = cb_take_conj w 9 in
  let bths = map (cb_bound_th zb eb) bks in
  (EVERY (map (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) bths) THEN
   CB_FINISH_CONG_TAC c d loeq) (asl,w);;

let P521_CB_FINISH = prove
 (cb_finish_tm,
  REPEAT GEN_TAC THEN DISCH_THEN CB_FINISH_TAC);;

(* ========================================================================= *)
(* Lemmas for the leaves' outputs: the carry words, the carried R-form of    *)
(* the result, the extra term held in Q0-Q4, and the int forms of the lane   *)
(* sums (iword of an integer sum of atoms).                                  *)
(* ========================================================================= *)

let CB_CARRY_WORD = prove
 (`!a b:int64 m n.
     m <= 58 /\ 57 <= n
     ==> val(word_shl (word_add (word_and (word(2 EXP m - 1)) a)
                                (word_ushr b n)) 3) =
         8 * (val a MOD 2 EXP m + val b DIV 2 EXP n)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[WORD_AND_SYM] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD;
              VAL_WORD_USHR; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(a:int64) MOD 2 EXP m < 2 EXP 58 /\
                val(b:int64) DIV 2 EXP n < 2 EXP 7`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC LTE_TRANS `2 EXP m` THEN
      ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN
      ASM_ARITH_TAC;
      SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      TRANS_TAC LTE_TRANS `2 EXP 64` THEN REWRITE_TAC[VAL_BOUND_64] THEN
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `u = val(a:int64) MOD 2 EXP m + val(b:int64) DIV 2 EXP n` THEN
  SUBGOAL_THEN `u < 2 EXP 61` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    UNDISCH_TAC `val(a:int64) MOD 2 EXP m < 2 EXP 58` THEN
    UNDISCH_TAC `val(b:int64) DIV 2 EXP n < 2 EXP 7` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `u MOD 2 EXP 64 = u` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `u < 2 EXP 61` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `x = 8 * u ==> x = 8 * u`) THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`] THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `u < 2 EXP 61` THEN ARITH_TAC);;

(* The three instances that occur, with the masks as numerals.              *)

let CB_CARRY_58_58 = prove
 (`!a b:int64.
     val(word_shl (word_add (word_and (word 288230376151711743) a)
                            (word_ushr b 58)) 3) =
     8 * (val a MOD 2 EXP 58 + val b DIV 2 EXP 58)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `58`; `58`] CB_CARRY_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CB_CARRY_58_57 = prove
 (`!a b:int64.
     val(word_shl (word_add (word_and (word 288230376151711743) a)
                            (word_ushr b 57)) 3) =
     8 * (val a MOD 2 EXP 58 + val b DIV 2 EXP 57)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `58`; `57`] CB_CARRY_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CB_CARRY_57_58 = prove
 (`!a b:int64.
     val(word_shl (word_add (word_and (word 144115188075855871) a)
                            (word_ushr b 58)) 3) =
     8 * (val a MOD 2 EXP 57 + val b DIV 2 EXP 58)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `57`; `58`] CB_CARRY_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let CB_CARRY_BOUNDS = prove
 (`!(a:int64) (b:int64).
     val a MOD 2 EXP 58 + val b DIV 2 EXP 58 < 2 EXP 58 + 64 /\
     val a MOD 2 EXP 58 + val b DIV 2 EXP 57 < 2 EXP 58 + 128 /\
     val a MOD 2 EXP 57 + val b DIV 2 EXP 58 < 2 EXP 57 + 64`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `val(b:int64) DIV 2 EXP 58 < 64 /\ val(b:int64) DIV 2 EXP 57 < 128`
  MP_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN ARITH_TAC;
    MP_TAC(SPECL [`val(a:int64)`; `2 EXP 58`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`val(a:int64)`; `2 EXP 57`] MOD_LT_EQ) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC]);;

(* A 10-word R-form whose limb words are 8 * n_k with carried bounds.        *)

let CB_OUT_CARRIED = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8 w9:int64 n0 n1 n2 n3 n4 n5 n6 n7 n8.
     val w0 = 8 * n0 /\ val w2 = 8 * n1 /\ val w4 = 8 * n2 /\
     val w6 = 8 * n3 /\ val w8 = 8 * n4 /\ val w1 = 8 * n5 /\
     val w3 = 8 * n6 /\ val w5 = 8 * n7 /\ val w7 = 8 * n8 /\
     n0 < 2 EXP 58 + 128 /\ n1 < 2 EXP 58 + 64 /\ n2 < 2 EXP 58 + 64 /\
     n3 < 2 EXP 58 + 64 /\ n4 < 2 EXP 58 + 64 /\ n5 < 2 EXP 58 + 64 /\
     n6 < 2 EXP 58 + 64 /\ n7 < 2 EXP 58 + 64 /\ n8 < 2 EXP 57 + 64
     ==> p521_hyb_carried
          (bignum_of_wordlist [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9]) /\
         p521_hyb_val
          (bignum_of_wordlist [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9]) =
         n0 + 2 EXP 58 * n1 + 2 EXP 116 * n2 + 2 EXP 174 * n3 +
         2 EXP 232 * n4 + 2 EXP 290 * n5 + 2 EXP 348 * n6 +
         2 EXP 406 * n7 + 2 EXP 464 * n8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_hyb_carried; p521_hyb_val; p521_hyb_limb] THEN
  REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`;
              ARITH_RULE `1 <= k /\ k <= 7 <=> k < 8 /\ ~(k = 0)`] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[p521_hyb_rword] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;

(* The extra term: Q0-Q4 as a 10-word R-form.                                *)

let CB_VAL128 = prove
 (`!q:int128. val q = val(word_subword q (0,64):int64) +
                      2 EXP 64 * val(word_subword q (64,64):int64)`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CB_SPLIT128] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  ARITH_TAC);;

let CB_QNUM_WORDLIST = prove
 (`!q0 q1 q2 q3 q4:int128.
     p521_cb_qnum q0 q1 q2 q3 q4 =
     bignum_of_wordlist
      [word_subword q0 (0,64):int64; word_subword q0 (64,64);
       word_subword q1 (0,64); word_subword q1 (64,64);
       word_subword q2 (0,64); word_subword q2 (64,64);
       word_subword q3 (0,64); word_subword q3 (64,64);
       word_subword q4 (0,64); word_subword q4 (64,64)]`,
  REWRITE_TAC[p521_cb_qnum; bignum_of_wordlist; CB_VAL128] THEN ARITH_TAC);;

let CB_QNUM_LIMBS = prove
 (`!q0 q1 q2 q3 q4:int128.
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 0 =
       val(word_subword q0 (0,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 1 =
       val(word_subword q1 (0,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 2 =
       val(word_subword q2 (0,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 3 =
       val(word_subword q3 (0,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 4 =
       val(word_subword q4 (0,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 5 =
       val(word_subword q0 (64,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 6 =
       val(word_subword q1 (64,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 7 =
       val(word_subword q2 (64,64):int64) DIV 2 EXP 3 /\
     p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) 8 =
       val(word_subword q3 (64,64):int64) DIV 2 EXP 3`,
  REWRITE_TAC[CB_QNUM_WORDLIST; p521_hyb_limb; p521_hyb_rword] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

(* Lane sums as iword of integer sums.                                       *)

let CB_IW_ADD = prove
 (`!a b:int64 x y. a = iword x /\ b = iword y ==> word_add a b = iword(x + y)`,
  SIMP_TAC[IWORD_INT_ADD]);;

let CB_IW_USHR = prove
 (`!z:int64 n. word_ushr z n = iword(&(val z DIV 2 EXP n))`,
  REWRITE_TAC[GSYM WORD_IWORD; GSYM VAL_WORD_USHR; WORD_VAL]);;

let CB_IW_VAL = prove
 (`!z:int64. z = iword(&(val z))`,
  REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL]);;

let CB_IW_IVAL = prove
 (`!z:int64. z = iword(ival z)`,
  REWRITE_TAC[IWORD_IVAL]);;

let CB_IW_WORD = prove
 (`!n. word n:int64 = iword(&n)`,
  REWRITE_TAC[WORD_IWORD]);;

let CB_IW_WORDNEG = prove
 (`!n. word n:int64 = iword(&n - &2 pow 64)`,
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; DIMINDEX_64] THEN INTEGER_TAC);;

let CB_SHL1 = prove
 (`!x:int64. word_shl x 1 = word_add x x`,
  CONV_TAC WORD_BLAST);;

let CB_VAL_IWORD = prove
 (`!a:int64 x y. a = iword x /\ x = y /\ &0 <= y /\ y < &2 pow 64
                 ==> &(val a) = y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_VAL_IWORD THEN ASM_REWRITE_TAC[DIMINDEX_64]);;

(* |- t = iword L for a lane sum t; kinds.(i) = "xhi" for the signed room   *)
(* words (ival atoms), anything else for val atoms.                         *)

let cb_two63 = power_num (Num.num_of_int 2) (Num.num_of_int 63);;

let cb_zindex v =
  let s = fst(dest_var v) in
  if String.length s > 2 && String.sub s 0 2 = "z_"
  then int_of_string (String.sub s 2 (String.length s - 2)) else -1;;

let rec cb_iw kinds t =
  match t with
    Comb(Comb(Const("word_add",_),a),b) ->
      MATCH_MP CB_IW_ADD (CONJ (cb_iw kinds a) (cb_iw kinds b))
  | Comb(Comb(Const("word_ushr",_),z),n) -> SPECL [z; n] CB_IW_USHR
  | Comb(Comb(Const("word_shl",_),z),n) when n = `0` ->
      TRANS (ISPEC z WORD_SHL_ZERO) (cb_iw kinds z)
  | Comb(Comb(Const("word_shl",_),z),n) when n = `1` ->
      TRANS (SPEC z CB_SHL1) (cb_iw kinds (mk_binop `word_add:int64->int64->int64` z z))
  | Comb(Const("word",_),n) ->
      if dest_numeral n >=/ cb_two63 then
        CONV_RULE (RAND_CONV(RAND_CONV INT_REDUCE_CONV)) (SPEC n CB_IW_WORDNEG)
      else SPEC n CB_IW_WORD
  | Var(nm,_) ->
      let i = cb_zindex t in
      if i >= 0 && kinds.(i) = "xhi" then SPEC t CB_IW_IVAL
      else SPEC t CB_IW_VAL
  | _ -> failwith ("cb_iw: " ^ string_of_term t);;

(* ========================================================================= *)
(* Simulation setup and post-processing shared by the three leaves.          *)
(* ========================================================================= *)

(* The old-room NEON loads (the same in m, m0, mL): the address terms the    *)
(* stepper produces and their offsets from q.                                *)

let cb_qaddrs =
  let q = `q:int64` in
  let wa a k = mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                       mk_comb(`word:num->int64`, mk_small_numeral k)) in
  let lds = [("ldp", -368); ("ldp", -336); ("ldp", -304); ("ldp", -272);
             ("ldur", -240); ("ldp", -160); ("ldp", 128); ("ldp", -192);
             ("ldp", 160); ("ldp", 192); ("ldp", 288); ("ldp", -224);
             ("ldp", 32); ("ldp", 224); ("ldp", 256); ("ldp", -128);
             ("ldp", -32); ("ldp", 0); ("ldp", 320); ("ldp", -96);
             ("ldp", -64); ("ldp", 64); ("ldp", 96)] in
  flat (map (fun (op,k) ->
    if op = "ldur" then
      [mk_comb(mk_comb(`word_add:int64->int64->int64`,q),
               mk_comb(`word:num->int64`,
                 mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                            Num.num_of_int(-k)))), k]
    else if k < 0 then
      let a = cb_mk_addr q k in [a,k; wa a 16, k+16]
    else [cb_mk_addr q k, k; cb_mk_addr q (k+16), k+16]) lds);;

let CB_LEAF_SETUP_TAC =
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(x,8 * 46)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_" `read (memory :> bytes(y,8 * 10)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_sub q (word 368),8 * 90)) s0` THEN
  CB_B128_TAC `s0:armstate` `q:int64` 368 cb_qaddrs THEN
  DISCARD_MATCHING_ASSUMPTIONS
   [`read (memory :> bytes64 (word_add (word_sub q (word 368)) (word n))) s0 = z`;
    `read (memory :> bytes64 (word_sub q (word 368))) s0 = z`];;

(* Byte offsets of address terms from a base (mod 2^64).                    *)

let cb_two64 = power_num (Num.num_of_int 2) (Num.num_of_int 64);;

let rec cb_offset base a =
  if a = base then Num.num_of_int 0 else
  match a with
    Comb(Comb(Const("word_add",_),a1),Comb(Const("word",_),n)) when is_numeral n ->
      mod_num (cb_offset base a1 +/ dest_numeral n) cb_two64
  | Comb(Comb(Const("word_sub",_),a1),Comb(Const("word",_),n)) when is_numeral n ->
      mod_num (cb_offset base a1 +/ cb_two64 -/ dest_numeral n) cb_two64
  | _ -> failwith "cb_offset";;

let cb_mem64_facts base s asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),
        Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes64",_),a))),
          s')),_) when s' = s -> (cb_offset base a, (a, th))
    | _ -> fail()) asl;;

(* |- read (memory :> bytes64 a) s = v for a read term, from a fact with an *)
(* equal address at the same offset.                                        *)

let cb_resolve64 base facts rd =
  let a = rand(rand(rand(rator rd))) in
  let off = cb_offset base a in
  let (a', th) = snd(find (fun (off',_) -> off' =/ off) facts) in
  if a' = a then th else CONV_RULE (LAND_CONV (CB_ADDR_CONV (cb_addr_eq a' a))) th;;

let CB_WORD_BIGDIGIT_EL = prove
 (`!l n i. bignum_of_wordlist l = n /\ i < LENGTH l
           ==> word(bigdigit n i):int64 = EL i l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; WORD_VAL]);;

(* From |- bignum_of_wordlist [w_0; ...] = n: |- word(bigdigit n i) = w_i. *)

let cb_digit_eqs th =
  let l = rand(lhand(concl th)) and n = rand(concl th) in
  let len = length(dest_list l) in
  let lenth = (REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV)
                (mk_icomb(`LENGTH:(int64)list->num`, l)) in
  map (fun i ->
    let lt = EQT_ELIM((RAND_CONV(K lenth) THENC NUM_REDUCE_CONV)
               (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                         (mk_icomb(`LENGTH:(int64)list->num`, l)))) in
    CONV_RULE (RAND_CONV EL_CONV)
      (MP (SPECL [l; n; mk_small_numeral i] CB_WORD_BIGDIGIT_EL) (CONJ th lt)))
   (0--(len - 1));;

let cb_find_wordlist_eq asl n =
  snd(find (fun (_,th) ->
    let c = concl th in
    is_eq c && rand c = n &&
    (match lhand c with
       Comb(Const("bignum_of_wordlist",_),_) -> true | _ -> false)) asl);;

(* The new room: read (memory :> bytes(base - 368, 8 * 90)) s =            *)
(* p521_cb_room la b.                                                       *)

let CB_NEWROOM_TAC base : tactic = fun (asl,w) ->
  let s = rand(lhand w) in
  let la = lhand(rand w) and b = rand(rand w) in
  let xeqs = cb_digit_eqs (cb_find_wordlist_eq asl la)
  and yeqs = cb_digit_eqs (cb_find_wordlist_eq asl b) in
  let facts = cb_mem64_facts base s asl in
  (CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
   (fun (asl,w) ->
      let rds = dest_list(rand(lhand w)) in
      PURE_REWRITE_TAC (map (cb_resolve64 base facts) rds) (asl,w)) THEN
   REWRITE_TAC[p521_cb_room] THEN PURE_REWRITE_TAC (xeqs @ yeqs) THEN
   REWRITE_TAC[CB_WORD_MUL; ADD_CLAUSES]) (asl,w);;

(* The output: the ten words at pz (from the bytes128 store facts), the     *)
(* column lanes, the finish lemma, and the carried result.                  *)

let cb_split128 th =
  CONJUNCTS (CONV_RULE (BINOP_CONV (RAND_CONV CB_LANE_CONV))
                       (CONV_RULE (READ_MEMORY_SPLIT_CONV 1) th));;

let cb_mem128_facts base s asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),
        Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes128",_),a))),
          s')),_) when s' = s -> (cb_offset base a, th)
    | _ -> fail()) asl;;

let cb_dest_out t =
  let sh, _ = dest_binop `word_shl:int64->num->int64` t in
  let a1, a2 = dest_binop `word_add:int64->int64->int64` sh in
  let _, aa = dest_binop `word_and:int64->int64->int64` a1 in
  let b, _ = dest_binop `word_ushr:int64->num->int64` a2 in
  aa, b;;

let cb_rwordk k = if k < 4 then 2 * k else if k = 4 then 8 else 2 * k - 9;;

(* extra = true for cb_leaf_m (extra term from Q0-Q4), false otherwise.    *)

let CB_OUTPUT_TAC extra : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  fun (asl,w) ->
  let ex = snd(dest_exists w) in
  let rd = lhand(lhand ex) in
  let s = rand rd and pz = lhand(rand(rand(rand(rator rd)))) in
  let p128 = cb_mem128_facts pz s asl in
  let words = flat (map (fun (_,th) -> cb_split128 th) p128) in
  let wfacts = map (fun th -> cb_offset pz (rand(rand(rand(rator(lhand(concl th)))))),
                              (rand(rand(rand(rator(lhand(concl th))))), th)) words in
  let wterm t = rand(concl(snd(snd(find (fun (off,_) -> off =/ Num.num_of_int (8 * t)) wfacts)))) in
  let ws = map wterm (0--9) in
  let lanes = map (fun k -> fst(cb_dest_out (el (cb_rwordk k) ws))) (0--8) in
  (* the finish lemma *)
  let c = `c:num` and d = `d:num` in
  let cc = snd(find (fun (_,th) -> concl th = mk_comb(`p521_hyb_carried`, c)) asl)
  and cd = snd(find (fun (_,th) -> concl th = mk_comb(`p521_hyb_carried`, d)) asl) in
  let lzeq = snd(find (fun (_,th) ->
     let t = concl th in is_eq t && is_var(lhand t) &&
       (match rand t with
          Comb(Comb(Const("p521_cb_room",_),_),_) -> true | _ -> false)) asl) in
  let lz = lhand(concl lzeq) in
  let zeq = cb_find_wordlist_eq asl lz in
  let room = TRANS zeq lzeq in
  let zs = dest_list(rand(lhand(concl zeq))) in
  let qs = [`q0:int128`; `q1:int128`; `q2:int128`; `q3:int128`; `q4:int128`] in
  let qnum = list_mk_comb(`p521_cb_qnum`, qs) in
  let es, ebs =
    if extra then
      let lh = snd(find (fun (_,th) -> is_forall(concl th) &&
                  free_in qnum (concl th)) asl) in
      map (fun k -> mk_comb(mk_comb(`p521_hyb_limb`, qnum), mk_small_numeral k)) (0--8),
      map (fun k -> MP (SPEC (mk_small_numeral k) lh)
                       (EQT_ELIM(NUM_REDUCE_CONV
                          (mk_binop `(<=):num->num->bool` (mk_small_numeral k) `8`))))
          (0--8)
    else
      replicate `0` 9,
      replicate (EQT_ELIM(NUM_REDUCE_CONV `0 < 2 EXP 59`)) 9 in
  let fin = MP (SPECL ([c; d] @ es @ zs) P521_CB_FINISH)
               (cb_conjs ([cc; cd; room] @ ebs)) in
  let rec splitn n th =
    if n = 0 then [th] else CONJUNCT1 th :: splitn (n - 1) (CONJUNCT2 th) in
  let fcs = splitn 9 fin in
  let bnds = map (fun k -> el k fcs) (0--8) and congf = el 9 fcs in
  let kinds = Array.of_list cb_room_kinds in
  let qlimbs = if extra then map GSYM (CONJUNCTS (SPECL qs CB_QNUM_LIMBS)) else [] in
  let vks = map (fun k ->
    let ak = el k lanes and bk = el k bnds in
    let lk = rand(lhand(concl bk)) in
    let iw = cb_iw kinds ak in
    let iw' = if extra then CONV_RULE (RAND_CONV(RAND_CONV(SUBS_CONV qlimbs))) iw
              else iw in
    let l2 = rand(rand(concl iw')) in
    let eq = cb_gen_conv INT_ARITH (mk_eq(l2, lk)) in
    MP (SPECL [ak; l2; lk] CB_VAL_IWORD)
       (cb_conjs [iw'; eq; CONJUNCT1 bk; CONJUNCT2 bk])) (0--8) in
  let cong = MP (SPECL (map (fun a -> mk_comb(`val:int64->num`, a)) lanes) congf)
                (cb_conjs vks) in
  let cong' = if extra then cong
              else REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES; INT_ADD_RID] cong in
  (* the carried result *)
  let carry k =
    let w = el (cb_rwordk k) ws in
    let a, b = cb_dest_out w in
    let lem = if k = 0 then CB_CARRY_58_57 else if k = 8 then CB_CARRY_57_58
              else CB_CARRY_58_58 in
    let vth = SPECL [a; b] lem in
    let bth = let t = SPECL [a; b] CB_CARRY_BOUNDS in
              if k = 0 then CONJUNCT1(CONJUNCT2 t)
              else if k = 8 then CONJUNCT2(CONJUNCT2 t) else CONJUNCT1 t in
    vth, bth in
  let cs = map carry (0--8) in
  let ns = map (fun (vth,_) -> rand(rand(concl vth))) cs in
  let oc = MP (SPECL (ws @ ns) CB_OUT_CARRIED)
              (cb_conjs (map fst cs @ map snd cs)) in
  let resolve = cb_resolve64 pz wfacts in
  (EXISTS_TAC (mk_comb(`bignum_of_wordlist`, mk_list(ws, `:int64`))) THEN
   CONJ_TAC THENL
    [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
     (fun (asl,w) ->
        let rds = dest_list(rand(lhand w)) in
        PURE_REWRITE_TAC (map resolve rds) (asl,w)) THEN
     REWRITE_TAC[];
     ALL_TAC] THEN
   CONJ_TAC THENL [ACCEPT_TAC (CONJUNCT1 oc); ALL_TAC] THEN
   REWRITE_TAC[CONJUNCT2 oc] THEN
   (if extra then GEN_REWRITE_TAC ONCE_DEPTH_CONV [SPEC qnum p521_hyb_val]
    else ALL_TAC) THEN
   ACCEPT_TAC cong') (asl,w);;

(* The frame. The stepper's room store addresses (word_sub r (word k),       *)
(* word_add r (word k), ...) are not related to the region base             *)
(* word_sub r (word roff) by CONTAINED_TAC, so first rewrite every bytes64 / *)
(* bytes128 address at offset k from r with 0 <= k + roff < len in the      *)
(* accumulated MAYCHANGE assumption to word_add (word_sub r (word roff))    *)
(* (word (k + roff)).                                                       *)

let cb_room_canon_conv r roff len t =
  match t with
    Comb(Const(("bytes64"|"bytes128"),_),a) ->
      let k = cb_offset r a in
      let k' = mod_num (k +/ Num.num_of_int roff) cb_two64 in
      if k' </ Num.num_of_int len then
        let rb = cb_mk_addr r (-roff) in
        let a' = mk_comb(mk_comb(`word_add:int64->int64->int64`, rb),
                         mk_comb(`word:num->int64`, mk_numeral k')) in
        if a' = a then failwith "cb_room_canon_conv" else
        RAND_CONV (K (cb_addr_eq a a')) t
      else failwith "cb_room_canon_conv"
  | _ -> failwith "cb_room_canon_conv";;

let CB_FRAME_TAC r roff len =
  FIRST_X_ASSUM(fun th ->
    if maychange_term(concl th) then
      ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV(cb_room_canon_conv r roff len)) th)
    else failwith "CB_FRAME_TAC") THEN
  MONOTONE_MAYCHANGE_TAC;;

(* ========================================================================= *)
(* From the r/q-form core lemmas to the rn/ro-form subroutine theorems.      *)
(* ========================================================================= *)

let CB_ALIGNED_2048 = prove
 (`!x:int64. aligned 2048 x ==> word_and x (word 2047) = word 0`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIVIDES_MOD] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN
  REWRITE_TAC[ARITH_RULE `2047 = 2 EXP 11 - 1`; VAL_WORD_AND_MASK_WORD] THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 EXP 11 = 2048`]);;

let CB_ROOM_LAYOUT = prove
 (`!rn ro:int64.
     aligned 2048 rn /\ ro = word_add rn (word 1024) \/
     aligned 2048 ro /\ rn = word_add ro (word 1024)
     ==> word_xor (word_add rn (word 368)) (word 1024) =
         word_add ro (word 368) /\
         nonoverlapping (rn,720) (ro,720)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP CB_ALIGNED_2048) SUBST1_TAC)) THEN
  CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC BITBLAST_RULE);;

let CB_ENSURES_WEAKEN = prove
 (`!P Q P' Q' C.
     (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s)
     ==> ensures arm P Q C ==> ensures arm P' Q' C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC `Q:armstate->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC `P:armstate->bool` THEN
  ASM_REWRITE_TAC[]);;

let CB_ENSURES_FALSE_PRE = prove
 (`!P Q C. (!s. ~(P s)) ==> ensures arm P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let CB_SUB368 = WORD_RULE `word_sub (word_add x (word 368)) (word 368):int64 = x`;;

(* ========================================================================= *)
(* Lemmas for cb_leaf_mL's L-form output: the stored difference lanes as     *)
(* iword(&w * (&(val x) - &(val y))), and the L-form of a 10-word list.      *)
(* ========================================================================= *)

let CB_DV_SUB = prove
 (`!x y:int64. word_sub x y = iword(&1 * (&(val x) - &(val y)))`,
  REWRITE_TAC[INT_MUL_LID; IWORD_INT_SUB; GSYM WORD_IWORD; WORD_VAL]);;

let CB_DV_SHL0 = prove
 (`!x y:int64.
     word_sub (word_shl x 0) (word_shl y 0) = iword(&1 * (&(val x) - &(val y)))`,
  REWRITE_TAC[WORD_SHL_ZERO; CB_DV_SUB]);;

let CB_DV_SHL1 = prove
 (`!x y:int64.
     word_sub (word_shl x 1) (word_shl y 1) = iword(&2 * (&(val x) - &(val y)))`,
  REWRITE_TAC[CB_SHL1; INT_ARITH `&2 * (a - b):int = (a + a) - (b + b)`] THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_ADD; GSYM WORD_IWORD; WORD_VAL]);;

let CB_DV_SHLSUB = prove
 (`!x y:int64.
     word_shl (word_sub x y) 1 = iword(&2 * (&(val x) - &(val y)))`,
  REWRITE_TAC[CB_SHL1; INT_ARITH `&2 * (a - b):int = (a - b) + (a - b)`] THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_ADD; GSYM WORD_IWORD; WORD_VAL]);;

let CB_DV_CONV =
  FIRST_CONV (map REWR_CONV [CB_DV_SHL0; CB_DV_SHL1; CB_DV_SHLSUB; CB_DV_SUB]);;

(* p521_cb_lform (bignum_of_wordlist [w0; ...; w9]) as an explicit list.     *)

let CB_LFORM_WORDLIST =
  let ws = map (fun i -> mk_var("w" ^ string_of_int i, `:int64`)) (0--9) in
  let a = mk_comb(`bignum_of_wordlist`, mk_list(ws, `:int64`)) in
  let defl = dest_list(rand(rhs(snd(strip_forall(concl p521_cb_lform))))) in
  let rword k = if k < 4 then 2 * k else if k = 4 then 8 else 2 * k - 9 in
  let ival w = mk_comb(`int_of_num`, mk_comb(`val:int64->num`, w)) in
  let item t =
    match t with
      Comb(Const("word",_), Comb(Comb(Const("bigdigit",_),_),k)) ->
        el (dest_small_numeral k) ws
    | _ ->
        let _, args = strip_comb t in
        let i = dest_small_numeral(el 1 args) and j = dest_small_numeral(el 2 args)
        and w = el 3 args in
        mk_comb(`iword:int->int64`,
          mk_binop `( * ):int->int->int` (mk_comb(`int_of_num`, w))
            (mk_binop `(-):int->int->int` (ival (el (rword i) ws))
                                          (ival (el (rword j) ws)))) in
  let rhs_t = mk_comb(`bignum_of_wordlist`, mk_list(map item defl, `:int64`)) in
  let tm = list_mk_forall(ws, mk_eq(mk_comb(`p521_cb_lform`, a), rhs_t)) in
  prove(tm,
    REPEAT GEN_TAC THEN REWRITE_TAC[p521_cb_lform; p521_cb_dword; p521_hyb_rword] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_VAL]);;

(* The L-form output conjunct                                                *)
(*   read (memory :> bytes (pz,8 * 46)) s = p521_cb_lform t                  *)
(* with t = read (memory :> bytes (pz,8 * 10)) s or a bignum_of_wordlist,    *)
(* from the bytes128 store facts and the bytes64 facts at pz in state s.     *)

let CB_LFORM_OUT_TAC : tactic = fun (asl,w) ->
  let rd = lhand w in
  let s = rand rd and pz = lhand(rand(rand(rand(rator rd)))) in
  let p128 = cb_mem128_facts pz s asl in
  let words = flat (map (fun (_,th) -> cb_split128 th) p128) in
  let wfacts = map (fun th ->
      let a = rand(rand(rand(rator(lhand(concl th))))) in
      let off = cb_offset pz a in
      let th' = if off </ Num.num_of_int 80 then th
                else CONV_RULE (RAND_CONV CB_DV_CONV) th in
      off, (a, th')) words in
  let facts = wfacts @ cb_mem64_facts pz s asl in
  let resolve = cb_resolve64 pz facts in
  let is_rd64 t =
    match t with
      Comb(Comb(Const("read",_),
                Comb(Comb(Const(":>",_),Const("memory",_)),
                     Comb(Const("bytes64",_),_))), s') -> s' = s
    | _ -> false in
  (CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV THENC
            RAND_CONV(TRY_CONV(RAND_CONV BIGNUM_LEXPAND_CONV))) THEN
   (fun (asl,w) ->
      PURE_REWRITE_TAC (map resolve (setify (find_terms is_rd64 w))) (asl,w)) THEN
   GEN_REWRITE_TAC RAND_CONV [CB_LFORM_WORDLIST] THEN REFL_TAC) (asl,w);;

(* The core statement for cb_leaf_m (r/q form). *)
let cb_leaf_m_core_tm = `!x y r q pz pc la b lz q0 q1 q2 q3 q4 returnaddress.
    word_xor r (word 1024) = q /\
    nonoverlapping (word pc,1308) (word_sub r (word 368),720) /\
    nonoverlapping (word pc,1308) (pz,80) /\
    nonoverlapping (word_sub r (word 368),720) (word_sub q (word 368),720) /\
    nonoverlapping (x,368) (word_sub r (word 368),720) /\
    nonoverlapping (pz,80) (word_sub r (word 368),720)
    ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m_mc /\
             read PC s = word pc /\
             read X30 s = returnaddress /\
             read X0 s = x /\
             read X1 s = y /\
             read X2 s = r /\
             read X4 s = pz /\
             read Q0 s = q0 /\
             read Q1 s = q1 /\
             read Q2 s = q2 /\
             read Q3 s = q3 /\
             read Q4 s = q4 /\
             read Q23 s = word 18446744073709551610 /\
             read Q24 s = word 1 /\
             read Q25 s = word 0 /\
             read Q26 s = word 316356262996809977751106080346722009088 /\
             read Q27 s = word 47852207848256971261110430892071845879 /\
             read Q28 s = word 340282366920938462430356939304033320902 /\
             read Q29 s = word 288230376151711743 /\
             read Q30 s = word 2658455991569831727649100423002849279 /\
             read Q31 s = word 5316911983139663473456714543563538431 /\
             read (memory :> bytes (x,8 * 46)) s = la /\
             read (memory :> bytes (y,8 * 10)) s = b /\
             read (memory :> bytes (word_sub q (word 368),8 * 90)) s = lz)
        (\s. read PC s = returnaddress /\
             read X2 s = q /\
             read (memory :> bytes (word_sub r (word 368),8 * 90)) s =
             p521_cb_room la b /\
             (!c d. p521_hyb_carried c /\ p521_hyb_carried d /\
                    lz = p521_cb_room (p521_cb_lform c) d /\
                    (!k. k <= 8
                         ==> p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) k <
                             2 EXP 59)
                    ==> ?z. read (memory :> bytes (pz,8 * 10)) s = z /\
                            p521_hyb_carried z /\
                            (&(p521_hyb_val z):int ==
                             &(p521_hyb_val c) * &(p521_hyb_val d) +
                             &(p521_hyb_val (p521_cb_qnum q0 q1 q2 q3 q4)))
                            (mod &p_521)))
        (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                    X15; X16; X17; X19; X20; X21; X22; X23] ,,
         MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                    Q17] ,,
         MAYCHANGE [memory :> bytes (word_sub r (word 368),720);
                    memory :> bytes (pz,80)] ,,
         MAYCHANGE [events])`;;

(* cb_leaf_m: the core lemma (r/q form, arbitrary old room lz). *)

let CB_LEAF_M_CORE = prove
 (cb_leaf_m_core_tm,
  CB_LEAF_SETUP_TAC THEN
  CB_STEPS_TAC CB_LEAF_M_EXEC (1--327) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CB_FRAME_TAC `r:int64` 368 720] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [CB_NEWROOM_TAC `r:int64`; ALL_TAC] THEN
  CB_OUTPUT_TAC true);;

(* cb_leaf_m: the subroutine theorem (rn/ro form) from the core lemma. *)

let P521_HYB_CB_LEAF_M_SUBR_CORRECT = prove
 (`!pa pb pz rn ro la b c d q0 q1 q2 q3 q4 pc returnaddress.
    (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
     aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (rn,720) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (pz,80) /\
    nonoverlapping (pa,368) (rn,720) /\
    nonoverlapping (pz,80) (rn,720)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X0 s = pa /\ read X1 s = pb /\
          read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
          read (memory :> bytes(pa,368)) s = la /\
          read (memory :> bytes(pb,80)) s = b /\
          read (memory :> bytes(ro,720)) s = p521_cb_room (p521_cb_lform c) d /\
          p521_hyb_carried c /\ p521_hyb_carried d /\
          read Q0 s = q0 /\ read Q1 s = q1 /\ read Q2 s = q2 /\
          read Q3 s = q3 /\ read Q4 s = q4 /\
          (!k. k <= 8
               ==> p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) k < 2 EXP 59) /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 316356262996809977751106080346722009088 /\
          read Q27 s = word 47852207848256971261110430892071845879 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = returnaddress /\
          read X2 s = word_add ro (word 368) /\
          read (memory :> bytes(rn,720)) s = p521_cb_room la b /\
          ?r. read (memory :> bytes(pz,80)) s = r /\ p521_hyb_carried r /\
              (&(p521_hyb_val r):int ==
               &(p521_hyb_val c) * &(p521_hyb_val d) +
               &(p521_hyb_val (p521_cb_qnum q0 q1 q2 q3 q4))) (mod &p_521))
     (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                 Q17] ,,
      MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst CB_LEAF_M_EXEC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP CB_ROOM_LAYOUT)
                             STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC
   `p521_hyb_carried c /\ p521_hyb_carried d /\
    (!k. k <= 8 ==> p521_hyb_limb (p521_cb_qnum q0 q1 q2 q3 q4) k < 2 EXP 59)`
  THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC;
    MATCH_MP_TAC CB_ENSURES_FALSE_PRE THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `word_add rn (word 368):int64`;
                `word_add ro (word 368):int64`; `pz:int64`; `pc:num`;
                `la:num`; `b:num`; `p521_cb_room (p521_cb_lform c) d`;
                `q0:int128`; `q1:int128`; `q2:int128`; `q3:int128`;
                `q4:int128`; `returnaddress:int64`] CB_LEAF_M_CORE) THEN
  ASM_REWRITE_TAC[CB_SUB368] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  MATCH_MP_TAC CB_ENSURES_WEAKEN THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `d:num`]) THEN ASM_REWRITE_TAC[]);;

(* The core statement for cb_leaf_m0 (r/q form). *)
let cb_leaf_m0_core_tm = `!x y r q pz pc la b lz returnaddress.
    word_xor r (word 1024) = q /\
    nonoverlapping (word pc,1288) (word_sub r (word 368),720) /\
    nonoverlapping (word pc,1288) (pz,80) /\
    nonoverlapping (word_sub r (word 368),720) (word_sub q (word 368),720) /\
    nonoverlapping (x,368) (word_sub r (word 368),720) /\
    nonoverlapping (pz,80) (word_sub r (word 368),720)
    ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m0_mc /\
             read PC s = word pc /\
             read X30 s = returnaddress /\
             read X0 s = x /\
             read X1 s = y /\
             read X2 s = r /\
             read X4 s = pz /\
             read Q23 s = word 18446744073709551610 /\
             read Q24 s = word 1 /\
             read Q25 s = word 0 /\
             read Q26 s = word 316356262996809977751106080346722009088 /\
             read Q27 s = word 47852207848256971261110430892071845879 /\
             read Q28 s = word 340282366920938462430356939304033320902 /\
             read Q29 s = word 288230376151711743 /\
             read Q30 s = word 2658455991569831727649100423002849279 /\
             read Q31 s = word 5316911983139663473456714543563538431 /\
             read (memory :> bytes (x,8 * 46)) s = la /\
             read (memory :> bytes (y,8 * 10)) s = b /\
             read (memory :> bytes (word_sub q (word 368),8 * 90)) s = lz)
        (\s. read PC s = returnaddress /\
             read X2 s = q /\
             read (memory :> bytes (word_sub r (word 368),8 * 90)) s =
             p521_cb_room la b /\
             (!c d. p521_hyb_carried c /\ p521_hyb_carried d /\
                    lz = p521_cb_room (p521_cb_lform c) d
                    ==> ?z. read (memory :> bytes (pz,8 * 10)) s = z /\
                            p521_hyb_carried z /\
                            (&(p521_hyb_val z):int ==
                             &(p521_hyb_val c) * &(p521_hyb_val d))
                            (mod &p_521)))
        (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                    X15; X16; X17; X19; X20; X21; X22; X23] ,,
         MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                    Q17] ,,
         MAYCHANGE [memory :> bytes (word_sub r (word 368),720);
                    memory :> bytes (pz,80)] ,,
         MAYCHANGE [events])`;;

(* cb_leaf_m0: the core lemma (r/q form, arbitrary old room lz). *)

let CB_LEAF_M0_CORE = prove
 (cb_leaf_m0_core_tm,
  CB_LEAF_SETUP_TAC THEN
  CB_STEPS_TAC CB_LEAF_M0_EXEC (1--322) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CB_FRAME_TAC `r:int64` 368 720] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [CB_NEWROOM_TAC `r:int64`; ALL_TAC] THEN
  CB_OUTPUT_TAC false);;

(* cb_leaf_m0: the subroutine theorems (rn/ro form) from the core lemma:   *)
(* the ordinary one and the junk-finish one (no old-room precondition).   *)

let P521_HYB_CB_LEAF_M0_SUBR_CORRECT = prove
 (`!pa pb pz rn ro la b c d pc returnaddress.
    (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
     aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (rn,720) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (pz,80) /\
    nonoverlapping (pa,368) (rn,720) /\
    nonoverlapping (pz,80) (rn,720)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m0_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X0 s = pa /\ read X1 s = pb /\
          read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
          read (memory :> bytes(pa,368)) s = la /\
          read (memory :> bytes(pb,80)) s = b /\
          read (memory :> bytes(ro,720)) s = p521_cb_room (p521_cb_lform c) d /\
          p521_hyb_carried c /\ p521_hyb_carried d /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 316356262996809977751106080346722009088 /\
          read Q27 s = word 47852207848256971261110430892071845879 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = returnaddress /\
          read X2 s = word_add ro (word 368) /\
          read (memory :> bytes(rn,720)) s = p521_cb_room la b /\
          ?r. read (memory :> bytes(pz,80)) s = r /\ p521_hyb_carried r /\
              (&(p521_hyb_val r):int ==
               &(p521_hyb_val c) * &(p521_hyb_val d)) (mod &p_521))
     (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                 Q17] ,,
      MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst CB_LEAF_M0_EXEC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP CB_ROOM_LAYOUT)
                             STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `p521_hyb_carried c /\ p521_hyb_carried d` THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC;
    MATCH_MP_TAC CB_ENSURES_FALSE_PRE THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `word_add rn (word 368):int64`;
                `word_add ro (word 368):int64`; `pz:int64`; `pc:num`;
                `la:num`; `b:num`; `p521_cb_room (p521_cb_lform c) d`;
                `returnaddress:int64`] CB_LEAF_M0_CORE) THEN
  ASM_REWRITE_TAC[CB_SUB368] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  MATCH_MP_TAC CB_ENSURES_WEAKEN THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `d:num`]) THEN ASM_REWRITE_TAC[]);;

let P521_HYB_CB_LEAF_M0_JUNK_SUBR_CORRECT = prove
 (`!pa pb pz rn ro la b pc returnaddress.
    (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
     aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (rn,720) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (pz,80) /\
    nonoverlapping (pa,368) (rn,720) /\
    nonoverlapping (pz,80) (rn,720)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m0_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X0 s = pa /\ read X1 s = pb /\
          read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
          read (memory :> bytes(pa,368)) s = la /\
          read (memory :> bytes(pb,80)) s = b /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 316356262996809977751106080346722009088 /\
          read Q27 s = word 47852207848256971261110430892071845879 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = returnaddress /\
          read X2 s = word_add ro (word 368) /\
          read (memory :> bytes(rn,720)) s = p521_cb_room la b)
     (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                 Q17] ,,
      MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst CB_LEAF_M0_EXEC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP CB_ROOM_LAYOUT)
                             STRIP_ASSUME_TAC) THEN
  GHOST_INTRO_TAC `lz:num` `read (memory :> bytes(ro,720))` THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `word_add rn (word 368):int64`;
                `word_add ro (word 368):int64`; `pz:int64`; `pc:num`;
                `la:num`; `b:num`; `lz:num`; `returnaddress:int64`]
               CB_LEAF_M0_CORE) THEN
  ASM_REWRITE_TAC[CB_SUB368] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  MATCH_MP_TAC CB_ENSURES_WEAKEN THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The core statement for cb_leaf_mL (r/q form). The L-form part of the    *)
(* output is unconditional (a function of the stored R-form words).        *)
let cb_leaf_mL_core_tm = `!x y r q pz pc la b lz returnaddress.
    word_xor r (word 1024) = q /\
    nonoverlapping (word pc,1460) (word_sub r (word 368),720) /\
    nonoverlapping (word pc,1460) (pz,368) /\
    nonoverlapping (word_sub r (word 368),720) (word_sub q (word 368),720) /\
    nonoverlapping (x,368) (word_sub r (word 368),720) /\
    nonoverlapping (pz,368) (word_sub r (word 368),720) /\
    nonoverlapping (x,368) (pz,368)
    ==> ensures arm
        (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_mL_mc /\
             read PC s = word pc /\
             read X30 s = returnaddress /\
             read X0 s = x /\
             read X1 s = y /\
             read X2 s = r /\
             read X4 s = pz /\
             read Q22 s = word 18446744073709551616 /\
             read Q23 s = word 18446744073709551610 /\
             read Q24 s = word 1 /\
             read Q25 s = word 0 /\
             read Q26 s = word 316356262996809977751106080346722009088 /\
             read Q27 s = word 47852207848256971261110430892071845879 /\
             read Q28 s = word 340282366920938462430356939304033320902 /\
             read Q29 s = word 288230376151711743 /\
             read Q30 s = word 2658455991569831727649100423002849279 /\
             read Q31 s = word 5316911983139663473456714543563538431 /\
             read (memory :> bytes (x,8 * 46)) s = la /\
             read (memory :> bytes (y,8 * 10)) s = b /\
             read (memory :> bytes (word_sub q (word 368),8 * 90)) s = lz)
        (\s. read PC s = returnaddress /\
             read X2 s = q /\
             read (memory :> bytes (word_sub r (word 368),8 * 90)) s =
             p521_cb_room la b /\
             read (memory :> bytes (pz,8 * 46)) s =
             p521_cb_lform (read (memory :> bytes (pz,8 * 10)) s) /\
             (!c d. p521_hyb_carried c /\ p521_hyb_carried d /\
                    lz = p521_cb_room (p521_cb_lform c) d
                    ==> ?z. read (memory :> bytes (pz,8 * 10)) s = z /\
                            p521_hyb_carried z /\
                            (&(p521_hyb_val z):int ==
                             &(p521_hyb_val c) * &(p521_hyb_val d))
                            (mod &p_521)))
        (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                    X15; X16; X17; X19; X20; X21; X22; X23] ,,
         MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                    Q17] ,,
         MAYCHANGE [memory :> bytes (word_sub r (word 368),720);
                    memory :> bytes (pz,368)] ,,
         MAYCHANGE [events])`;;

(* cb_leaf_mL: the core lemma (r/q form, arbitrary old room lz).            *)
(* Unlike m and m0, cb_leaf_mL stores to the new room (from instruction 11) *)
(* before its ldur from the old room (instruction 30). The stepper's        *)
(* address word_add q (word (2^64 - 240)) of that load is not related to    *)
(* the old-room region word_sub q (word 368) by the nonoverlap prover, so   *)
(* the loaded fact would be dropped at the first room store: give the      *)
(* nonoverlap of that 16-byte block and the new room explicitly.            *)

let CB_LDUR_NONOV_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add q (word 18446744073709551376):int64,16)
                   (word_sub r (word 368),720)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cb_addr_eq `word_add q (word 18446744073709551376):int64`
                           `word_add (word_sub q (word 368)) (word 128):int64`] THEN
    NONOVERLAPPING_TAC;
    ALL_TAC];;

let CB_LEAF_ML_CORE = prove
 (cb_leaf_mL_core_tm,
  CB_LEAF_SETUP_TAC THEN CB_LDUR_NONOV_TAC THEN
  CB_STEPS_TAC CB_LEAF_ML_EXEC (1--365) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CB_FRAME_TAC `r:int64` 368 720] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [CB_NEWROOM_TAC `r:int64`; ALL_TAC] THEN
  CONJ_TAC THENL [CB_LFORM_OUT_TAC; ALL_TAC] THEN
  CB_OUTPUT_TAC false);;

(* cb_leaf_mL: the subroutine theorem (rn/ro form) from the core lemma. *)

let P521_HYB_CB_LEAF_ML_SUBR_CORRECT = prove
 (`!pa pb pz rn ro la b c d pc returnaddress.
    (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
     aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (rn,720) /\
    nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (pz,368) /\
    nonoverlapping (pa,368) (rn,720) /\
    nonoverlapping (pz,368) (rn,720) /\
    nonoverlapping (pa,368) (pz,368)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_mL_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X0 s = pa /\ read X1 s = pb /\
          read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
          read (memory :> bytes(pa,368)) s = la /\
          read (memory :> bytes(pb,80)) s = b /\
          read (memory :> bytes(ro,720)) s = p521_cb_room (p521_cb_lform c) d /\
          p521_hyb_carried c /\ p521_hyb_carried d /\
          read Q22 s = word 18446744073709551616 /\
          read Q23 s = word 18446744073709551610 /\
          read Q24 s = word 1 /\
          read Q25 s = word 0 /\
          read Q26 s = word 316356262996809977751106080346722009088 /\
          read Q27 s = word 47852207848256971261110430892071845879 /\
          read Q28 s = word 340282366920938462430356939304033320902 /\
          read Q29 s = word 288230376151711743 /\
          read Q30 s = word 2658455991569831727649100423002849279 /\
          read Q31 s = word 5316911983139663473456714543563538431)
     (\s. read PC s = returnaddress /\
          read X2 s = word_add ro (word 368) /\
          read (memory :> bytes(rn,720)) s = p521_cb_room la b /\
          ?r. read (memory :> bytes(pz,80)) s = r /\
              read (memory :> bytes(pz,368)) s = p521_cb_lform r /\
              p521_hyb_carried r /\
              (&(p521_hyb_val r):int ==
               &(p521_hyb_val c) * &(p521_hyb_val d)) (mod &p_521))
     (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                 Q17] ,,
      MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,368)] ,,
      MAYCHANGE [events])`,
  REWRITE_TAC[fst CB_LEAF_ML_EXEC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP CB_ROOM_LAYOUT)
                             STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `p521_hyb_carried c /\ p521_hyb_carried d` THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC;
    MATCH_MP_TAC CB_ENSURES_FALSE_PRE THEN ASM_MESON_TAC[]] THEN
  MP_TAC(SPECL [`pa:int64`; `pb:int64`; `word_add rn (word 368):int64`;
                `word_add ro (word 368):int64`; `pz:int64`; `pc:num`;
                `la:num`; `b:num`; `p521_cb_room (p521_cb_lform c) d`;
                `returnaddress:int64`] CB_LEAF_ML_CORE) THEN
  ASM_REWRITE_TAC[CB_SUB368] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  MATCH_MP_TAC CB_ENSURES_WEAKEN THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `d:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:num` THEN ASM_REWRITE_TAC[]);;

(* cb_lform: the L-form of the R-form at X5, in place. *)

let cb_lform_core_tm = `!p a pc returnaddress.
    nonoverlapping (word pc,LENGTH p521_hyb_cb_lform_mc)
                   (word_add p (word 80),288)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lform_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X5 s = p /\ read (memory :> bytes(p,8 * 10)) s = a /\
          read Q22 s = word 18446744073709551616)
     (\s. read PC s = returnaddress /\
          read (memory :> bytes(p,8 * 46)) s = p521_cb_lform a)
     (MAYCHANGE [PC] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE [memory :> bytes(word_add p (word 80),288)] ,,
      MAYCHANGE [events])`;;

let cb_lform_qaddrs =
  let p = `p:int64` in
  map (fun k -> cb_mk_addr p k, k) [0; 16; 32; 48; 64];;

let CB_LFORM_CORE = prove
 (cb_lform_core_tm,
  REWRITE_TAC[fst CB_LFORM_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "a_" `read (memory :> bytes(p,8 * 10)) s0` THEN
  CB_B128_TAC `s0:armstate` `p:int64` 0 cb_lform_qaddrs THEN
  CB_STEPS_TAC CB_LFORM_EXEC (1--47) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "a" THEN CB_LFORM_OUT_TAC);;

let P521_HYB_CB_LFORM_SUBR_CORRECT = prove
 (`!p a pc returnaddress.
    nonoverlapping (word pc,LENGTH p521_hyb_cb_lform_mc)
                   (word_add p (word 80),288)
    ==> ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lform_mc /\
          read PC s = word pc /\ read X30 s = returnaddress /\
          read X5 s = p /\ read (memory :> bytes(p,80)) s = a /\
          read Q22 s = word 18446744073709551616)
     (\s. read PC s = returnaddress /\
          read (memory :> bytes(p,368)) s = p521_cb_lform a)
     (MAYCHANGE [PC] ,,
      MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
      MAYCHANGE [memory :> bytes(word_add p (word 80),288)] ,,
      MAYCHANGE [events])`,
  MP_TAC CB_LFORM_CORE THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* cb_lookup.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The machine code of cb_lookup (literal)                                  *)

let p521_cbl_bytes_of_words ws =
  let b = Bytes.create (4 * List.length ws) in
  List.iteri (fun i w ->
    Bytes.set b (4 * i) (Char.chr (w land 255));
    Bytes.set b (4 * i + 1) (Char.chr ((w lsr 8) land 255));
    Bytes.set b (4 * i + 2) (Char.chr ((w lsr 16) land 255));
    Bytes.set b (4 * i + 3) (Char.chr ((w lsr 24) land 255))) ws;
  b;;

let p521_hyb_cb_lookup_mc =
  define_word_list "p521_hyb_cb_lookup_mc"
   (term_of_bytes (p521_cbl_bytes_of_words
[
  0x6dbc27e8; (* 0x0000: stp d8, d9, [sp, #-64]! *)
  0x6d012fea; (* 0x0004: stp d10, d11, [sp, #16] *)
  0x6d0237ec; (* 0x0008: stp d12, d13, [sp, #32] *)
  0x6d033fee; (* 0x000c: stp d14, d15, [sp, #48] *)
  0xaa0003e6; (* 0x0010: mov x6, x0 *)
  0xaa0103e7; (* 0x0014: mov x7, x1 *)
  0xd2800065; (* 0x0018: mov x5, #0x3 *)
  0xd503201f; (* 0x001c: nop *)
  0xd503201f; (* 0x0020: nop *)
  0xd503201f; (* 0x0024: nop *)
  0xd503201f; (* 0x0028: nop *)
  0xd503201f; (* 0x002c: nop *)
  0xd503201f; (* 0x0030: nop *)
  0xd503201f; (* 0x0034: nop *)
  0xd503201f; (* 0x0038: nop *)
  0xd503201f; (* 0x003c: nop *)
  0x3dc000e8; (* 0x0040: ldr q8, [x7] *)
  0x3dc010e5; (* 0x0044: ldr q5, [x7, #64] *)
  0x4f01e404; (* 0x0048: movi v4.16b, #0x20 *)
  0x6e248509; (* 0x004c: sub v9.16b, v8.16b, v4.16b *)
  0x6e24852a; (* 0x0050: sub v10.16b, v9.16b, v4.16b *)
  0x6e24854b; (* 0x0054: sub v11.16b, v10.16b, v4.16b *)
  0x4f07e706; (* 0x0058: movi v6.16b, #0xf8 *)
  0x4f00e7e7; (* 0x005c: movi v7.16b, #0x1f *)
  0x4e251cc6; (* 0x0060: and v6.16b, v6.16b, v5.16b *)
  0x4e251ce7; (* 0x0064: and v7.16b, v7.16b, v5.16b *)
  0xaa0603e3; (* 0x0068: mov x3, x6 *)
  0xd2800084; (* 0x006c: mov x4, #0x4 *)
  0xd503201f; (* 0x0070: nop *)
  0xd503201f; (* 0x0074: nop *)
  0xd503201f; (* 0x0078: nop *)
  0xd503201f; (* 0x007c: nop *)
  0xad400440; (* 0x0080: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x0084: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0088: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x008c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x0090: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x0094: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0098: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x009c: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x00a0: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x00a4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x00a8: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x00ac: ldp q0, q1, [x2, #128] *)
  0x4e082011; (* 0x00b0: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x00b4: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x00b8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x00bc: orr v17.16b, v17.16b, v4.16b *)
  0xad460440; (* 0x00c0: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x00c4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x00c8: orr v17.16b, v17.16b, v4.16b *)
  0xad470c42; (* 0x00cc: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x00d0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x00d4: orr v17.16b, v17.16b, v4.16b *)
  0xad480440; (* 0x00d8: ldp q0, q1, [x2, #256] *)
  0x4e082012; (* 0x00dc: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x00e0: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x00e4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x00e8: orr v18.16b, v18.16b, v4.16b *)
  0xad4a0440; (* 0x00ec: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x00f0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x00f4: orr v18.16b, v18.16b, v4.16b *)
  0xad4b0c42; (* 0x00f8: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x00fc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x0100: orr v18.16b, v18.16b, v4.16b *)
  0xad4c0440; (* 0x0104: ldp q0, q1, [x2, #384] *)
  0x4e082013; (* 0x0108: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x010c: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0110: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x0114: orr v19.16b, v19.16b, v4.16b *)
  0xad4e0440; (* 0x0118: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x011c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x0120: orr v19.16b, v19.16b, v4.16b *)
  0xad4f0c42; (* 0x0124: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x0128: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x012c: orr v19.16b, v19.16b, v4.16b *)
  0xad500440; (* 0x0130: ldp q0, q1, [x2, #512] *)
  0x4e082014; (* 0x0134: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x0138: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x013c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x0140: orr v20.16b, v20.16b, v4.16b *)
  0xad520440; (* 0x0144: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x0148: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x014c: orr v20.16b, v20.16b, v4.16b *)
  0xad530c42; (* 0x0150: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x0154: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x0158: orr v20.16b, v20.16b, v4.16b *)
  0xad540440; (* 0x015c: ldp q0, q1, [x2, #640] *)
  0x4e082015; (* 0x0160: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x0164: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x0168: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x016c: orr v21.16b, v21.16b, v4.16b *)
  0xad560440; (* 0x0170: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0174: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x0178: orr v21.16b, v21.16b, v4.16b *)
  0xad570c42; (* 0x017c: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x0180: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x0184: orr v21.16b, v21.16b, v4.16b *)
  0xad580440; (* 0x0188: ldp q0, q1, [x2, #768] *)
  0x4e082016; (* 0x018c: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x0190: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x0194: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x0198: orr v22.16b, v22.16b, v4.16b *)
  0xad5a0440; (* 0x019c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x01a0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x01a4: orr v22.16b, v22.16b, v4.16b *)
  0xad5b0c42; (* 0x01a8: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x01ac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x01b0: orr v22.16b, v22.16b, v4.16b *)
  0xad5c0440; (* 0x01b4: ldp q0, q1, [x2, #896] *)
  0x4e082017; (* 0x01b8: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x01bc: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x01c0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x01c4: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x01c8: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x01cc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x01d0: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x01d4: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x01d8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x01dc: orr v23.16b, v23.16b, v4.16b *)
  0x91100042; (* 0x01e0: add x2, x2, #0x400 *)
  0xad400440; (* 0x01e4: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x01e8: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x01ec: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x01f0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x01f4: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x01f8: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x01fc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x0200: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x0204: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x0208: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x020c: orr v24.16b, v24.16b, v4.16b *)
  0xad440440; (* 0x0210: ldp q0, q1, [x2, #128] *)
  0x4e082019; (* 0x0214: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x0218: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x021c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x0220: orr v25.16b, v25.16b, v4.16b *)
  0xad460440; (* 0x0224: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x0228: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x022c: orr v25.16b, v25.16b, v4.16b *)
  0xad470c42; (* 0x0230: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x0234: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x0238: orr v25.16b, v25.16b, v4.16b *)
  0xad480440; (* 0x023c: ldp q0, q1, [x2, #256] *)
  0x4e08201a; (* 0x0240: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x0244: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x0248: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x024c: orr v26.16b, v26.16b, v4.16b *)
  0xad4a0440; (* 0x0250: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0254: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x0258: orr v26.16b, v26.16b, v4.16b *)
  0xad4b0c42; (* 0x025c: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0260: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x0264: orr v26.16b, v26.16b, v4.16b *)
  0xad4c0440; (* 0x0268: ldp q0, q1, [x2, #384] *)
  0x4e08201b; (* 0x026c: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0270: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0274: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x0278: orr v27.16b, v27.16b, v4.16b *)
  0xad4e0440; (* 0x027c: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x0280: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x0284: orr v27.16b, v27.16b, v4.16b *)
  0xad4f0c42; (* 0x0288: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x028c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x0290: orr v27.16b, v27.16b, v4.16b *)
  0xad500440; (* 0x0294: ldp q0, q1, [x2, #512] *)
  0x4e08201c; (* 0x0298: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x029c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x02a0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x02a4: orr v28.16b, v28.16b, v4.16b *)
  0xad520440; (* 0x02a8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x02ac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x02b0: orr v28.16b, v28.16b, v4.16b *)
  0xad530c42; (* 0x02b4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x02b8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x02bc: orr v28.16b, v28.16b, v4.16b *)
  0xad540440; (* 0x02c0: ldp q0, q1, [x2, #640] *)
  0x4e08201d; (* 0x02c4: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x02c8: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x02cc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x02d0: orr v29.16b, v29.16b, v4.16b *)
  0xad560440; (* 0x02d4: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x02d8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x02dc: orr v29.16b, v29.16b, v4.16b *)
  0xad570c42; (* 0x02e0: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x02e4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x02e8: orr v29.16b, v29.16b, v4.16b *)
  0xad580440; (* 0x02ec: ldp q0, q1, [x2, #768] *)
  0x4e08201e; (* 0x02f0: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x02f4: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x02f8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x02fc: orr v30.16b, v30.16b, v4.16b *)
  0xad5a0440; (* 0x0300: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x0304: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x0308: orr v30.16b, v30.16b, v4.16b *)
  0xad5b0c42; (* 0x030c: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x0310: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x0314: orr v30.16b, v30.16b, v4.16b *)
  0xad5c0440; (* 0x0318: ldp q0, q1, [x2, #896] *)
  0x4e08201f; (* 0x031c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x0320: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x0324: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x0328: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x032c: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x0330: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x0334: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x0338: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x033c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x0340: orr v31.16b, v31.16b, v4.16b *)
  0x91100042; (* 0x0344: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x0348: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x034c: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x0350: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x0354: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x0358: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x035c: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x0360: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x0364: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x0368: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x036c: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x0370: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x0374: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x0378: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x037c: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x0380: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x0384: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x0388: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x038c: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x0390: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x0394: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x0398: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x039c: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x03a0: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x03a4: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x03a8: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x03ac: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x03b0: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x03b4: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x03b8: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x03bc: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x03c0: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x03c4: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x03c8: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x03cc: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x03d0: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x03d4: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x03d8: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x03dc: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x03e0: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x03e4: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x03e8: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x03ec: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x03f0: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x03f4: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x03f8: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x03fc: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x0400: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x0404: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x0408: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x040c: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x0410: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x0414: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x0418: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x041c: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x0420: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x0424: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x0428: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x042c: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x0430: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x0434: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x0438: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x043c: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x0440: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x0444: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x0448: str q27, [x3] *)
  0x3d80a07e; (* 0x044c: str q30, [x3, #640] *)
  0x3d81407d; (* 0x0450: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x0454: str q22, [x3, #1920] *)
  0x3d828064; (* 0x0458: str q4, [x3, #2560] *)
  0x3d832070; (* 0x045c: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x0460: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x0464: str q28, [x3, #4480] *)
  0x3d850074; (* 0x0468: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x046c: str q26, [x3, #5760] *)
  0x3d864078; (* 0x0470: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x0474: str q25, [x3, #7040] *)
  0x3d878071; (* 0x0478: str q17, [x3, #7680] *)
  0x3d882073; (* 0x047c: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x0480: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x0484: str q31, [x3, #9600] *)
  0x91004063; (* 0x0488: add x3, x3, #0x10 *)
  0xf1000484; (* 0x048c: subs x4, x4, #0x1 *)
  0x54ffdf81; (* 0x0490: b.ne 0x0080 <Lp521_jscalarmulbase_alt_cb_c4l_a_x> *)
  0xad400440; (* 0x0494: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x0498: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x049c: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x04a0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x04a4: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x04a8: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x04ac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x04b0: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x04b4: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x04b8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x04bc: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x04c0: ldp q0, q1, [x2, #128] *)
  0x4e082011; (* 0x04c4: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x04c8: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x04cc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x04d0: orr v17.16b, v17.16b, v4.16b *)
  0xad460440; (* 0x04d4: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x04d8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x04dc: orr v17.16b, v17.16b, v4.16b *)
  0xad470c42; (* 0x04e0: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x04e4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x04e8: orr v17.16b, v17.16b, v4.16b *)
  0xad480440; (* 0x04ec: ldp q0, q1, [x2, #256] *)
  0x4e082012; (* 0x04f0: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x04f4: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x04f8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x04fc: orr v18.16b, v18.16b, v4.16b *)
  0xad4a0440; (* 0x0500: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0504: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x0508: orr v18.16b, v18.16b, v4.16b *)
  0xad4b0c42; (* 0x050c: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0510: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x0514: orr v18.16b, v18.16b, v4.16b *)
  0xad4c0440; (* 0x0518: ldp q0, q1, [x2, #384] *)
  0x4e082013; (* 0x051c: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0520: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0524: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x0528: orr v19.16b, v19.16b, v4.16b *)
  0xad4e0440; (* 0x052c: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x0530: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x0534: orr v19.16b, v19.16b, v4.16b *)
  0xad4f0c42; (* 0x0538: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x053c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x0540: orr v19.16b, v19.16b, v4.16b *)
  0xad500440; (* 0x0544: ldp q0, q1, [x2, #512] *)
  0x4e082014; (* 0x0548: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x054c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x0550: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x0554: orr v20.16b, v20.16b, v4.16b *)
  0xad520440; (* 0x0558: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x055c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x0560: orr v20.16b, v20.16b, v4.16b *)
  0xad530c42; (* 0x0564: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x0568: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x056c: orr v20.16b, v20.16b, v4.16b *)
  0xad540440; (* 0x0570: ldp q0, q1, [x2, #640] *)
  0x4e082015; (* 0x0574: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x0578: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x057c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x0580: orr v21.16b, v21.16b, v4.16b *)
  0xad560440; (* 0x0584: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0588: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x058c: orr v21.16b, v21.16b, v4.16b *)
  0xad570c42; (* 0x0590: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x0594: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x0598: orr v21.16b, v21.16b, v4.16b *)
  0xad580440; (* 0x059c: ldp q0, q1, [x2, #768] *)
  0x4e082016; (* 0x05a0: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x05a4: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x05a8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x05ac: orr v22.16b, v22.16b, v4.16b *)
  0xad5a0440; (* 0x05b0: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x05b4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x05b8: orr v22.16b, v22.16b, v4.16b *)
  0xad5b0c42; (* 0x05bc: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x05c0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x05c4: orr v22.16b, v22.16b, v4.16b *)
  0xad5c0440; (* 0x05c8: ldp q0, q1, [x2, #896] *)
  0x4e082017; (* 0x05cc: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x05d0: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x05d4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x05d8: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x05dc: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x05e0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x05e4: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x05e8: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x05ec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x05f0: orr v23.16b, v23.16b, v4.16b *)
  0x91100042; (* 0x05f4: add x2, x2, #0x400 *)
  0xad400440; (* 0x05f8: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x05fc: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0600: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x0604: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x0608: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x060c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0610: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x0614: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x0618: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x061c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x0620: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x0624: eor v24.16b, v24.16b, v6.16b *)
  0xad440440; (* 0x0628: ldp q0, q1, [x2, #128] *)
  0x4e082019; (* 0x062c: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x0630: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x0634: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x0638: orr v25.16b, v25.16b, v4.16b *)
  0xad460440; (* 0x063c: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x0640: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x0644: orr v25.16b, v25.16b, v4.16b *)
  0xad470c42; (* 0x0648: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x064c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x0650: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x0654: eor v25.16b, v25.16b, v5.16b *)
  0xad480440; (* 0x0658: ldp q0, q1, [x2, #256] *)
  0x4e08201a; (* 0x065c: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x0660: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x0664: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x0668: orr v26.16b, v26.16b, v4.16b *)
  0xad4a0440; (* 0x066c: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0670: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x0674: orr v26.16b, v26.16b, v4.16b *)
  0xad4b0c42; (* 0x0678: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x067c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x0680: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x0684: eor v26.16b, v26.16b, v5.16b *)
  0xad4c0440; (* 0x0688: ldp q0, q1, [x2, #384] *)
  0x4e08201b; (* 0x068c: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0690: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0694: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x0698: orr v27.16b, v27.16b, v4.16b *)
  0xad4e0440; (* 0x069c: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x06a0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x06a4: orr v27.16b, v27.16b, v4.16b *)
  0xad4f0c42; (* 0x06a8: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x06ac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x06b0: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x06b4: eor v27.16b, v27.16b, v5.16b *)
  0xad500440; (* 0x06b8: ldp q0, q1, [x2, #512] *)
  0x4e08201c; (* 0x06bc: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x06c0: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x06c4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x06c8: orr v28.16b, v28.16b, v4.16b *)
  0xad520440; (* 0x06cc: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x06d0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x06d4: orr v28.16b, v28.16b, v4.16b *)
  0xad530c42; (* 0x06d8: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x06dc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x06e0: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x06e4: eor v28.16b, v28.16b, v5.16b *)
  0xad540440; (* 0x06e8: ldp q0, q1, [x2, #640] *)
  0x4e08201d; (* 0x06ec: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x06f0: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x06f4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x06f8: orr v29.16b, v29.16b, v4.16b *)
  0xad560440; (* 0x06fc: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0700: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x0704: orr v29.16b, v29.16b, v4.16b *)
  0xad570c42; (* 0x0708: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x070c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x0710: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x0714: eor v29.16b, v29.16b, v5.16b *)
  0xad580440; (* 0x0718: ldp q0, q1, [x2, #768] *)
  0x4e08201e; (* 0x071c: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x0720: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x0724: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x0728: orr v30.16b, v30.16b, v4.16b *)
  0xad5a0440; (* 0x072c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x0730: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x0734: orr v30.16b, v30.16b, v4.16b *)
  0xad5b0c42; (* 0x0738: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x073c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x0740: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x0744: eor v30.16b, v30.16b, v5.16b *)
  0xad5c0440; (* 0x0748: ldp q0, q1, [x2, #896] *)
  0x4e08201f; (* 0x074c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x0750: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x0754: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x0758: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x075c: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x0760: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x0764: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x0768: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x076c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x0770: orr v31.16b, v31.16b, v4.16b *)
  0x6e271fff; (* 0x0774: eor v31.16b, v31.16b, v7.16b *)
  0x91100042; (* 0x0778: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x077c: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x0780: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x0784: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x0788: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x078c: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x0790: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x0794: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x0798: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x079c: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x07a0: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x07a4: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x07a8: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x07ac: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x07b0: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x07b4: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x07b8: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x07bc: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x07c0: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x07c4: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x07c8: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x07cc: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x07d0: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x07d4: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x07d8: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x07dc: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x07e0: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x07e4: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x07e8: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x07ec: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x07f0: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x07f4: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x07f8: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x07fc: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x0800: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x0804: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x0808: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x080c: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x0810: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x0814: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x0818: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x081c: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x0820: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x0824: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x0828: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x082c: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x0830: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x0834: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x0838: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x083c: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x0840: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x0844: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x0848: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x084c: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x0850: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x0854: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x0858: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x085c: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x0860: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x0864: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x0868: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x086c: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x0870: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x0874: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x0878: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d8010db; (* 0x087c: str q27, [x6, #64] *)
  0x5e180777; (* 0x0880: mov d23, v27.d[1] *)
  0xfd0048d7; (* 0x0884: str d23, [x6, #144] *)
  0x3d80b0de; (* 0x0888: str q30, [x6, #704] *)
  0x5e1807d7; (* 0x088c: mov d23, v30.d[1] *)
  0xfd0188d7; (* 0x0890: str d23, [x6, #784] *)
  0x3d8150dd; (* 0x0894: str q29, [x6, #1344] *)
  0x5e1807b7; (* 0x0898: mov d23, v29.d[1] *)
  0xfd02c8d7; (* 0x089c: str d23, [x6, #1424] *)
  0x3d81f0d6; (* 0x08a0: str q22, [x6, #1984] *)
  0x5e1806d7; (* 0x08a4: mov d23, v22.d[1] *)
  0xfd0408d7; (* 0x08a8: str d23, [x6, #2064] *)
  0x3d8290c4; (* 0x08ac: str q4, [x6, #2624] *)
  0x5e180497; (* 0x08b0: mov d23, v4.d[1] *)
  0xfd0548d7; (* 0x08b4: str d23, [x6, #2704] *)
  0x3d8330d0; (* 0x08b8: str q16, [x6, #3264] *)
  0x5e180617; (* 0x08bc: mov d23, v16.d[1] *)
  0xfd0688d7; (* 0x08c0: str d23, [x6, #3344] *)
  0x3d83d0d2; (* 0x08c4: str q18, [x6, #3904] *)
  0x5e180657; (* 0x08c8: mov d23, v18.d[1] *)
  0xfd07c8d7; (* 0x08cc: str d23, [x6, #3984] *)
  0x3d8470dc; (* 0x08d0: str q28, [x6, #4544] *)
  0x5e180797; (* 0x08d4: mov d23, v28.d[1] *)
  0xfd0908d7; (* 0x08d8: str d23, [x6, #4624] *)
  0x3d8510d4; (* 0x08dc: str q20, [x6, #5184] *)
  0x5e180697; (* 0x08e0: mov d23, v20.d[1] *)
  0xfd0a48d7; (* 0x08e4: str d23, [x6, #5264] *)
  0x3d85b0da; (* 0x08e8: str q26, [x6, #5824] *)
  0x5e180757; (* 0x08ec: mov d23, v26.d[1] *)
  0xfd0b88d7; (* 0x08f0: str d23, [x6, #5904] *)
  0x3d8650d8; (* 0x08f4: str q24, [x6, #6464] *)
  0x5e180717; (* 0x08f8: mov d23, v24.d[1] *)
  0xfd0cc8d7; (* 0x08fc: str d23, [x6, #6544] *)
  0x3d86f0d9; (* 0x0900: str q25, [x6, #7104] *)
  0x5e180737; (* 0x0904: mov d23, v25.d[1] *)
  0xfd0e08d7; (* 0x0908: str d23, [x6, #7184] *)
  0x3d8790d1; (* 0x090c: str q17, [x6, #7744] *)
  0x5e180637; (* 0x0910: mov d23, v17.d[1] *)
  0xfd0f48d7; (* 0x0914: str d23, [x6, #7824] *)
  0x3d8830d3; (* 0x0918: str q19, [x6, #8384] *)
  0x5e180677; (* 0x091c: mov d23, v19.d[1] *)
  0xfd1088d7; (* 0x0920: str d23, [x6, #8464] *)
  0x3d88d0d5; (* 0x0924: str q21, [x6, #9024] *)
  0x5e1806b7; (* 0x0928: mov d23, v21.d[1] *)
  0xfd11c8d7; (* 0x092c: str d23, [x6, #9104] *)
  0x3d8970df; (* 0x0930: str q31, [x6, #9664] *)
  0x5e1807f7; (* 0x0934: mov d23, v31.d[1] *)
  0xfd1308d7; (* 0x0938: str d23, [x6, #9744] *)
  0x910140c3; (* 0x093c: add x3, x6, #0x50 *)
  0xd2800064; (* 0x0940: mov x4, #0x3 *)
  0xd503201f; (* 0x0944: nop *)
  0xd503201f; (* 0x0948: nop *)
  0xd503201f; (* 0x094c: nop *)
  0xd503201f; (* 0x0950: nop *)
  0xd503201f; (* 0x0954: nop *)
  0xd503201f; (* 0x0958: nop *)
  0xd503201f; (* 0x095c: nop *)
  0xd503201f; (* 0x0960: nop *)
  0xd503201f; (* 0x0964: nop *)
  0xd503201f; (* 0x0968: nop *)
  0xd503201f; (* 0x096c: nop *)
  0xd503201f; (* 0x0970: nop *)
  0xd503201f; (* 0x0974: nop *)
  0xd503201f; (* 0x0978: nop *)
  0xd503201f; (* 0x097c: nop *)
  0xad400440; (* 0x0980: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x0984: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0988: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x098c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x0990: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x0994: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0998: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x099c: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x09a0: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x09a4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x09a8: orr v16.16b, v16.16b, v4.16b *)
  0x6e261e10; (* 0x09ac: eor v16.16b, v16.16b, v6.16b *)
  0xad440440; (* 0x09b0: ldp q0, q1, [x2, #128] *)
  0x4e082011; (* 0x09b4: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x09b8: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x09bc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x09c0: orr v17.16b, v17.16b, v4.16b *)
  0xad460440; (* 0x09c4: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x09c8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x09cc: orr v17.16b, v17.16b, v4.16b *)
  0xad470c42; (* 0x09d0: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x09d4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x09d8: orr v17.16b, v17.16b, v4.16b *)
  0x6e251e31; (* 0x09dc: eor v17.16b, v17.16b, v5.16b *)
  0xad480440; (* 0x09e0: ldp q0, q1, [x2, #256] *)
  0x4e082012; (* 0x09e4: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x09e8: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x09ec: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x09f0: orr v18.16b, v18.16b, v4.16b *)
  0xad4a0440; (* 0x09f4: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x09f8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x09fc: orr v18.16b, v18.16b, v4.16b *)
  0xad4b0c42; (* 0x0a00: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0a04: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x0a08: orr v18.16b, v18.16b, v4.16b *)
  0x6e251e52; (* 0x0a0c: eor v18.16b, v18.16b, v5.16b *)
  0xad4c0440; (* 0x0a10: ldp q0, q1, [x2, #384] *)
  0x4e082013; (* 0x0a14: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0a18: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0a1c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x0a20: orr v19.16b, v19.16b, v4.16b *)
  0xad4e0440; (* 0x0a24: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x0a28: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x0a2c: orr v19.16b, v19.16b, v4.16b *)
  0xad4f0c42; (* 0x0a30: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x0a34: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x0a38: orr v19.16b, v19.16b, v4.16b *)
  0x6e251e73; (* 0x0a3c: eor v19.16b, v19.16b, v5.16b *)
  0xad500440; (* 0x0a40: ldp q0, q1, [x2, #512] *)
  0x4e082014; (* 0x0a44: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x0a48: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x0a4c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x0a50: orr v20.16b, v20.16b, v4.16b *)
  0xad520440; (* 0x0a54: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x0a58: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x0a5c: orr v20.16b, v20.16b, v4.16b *)
  0xad530c42; (* 0x0a60: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x0a64: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x0a68: orr v20.16b, v20.16b, v4.16b *)
  0x6e251e94; (* 0x0a6c: eor v20.16b, v20.16b, v5.16b *)
  0xad540440; (* 0x0a70: ldp q0, q1, [x2, #640] *)
  0x4e082015; (* 0x0a74: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x0a78: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x0a7c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x0a80: orr v21.16b, v21.16b, v4.16b *)
  0xad560440; (* 0x0a84: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0a88: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x0a8c: orr v21.16b, v21.16b, v4.16b *)
  0xad570c42; (* 0x0a90: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x0a94: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x0a98: orr v21.16b, v21.16b, v4.16b *)
  0x6e251eb5; (* 0x0a9c: eor v21.16b, v21.16b, v5.16b *)
  0xad580440; (* 0x0aa0: ldp q0, q1, [x2, #768] *)
  0x4e082016; (* 0x0aa4: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x0aa8: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x0aac: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x0ab0: orr v22.16b, v22.16b, v4.16b *)
  0xad5a0440; (* 0x0ab4: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x0ab8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x0abc: orr v22.16b, v22.16b, v4.16b *)
  0xad5b0c42; (* 0x0ac0: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x0ac4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x0ac8: orr v22.16b, v22.16b, v4.16b *)
  0x6e251ed6; (* 0x0acc: eor v22.16b, v22.16b, v5.16b *)
  0xad5c0440; (* 0x0ad0: ldp q0, q1, [x2, #896] *)
  0x4e082017; (* 0x0ad4: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x0ad8: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x0adc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x0ae0: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x0ae4: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x0ae8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x0aec: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x0af0: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x0af4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x0af8: orr v23.16b, v23.16b, v4.16b *)
  0x6e271ef7; (* 0x0afc: eor v23.16b, v23.16b, v7.16b *)
  0x91100042; (* 0x0b00: add x2, x2, #0x400 *)
  0xad400440; (* 0x0b04: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x0b08: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0b0c: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x0b10: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x0b14: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x0b18: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0b1c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x0b20: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x0b24: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x0b28: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x0b2c: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x0b30: eor v24.16b, v24.16b, v6.16b *)
  0xad440440; (* 0x0b34: ldp q0, q1, [x2, #128] *)
  0x4e082019; (* 0x0b38: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x0b3c: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x0b40: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x0b44: orr v25.16b, v25.16b, v4.16b *)
  0xad460440; (* 0x0b48: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x0b4c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x0b50: orr v25.16b, v25.16b, v4.16b *)
  0xad470c42; (* 0x0b54: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x0b58: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x0b5c: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x0b60: eor v25.16b, v25.16b, v5.16b *)
  0xad480440; (* 0x0b64: ldp q0, q1, [x2, #256] *)
  0x4e08201a; (* 0x0b68: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x0b6c: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x0b70: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x0b74: orr v26.16b, v26.16b, v4.16b *)
  0xad4a0440; (* 0x0b78: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0b7c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x0b80: orr v26.16b, v26.16b, v4.16b *)
  0xad4b0c42; (* 0x0b84: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0b88: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x0b8c: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x0b90: eor v26.16b, v26.16b, v5.16b *)
  0xad4c0440; (* 0x0b94: ldp q0, q1, [x2, #384] *)
  0x4e08201b; (* 0x0b98: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0b9c: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0ba0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x0ba4: orr v27.16b, v27.16b, v4.16b *)
  0xad4e0440; (* 0x0ba8: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x0bac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x0bb0: orr v27.16b, v27.16b, v4.16b *)
  0xad4f0c42; (* 0x0bb4: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x0bb8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x0bbc: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x0bc0: eor v27.16b, v27.16b, v5.16b *)
  0xad500440; (* 0x0bc4: ldp q0, q1, [x2, #512] *)
  0x4e08201c; (* 0x0bc8: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x0bcc: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x0bd0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x0bd4: orr v28.16b, v28.16b, v4.16b *)
  0xad520440; (* 0x0bd8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x0bdc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x0be0: orr v28.16b, v28.16b, v4.16b *)
  0xad530c42; (* 0x0be4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x0be8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x0bec: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x0bf0: eor v28.16b, v28.16b, v5.16b *)
  0xad540440; (* 0x0bf4: ldp q0, q1, [x2, #640] *)
  0x4e08201d; (* 0x0bf8: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x0bfc: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x0c00: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x0c04: orr v29.16b, v29.16b, v4.16b *)
  0xad560440; (* 0x0c08: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0c0c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x0c10: orr v29.16b, v29.16b, v4.16b *)
  0xad570c42; (* 0x0c14: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x0c18: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x0c1c: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x0c20: eor v29.16b, v29.16b, v5.16b *)
  0xad580440; (* 0x0c24: ldp q0, q1, [x2, #768] *)
  0x4e08201e; (* 0x0c28: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x0c2c: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x0c30: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x0c34: orr v30.16b, v30.16b, v4.16b *)
  0xad5a0440; (* 0x0c38: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x0c3c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x0c40: orr v30.16b, v30.16b, v4.16b *)
  0xad5b0c42; (* 0x0c44: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x0c48: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x0c4c: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x0c50: eor v30.16b, v30.16b, v5.16b *)
  0xad5c0440; (* 0x0c54: ldp q0, q1, [x2, #896] *)
  0x4e08201f; (* 0x0c58: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x0c5c: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x0c60: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x0c64: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x0c68: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x0c6c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x0c70: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x0c74: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x0c78: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x0c7c: orr v31.16b, v31.16b, v4.16b *)
  0x6e271fff; (* 0x0c80: eor v31.16b, v31.16b, v7.16b *)
  0x91100042; (* 0x0c84: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x0c88: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x0c8c: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x0c90: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x0c94: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x0c98: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x0c9c: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x0ca0: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x0ca4: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x0ca8: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x0cac: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x0cb0: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x0cb4: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x0cb8: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x0cbc: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x0cc0: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x0cc4: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x0cc8: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x0ccc: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x0cd0: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x0cd4: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x0cd8: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x0cdc: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x0ce0: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x0ce4: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x0ce8: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x0cec: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x0cf0: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x0cf4: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x0cf8: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x0cfc: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x0d00: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x0d04: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x0d08: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x0d0c: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x0d10: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x0d14: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x0d18: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x0d1c: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x0d20: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x0d24: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x0d28: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x0d2c: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x0d30: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x0d34: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x0d38: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x0d3c: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x0d40: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x0d44: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x0d48: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x0d4c: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x0d50: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x0d54: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x0d58: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x0d5c: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x0d60: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x0d64: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x0d68: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x0d6c: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x0d70: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x0d74: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x0d78: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x0d7c: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x0d80: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x0d84: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x0d88: str q27, [x3] *)
  0x3d80a07e; (* 0x0d8c: str q30, [x3, #640] *)
  0x3d81407d; (* 0x0d90: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x0d94: str q22, [x3, #1920] *)
  0x3d828064; (* 0x0d98: str q4, [x3, #2560] *)
  0x3d832070; (* 0x0d9c: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x0da0: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x0da4: str q28, [x3, #4480] *)
  0x3d850074; (* 0x0da8: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x0dac: str q26, [x3, #5760] *)
  0x3d864078; (* 0x0db0: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x0db4: str q25, [x3, #7040] *)
  0x3d878071; (* 0x0db8: str q17, [x3, #7680] *)
  0x3d882073; (* 0x0dbc: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x0dc0: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x0dc4: str q31, [x3, #9600] *)
  0x91004063; (* 0x0dc8: add x3, x3, #0x10 *)
  0xf1000484; (* 0x0dcc: subs x4, x4, #0x1 *)
  0x54ffdd81; (* 0x0dd0: b.ne 0x0980 <Lp521_jscalarmulbase_alt_cb_c4l_a_y> *)
  0xad400440; (* 0x0dd4: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x0dd8: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0ddc: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x0de0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x0de4: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x0de8: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0dec: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x0df0: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x0df4: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x0df8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x0dfc: orr v16.16b, v16.16b, v4.16b *)
  0x6e261e10; (* 0x0e00: eor v16.16b, v16.16b, v6.16b *)
  0xad440440; (* 0x0e04: ldp q0, q1, [x2, #128] *)
  0x4e082011; (* 0x0e08: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x0e0c: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x0e10: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x0e14: orr v17.16b, v17.16b, v4.16b *)
  0xad460440; (* 0x0e18: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x0e1c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x0e20: orr v17.16b, v17.16b, v4.16b *)
  0xad470c42; (* 0x0e24: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x0e28: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x0e2c: orr v17.16b, v17.16b, v4.16b *)
  0x6e251e31; (* 0x0e30: eor v17.16b, v17.16b, v5.16b *)
  0xad480440; (* 0x0e34: ldp q0, q1, [x2, #256] *)
  0x4e082012; (* 0x0e38: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x0e3c: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x0e40: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x0e44: orr v18.16b, v18.16b, v4.16b *)
  0xad4a0440; (* 0x0e48: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0e4c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x0e50: orr v18.16b, v18.16b, v4.16b *)
  0xad4b0c42; (* 0x0e54: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0e58: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x0e5c: orr v18.16b, v18.16b, v4.16b *)
  0x6e251e52; (* 0x0e60: eor v18.16b, v18.16b, v5.16b *)
  0xad4c0440; (* 0x0e64: ldp q0, q1, [x2, #384] *)
  0x4e082013; (* 0x0e68: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0e6c: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0e70: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x0e74: orr v19.16b, v19.16b, v4.16b *)
  0xad4e0440; (* 0x0e78: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x0e7c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x0e80: orr v19.16b, v19.16b, v4.16b *)
  0xad4f0c42; (* 0x0e84: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x0e88: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x0e8c: orr v19.16b, v19.16b, v4.16b *)
  0x6e251e73; (* 0x0e90: eor v19.16b, v19.16b, v5.16b *)
  0xad500440; (* 0x0e94: ldp q0, q1, [x2, #512] *)
  0x4e082014; (* 0x0e98: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x0e9c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x0ea0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x0ea4: orr v20.16b, v20.16b, v4.16b *)
  0xad520440; (* 0x0ea8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x0eac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x0eb0: orr v20.16b, v20.16b, v4.16b *)
  0xad530c42; (* 0x0eb4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x0eb8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x0ebc: orr v20.16b, v20.16b, v4.16b *)
  0x6e251e94; (* 0x0ec0: eor v20.16b, v20.16b, v5.16b *)
  0xad540440; (* 0x0ec4: ldp q0, q1, [x2, #640] *)
  0x4e082015; (* 0x0ec8: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x0ecc: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x0ed0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x0ed4: orr v21.16b, v21.16b, v4.16b *)
  0xad560440; (* 0x0ed8: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x0edc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x0ee0: orr v21.16b, v21.16b, v4.16b *)
  0xad570c42; (* 0x0ee4: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x0ee8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x0eec: orr v21.16b, v21.16b, v4.16b *)
  0x6e251eb5; (* 0x0ef0: eor v21.16b, v21.16b, v5.16b *)
  0xad580440; (* 0x0ef4: ldp q0, q1, [x2, #768] *)
  0x4e082016; (* 0x0ef8: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x0efc: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x0f00: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x0f04: orr v22.16b, v22.16b, v4.16b *)
  0xad5a0440; (* 0x0f08: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x0f0c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x0f10: orr v22.16b, v22.16b, v4.16b *)
  0xad5b0c42; (* 0x0f14: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x0f18: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x0f1c: orr v22.16b, v22.16b, v4.16b *)
  0x6e251ed6; (* 0x0f20: eor v22.16b, v22.16b, v5.16b *)
  0xad5c0440; (* 0x0f24: ldp q0, q1, [x2, #896] *)
  0x4e082017; (* 0x0f28: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x0f2c: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x0f30: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x0f34: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x0f38: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x0f3c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x0f40: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x0f44: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x0f48: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x0f4c: orr v23.16b, v23.16b, v4.16b *)
  0x6e271ef7; (* 0x0f50: eor v23.16b, v23.16b, v7.16b *)
  0x91100042; (* 0x0f54: add x2, x2, #0x400 *)
  0xad400440; (* 0x0f58: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x0f5c: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x0f60: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x0f64: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x0f68: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x0f6c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x0f70: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x0f74: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x0f78: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x0f7c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x0f80: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x0f84: eor v24.16b, v24.16b, v6.16b *)
  0xad440440; (* 0x0f88: ldp q0, q1, [x2, #128] *)
  0x4e082019; (* 0x0f8c: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad450c42; (* 0x0f90: ldp q2, q3, [x2, #160] *)
  0x4e092044; (* 0x0f94: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x0f98: orr v25.16b, v25.16b, v4.16b *)
  0xad460440; (* 0x0f9c: ldp q0, q1, [x2, #192] *)
  0x4e0a2004; (* 0x0fa0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x0fa4: orr v25.16b, v25.16b, v4.16b *)
  0xad470c42; (* 0x0fa8: ldp q2, q3, [x2, #224] *)
  0x4e0b2044; (* 0x0fac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x0fb0: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x0fb4: eor v25.16b, v25.16b, v5.16b *)
  0xad480440; (* 0x0fb8: ldp q0, q1, [x2, #256] *)
  0x4e08201a; (* 0x0fbc: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x0fc0: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x0fc4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x0fc8: orr v26.16b, v26.16b, v4.16b *)
  0xad4a0440; (* 0x0fcc: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x0fd0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x0fd4: orr v26.16b, v26.16b, v4.16b *)
  0xad4b0c42; (* 0x0fd8: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x0fdc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x0fe0: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x0fe4: eor v26.16b, v26.16b, v5.16b *)
  0xad4c0440; (* 0x0fe8: ldp q0, q1, [x2, #384] *)
  0x4e08201b; (* 0x0fec: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad4d0c42; (* 0x0ff0: ldp q2, q3, [x2, #416] *)
  0x4e092044; (* 0x0ff4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x0ff8: orr v27.16b, v27.16b, v4.16b *)
  0xad4e0440; (* 0x0ffc: ldp q0, q1, [x2, #448] *)
  0x4e0a2004; (* 0x1000: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x1004: orr v27.16b, v27.16b, v4.16b *)
  0xad4f0c42; (* 0x1008: ldp q2, q3, [x2, #480] *)
  0x4e0b2044; (* 0x100c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x1010: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x1014: eor v27.16b, v27.16b, v5.16b *)
  0xad500440; (* 0x1018: ldp q0, q1, [x2, #512] *)
  0x4e08201c; (* 0x101c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1020: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1024: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x1028: orr v28.16b, v28.16b, v4.16b *)
  0xad520440; (* 0x102c: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1030: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x1034: orr v28.16b, v28.16b, v4.16b *)
  0xad530c42; (* 0x1038: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x103c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x1040: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x1044: eor v28.16b, v28.16b, v5.16b *)
  0xad540440; (* 0x1048: ldp q0, q1, [x2, #640] *)
  0x4e08201d; (* 0x104c: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad550c42; (* 0x1050: ldp q2, q3, [x2, #672] *)
  0x4e092044; (* 0x1054: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x1058: orr v29.16b, v29.16b, v4.16b *)
  0xad560440; (* 0x105c: ldp q0, q1, [x2, #704] *)
  0x4e0a2004; (* 0x1060: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x1064: orr v29.16b, v29.16b, v4.16b *)
  0xad570c42; (* 0x1068: ldp q2, q3, [x2, #736] *)
  0x4e0b2044; (* 0x106c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x1070: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x1074: eor v29.16b, v29.16b, v5.16b *)
  0xad580440; (* 0x1078: ldp q0, q1, [x2, #768] *)
  0x4e08201e; (* 0x107c: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1080: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1084: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x1088: orr v30.16b, v30.16b, v4.16b *)
  0xad5a0440; (* 0x108c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1090: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x1094: orr v30.16b, v30.16b, v4.16b *)
  0xad5b0c42; (* 0x1098: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x109c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x10a0: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x10a4: eor v30.16b, v30.16b, v5.16b *)
  0xad5c0440; (* 0x10a8: ldp q0, q1, [x2, #896] *)
  0x4e08201f; (* 0x10ac: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad5d0c42; (* 0x10b0: ldp q2, q3, [x2, #928] *)
  0x4e092044; (* 0x10b4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x10b8: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x10bc: ldp q0, q1, [x2, #960] *)
  0x4e0a2004; (* 0x10c0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x10c4: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x10c8: ldp q2, q3, [x2, #992] *)
  0x4e0b2044; (* 0x10cc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x10d0: orr v31.16b, v31.16b, v4.16b *)
  0x4f00e5e4; (* 0x10d4: movi v4.16b, #0xf *)
  0x4e251c84; (* 0x10d8: and v4.16b, v4.16b, v5.16b *)
  0x6e241fff; (* 0x10dc: eor v31.16b, v31.16b, v4.16b *)
  0x91100042; (* 0x10e0: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x10e4: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x10e8: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x10ec: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x10f0: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x10f4: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x10f8: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x10fc: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x1100: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x1104: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x1108: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x110c: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x1110: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x1114: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x1118: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x111c: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x1120: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x1124: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x1128: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x112c: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x1130: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x1134: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x1138: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x113c: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x1140: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x1144: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x1148: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x114c: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x1150: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x1154: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x1158: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x115c: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x1160: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x1164: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x1168: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x116c: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x1170: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x1174: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x1178: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x117c: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x1180: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x1184: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x1188: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x118c: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x1190: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x1194: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x1198: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x119c: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x11a0: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x11a4: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x11a8: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x11ac: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x11b0: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x11b4: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x11b8: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x11bc: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x11c0: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x11c4: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x11c8: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x11cc: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x11d0: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x11d4: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x11d8: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x11dc: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x11e0: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x11e4: str q27, [x3] *)
  0x3d80a07e; (* 0x11e8: str q30, [x3, #640] *)
  0x3d81407d; (* 0x11ec: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x11f0: str q22, [x3, #1920] *)
  0x3d828064; (* 0x11f4: str q4, [x3, #2560] *)
  0x3d832070; (* 0x11f8: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x11fc: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x1200: str q28, [x3, #4480] *)
  0x3d850074; (* 0x1204: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x1208: str q26, [x3, #5760] *)
  0x3d864078; (* 0x120c: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x1210: str q25, [x3, #7040] *)
  0x3d878071; (* 0x1214: str q17, [x3, #7680] *)
  0x3d882073; (* 0x1218: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x121c: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x1220: str q31, [x3, #9600] *)
  0x910280c6; (* 0x1224: add x6, x6, #0xa0 *)
  0x910040e7; (* 0x1228: add x7, x7, #0x10 *)
  0xf10004a5; (* 0x122c: subs x5, x5, #0x1 *)
  0x54ff7081; (* 0x1230: b.ne 0x0040 <Lp521_jscalarmulbase_alt_cb_c4l_tab> *)
  0x3dc000e8; (* 0x1234: ldr q8, [x7] *)
  0x3dc010e5; (* 0x1238: ldr q5, [x7, #64] *)
  0x4f01e404; (* 0x123c: movi v4.16b, #0x20 *)
  0x6e248509; (* 0x1240: sub v9.16b, v8.16b, v4.16b *)
  0x6e24852a; (* 0x1244: sub v10.16b, v9.16b, v4.16b *)
  0x6e24854b; (* 0x1248: sub v11.16b, v10.16b, v4.16b *)
  0x6e24856c; (* 0x124c: sub v12.16b, v11.16b, v4.16b *)
  0x6e24858d; (* 0x1250: sub v13.16b, v12.16b, v4.16b *)
  0x6e2485ae; (* 0x1254: sub v14.16b, v13.16b, v4.16b *)
  0x6e2485cf; (* 0x1258: sub v15.16b, v14.16b, v4.16b *)
  0x4f07e706; (* 0x125c: movi v6.16b, #0xf8 *)
  0x4f00e7e7; (* 0x1260: movi v7.16b, #0x1f *)
  0x4e251cc6; (* 0x1264: and v6.16b, v6.16b, v5.16b *)
  0x4e251ce7; (* 0x1268: and v7.16b, v7.16b, v5.16b *)
  0xaa0603e3; (* 0x126c: mov x3, x6 *)
  0xd2800084; (* 0x1270: mov x4, #0x4 *)
  0xd503201f; (* 0x1274: nop *)
  0xd503201f; (* 0x1278: nop *)
  0xd503201f; (* 0x127c: nop *)
  0xad400440; (* 0x1280: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x1284: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x1288: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x128c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x1290: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x1294: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x1298: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x129c: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x12a0: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x12a4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x12a8: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x12ac: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x12b0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e10; (* 0x12b4: orr v16.16b, v16.16b, v4.16b *)
  0xad450c42; (* 0x12b8: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x12bc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e10; (* 0x12c0: orr v16.16b, v16.16b, v4.16b *)
  0xad460440; (* 0x12c4: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x12c8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e10; (* 0x12cc: orr v16.16b, v16.16b, v4.16b *)
  0xad470c42; (* 0x12d0: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x12d4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e10; (* 0x12d8: orr v16.16b, v16.16b, v4.16b *)
  0xad480440; (* 0x12dc: ldp q0, q1, [x2, #256] *)
  0x4e082011; (* 0x12e0: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x12e4: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x12e8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x12ec: orr v17.16b, v17.16b, v4.16b *)
  0xad4a0440; (* 0x12f0: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x12f4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x12f8: orr v17.16b, v17.16b, v4.16b *)
  0xad4b0c42; (* 0x12fc: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1300: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x1304: orr v17.16b, v17.16b, v4.16b *)
  0xad4c0440; (* 0x1308: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x130c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e31; (* 0x1310: orr v17.16b, v17.16b, v4.16b *)
  0xad4d0c42; (* 0x1314: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1318: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e31; (* 0x131c: orr v17.16b, v17.16b, v4.16b *)
  0xad4e0440; (* 0x1320: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1324: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e31; (* 0x1328: orr v17.16b, v17.16b, v4.16b *)
  0xad4f0c42; (* 0x132c: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1330: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e31; (* 0x1334: orr v17.16b, v17.16b, v4.16b *)
  0xad500440; (* 0x1338: ldp q0, q1, [x2, #512] *)
  0x4e082012; (* 0x133c: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1340: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1344: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x1348: orr v18.16b, v18.16b, v4.16b *)
  0xad520440; (* 0x134c: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1350: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x1354: orr v18.16b, v18.16b, v4.16b *)
  0xad530c42; (* 0x1358: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x135c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x1360: orr v18.16b, v18.16b, v4.16b *)
  0xad540440; (* 0x1364: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1368: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e52; (* 0x136c: orr v18.16b, v18.16b, v4.16b *)
  0xad550c42; (* 0x1370: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x1374: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e52; (* 0x1378: orr v18.16b, v18.16b, v4.16b *)
  0xad560440; (* 0x137c: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1380: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e52; (* 0x1384: orr v18.16b, v18.16b, v4.16b *)
  0xad570c42; (* 0x1388: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x138c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e52; (* 0x1390: orr v18.16b, v18.16b, v4.16b *)
  0xad580440; (* 0x1394: ldp q0, q1, [x2, #768] *)
  0x4e082013; (* 0x1398: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x139c: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x13a0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x13a4: orr v19.16b, v19.16b, v4.16b *)
  0xad5a0440; (* 0x13a8: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x13ac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x13b0: orr v19.16b, v19.16b, v4.16b *)
  0xad5b0c42; (* 0x13b4: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x13b8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x13bc: orr v19.16b, v19.16b, v4.16b *)
  0xad5c0440; (* 0x13c0: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x13c4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e73; (* 0x13c8: orr v19.16b, v19.16b, v4.16b *)
  0xad5d0c42; (* 0x13cc: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x13d0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e73; (* 0x13d4: orr v19.16b, v19.16b, v4.16b *)
  0xad5e0440; (* 0x13d8: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x13dc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e73; (* 0x13e0: orr v19.16b, v19.16b, v4.16b *)
  0xad5f0c42; (* 0x13e4: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x13e8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e73; (* 0x13ec: orr v19.16b, v19.16b, v4.16b *)
  0x91100042; (* 0x13f0: add x2, x2, #0x400 *)
  0xad400440; (* 0x13f4: ldp q0, q1, [x2] *)
  0x4e082014; (* 0x13f8: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x13fc: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x1400: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x1404: orr v20.16b, v20.16b, v4.16b *)
  0xad420440; (* 0x1408: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x140c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x1410: orr v20.16b, v20.16b, v4.16b *)
  0xad430c42; (* 0x1414: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x1418: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x141c: orr v20.16b, v20.16b, v4.16b *)
  0xad440440; (* 0x1420: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x1424: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e94; (* 0x1428: orr v20.16b, v20.16b, v4.16b *)
  0xad450c42; (* 0x142c: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x1430: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e94; (* 0x1434: orr v20.16b, v20.16b, v4.16b *)
  0xad460440; (* 0x1438: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x143c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e94; (* 0x1440: orr v20.16b, v20.16b, v4.16b *)
  0xad470c42; (* 0x1444: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x1448: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e94; (* 0x144c: orr v20.16b, v20.16b, v4.16b *)
  0xad480440; (* 0x1450: ldp q0, q1, [x2, #256] *)
  0x4e082015; (* 0x1454: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1458: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x145c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x1460: orr v21.16b, v21.16b, v4.16b *)
  0xad4a0440; (* 0x1464: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1468: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x146c: orr v21.16b, v21.16b, v4.16b *)
  0xad4b0c42; (* 0x1470: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1474: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x1478: orr v21.16b, v21.16b, v4.16b *)
  0xad4c0440; (* 0x147c: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1480: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41eb5; (* 0x1484: orr v21.16b, v21.16b, v4.16b *)
  0xad4d0c42; (* 0x1488: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x148c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41eb5; (* 0x1490: orr v21.16b, v21.16b, v4.16b *)
  0xad4e0440; (* 0x1494: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1498: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41eb5; (* 0x149c: orr v21.16b, v21.16b, v4.16b *)
  0xad4f0c42; (* 0x14a0: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x14a4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41eb5; (* 0x14a8: orr v21.16b, v21.16b, v4.16b *)
  0xad500440; (* 0x14ac: ldp q0, q1, [x2, #512] *)
  0x4e082016; (* 0x14b0: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x14b4: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x14b8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x14bc: orr v22.16b, v22.16b, v4.16b *)
  0xad520440; (* 0x14c0: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x14c4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x14c8: orr v22.16b, v22.16b, v4.16b *)
  0xad530c42; (* 0x14cc: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x14d0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x14d4: orr v22.16b, v22.16b, v4.16b *)
  0xad540440; (* 0x14d8: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x14dc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ed6; (* 0x14e0: orr v22.16b, v22.16b, v4.16b *)
  0xad550c42; (* 0x14e4: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x14e8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ed6; (* 0x14ec: orr v22.16b, v22.16b, v4.16b *)
  0xad560440; (* 0x14f0: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x14f4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ed6; (* 0x14f8: orr v22.16b, v22.16b, v4.16b *)
  0xad570c42; (* 0x14fc: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1500: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ed6; (* 0x1504: orr v22.16b, v22.16b, v4.16b *)
  0xad580440; (* 0x1508: ldp q0, q1, [x2, #768] *)
  0x4e082017; (* 0x150c: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1510: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1514: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x1518: orr v23.16b, v23.16b, v4.16b *)
  0xad5a0440; (* 0x151c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1520: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x1524: orr v23.16b, v23.16b, v4.16b *)
  0xad5b0c42; (* 0x1528: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x152c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x1530: orr v23.16b, v23.16b, v4.16b *)
  0xad5c0440; (* 0x1534: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1538: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ef7; (* 0x153c: orr v23.16b, v23.16b, v4.16b *)
  0xad5d0c42; (* 0x1540: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x1544: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ef7; (* 0x1548: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x154c: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1550: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ef7; (* 0x1554: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x1558: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x155c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ef7; (* 0x1560: orr v23.16b, v23.16b, v4.16b *)
  0x91100042; (* 0x1564: add x2, x2, #0x400 *)
  0xad400440; (* 0x1568: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x156c: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x1570: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x1574: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x1578: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x157c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x1580: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x1584: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x1588: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x158c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x1590: orr v24.16b, v24.16b, v4.16b *)
  0xad440440; (* 0x1594: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x1598: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f18; (* 0x159c: orr v24.16b, v24.16b, v4.16b *)
  0xad450c42; (* 0x15a0: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x15a4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f18; (* 0x15a8: orr v24.16b, v24.16b, v4.16b *)
  0xad460440; (* 0x15ac: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x15b0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f18; (* 0x15b4: orr v24.16b, v24.16b, v4.16b *)
  0xad470c42; (* 0x15b8: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x15bc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f18; (* 0x15c0: orr v24.16b, v24.16b, v4.16b *)
  0xad480440; (* 0x15c4: ldp q0, q1, [x2, #256] *)
  0x4e082019; (* 0x15c8: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x15cc: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x15d0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x15d4: orr v25.16b, v25.16b, v4.16b *)
  0xad4a0440; (* 0x15d8: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x15dc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x15e0: orr v25.16b, v25.16b, v4.16b *)
  0xad4b0c42; (* 0x15e4: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x15e8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x15ec: orr v25.16b, v25.16b, v4.16b *)
  0xad4c0440; (* 0x15f0: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x15f4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f39; (* 0x15f8: orr v25.16b, v25.16b, v4.16b *)
  0xad4d0c42; (* 0x15fc: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1600: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f39; (* 0x1604: orr v25.16b, v25.16b, v4.16b *)
  0xad4e0440; (* 0x1608: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x160c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f39; (* 0x1610: orr v25.16b, v25.16b, v4.16b *)
  0xad4f0c42; (* 0x1614: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1618: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f39; (* 0x161c: orr v25.16b, v25.16b, v4.16b *)
  0xad500440; (* 0x1620: ldp q0, q1, [x2, #512] *)
  0x4e08201a; (* 0x1624: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1628: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x162c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x1630: orr v26.16b, v26.16b, v4.16b *)
  0xad520440; (* 0x1634: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1638: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x163c: orr v26.16b, v26.16b, v4.16b *)
  0xad530c42; (* 0x1640: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x1644: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x1648: orr v26.16b, v26.16b, v4.16b *)
  0xad540440; (* 0x164c: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1650: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f5a; (* 0x1654: orr v26.16b, v26.16b, v4.16b *)
  0xad550c42; (* 0x1658: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x165c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f5a; (* 0x1660: orr v26.16b, v26.16b, v4.16b *)
  0xad560440; (* 0x1664: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1668: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f5a; (* 0x166c: orr v26.16b, v26.16b, v4.16b *)
  0xad570c42; (* 0x1670: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1674: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f5a; (* 0x1678: orr v26.16b, v26.16b, v4.16b *)
  0xad580440; (* 0x167c: ldp q0, q1, [x2, #768] *)
  0x4e08201b; (* 0x1680: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1684: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1688: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x168c: orr v27.16b, v27.16b, v4.16b *)
  0xad5a0440; (* 0x1690: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1694: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x1698: orr v27.16b, v27.16b, v4.16b *)
  0xad5b0c42; (* 0x169c: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x16a0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x16a4: orr v27.16b, v27.16b, v4.16b *)
  0xad5c0440; (* 0x16a8: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x16ac: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f7b; (* 0x16b0: orr v27.16b, v27.16b, v4.16b *)
  0xad5d0c42; (* 0x16b4: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x16b8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f7b; (* 0x16bc: orr v27.16b, v27.16b, v4.16b *)
  0xad5e0440; (* 0x16c0: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x16c4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f7b; (* 0x16c8: orr v27.16b, v27.16b, v4.16b *)
  0xad5f0c42; (* 0x16cc: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x16d0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f7b; (* 0x16d4: orr v27.16b, v27.16b, v4.16b *)
  0x91100042; (* 0x16d8: add x2, x2, #0x400 *)
  0xad400440; (* 0x16dc: ldp q0, q1, [x2] *)
  0x4e08201c; (* 0x16e0: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x16e4: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x16e8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x16ec: orr v28.16b, v28.16b, v4.16b *)
  0xad420440; (* 0x16f0: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x16f4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x16f8: orr v28.16b, v28.16b, v4.16b *)
  0xad430c42; (* 0x16fc: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x1700: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x1704: orr v28.16b, v28.16b, v4.16b *)
  0xad440440; (* 0x1708: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x170c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f9c; (* 0x1710: orr v28.16b, v28.16b, v4.16b *)
  0xad450c42; (* 0x1714: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x1718: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f9c; (* 0x171c: orr v28.16b, v28.16b, v4.16b *)
  0xad460440; (* 0x1720: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x1724: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f9c; (* 0x1728: orr v28.16b, v28.16b, v4.16b *)
  0xad470c42; (* 0x172c: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x1730: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f9c; (* 0x1734: orr v28.16b, v28.16b, v4.16b *)
  0xad480440; (* 0x1738: ldp q0, q1, [x2, #256] *)
  0x4e08201d; (* 0x173c: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1740: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x1744: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x1748: orr v29.16b, v29.16b, v4.16b *)
  0xad4a0440; (* 0x174c: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1750: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x1754: orr v29.16b, v29.16b, v4.16b *)
  0xad4b0c42; (* 0x1758: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x175c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x1760: orr v29.16b, v29.16b, v4.16b *)
  0xad4c0440; (* 0x1764: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1768: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fbd; (* 0x176c: orr v29.16b, v29.16b, v4.16b *)
  0xad4d0c42; (* 0x1770: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1774: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fbd; (* 0x1778: orr v29.16b, v29.16b, v4.16b *)
  0xad4e0440; (* 0x177c: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1780: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fbd; (* 0x1784: orr v29.16b, v29.16b, v4.16b *)
  0xad4f0c42; (* 0x1788: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x178c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fbd; (* 0x1790: orr v29.16b, v29.16b, v4.16b *)
  0xad500440; (* 0x1794: ldp q0, q1, [x2, #512] *)
  0x4e08201e; (* 0x1798: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x179c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x17a0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x17a4: orr v30.16b, v30.16b, v4.16b *)
  0xad520440; (* 0x17a8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x17ac: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x17b0: orr v30.16b, v30.16b, v4.16b *)
  0xad530c42; (* 0x17b4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x17b8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x17bc: orr v30.16b, v30.16b, v4.16b *)
  0xad540440; (* 0x17c0: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x17c4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fde; (* 0x17c8: orr v30.16b, v30.16b, v4.16b *)
  0xad550c42; (* 0x17cc: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x17d0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fde; (* 0x17d4: orr v30.16b, v30.16b, v4.16b *)
  0xad560440; (* 0x17d8: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x17dc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fde; (* 0x17e0: orr v30.16b, v30.16b, v4.16b *)
  0xad570c42; (* 0x17e4: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x17e8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fde; (* 0x17ec: orr v30.16b, v30.16b, v4.16b *)
  0xad580440; (* 0x17f0: ldp q0, q1, [x2, #768] *)
  0x4e08201f; (* 0x17f4: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x17f8: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x17fc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x1800: orr v31.16b, v31.16b, v4.16b *)
  0xad5a0440; (* 0x1804: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1808: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x180c: orr v31.16b, v31.16b, v4.16b *)
  0xad5b0c42; (* 0x1810: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x1814: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x1818: orr v31.16b, v31.16b, v4.16b *)
  0xad5c0440; (* 0x181c: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1820: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fff; (* 0x1824: orr v31.16b, v31.16b, v4.16b *)
  0xad5d0c42; (* 0x1828: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x182c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fff; (* 0x1830: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x1834: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1838: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fff; (* 0x183c: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x1840: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x1844: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fff; (* 0x1848: orr v31.16b, v31.16b, v4.16b *)
  0x91100042; (* 0x184c: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x1850: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x1854: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x1858: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x185c: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x1860: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x1864: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x1868: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x186c: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x1870: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x1874: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x1878: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x187c: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x1880: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x1884: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x1888: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x188c: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x1890: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x1894: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x1898: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x189c: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x18a0: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x18a4: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x18a8: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x18ac: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x18b0: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x18b4: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x18b8: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x18bc: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x18c0: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x18c4: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x18c8: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x18cc: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x18d0: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x18d4: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x18d8: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x18dc: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x18e0: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x18e4: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x18e8: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x18ec: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x18f0: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x18f4: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x18f8: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x18fc: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x1900: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x1904: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x1908: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x190c: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x1910: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x1914: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x1918: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x191c: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x1920: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x1924: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x1928: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x192c: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x1930: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x1934: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x1938: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x193c: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x1940: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x1944: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x1948: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x194c: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x1950: str q27, [x3] *)
  0x3d80a07e; (* 0x1954: str q30, [x3, #640] *)
  0x3d81407d; (* 0x1958: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x195c: str q22, [x3, #1920] *)
  0x3d828064; (* 0x1960: str q4, [x3, #2560] *)
  0x3d832070; (* 0x1964: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x1968: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x196c: str q28, [x3, #4480] *)
  0x3d850074; (* 0x1970: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x1974: str q26, [x3, #5760] *)
  0x3d864078; (* 0x1978: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x197c: str q25, [x3, #7040] *)
  0x3d878071; (* 0x1980: str q17, [x3, #7680] *)
  0x3d882073; (* 0x1984: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x1988: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x198c: str q31, [x3, #9600] *)
  0x91004063; (* 0x1990: add x3, x3, #0x10 *)
  0xf1000484; (* 0x1994: subs x4, x4, #0x1 *)
  0x54ffc741; (* 0x1998: b.ne 0x1280 <Lp521_jscalarmulbase_alt_cb_c4l_b_x> *)
  0xad400440; (* 0x199c: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x19a0: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x19a4: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x19a8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x19ac: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x19b0: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x19b4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x19b8: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x19bc: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x19c0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x19c4: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x19c8: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x19cc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e10; (* 0x19d0: orr v16.16b, v16.16b, v4.16b *)
  0xad450c42; (* 0x19d4: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x19d8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e10; (* 0x19dc: orr v16.16b, v16.16b, v4.16b *)
  0xad460440; (* 0x19e0: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x19e4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e10; (* 0x19e8: orr v16.16b, v16.16b, v4.16b *)
  0xad470c42; (* 0x19ec: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x19f0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e10; (* 0x19f4: orr v16.16b, v16.16b, v4.16b *)
  0xad480440; (* 0x19f8: ldp q0, q1, [x2, #256] *)
  0x4e082011; (* 0x19fc: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1a00: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x1a04: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x1a08: orr v17.16b, v17.16b, v4.16b *)
  0xad4a0440; (* 0x1a0c: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1a10: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x1a14: orr v17.16b, v17.16b, v4.16b *)
  0xad4b0c42; (* 0x1a18: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1a1c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x1a20: orr v17.16b, v17.16b, v4.16b *)
  0xad4c0440; (* 0x1a24: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1a28: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e31; (* 0x1a2c: orr v17.16b, v17.16b, v4.16b *)
  0xad4d0c42; (* 0x1a30: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1a34: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e31; (* 0x1a38: orr v17.16b, v17.16b, v4.16b *)
  0xad4e0440; (* 0x1a3c: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1a40: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e31; (* 0x1a44: orr v17.16b, v17.16b, v4.16b *)
  0xad4f0c42; (* 0x1a48: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1a4c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e31; (* 0x1a50: orr v17.16b, v17.16b, v4.16b *)
  0xad500440; (* 0x1a54: ldp q0, q1, [x2, #512] *)
  0x4e082012; (* 0x1a58: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1a5c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1a60: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x1a64: orr v18.16b, v18.16b, v4.16b *)
  0xad520440; (* 0x1a68: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1a6c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x1a70: orr v18.16b, v18.16b, v4.16b *)
  0xad530c42; (* 0x1a74: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x1a78: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x1a7c: orr v18.16b, v18.16b, v4.16b *)
  0xad540440; (* 0x1a80: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1a84: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e52; (* 0x1a88: orr v18.16b, v18.16b, v4.16b *)
  0xad550c42; (* 0x1a8c: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x1a90: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e52; (* 0x1a94: orr v18.16b, v18.16b, v4.16b *)
  0xad560440; (* 0x1a98: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1a9c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e52; (* 0x1aa0: orr v18.16b, v18.16b, v4.16b *)
  0xad570c42; (* 0x1aa4: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1aa8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e52; (* 0x1aac: orr v18.16b, v18.16b, v4.16b *)
  0xad580440; (* 0x1ab0: ldp q0, q1, [x2, #768] *)
  0x4e082013; (* 0x1ab4: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1ab8: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1abc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x1ac0: orr v19.16b, v19.16b, v4.16b *)
  0xad5a0440; (* 0x1ac4: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1ac8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x1acc: orr v19.16b, v19.16b, v4.16b *)
  0xad5b0c42; (* 0x1ad0: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x1ad4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x1ad8: orr v19.16b, v19.16b, v4.16b *)
  0xad5c0440; (* 0x1adc: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1ae0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e73; (* 0x1ae4: orr v19.16b, v19.16b, v4.16b *)
  0xad5d0c42; (* 0x1ae8: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x1aec: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e73; (* 0x1af0: orr v19.16b, v19.16b, v4.16b *)
  0xad5e0440; (* 0x1af4: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1af8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e73; (* 0x1afc: orr v19.16b, v19.16b, v4.16b *)
  0xad5f0c42; (* 0x1b00: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x1b04: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e73; (* 0x1b08: orr v19.16b, v19.16b, v4.16b *)
  0x91100042; (* 0x1b0c: add x2, x2, #0x400 *)
  0xad400440; (* 0x1b10: ldp q0, q1, [x2] *)
  0x4e082014; (* 0x1b14: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x1b18: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x1b1c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x1b20: orr v20.16b, v20.16b, v4.16b *)
  0xad420440; (* 0x1b24: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x1b28: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x1b2c: orr v20.16b, v20.16b, v4.16b *)
  0xad430c42; (* 0x1b30: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x1b34: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x1b38: orr v20.16b, v20.16b, v4.16b *)
  0xad440440; (* 0x1b3c: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x1b40: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e94; (* 0x1b44: orr v20.16b, v20.16b, v4.16b *)
  0xad450c42; (* 0x1b48: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x1b4c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e94; (* 0x1b50: orr v20.16b, v20.16b, v4.16b *)
  0xad460440; (* 0x1b54: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x1b58: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e94; (* 0x1b5c: orr v20.16b, v20.16b, v4.16b *)
  0xad470c42; (* 0x1b60: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x1b64: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e94; (* 0x1b68: orr v20.16b, v20.16b, v4.16b *)
  0xad480440; (* 0x1b6c: ldp q0, q1, [x2, #256] *)
  0x4e082015; (* 0x1b70: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1b74: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x1b78: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x1b7c: orr v21.16b, v21.16b, v4.16b *)
  0xad4a0440; (* 0x1b80: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1b84: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x1b88: orr v21.16b, v21.16b, v4.16b *)
  0xad4b0c42; (* 0x1b8c: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1b90: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x1b94: orr v21.16b, v21.16b, v4.16b *)
  0xad4c0440; (* 0x1b98: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1b9c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41eb5; (* 0x1ba0: orr v21.16b, v21.16b, v4.16b *)
  0xad4d0c42; (* 0x1ba4: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1ba8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41eb5; (* 0x1bac: orr v21.16b, v21.16b, v4.16b *)
  0xad4e0440; (* 0x1bb0: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1bb4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41eb5; (* 0x1bb8: orr v21.16b, v21.16b, v4.16b *)
  0xad4f0c42; (* 0x1bbc: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1bc0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41eb5; (* 0x1bc4: orr v21.16b, v21.16b, v4.16b *)
  0xad500440; (* 0x1bc8: ldp q0, q1, [x2, #512] *)
  0x4e082016; (* 0x1bcc: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1bd0: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1bd4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x1bd8: orr v22.16b, v22.16b, v4.16b *)
  0xad520440; (* 0x1bdc: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1be0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x1be4: orr v22.16b, v22.16b, v4.16b *)
  0xad530c42; (* 0x1be8: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x1bec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x1bf0: orr v22.16b, v22.16b, v4.16b *)
  0xad540440; (* 0x1bf4: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1bf8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ed6; (* 0x1bfc: orr v22.16b, v22.16b, v4.16b *)
  0xad550c42; (* 0x1c00: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x1c04: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ed6; (* 0x1c08: orr v22.16b, v22.16b, v4.16b *)
  0xad560440; (* 0x1c0c: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1c10: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ed6; (* 0x1c14: orr v22.16b, v22.16b, v4.16b *)
  0xad570c42; (* 0x1c18: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1c1c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ed6; (* 0x1c20: orr v22.16b, v22.16b, v4.16b *)
  0xad580440; (* 0x1c24: ldp q0, q1, [x2, #768] *)
  0x4e082017; (* 0x1c28: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1c2c: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1c30: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x1c34: orr v23.16b, v23.16b, v4.16b *)
  0xad5a0440; (* 0x1c38: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1c3c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x1c40: orr v23.16b, v23.16b, v4.16b *)
  0xad5b0c42; (* 0x1c44: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x1c48: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x1c4c: orr v23.16b, v23.16b, v4.16b *)
  0xad5c0440; (* 0x1c50: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1c54: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ef7; (* 0x1c58: orr v23.16b, v23.16b, v4.16b *)
  0xad5d0c42; (* 0x1c5c: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x1c60: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ef7; (* 0x1c64: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x1c68: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1c6c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ef7; (* 0x1c70: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x1c74: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x1c78: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ef7; (* 0x1c7c: orr v23.16b, v23.16b, v4.16b *)
  0x91100042; (* 0x1c80: add x2, x2, #0x400 *)
  0xad400440; (* 0x1c84: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x1c88: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x1c8c: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x1c90: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x1c94: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x1c98: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x1c9c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x1ca0: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x1ca4: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x1ca8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x1cac: orr v24.16b, v24.16b, v4.16b *)
  0xad440440; (* 0x1cb0: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x1cb4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f18; (* 0x1cb8: orr v24.16b, v24.16b, v4.16b *)
  0xad450c42; (* 0x1cbc: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x1cc0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f18; (* 0x1cc4: orr v24.16b, v24.16b, v4.16b *)
  0xad460440; (* 0x1cc8: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x1ccc: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f18; (* 0x1cd0: orr v24.16b, v24.16b, v4.16b *)
  0xad470c42; (* 0x1cd4: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x1cd8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f18; (* 0x1cdc: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x1ce0: eor v24.16b, v24.16b, v6.16b *)
  0xad480440; (* 0x1ce4: ldp q0, q1, [x2, #256] *)
  0x4e082019; (* 0x1ce8: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1cec: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x1cf0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x1cf4: orr v25.16b, v25.16b, v4.16b *)
  0xad4a0440; (* 0x1cf8: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1cfc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x1d00: orr v25.16b, v25.16b, v4.16b *)
  0xad4b0c42; (* 0x1d04: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1d08: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x1d0c: orr v25.16b, v25.16b, v4.16b *)
  0xad4c0440; (* 0x1d10: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1d14: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f39; (* 0x1d18: orr v25.16b, v25.16b, v4.16b *)
  0xad4d0c42; (* 0x1d1c: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1d20: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f39; (* 0x1d24: orr v25.16b, v25.16b, v4.16b *)
  0xad4e0440; (* 0x1d28: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1d2c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f39; (* 0x1d30: orr v25.16b, v25.16b, v4.16b *)
  0xad4f0c42; (* 0x1d34: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1d38: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f39; (* 0x1d3c: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x1d40: eor v25.16b, v25.16b, v5.16b *)
  0xad500440; (* 0x1d44: ldp q0, q1, [x2, #512] *)
  0x4e08201a; (* 0x1d48: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1d4c: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1d50: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x1d54: orr v26.16b, v26.16b, v4.16b *)
  0xad520440; (* 0x1d58: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1d5c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x1d60: orr v26.16b, v26.16b, v4.16b *)
  0xad530c42; (* 0x1d64: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x1d68: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x1d6c: orr v26.16b, v26.16b, v4.16b *)
  0xad540440; (* 0x1d70: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1d74: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f5a; (* 0x1d78: orr v26.16b, v26.16b, v4.16b *)
  0xad550c42; (* 0x1d7c: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x1d80: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f5a; (* 0x1d84: orr v26.16b, v26.16b, v4.16b *)
  0xad560440; (* 0x1d88: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1d8c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f5a; (* 0x1d90: orr v26.16b, v26.16b, v4.16b *)
  0xad570c42; (* 0x1d94: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1d98: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f5a; (* 0x1d9c: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x1da0: eor v26.16b, v26.16b, v5.16b *)
  0xad580440; (* 0x1da4: ldp q0, q1, [x2, #768] *)
  0x4e08201b; (* 0x1da8: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1dac: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1db0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x1db4: orr v27.16b, v27.16b, v4.16b *)
  0xad5a0440; (* 0x1db8: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1dbc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x1dc0: orr v27.16b, v27.16b, v4.16b *)
  0xad5b0c42; (* 0x1dc4: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x1dc8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x1dcc: orr v27.16b, v27.16b, v4.16b *)
  0xad5c0440; (* 0x1dd0: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1dd4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f7b; (* 0x1dd8: orr v27.16b, v27.16b, v4.16b *)
  0xad5d0c42; (* 0x1ddc: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x1de0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f7b; (* 0x1de4: orr v27.16b, v27.16b, v4.16b *)
  0xad5e0440; (* 0x1de8: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1dec: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f7b; (* 0x1df0: orr v27.16b, v27.16b, v4.16b *)
  0xad5f0c42; (* 0x1df4: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x1df8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f7b; (* 0x1dfc: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x1e00: eor v27.16b, v27.16b, v5.16b *)
  0x91100042; (* 0x1e04: add x2, x2, #0x400 *)
  0xad400440; (* 0x1e08: ldp q0, q1, [x2] *)
  0x4e08201c; (* 0x1e0c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x1e10: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x1e14: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x1e18: orr v28.16b, v28.16b, v4.16b *)
  0xad420440; (* 0x1e1c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x1e20: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x1e24: orr v28.16b, v28.16b, v4.16b *)
  0xad430c42; (* 0x1e28: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x1e2c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x1e30: orr v28.16b, v28.16b, v4.16b *)
  0xad440440; (* 0x1e34: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x1e38: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f9c; (* 0x1e3c: orr v28.16b, v28.16b, v4.16b *)
  0xad450c42; (* 0x1e40: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x1e44: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f9c; (* 0x1e48: orr v28.16b, v28.16b, v4.16b *)
  0xad460440; (* 0x1e4c: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x1e50: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f9c; (* 0x1e54: orr v28.16b, v28.16b, v4.16b *)
  0xad470c42; (* 0x1e58: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x1e5c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f9c; (* 0x1e60: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x1e64: eor v28.16b, v28.16b, v5.16b *)
  0xad480440; (* 0x1e68: ldp q0, q1, [x2, #256] *)
  0x4e08201d; (* 0x1e6c: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x1e70: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x1e74: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x1e78: orr v29.16b, v29.16b, v4.16b *)
  0xad4a0440; (* 0x1e7c: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x1e80: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x1e84: orr v29.16b, v29.16b, v4.16b *)
  0xad4b0c42; (* 0x1e88: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x1e8c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x1e90: orr v29.16b, v29.16b, v4.16b *)
  0xad4c0440; (* 0x1e94: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x1e98: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fbd; (* 0x1e9c: orr v29.16b, v29.16b, v4.16b *)
  0xad4d0c42; (* 0x1ea0: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x1ea4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fbd; (* 0x1ea8: orr v29.16b, v29.16b, v4.16b *)
  0xad4e0440; (* 0x1eac: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x1eb0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fbd; (* 0x1eb4: orr v29.16b, v29.16b, v4.16b *)
  0xad4f0c42; (* 0x1eb8: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x1ebc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fbd; (* 0x1ec0: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x1ec4: eor v29.16b, v29.16b, v5.16b *)
  0xad500440; (* 0x1ec8: ldp q0, q1, [x2, #512] *)
  0x4e08201e; (* 0x1ecc: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x1ed0: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x1ed4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x1ed8: orr v30.16b, v30.16b, v4.16b *)
  0xad520440; (* 0x1edc: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x1ee0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x1ee4: orr v30.16b, v30.16b, v4.16b *)
  0xad530c42; (* 0x1ee8: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x1eec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x1ef0: orr v30.16b, v30.16b, v4.16b *)
  0xad540440; (* 0x1ef4: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x1ef8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fde; (* 0x1efc: orr v30.16b, v30.16b, v4.16b *)
  0xad550c42; (* 0x1f00: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x1f04: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fde; (* 0x1f08: orr v30.16b, v30.16b, v4.16b *)
  0xad560440; (* 0x1f0c: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x1f10: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fde; (* 0x1f14: orr v30.16b, v30.16b, v4.16b *)
  0xad570c42; (* 0x1f18: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x1f1c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fde; (* 0x1f20: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x1f24: eor v30.16b, v30.16b, v5.16b *)
  0xad580440; (* 0x1f28: ldp q0, q1, [x2, #768] *)
  0x4e08201f; (* 0x1f2c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x1f30: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x1f34: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x1f38: orr v31.16b, v31.16b, v4.16b *)
  0xad5a0440; (* 0x1f3c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x1f40: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x1f44: orr v31.16b, v31.16b, v4.16b *)
  0xad5b0c42; (* 0x1f48: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x1f4c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x1f50: orr v31.16b, v31.16b, v4.16b *)
  0xad5c0440; (* 0x1f54: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x1f58: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fff; (* 0x1f5c: orr v31.16b, v31.16b, v4.16b *)
  0xad5d0c42; (* 0x1f60: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x1f64: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fff; (* 0x1f68: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x1f6c: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x1f70: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fff; (* 0x1f74: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x1f78: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x1f7c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fff; (* 0x1f80: orr v31.16b, v31.16b, v4.16b *)
  0x6e271fff; (* 0x1f84: eor v31.16b, v31.16b, v7.16b *)
  0x91100042; (* 0x1f88: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x1f8c: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x1f90: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x1f94: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x1f98: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x1f9c: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x1fa0: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x1fa4: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x1fa8: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x1fac: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x1fb0: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x1fb4: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x1fb8: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x1fbc: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x1fc0: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x1fc4: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x1fc8: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x1fcc: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x1fd0: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x1fd4: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x1fd8: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x1fdc: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x1fe0: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x1fe4: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x1fe8: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x1fec: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x1ff0: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x1ff4: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x1ff8: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x1ffc: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x2000: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x2004: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x2008: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x200c: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x2010: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x2014: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x2018: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x201c: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x2020: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x2024: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x2028: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x202c: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x2030: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x2034: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x2038: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x203c: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x2040: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x2044: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x2048: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x204c: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x2050: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x2054: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x2058: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x205c: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x2060: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x2064: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x2068: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x206c: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x2070: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x2074: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x2078: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x207c: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x2080: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x2084: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x2088: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d8010db; (* 0x208c: str q27, [x6, #64] *)
  0x5e180777; (* 0x2090: mov d23, v27.d[1] *)
  0xfd0048d7; (* 0x2094: str d23, [x6, #144] *)
  0x3d80b0de; (* 0x2098: str q30, [x6, #704] *)
  0x5e1807d7; (* 0x209c: mov d23, v30.d[1] *)
  0xfd0188d7; (* 0x20a0: str d23, [x6, #784] *)
  0x3d8150dd; (* 0x20a4: str q29, [x6, #1344] *)
  0x5e1807b7; (* 0x20a8: mov d23, v29.d[1] *)
  0xfd02c8d7; (* 0x20ac: str d23, [x6, #1424] *)
  0x3d81f0d6; (* 0x20b0: str q22, [x6, #1984] *)
  0x5e1806d7; (* 0x20b4: mov d23, v22.d[1] *)
  0xfd0408d7; (* 0x20b8: str d23, [x6, #2064] *)
  0x3d8290c4; (* 0x20bc: str q4, [x6, #2624] *)
  0x5e180497; (* 0x20c0: mov d23, v4.d[1] *)
  0xfd0548d7; (* 0x20c4: str d23, [x6, #2704] *)
  0x3d8330d0; (* 0x20c8: str q16, [x6, #3264] *)
  0x5e180617; (* 0x20cc: mov d23, v16.d[1] *)
  0xfd0688d7; (* 0x20d0: str d23, [x6, #3344] *)
  0x3d83d0d2; (* 0x20d4: str q18, [x6, #3904] *)
  0x5e180657; (* 0x20d8: mov d23, v18.d[1] *)
  0xfd07c8d7; (* 0x20dc: str d23, [x6, #3984] *)
  0x3d8470dc; (* 0x20e0: str q28, [x6, #4544] *)
  0x5e180797; (* 0x20e4: mov d23, v28.d[1] *)
  0xfd0908d7; (* 0x20e8: str d23, [x6, #4624] *)
  0x3d8510d4; (* 0x20ec: str q20, [x6, #5184] *)
  0x5e180697; (* 0x20f0: mov d23, v20.d[1] *)
  0xfd0a48d7; (* 0x20f4: str d23, [x6, #5264] *)
  0x3d85b0da; (* 0x20f8: str q26, [x6, #5824] *)
  0x5e180757; (* 0x20fc: mov d23, v26.d[1] *)
  0xfd0b88d7; (* 0x2100: str d23, [x6, #5904] *)
  0x3d8650d8; (* 0x2104: str q24, [x6, #6464] *)
  0x5e180717; (* 0x2108: mov d23, v24.d[1] *)
  0xfd0cc8d7; (* 0x210c: str d23, [x6, #6544] *)
  0x3d86f0d9; (* 0x2110: str q25, [x6, #7104] *)
  0x5e180737; (* 0x2114: mov d23, v25.d[1] *)
  0xfd0e08d7; (* 0x2118: str d23, [x6, #7184] *)
  0x3d8790d1; (* 0x211c: str q17, [x6, #7744] *)
  0x5e180637; (* 0x2120: mov d23, v17.d[1] *)
  0xfd0f48d7; (* 0x2124: str d23, [x6, #7824] *)
  0x3d8830d3; (* 0x2128: str q19, [x6, #8384] *)
  0x5e180677; (* 0x212c: mov d23, v19.d[1] *)
  0xfd1088d7; (* 0x2130: str d23, [x6, #8464] *)
  0x3d88d0d5; (* 0x2134: str q21, [x6, #9024] *)
  0x5e1806b7; (* 0x2138: mov d23, v21.d[1] *)
  0xfd11c8d7; (* 0x213c: str d23, [x6, #9104] *)
  0x3d8970df; (* 0x2140: str q31, [x6, #9664] *)
  0x5e1807f7; (* 0x2144: mov d23, v31.d[1] *)
  0xfd1308d7; (* 0x2148: str d23, [x6, #9744] *)
  0x910140c3; (* 0x214c: add x3, x6, #0x50 *)
  0xd2800064; (* 0x2150: mov x4, #0x3 *)
  0xd503201f; (* 0x2154: nop *)
  0xd503201f; (* 0x2158: nop *)
  0xd503201f; (* 0x215c: nop *)
  0xd503201f; (* 0x2160: nop *)
  0xd503201f; (* 0x2164: nop *)
  0xd503201f; (* 0x2168: nop *)
  0xd503201f; (* 0x216c: nop *)
  0xd503201f; (* 0x2170: nop *)
  0xd503201f; (* 0x2174: nop *)
  0xd503201f; (* 0x2178: nop *)
  0xd503201f; (* 0x217c: nop *)
  0xad400440; (* 0x2180: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x2184: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2188: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x218c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x2190: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x2194: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x2198: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x219c: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x21a0: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x21a4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x21a8: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x21ac: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x21b0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e10; (* 0x21b4: orr v16.16b, v16.16b, v4.16b *)
  0xad450c42; (* 0x21b8: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x21bc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e10; (* 0x21c0: orr v16.16b, v16.16b, v4.16b *)
  0xad460440; (* 0x21c4: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x21c8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e10; (* 0x21cc: orr v16.16b, v16.16b, v4.16b *)
  0xad470c42; (* 0x21d0: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x21d4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e10; (* 0x21d8: orr v16.16b, v16.16b, v4.16b *)
  0x6e261e10; (* 0x21dc: eor v16.16b, v16.16b, v6.16b *)
  0xad480440; (* 0x21e0: ldp q0, q1, [x2, #256] *)
  0x4e082011; (* 0x21e4: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x21e8: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x21ec: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x21f0: orr v17.16b, v17.16b, v4.16b *)
  0xad4a0440; (* 0x21f4: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x21f8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x21fc: orr v17.16b, v17.16b, v4.16b *)
  0xad4b0c42; (* 0x2200: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2204: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x2208: orr v17.16b, v17.16b, v4.16b *)
  0xad4c0440; (* 0x220c: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2210: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e31; (* 0x2214: orr v17.16b, v17.16b, v4.16b *)
  0xad4d0c42; (* 0x2218: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x221c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e31; (* 0x2220: orr v17.16b, v17.16b, v4.16b *)
  0xad4e0440; (* 0x2224: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2228: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e31; (* 0x222c: orr v17.16b, v17.16b, v4.16b *)
  0xad4f0c42; (* 0x2230: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x2234: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e31; (* 0x2238: orr v17.16b, v17.16b, v4.16b *)
  0x6e251e31; (* 0x223c: eor v17.16b, v17.16b, v5.16b *)
  0xad500440; (* 0x2240: ldp q0, q1, [x2, #512] *)
  0x4e082012; (* 0x2244: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x2248: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x224c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x2250: orr v18.16b, v18.16b, v4.16b *)
  0xad520440; (* 0x2254: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x2258: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x225c: orr v18.16b, v18.16b, v4.16b *)
  0xad530c42; (* 0x2260: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x2264: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x2268: orr v18.16b, v18.16b, v4.16b *)
  0xad540440; (* 0x226c: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x2270: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e52; (* 0x2274: orr v18.16b, v18.16b, v4.16b *)
  0xad550c42; (* 0x2278: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x227c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e52; (* 0x2280: orr v18.16b, v18.16b, v4.16b *)
  0xad560440; (* 0x2284: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2288: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e52; (* 0x228c: orr v18.16b, v18.16b, v4.16b *)
  0xad570c42; (* 0x2290: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2294: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e52; (* 0x2298: orr v18.16b, v18.16b, v4.16b *)
  0x6e251e52; (* 0x229c: eor v18.16b, v18.16b, v5.16b *)
  0xad580440; (* 0x22a0: ldp q0, q1, [x2, #768] *)
  0x4e082013; (* 0x22a4: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x22a8: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x22ac: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x22b0: orr v19.16b, v19.16b, v4.16b *)
  0xad5a0440; (* 0x22b4: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x22b8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x22bc: orr v19.16b, v19.16b, v4.16b *)
  0xad5b0c42; (* 0x22c0: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x22c4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x22c8: orr v19.16b, v19.16b, v4.16b *)
  0xad5c0440; (* 0x22cc: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x22d0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e73; (* 0x22d4: orr v19.16b, v19.16b, v4.16b *)
  0xad5d0c42; (* 0x22d8: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x22dc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e73; (* 0x22e0: orr v19.16b, v19.16b, v4.16b *)
  0xad5e0440; (* 0x22e4: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x22e8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e73; (* 0x22ec: orr v19.16b, v19.16b, v4.16b *)
  0xad5f0c42; (* 0x22f0: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x22f4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e73; (* 0x22f8: orr v19.16b, v19.16b, v4.16b *)
  0x6e251e73; (* 0x22fc: eor v19.16b, v19.16b, v5.16b *)
  0x91100042; (* 0x2300: add x2, x2, #0x400 *)
  0xad400440; (* 0x2304: ldp q0, q1, [x2] *)
  0x4e082014; (* 0x2308: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x230c: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2310: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x2314: orr v20.16b, v20.16b, v4.16b *)
  0xad420440; (* 0x2318: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x231c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x2320: orr v20.16b, v20.16b, v4.16b *)
  0xad430c42; (* 0x2324: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2328: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x232c: orr v20.16b, v20.16b, v4.16b *)
  0xad440440; (* 0x2330: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x2334: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e94; (* 0x2338: orr v20.16b, v20.16b, v4.16b *)
  0xad450c42; (* 0x233c: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2340: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e94; (* 0x2344: orr v20.16b, v20.16b, v4.16b *)
  0xad460440; (* 0x2348: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x234c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e94; (* 0x2350: orr v20.16b, v20.16b, v4.16b *)
  0xad470c42; (* 0x2354: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2358: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e94; (* 0x235c: orr v20.16b, v20.16b, v4.16b *)
  0x6e251e94; (* 0x2360: eor v20.16b, v20.16b, v5.16b *)
  0xad480440; (* 0x2364: ldp q0, q1, [x2, #256] *)
  0x4e082015; (* 0x2368: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x236c: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2370: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x2374: orr v21.16b, v21.16b, v4.16b *)
  0xad4a0440; (* 0x2378: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x237c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x2380: orr v21.16b, v21.16b, v4.16b *)
  0xad4b0c42; (* 0x2384: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2388: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x238c: orr v21.16b, v21.16b, v4.16b *)
  0xad4c0440; (* 0x2390: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2394: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41eb5; (* 0x2398: orr v21.16b, v21.16b, v4.16b *)
  0xad4d0c42; (* 0x239c: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x23a0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41eb5; (* 0x23a4: orr v21.16b, v21.16b, v4.16b *)
  0xad4e0440; (* 0x23a8: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x23ac: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41eb5; (* 0x23b0: orr v21.16b, v21.16b, v4.16b *)
  0xad4f0c42; (* 0x23b4: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x23b8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41eb5; (* 0x23bc: orr v21.16b, v21.16b, v4.16b *)
  0x6e251eb5; (* 0x23c0: eor v21.16b, v21.16b, v5.16b *)
  0xad500440; (* 0x23c4: ldp q0, q1, [x2, #512] *)
  0x4e082016; (* 0x23c8: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x23cc: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x23d0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x23d4: orr v22.16b, v22.16b, v4.16b *)
  0xad520440; (* 0x23d8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x23dc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x23e0: orr v22.16b, v22.16b, v4.16b *)
  0xad530c42; (* 0x23e4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x23e8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x23ec: orr v22.16b, v22.16b, v4.16b *)
  0xad540440; (* 0x23f0: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x23f4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ed6; (* 0x23f8: orr v22.16b, v22.16b, v4.16b *)
  0xad550c42; (* 0x23fc: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2400: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ed6; (* 0x2404: orr v22.16b, v22.16b, v4.16b *)
  0xad560440; (* 0x2408: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x240c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ed6; (* 0x2410: orr v22.16b, v22.16b, v4.16b *)
  0xad570c42; (* 0x2414: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2418: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ed6; (* 0x241c: orr v22.16b, v22.16b, v4.16b *)
  0x6e251ed6; (* 0x2420: eor v22.16b, v22.16b, v5.16b *)
  0xad580440; (* 0x2424: ldp q0, q1, [x2, #768] *)
  0x4e082017; (* 0x2428: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x242c: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2430: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x2434: orr v23.16b, v23.16b, v4.16b *)
  0xad5a0440; (* 0x2438: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x243c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x2440: orr v23.16b, v23.16b, v4.16b *)
  0xad5b0c42; (* 0x2444: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2448: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x244c: orr v23.16b, v23.16b, v4.16b *)
  0xad5c0440; (* 0x2450: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x2454: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ef7; (* 0x2458: orr v23.16b, v23.16b, v4.16b *)
  0xad5d0c42; (* 0x245c: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2460: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ef7; (* 0x2464: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x2468: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x246c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ef7; (* 0x2470: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x2474: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2478: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ef7; (* 0x247c: orr v23.16b, v23.16b, v4.16b *)
  0x6e271ef7; (* 0x2480: eor v23.16b, v23.16b, v7.16b *)
  0x91100042; (* 0x2484: add x2, x2, #0x400 *)
  0xad400440; (* 0x2488: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x248c: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2490: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2494: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x2498: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x249c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x24a0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x24a4: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x24a8: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x24ac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x24b0: orr v24.16b, v24.16b, v4.16b *)
  0xad440440; (* 0x24b4: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x24b8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f18; (* 0x24bc: orr v24.16b, v24.16b, v4.16b *)
  0xad450c42; (* 0x24c0: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x24c4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f18; (* 0x24c8: orr v24.16b, v24.16b, v4.16b *)
  0xad460440; (* 0x24cc: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x24d0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f18; (* 0x24d4: orr v24.16b, v24.16b, v4.16b *)
  0xad470c42; (* 0x24d8: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x24dc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f18; (* 0x24e0: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x24e4: eor v24.16b, v24.16b, v6.16b *)
  0xad480440; (* 0x24e8: ldp q0, q1, [x2, #256] *)
  0x4e082019; (* 0x24ec: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x24f0: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x24f4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x24f8: orr v25.16b, v25.16b, v4.16b *)
  0xad4a0440; (* 0x24fc: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2500: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x2504: orr v25.16b, v25.16b, v4.16b *)
  0xad4b0c42; (* 0x2508: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x250c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x2510: orr v25.16b, v25.16b, v4.16b *)
  0xad4c0440; (* 0x2514: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2518: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f39; (* 0x251c: orr v25.16b, v25.16b, v4.16b *)
  0xad4d0c42; (* 0x2520: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x2524: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f39; (* 0x2528: orr v25.16b, v25.16b, v4.16b *)
  0xad4e0440; (* 0x252c: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2530: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f39; (* 0x2534: orr v25.16b, v25.16b, v4.16b *)
  0xad4f0c42; (* 0x2538: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x253c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f39; (* 0x2540: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x2544: eor v25.16b, v25.16b, v5.16b *)
  0xad500440; (* 0x2548: ldp q0, q1, [x2, #512] *)
  0x4e08201a; (* 0x254c: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x2550: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x2554: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x2558: orr v26.16b, v26.16b, v4.16b *)
  0xad520440; (* 0x255c: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x2560: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x2564: orr v26.16b, v26.16b, v4.16b *)
  0xad530c42; (* 0x2568: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x256c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x2570: orr v26.16b, v26.16b, v4.16b *)
  0xad540440; (* 0x2574: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x2578: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f5a; (* 0x257c: orr v26.16b, v26.16b, v4.16b *)
  0xad550c42; (* 0x2580: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2584: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f5a; (* 0x2588: orr v26.16b, v26.16b, v4.16b *)
  0xad560440; (* 0x258c: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2590: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f5a; (* 0x2594: orr v26.16b, v26.16b, v4.16b *)
  0xad570c42; (* 0x2598: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x259c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f5a; (* 0x25a0: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x25a4: eor v26.16b, v26.16b, v5.16b *)
  0xad580440; (* 0x25a8: ldp q0, q1, [x2, #768] *)
  0x4e08201b; (* 0x25ac: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x25b0: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x25b4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x25b8: orr v27.16b, v27.16b, v4.16b *)
  0xad5a0440; (* 0x25bc: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x25c0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x25c4: orr v27.16b, v27.16b, v4.16b *)
  0xad5b0c42; (* 0x25c8: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x25cc: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x25d0: orr v27.16b, v27.16b, v4.16b *)
  0xad5c0440; (* 0x25d4: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x25d8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f7b; (* 0x25dc: orr v27.16b, v27.16b, v4.16b *)
  0xad5d0c42; (* 0x25e0: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x25e4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f7b; (* 0x25e8: orr v27.16b, v27.16b, v4.16b *)
  0xad5e0440; (* 0x25ec: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x25f0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f7b; (* 0x25f4: orr v27.16b, v27.16b, v4.16b *)
  0xad5f0c42; (* 0x25f8: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x25fc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f7b; (* 0x2600: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x2604: eor v27.16b, v27.16b, v5.16b *)
  0x91100042; (* 0x2608: add x2, x2, #0x400 *)
  0xad400440; (* 0x260c: ldp q0, q1, [x2] *)
  0x4e08201c; (* 0x2610: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2614: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2618: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x261c: orr v28.16b, v28.16b, v4.16b *)
  0xad420440; (* 0x2620: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x2624: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x2628: orr v28.16b, v28.16b, v4.16b *)
  0xad430c42; (* 0x262c: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2630: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x2634: orr v28.16b, v28.16b, v4.16b *)
  0xad440440; (* 0x2638: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x263c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f9c; (* 0x2640: orr v28.16b, v28.16b, v4.16b *)
  0xad450c42; (* 0x2644: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2648: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f9c; (* 0x264c: orr v28.16b, v28.16b, v4.16b *)
  0xad460440; (* 0x2650: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x2654: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f9c; (* 0x2658: orr v28.16b, v28.16b, v4.16b *)
  0xad470c42; (* 0x265c: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2660: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f9c; (* 0x2664: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x2668: eor v28.16b, v28.16b, v5.16b *)
  0xad480440; (* 0x266c: ldp q0, q1, [x2, #256] *)
  0x4e08201d; (* 0x2670: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x2674: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2678: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x267c: orr v29.16b, v29.16b, v4.16b *)
  0xad4a0440; (* 0x2680: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2684: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x2688: orr v29.16b, v29.16b, v4.16b *)
  0xad4b0c42; (* 0x268c: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2690: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x2694: orr v29.16b, v29.16b, v4.16b *)
  0xad4c0440; (* 0x2698: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x269c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fbd; (* 0x26a0: orr v29.16b, v29.16b, v4.16b *)
  0xad4d0c42; (* 0x26a4: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x26a8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fbd; (* 0x26ac: orr v29.16b, v29.16b, v4.16b *)
  0xad4e0440; (* 0x26b0: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x26b4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fbd; (* 0x26b8: orr v29.16b, v29.16b, v4.16b *)
  0xad4f0c42; (* 0x26bc: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x26c0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fbd; (* 0x26c4: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x26c8: eor v29.16b, v29.16b, v5.16b *)
  0xad500440; (* 0x26cc: ldp q0, q1, [x2, #512] *)
  0x4e08201e; (* 0x26d0: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x26d4: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x26d8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x26dc: orr v30.16b, v30.16b, v4.16b *)
  0xad520440; (* 0x26e0: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x26e4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x26e8: orr v30.16b, v30.16b, v4.16b *)
  0xad530c42; (* 0x26ec: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x26f0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x26f4: orr v30.16b, v30.16b, v4.16b *)
  0xad540440; (* 0x26f8: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x26fc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fde; (* 0x2700: orr v30.16b, v30.16b, v4.16b *)
  0xad550c42; (* 0x2704: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2708: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fde; (* 0x270c: orr v30.16b, v30.16b, v4.16b *)
  0xad560440; (* 0x2710: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2714: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fde; (* 0x2718: orr v30.16b, v30.16b, v4.16b *)
  0xad570c42; (* 0x271c: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2720: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fde; (* 0x2724: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x2728: eor v30.16b, v30.16b, v5.16b *)
  0xad580440; (* 0x272c: ldp q0, q1, [x2, #768] *)
  0x4e08201f; (* 0x2730: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x2734: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2738: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x273c: orr v31.16b, v31.16b, v4.16b *)
  0xad5a0440; (* 0x2740: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x2744: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x2748: orr v31.16b, v31.16b, v4.16b *)
  0xad5b0c42; (* 0x274c: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2750: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x2754: orr v31.16b, v31.16b, v4.16b *)
  0xad5c0440; (* 0x2758: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x275c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fff; (* 0x2760: orr v31.16b, v31.16b, v4.16b *)
  0xad5d0c42; (* 0x2764: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2768: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fff; (* 0x276c: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x2770: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x2774: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fff; (* 0x2778: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x277c: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2780: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fff; (* 0x2784: orr v31.16b, v31.16b, v4.16b *)
  0x6e271fff; (* 0x2788: eor v31.16b, v31.16b, v7.16b *)
  0x91100042; (* 0x278c: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x2790: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x2794: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x2798: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x279c: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x27a0: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x27a4: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x27a8: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x27ac: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x27b0: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x27b4: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x27b8: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x27bc: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x27c0: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x27c4: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x27c8: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x27cc: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x27d0: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x27d4: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x27d8: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x27dc: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x27e0: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x27e4: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x27e8: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x27ec: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x27f0: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x27f4: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x27f8: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x27fc: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x2800: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x2804: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x2808: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x280c: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x2810: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x2814: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x2818: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x281c: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x2820: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x2824: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x2828: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x282c: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x2830: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x2834: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x2838: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x283c: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x2840: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x2844: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x2848: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x284c: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x2850: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x2854: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x2858: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x285c: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x2860: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x2864: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x2868: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x286c: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x2870: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x2874: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x2878: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x287c: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x2880: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x2884: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x2888: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x288c: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x2890: str q27, [x3] *)
  0x3d80a07e; (* 0x2894: str q30, [x3, #640] *)
  0x3d81407d; (* 0x2898: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x289c: str q22, [x3, #1920] *)
  0x3d828064; (* 0x28a0: str q4, [x3, #2560] *)
  0x3d832070; (* 0x28a4: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x28a8: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x28ac: str q28, [x3, #4480] *)
  0x3d850074; (* 0x28b0: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x28b4: str q26, [x3, #5760] *)
  0x3d864078; (* 0x28b8: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x28bc: str q25, [x3, #7040] *)
  0x3d878071; (* 0x28c0: str q17, [x3, #7680] *)
  0x3d882073; (* 0x28c4: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x28c8: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x28cc: str q31, [x3, #9600] *)
  0x91004063; (* 0x28d0: add x3, x3, #0x10 *)
  0xf1000484; (* 0x28d4: subs x4, x4, #0x1 *)
  0x54ffc541; (* 0x28d8: b.ne 0x2180 <Lp521_jscalarmulbase_alt_cb_c4l_b_y> *)
  0xad400440; (* 0x28dc: ldp q0, q1, [x2] *)
  0x4e082010; (* 0x28e0: tbl v16.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x28e4: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x28e8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e10; (* 0x28ec: orr v16.16b, v16.16b, v4.16b *)
  0xad420440; (* 0x28f0: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x28f4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e10; (* 0x28f8: orr v16.16b, v16.16b, v4.16b *)
  0xad430c42; (* 0x28fc: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2900: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e10; (* 0x2904: orr v16.16b, v16.16b, v4.16b *)
  0xad440440; (* 0x2908: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x290c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e10; (* 0x2910: orr v16.16b, v16.16b, v4.16b *)
  0xad450c42; (* 0x2914: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2918: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e10; (* 0x291c: orr v16.16b, v16.16b, v4.16b *)
  0xad460440; (* 0x2920: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x2924: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e10; (* 0x2928: orr v16.16b, v16.16b, v4.16b *)
  0xad470c42; (* 0x292c: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2930: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e10; (* 0x2934: orr v16.16b, v16.16b, v4.16b *)
  0x6e261e10; (* 0x2938: eor v16.16b, v16.16b, v6.16b *)
  0xad480440; (* 0x293c: ldp q0, q1, [x2, #256] *)
  0x4e082011; (* 0x2940: tbl v17.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x2944: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2948: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e31; (* 0x294c: orr v17.16b, v17.16b, v4.16b *)
  0xad4a0440; (* 0x2950: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2954: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e31; (* 0x2958: orr v17.16b, v17.16b, v4.16b *)
  0xad4b0c42; (* 0x295c: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2960: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e31; (* 0x2964: orr v17.16b, v17.16b, v4.16b *)
  0xad4c0440; (* 0x2968: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x296c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e31; (* 0x2970: orr v17.16b, v17.16b, v4.16b *)
  0xad4d0c42; (* 0x2974: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x2978: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e31; (* 0x297c: orr v17.16b, v17.16b, v4.16b *)
  0xad4e0440; (* 0x2980: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2984: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e31; (* 0x2988: orr v17.16b, v17.16b, v4.16b *)
  0xad4f0c42; (* 0x298c: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x2990: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e31; (* 0x2994: orr v17.16b, v17.16b, v4.16b *)
  0x6e251e31; (* 0x2998: eor v17.16b, v17.16b, v5.16b *)
  0xad500440; (* 0x299c: ldp q0, q1, [x2, #512] *)
  0x4e082012; (* 0x29a0: tbl v18.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x29a4: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x29a8: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e52; (* 0x29ac: orr v18.16b, v18.16b, v4.16b *)
  0xad520440; (* 0x29b0: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x29b4: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e52; (* 0x29b8: orr v18.16b, v18.16b, v4.16b *)
  0xad530c42; (* 0x29bc: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x29c0: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e52; (* 0x29c4: orr v18.16b, v18.16b, v4.16b *)
  0xad540440; (* 0x29c8: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x29cc: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e52; (* 0x29d0: orr v18.16b, v18.16b, v4.16b *)
  0xad550c42; (* 0x29d4: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x29d8: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e52; (* 0x29dc: orr v18.16b, v18.16b, v4.16b *)
  0xad560440; (* 0x29e0: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x29e4: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e52; (* 0x29e8: orr v18.16b, v18.16b, v4.16b *)
  0xad570c42; (* 0x29ec: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x29f0: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e52; (* 0x29f4: orr v18.16b, v18.16b, v4.16b *)
  0x6e251e52; (* 0x29f8: eor v18.16b, v18.16b, v5.16b *)
  0xad580440; (* 0x29fc: ldp q0, q1, [x2, #768] *)
  0x4e082013; (* 0x2a00: tbl v19.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x2a04: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2a08: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e73; (* 0x2a0c: orr v19.16b, v19.16b, v4.16b *)
  0xad5a0440; (* 0x2a10: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x2a14: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e73; (* 0x2a18: orr v19.16b, v19.16b, v4.16b *)
  0xad5b0c42; (* 0x2a1c: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2a20: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e73; (* 0x2a24: orr v19.16b, v19.16b, v4.16b *)
  0xad5c0440; (* 0x2a28: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x2a2c: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e73; (* 0x2a30: orr v19.16b, v19.16b, v4.16b *)
  0xad5d0c42; (* 0x2a34: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2a38: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e73; (* 0x2a3c: orr v19.16b, v19.16b, v4.16b *)
  0xad5e0440; (* 0x2a40: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x2a44: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e73; (* 0x2a48: orr v19.16b, v19.16b, v4.16b *)
  0xad5f0c42; (* 0x2a4c: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2a50: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e73; (* 0x2a54: orr v19.16b, v19.16b, v4.16b *)
  0x6e251e73; (* 0x2a58: eor v19.16b, v19.16b, v5.16b *)
  0x91100042; (* 0x2a5c: add x2, x2, #0x400 *)
  0xad400440; (* 0x2a60: ldp q0, q1, [x2] *)
  0x4e082014; (* 0x2a64: tbl v20.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2a68: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2a6c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41e94; (* 0x2a70: orr v20.16b, v20.16b, v4.16b *)
  0xad420440; (* 0x2a74: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x2a78: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41e94; (* 0x2a7c: orr v20.16b, v20.16b, v4.16b *)
  0xad430c42; (* 0x2a80: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2a84: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41e94; (* 0x2a88: orr v20.16b, v20.16b, v4.16b *)
  0xad440440; (* 0x2a8c: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x2a90: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41e94; (* 0x2a94: orr v20.16b, v20.16b, v4.16b *)
  0xad450c42; (* 0x2a98: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2a9c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41e94; (* 0x2aa0: orr v20.16b, v20.16b, v4.16b *)
  0xad460440; (* 0x2aa4: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x2aa8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41e94; (* 0x2aac: orr v20.16b, v20.16b, v4.16b *)
  0xad470c42; (* 0x2ab0: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2ab4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41e94; (* 0x2ab8: orr v20.16b, v20.16b, v4.16b *)
  0x6e251e94; (* 0x2abc: eor v20.16b, v20.16b, v5.16b *)
  0xad480440; (* 0x2ac0: ldp q0, q1, [x2, #256] *)
  0x4e082015; (* 0x2ac4: tbl v21.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x2ac8: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2acc: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41eb5; (* 0x2ad0: orr v21.16b, v21.16b, v4.16b *)
  0xad4a0440; (* 0x2ad4: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2ad8: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41eb5; (* 0x2adc: orr v21.16b, v21.16b, v4.16b *)
  0xad4b0c42; (* 0x2ae0: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2ae4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41eb5; (* 0x2ae8: orr v21.16b, v21.16b, v4.16b *)
  0xad4c0440; (* 0x2aec: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2af0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41eb5; (* 0x2af4: orr v21.16b, v21.16b, v4.16b *)
  0xad4d0c42; (* 0x2af8: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x2afc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41eb5; (* 0x2b00: orr v21.16b, v21.16b, v4.16b *)
  0xad4e0440; (* 0x2b04: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2b08: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41eb5; (* 0x2b0c: orr v21.16b, v21.16b, v4.16b *)
  0xad4f0c42; (* 0x2b10: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x2b14: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41eb5; (* 0x2b18: orr v21.16b, v21.16b, v4.16b *)
  0x6e251eb5; (* 0x2b1c: eor v21.16b, v21.16b, v5.16b *)
  0xad500440; (* 0x2b20: ldp q0, q1, [x2, #512] *)
  0x4e082016; (* 0x2b24: tbl v22.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x2b28: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x2b2c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ed6; (* 0x2b30: orr v22.16b, v22.16b, v4.16b *)
  0xad520440; (* 0x2b34: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x2b38: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ed6; (* 0x2b3c: orr v22.16b, v22.16b, v4.16b *)
  0xad530c42; (* 0x2b40: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x2b44: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ed6; (* 0x2b48: orr v22.16b, v22.16b, v4.16b *)
  0xad540440; (* 0x2b4c: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x2b50: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ed6; (* 0x2b54: orr v22.16b, v22.16b, v4.16b *)
  0xad550c42; (* 0x2b58: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2b5c: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ed6; (* 0x2b60: orr v22.16b, v22.16b, v4.16b *)
  0xad560440; (* 0x2b64: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2b68: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ed6; (* 0x2b6c: orr v22.16b, v22.16b, v4.16b *)
  0xad570c42; (* 0x2b70: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2b74: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ed6; (* 0x2b78: orr v22.16b, v22.16b, v4.16b *)
  0x6e251ed6; (* 0x2b7c: eor v22.16b, v22.16b, v5.16b *)
  0xad580440; (* 0x2b80: ldp q0, q1, [x2, #768] *)
  0x4e082017; (* 0x2b84: tbl v23.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x2b88: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2b8c: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41ef7; (* 0x2b90: orr v23.16b, v23.16b, v4.16b *)
  0xad5a0440; (* 0x2b94: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x2b98: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41ef7; (* 0x2b9c: orr v23.16b, v23.16b, v4.16b *)
  0xad5b0c42; (* 0x2ba0: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2ba4: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41ef7; (* 0x2ba8: orr v23.16b, v23.16b, v4.16b *)
  0xad5c0440; (* 0x2bac: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x2bb0: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41ef7; (* 0x2bb4: orr v23.16b, v23.16b, v4.16b *)
  0xad5d0c42; (* 0x2bb8: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2bbc: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41ef7; (* 0x2bc0: orr v23.16b, v23.16b, v4.16b *)
  0xad5e0440; (* 0x2bc4: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x2bc8: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41ef7; (* 0x2bcc: orr v23.16b, v23.16b, v4.16b *)
  0xad5f0c42; (* 0x2bd0: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2bd4: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41ef7; (* 0x2bd8: orr v23.16b, v23.16b, v4.16b *)
  0x6e271ef7; (* 0x2bdc: eor v23.16b, v23.16b, v7.16b *)
  0x91100042; (* 0x2be0: add x2, x2, #0x400 *)
  0xad400440; (* 0x2be4: ldp q0, q1, [x2] *)
  0x4e082018; (* 0x2be8: tbl v24.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2bec: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2bf0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f18; (* 0x2bf4: orr v24.16b, v24.16b, v4.16b *)
  0xad420440; (* 0x2bf8: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x2bfc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f18; (* 0x2c00: orr v24.16b, v24.16b, v4.16b *)
  0xad430c42; (* 0x2c04: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2c08: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f18; (* 0x2c0c: orr v24.16b, v24.16b, v4.16b *)
  0xad440440; (* 0x2c10: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x2c14: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f18; (* 0x2c18: orr v24.16b, v24.16b, v4.16b *)
  0xad450c42; (* 0x2c1c: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2c20: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f18; (* 0x2c24: orr v24.16b, v24.16b, v4.16b *)
  0xad460440; (* 0x2c28: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x2c2c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f18; (* 0x2c30: orr v24.16b, v24.16b, v4.16b *)
  0xad470c42; (* 0x2c34: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2c38: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f18; (* 0x2c3c: orr v24.16b, v24.16b, v4.16b *)
  0x6e261f18; (* 0x2c40: eor v24.16b, v24.16b, v6.16b *)
  0xad480440; (* 0x2c44: ldp q0, q1, [x2, #256] *)
  0x4e082019; (* 0x2c48: tbl v25.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x2c4c: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2c50: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f39; (* 0x2c54: orr v25.16b, v25.16b, v4.16b *)
  0xad4a0440; (* 0x2c58: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2c5c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f39; (* 0x2c60: orr v25.16b, v25.16b, v4.16b *)
  0xad4b0c42; (* 0x2c64: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2c68: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f39; (* 0x2c6c: orr v25.16b, v25.16b, v4.16b *)
  0xad4c0440; (* 0x2c70: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2c74: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f39; (* 0x2c78: orr v25.16b, v25.16b, v4.16b *)
  0xad4d0c42; (* 0x2c7c: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x2c80: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f39; (* 0x2c84: orr v25.16b, v25.16b, v4.16b *)
  0xad4e0440; (* 0x2c88: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2c8c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f39; (* 0x2c90: orr v25.16b, v25.16b, v4.16b *)
  0xad4f0c42; (* 0x2c94: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x2c98: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f39; (* 0x2c9c: orr v25.16b, v25.16b, v4.16b *)
  0x6e251f39; (* 0x2ca0: eor v25.16b, v25.16b, v5.16b *)
  0xad500440; (* 0x2ca4: ldp q0, q1, [x2, #512] *)
  0x4e08201a; (* 0x2ca8: tbl v26.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x2cac: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x2cb0: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f5a; (* 0x2cb4: orr v26.16b, v26.16b, v4.16b *)
  0xad520440; (* 0x2cb8: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x2cbc: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f5a; (* 0x2cc0: orr v26.16b, v26.16b, v4.16b *)
  0xad530c42; (* 0x2cc4: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x2cc8: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f5a; (* 0x2ccc: orr v26.16b, v26.16b, v4.16b *)
  0xad540440; (* 0x2cd0: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x2cd4: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f5a; (* 0x2cd8: orr v26.16b, v26.16b, v4.16b *)
  0xad550c42; (* 0x2cdc: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2ce0: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f5a; (* 0x2ce4: orr v26.16b, v26.16b, v4.16b *)
  0xad560440; (* 0x2ce8: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2cec: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f5a; (* 0x2cf0: orr v26.16b, v26.16b, v4.16b *)
  0xad570c42; (* 0x2cf4: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2cf8: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f5a; (* 0x2cfc: orr v26.16b, v26.16b, v4.16b *)
  0x6e251f5a; (* 0x2d00: eor v26.16b, v26.16b, v5.16b *)
  0xad580440; (* 0x2d04: ldp q0, q1, [x2, #768] *)
  0x4e08201b; (* 0x2d08: tbl v27.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x2d0c: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2d10: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f7b; (* 0x2d14: orr v27.16b, v27.16b, v4.16b *)
  0xad5a0440; (* 0x2d18: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x2d1c: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f7b; (* 0x2d20: orr v27.16b, v27.16b, v4.16b *)
  0xad5b0c42; (* 0x2d24: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2d28: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f7b; (* 0x2d2c: orr v27.16b, v27.16b, v4.16b *)
  0xad5c0440; (* 0x2d30: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x2d34: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f7b; (* 0x2d38: orr v27.16b, v27.16b, v4.16b *)
  0xad5d0c42; (* 0x2d3c: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2d40: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f7b; (* 0x2d44: orr v27.16b, v27.16b, v4.16b *)
  0xad5e0440; (* 0x2d48: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x2d4c: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f7b; (* 0x2d50: orr v27.16b, v27.16b, v4.16b *)
  0xad5f0c42; (* 0x2d54: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2d58: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f7b; (* 0x2d5c: orr v27.16b, v27.16b, v4.16b *)
  0x6e251f7b; (* 0x2d60: eor v27.16b, v27.16b, v5.16b *)
  0x91100042; (* 0x2d64: add x2, x2, #0x400 *)
  0xad400440; (* 0x2d68: ldp q0, q1, [x2] *)
  0x4e08201c; (* 0x2d6c: tbl v28.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad410c42; (* 0x2d70: ldp q2, q3, [x2, #32] *)
  0x4e092044; (* 0x2d74: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41f9c; (* 0x2d78: orr v28.16b, v28.16b, v4.16b *)
  0xad420440; (* 0x2d7c: ldp q0, q1, [x2, #64] *)
  0x4e0a2004; (* 0x2d80: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41f9c; (* 0x2d84: orr v28.16b, v28.16b, v4.16b *)
  0xad430c42; (* 0x2d88: ldp q2, q3, [x2, #96] *)
  0x4e0b2044; (* 0x2d8c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41f9c; (* 0x2d90: orr v28.16b, v28.16b, v4.16b *)
  0xad440440; (* 0x2d94: ldp q0, q1, [x2, #128] *)
  0x4e0c2004; (* 0x2d98: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41f9c; (* 0x2d9c: orr v28.16b, v28.16b, v4.16b *)
  0xad450c42; (* 0x2da0: ldp q2, q3, [x2, #160] *)
  0x4e0d2044; (* 0x2da4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41f9c; (* 0x2da8: orr v28.16b, v28.16b, v4.16b *)
  0xad460440; (* 0x2dac: ldp q0, q1, [x2, #192] *)
  0x4e0e2004; (* 0x2db0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41f9c; (* 0x2db4: orr v28.16b, v28.16b, v4.16b *)
  0xad470c42; (* 0x2db8: ldp q2, q3, [x2, #224] *)
  0x4e0f2044; (* 0x2dbc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41f9c; (* 0x2dc0: orr v28.16b, v28.16b, v4.16b *)
  0x6e251f9c; (* 0x2dc4: eor v28.16b, v28.16b, v5.16b *)
  0xad480440; (* 0x2dc8: ldp q0, q1, [x2, #256] *)
  0x4e08201d; (* 0x2dcc: tbl v29.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad490c42; (* 0x2dd0: ldp q2, q3, [x2, #288] *)
  0x4e092044; (* 0x2dd4: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fbd; (* 0x2dd8: orr v29.16b, v29.16b, v4.16b *)
  0xad4a0440; (* 0x2ddc: ldp q0, q1, [x2, #320] *)
  0x4e0a2004; (* 0x2de0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fbd; (* 0x2de4: orr v29.16b, v29.16b, v4.16b *)
  0xad4b0c42; (* 0x2de8: ldp q2, q3, [x2, #352] *)
  0x4e0b2044; (* 0x2dec: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fbd; (* 0x2df0: orr v29.16b, v29.16b, v4.16b *)
  0xad4c0440; (* 0x2df4: ldp q0, q1, [x2, #384] *)
  0x4e0c2004; (* 0x2df8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fbd; (* 0x2dfc: orr v29.16b, v29.16b, v4.16b *)
  0xad4d0c42; (* 0x2e00: ldp q2, q3, [x2, #416] *)
  0x4e0d2044; (* 0x2e04: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fbd; (* 0x2e08: orr v29.16b, v29.16b, v4.16b *)
  0xad4e0440; (* 0x2e0c: ldp q0, q1, [x2, #448] *)
  0x4e0e2004; (* 0x2e10: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fbd; (* 0x2e14: orr v29.16b, v29.16b, v4.16b *)
  0xad4f0c42; (* 0x2e18: ldp q2, q3, [x2, #480] *)
  0x4e0f2044; (* 0x2e1c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fbd; (* 0x2e20: orr v29.16b, v29.16b, v4.16b *)
  0x6e251fbd; (* 0x2e24: eor v29.16b, v29.16b, v5.16b *)
  0xad500440; (* 0x2e28: ldp q0, q1, [x2, #512] *)
  0x4e08201e; (* 0x2e2c: tbl v30.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad510c42; (* 0x2e30: ldp q2, q3, [x2, #544] *)
  0x4e092044; (* 0x2e34: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fde; (* 0x2e38: orr v30.16b, v30.16b, v4.16b *)
  0xad520440; (* 0x2e3c: ldp q0, q1, [x2, #576] *)
  0x4e0a2004; (* 0x2e40: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fde; (* 0x2e44: orr v30.16b, v30.16b, v4.16b *)
  0xad530c42; (* 0x2e48: ldp q2, q3, [x2, #608] *)
  0x4e0b2044; (* 0x2e4c: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fde; (* 0x2e50: orr v30.16b, v30.16b, v4.16b *)
  0xad540440; (* 0x2e54: ldp q0, q1, [x2, #640] *)
  0x4e0c2004; (* 0x2e58: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fde; (* 0x2e5c: orr v30.16b, v30.16b, v4.16b *)
  0xad550c42; (* 0x2e60: ldp q2, q3, [x2, #672] *)
  0x4e0d2044; (* 0x2e64: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fde; (* 0x2e68: orr v30.16b, v30.16b, v4.16b *)
  0xad560440; (* 0x2e6c: ldp q0, q1, [x2, #704] *)
  0x4e0e2004; (* 0x2e70: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fde; (* 0x2e74: orr v30.16b, v30.16b, v4.16b *)
  0xad570c42; (* 0x2e78: ldp q2, q3, [x2, #736] *)
  0x4e0f2044; (* 0x2e7c: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fde; (* 0x2e80: orr v30.16b, v30.16b, v4.16b *)
  0x6e251fde; (* 0x2e84: eor v30.16b, v30.16b, v5.16b *)
  0xad580440; (* 0x2e88: ldp q0, q1, [x2, #768] *)
  0x4e08201f; (* 0x2e8c: tbl v31.16b, {v0.16b-v1.16b}, v8.16b *)
  0xad590c42; (* 0x2e90: ldp q2, q3, [x2, #800] *)
  0x4e092044; (* 0x2e94: tbl v4.16b, {v2.16b-v3.16b}, v9.16b *)
  0x4ea41fff; (* 0x2e98: orr v31.16b, v31.16b, v4.16b *)
  0xad5a0440; (* 0x2e9c: ldp q0, q1, [x2, #832] *)
  0x4e0a2004; (* 0x2ea0: tbl v4.16b, {v0.16b-v1.16b}, v10.16b *)
  0x4ea41fff; (* 0x2ea4: orr v31.16b, v31.16b, v4.16b *)
  0xad5b0c42; (* 0x2ea8: ldp q2, q3, [x2, #864] *)
  0x4e0b2044; (* 0x2eac: tbl v4.16b, {v2.16b-v3.16b}, v11.16b *)
  0x4ea41fff; (* 0x2eb0: orr v31.16b, v31.16b, v4.16b *)
  0xad5c0440; (* 0x2eb4: ldp q0, q1, [x2, #896] *)
  0x4e0c2004; (* 0x2eb8: tbl v4.16b, {v0.16b-v1.16b}, v12.16b *)
  0x4ea41fff; (* 0x2ebc: orr v31.16b, v31.16b, v4.16b *)
  0xad5d0c42; (* 0x2ec0: ldp q2, q3, [x2, #928] *)
  0x4e0d2044; (* 0x2ec4: tbl v4.16b, {v2.16b-v3.16b}, v13.16b *)
  0x4ea41fff; (* 0x2ec8: orr v31.16b, v31.16b, v4.16b *)
  0xad5e0440; (* 0x2ecc: ldp q0, q1, [x2, #960] *)
  0x4e0e2004; (* 0x2ed0: tbl v4.16b, {v0.16b-v1.16b}, v14.16b *)
  0x4ea41fff; (* 0x2ed4: orr v31.16b, v31.16b, v4.16b *)
  0xad5f0c42; (* 0x2ed8: ldp q2, q3, [x2, #992] *)
  0x4e0f2044; (* 0x2edc: tbl v4.16b, {v2.16b-v3.16b}, v15.16b *)
  0x4ea41fff; (* 0x2ee0: orr v31.16b, v31.16b, v4.16b *)
  0x4f00e5e4; (* 0x2ee4: movi v4.16b, #0xf *)
  0x4e251c84; (* 0x2ee8: and v4.16b, v4.16b, v5.16b *)
  0x6e241fff; (* 0x2eec: eor v31.16b, v31.16b, v4.16b *)
  0x91100042; (* 0x2ef0: add x2, x2, #0x400 *)
  0x4e113a04; (* 0x2ef4: zip1 v4.16b, v16.16b, v17.16b *)
  0x4e117a11; (* 0x2ef8: zip2 v17.16b, v16.16b, v17.16b *)
  0x4e133a50; (* 0x2efc: zip1 v16.16b, v18.16b, v19.16b *)
  0x4e137a53; (* 0x2f00: zip2 v19.16b, v18.16b, v19.16b *)
  0x4e153a92; (* 0x2f04: zip1 v18.16b, v20.16b, v21.16b *)
  0x4e157a95; (* 0x2f08: zip2 v21.16b, v20.16b, v21.16b *)
  0x4e173ad4; (* 0x2f0c: zip1 v20.16b, v22.16b, v23.16b *)
  0x4e177ad7; (* 0x2f10: zip2 v23.16b, v22.16b, v23.16b *)
  0x4e193b16; (* 0x2f14: zip1 v22.16b, v24.16b, v25.16b *)
  0x4e197b19; (* 0x2f18: zip2 v25.16b, v24.16b, v25.16b *)
  0x4e1b3b58; (* 0x2f1c: zip1 v24.16b, v26.16b, v27.16b *)
  0x4e1b7b5b; (* 0x2f20: zip2 v27.16b, v26.16b, v27.16b *)
  0x4e1d3b9a; (* 0x2f24: zip1 v26.16b, v28.16b, v29.16b *)
  0x4e1d7b9d; (* 0x2f28: zip2 v29.16b, v28.16b, v29.16b *)
  0x4e1f3bdc; (* 0x2f2c: zip1 v28.16b, v30.16b, v31.16b *)
  0x4e1f7bdf; (* 0x2f30: zip2 v31.16b, v30.16b, v31.16b *)
  0x4e50389e; (* 0x2f34: zip1 v30.8h, v4.8h, v16.8h *)
  0x4e507890; (* 0x2f38: zip2 v16.8h, v4.8h, v16.8h *)
  0x4e543a44; (* 0x2f3c: zip1 v4.8h, v18.8h, v20.8h *)
  0x4e547a54; (* 0x2f40: zip2 v20.8h, v18.8h, v20.8h *)
  0x4e583ad2; (* 0x2f44: zip1 v18.8h, v22.8h, v24.8h *)
  0x4e587ad8; (* 0x2f48: zip2 v24.8h, v22.8h, v24.8h *)
  0x4e5c3b56; (* 0x2f4c: zip1 v22.8h, v26.8h, v28.8h *)
  0x4e5c7b5c; (* 0x2f50: zip2 v28.8h, v26.8h, v28.8h *)
  0x4e533a3a; (* 0x2f54: zip1 v26.8h, v17.8h, v19.8h *)
  0x4e537a33; (* 0x2f58: zip2 v19.8h, v17.8h, v19.8h *)
  0x4e573ab1; (* 0x2f5c: zip1 v17.8h, v21.8h, v23.8h *)
  0x4e577ab7; (* 0x2f60: zip2 v23.8h, v21.8h, v23.8h *)
  0x4e5b3b35; (* 0x2f64: zip1 v21.8h, v25.8h, v27.8h *)
  0x4e5b7b3b; (* 0x2f68: zip2 v27.8h, v25.8h, v27.8h *)
  0x4e5f3bb9; (* 0x2f6c: zip1 v25.8h, v29.8h, v31.8h *)
  0x4e5f7bbf; (* 0x2f70: zip2 v31.8h, v29.8h, v31.8h *)
  0x4e843bdd; (* 0x2f74: zip1 v29.4s, v30.4s, v4.4s *)
  0x4e847bc4; (* 0x2f78: zip2 v4.4s, v30.4s, v4.4s *)
  0x4e963a5e; (* 0x2f7c: zip1 v30.4s, v18.4s, v22.4s *)
  0x4e967a56; (* 0x2f80: zip2 v22.4s, v18.4s, v22.4s *)
  0x4e943a12; (* 0x2f84: zip1 v18.4s, v16.4s, v20.4s *)
  0x4e947a14; (* 0x2f88: zip2 v20.4s, v16.4s, v20.4s *)
  0x4e9c3b10; (* 0x2f8c: zip1 v16.4s, v24.4s, v28.4s *)
  0x4e9c7b1c; (* 0x2f90: zip2 v28.4s, v24.4s, v28.4s *)
  0x4e913b58; (* 0x2f94: zip1 v24.4s, v26.4s, v17.4s *)
  0x4e917b51; (* 0x2f98: zip2 v17.4s, v26.4s, v17.4s *)
  0x4e993aba; (* 0x2f9c: zip1 v26.4s, v21.4s, v25.4s *)
  0x4e997ab9; (* 0x2fa0: zip2 v25.4s, v21.4s, v25.4s *)
  0x4e973a75; (* 0x2fa4: zip1 v21.4s, v19.4s, v23.4s *)
  0x4e977a77; (* 0x2fa8: zip2 v23.4s, v19.4s, v23.4s *)
  0x4e9f3b73; (* 0x2fac: zip1 v19.4s, v27.4s, v31.4s *)
  0x4e9f7b7f; (* 0x2fb0: zip2 v31.4s, v27.4s, v31.4s *)
  0x4ede3bbb; (* 0x2fb4: zip1 v27.2d, v29.2d, v30.2d *)
  0x4ede7bbe; (* 0x2fb8: zip2 v30.2d, v29.2d, v30.2d *)
  0x4ed6389d; (* 0x2fbc: zip1 v29.2d, v4.2d, v22.2d *)
  0x4ed67896; (* 0x2fc0: zip2 v22.2d, v4.2d, v22.2d *)
  0x4ed03a44; (* 0x2fc4: zip1 v4.2d, v18.2d, v16.2d *)
  0x4ed07a50; (* 0x2fc8: zip2 v16.2d, v18.2d, v16.2d *)
  0x4edc3a92; (* 0x2fcc: zip1 v18.2d, v20.2d, v28.2d *)
  0x4edc7a9c; (* 0x2fd0: zip2 v28.2d, v20.2d, v28.2d *)
  0x4eda3b14; (* 0x2fd4: zip1 v20.2d, v24.2d, v26.2d *)
  0x4eda7b1a; (* 0x2fd8: zip2 v26.2d, v24.2d, v26.2d *)
  0x4ed93a38; (* 0x2fdc: zip1 v24.2d, v17.2d, v25.2d *)
  0x4ed97a39; (* 0x2fe0: zip2 v25.2d, v17.2d, v25.2d *)
  0x4ed33ab1; (* 0x2fe4: zip1 v17.2d, v21.2d, v19.2d *)
  0x4ed37ab3; (* 0x2fe8: zip2 v19.2d, v21.2d, v19.2d *)
  0x4edf3af5; (* 0x2fec: zip1 v21.2d, v23.2d, v31.2d *)
  0x4edf7aff; (* 0x2ff0: zip2 v31.2d, v23.2d, v31.2d *)
  0x3d80007b; (* 0x2ff4: str q27, [x3] *)
  0x3d80a07e; (* 0x2ff8: str q30, [x3, #640] *)
  0x3d81407d; (* 0x2ffc: str q29, [x3, #1280] *)
  0x3d81e076; (* 0x3000: str q22, [x3, #1920] *)
  0x3d828064; (* 0x3004: str q4, [x3, #2560] *)
  0x3d832070; (* 0x3008: str q16, [x3, #3200] *)
  0x3d83c072; (* 0x300c: str q18, [x3, #3840] *)
  0x3d84607c; (* 0x3010: str q28, [x3, #4480] *)
  0x3d850074; (* 0x3014: str q20, [x3, #5120] *)
  0x3d85a07a; (* 0x3018: str q26, [x3, #5760] *)
  0x3d864078; (* 0x301c: str q24, [x3, #6400] *)
  0x3d86e079; (* 0x3020: str q25, [x3, #7040] *)
  0x3d878071; (* 0x3024: str q17, [x3, #7680] *)
  0x3d882073; (* 0x3028: str q19, [x3, #8320] *)
  0x3d88c075; (* 0x302c: str q21, [x3, #8960] *)
  0x3d89607f; (* 0x3030: str q31, [x3, #9600] *)
  0x6d433fee; (* 0x3034: ldp d14, d15, [sp, #48] *)
  0x6d4237ec; (* 0x3038: ldp d12, d13, [sp, #32] *)
  0x6d412fea; (* 0x303c: ldp d10, d11, [sp, #16] *)
  0x6cc427e8; (* 0x3040: ldp d8, d9, [sp], #64 *)
  0xd65f03c0  (* 0x3044: ret *)
]
));;

(* ------------------------------------------------------------------------- *)
(* Decoding of the machine code.                                             *)
(* ------------------------------------------------------------------------- *)

let P521_HYB_CB_LOOKUP_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_lookup_mc;;

(* The disassembly of each instruction of cb_lookup, by offset / 4. *)

let p521_cbl_insn_text = ref [||];;

p521_cbl_insn_text := [|
  "stp d8, d9, [sp, #-64]!";
  "stp d10, d11, [sp, #16]";
  "stp d12, d13, [sp, #32]";
  "stp d14, d15, [sp, #48]";
  "mov x6, x0";
  "mov x7, x1";
  "mov x5, #0x3";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "ldr q8, [x7]";
  "ldr q5, [x7, #64]";
  "movi v4.16b, #0x20";
  "sub v9.16b, v8.16b, v4.16b";
  "sub v10.16b, v9.16b, v4.16b";
  "sub v11.16b, v10.16b, v4.16b";
  "movi v6.16b, #0xf8";
  "movi v7.16b, #0x1f";
  "and v6.16b, v6.16b, v5.16b";
  "and v7.16b, v7.16b, v5.16b";
  "mov x3, x6";
  "mov x4, #0x4";
  "nop";
  "nop";
  "nop";
  "nop";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "add x3, x3, #0x10";
  "subs x4, x4, #0x1";
  "b.ne 0x0080 <Lp521_jscalarmulbase_alt_cb_c4l_a_x>";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "eor v31.16b, v31.16b, v7.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x6, #64]";
  "mov d23, v27.d[1]";
  "str d23, [x6, #144]";
  "str q30, [x6, #704]";
  "mov d23, v30.d[1]";
  "str d23, [x6, #784]";
  "str q29, [x6, #1344]";
  "mov d23, v29.d[1]";
  "str d23, [x6, #1424]";
  "str q22, [x6, #1984]";
  "mov d23, v22.d[1]";
  "str d23, [x6, #2064]";
  "str q4, [x6, #2624]";
  "mov d23, v4.d[1]";
  "str d23, [x6, #2704]";
  "str q16, [x6, #3264]";
  "mov d23, v16.d[1]";
  "str d23, [x6, #3344]";
  "str q18, [x6, #3904]";
  "mov d23, v18.d[1]";
  "str d23, [x6, #3984]";
  "str q28, [x6, #4544]";
  "mov d23, v28.d[1]";
  "str d23, [x6, #4624]";
  "str q20, [x6, #5184]";
  "mov d23, v20.d[1]";
  "str d23, [x6, #5264]";
  "str q26, [x6, #5824]";
  "mov d23, v26.d[1]";
  "str d23, [x6, #5904]";
  "str q24, [x6, #6464]";
  "mov d23, v24.d[1]";
  "str d23, [x6, #6544]";
  "str q25, [x6, #7104]";
  "mov d23, v25.d[1]";
  "str d23, [x6, #7184]";
  "str q17, [x6, #7744]";
  "mov d23, v17.d[1]";
  "str d23, [x6, #7824]";
  "str q19, [x6, #8384]";
  "mov d23, v19.d[1]";
  "str d23, [x6, #8464]";
  "str q21, [x6, #9024]";
  "mov d23, v21.d[1]";
  "str d23, [x6, #9104]";
  "str q31, [x6, #9664]";
  "mov d23, v31.d[1]";
  "str d23, [x6, #9744]";
  "add x3, x6, #0x50";
  "mov x4, #0x3";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "eor v16.16b, v16.16b, v6.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "eor v17.16b, v17.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "eor v18.16b, v18.16b, v5.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "eor v19.16b, v19.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "eor v20.16b, v20.16b, v5.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "eor v21.16b, v21.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "eor v22.16b, v22.16b, v5.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "eor v23.16b, v23.16b, v7.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "eor v31.16b, v31.16b, v7.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "add x3, x3, #0x10";
  "subs x4, x4, #0x1";
  "b.ne 0x0980 <Lp521_jscalarmulbase_alt_cb_c4l_a_y>";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "eor v16.16b, v16.16b, v6.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "eor v17.16b, v17.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "eor v18.16b, v18.16b, v5.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "eor v19.16b, v19.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "eor v20.16b, v20.16b, v5.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "eor v21.16b, v21.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "eor v22.16b, v22.16b, v5.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "eor v23.16b, v23.16b, v7.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "movi v4.16b, #0xf";
  "and v4.16b, v4.16b, v5.16b";
  "eor v31.16b, v31.16b, v4.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "add x6, x6, #0xa0";
  "add x7, x7, #0x10";
  "subs x5, x5, #0x1";
  "b.ne 0x0040 <Lp521_jscalarmulbase_alt_cb_c4l_tab>";
  "ldr q8, [x7]";
  "ldr q5, [x7, #64]";
  "movi v4.16b, #0x20";
  "sub v9.16b, v8.16b, v4.16b";
  "sub v10.16b, v9.16b, v4.16b";
  "sub v11.16b, v10.16b, v4.16b";
  "sub v12.16b, v11.16b, v4.16b";
  "sub v13.16b, v12.16b, v4.16b";
  "sub v14.16b, v13.16b, v4.16b";
  "sub v15.16b, v14.16b, v4.16b";
  "movi v6.16b, #0xf8";
  "movi v7.16b, #0x1f";
  "and v6.16b, v6.16b, v5.16b";
  "and v7.16b, v7.16b, v5.16b";
  "mov x3, x6";
  "mov x4, #0x4";
  "nop";
  "nop";
  "nop";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "add x3, x3, #0x10";
  "subs x4, x4, #0x1";
  "b.ne 0x1280 <Lp521_jscalarmulbase_alt_cb_c4l_b_x>";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "eor v31.16b, v31.16b, v7.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x6, #64]";
  "mov d23, v27.d[1]";
  "str d23, [x6, #144]";
  "str q30, [x6, #704]";
  "mov d23, v30.d[1]";
  "str d23, [x6, #784]";
  "str q29, [x6, #1344]";
  "mov d23, v29.d[1]";
  "str d23, [x6, #1424]";
  "str q22, [x6, #1984]";
  "mov d23, v22.d[1]";
  "str d23, [x6, #2064]";
  "str q4, [x6, #2624]";
  "mov d23, v4.d[1]";
  "str d23, [x6, #2704]";
  "str q16, [x6, #3264]";
  "mov d23, v16.d[1]";
  "str d23, [x6, #3344]";
  "str q18, [x6, #3904]";
  "mov d23, v18.d[1]";
  "str d23, [x6, #3984]";
  "str q28, [x6, #4544]";
  "mov d23, v28.d[1]";
  "str d23, [x6, #4624]";
  "str q20, [x6, #5184]";
  "mov d23, v20.d[1]";
  "str d23, [x6, #5264]";
  "str q26, [x6, #5824]";
  "mov d23, v26.d[1]";
  "str d23, [x6, #5904]";
  "str q24, [x6, #6464]";
  "mov d23, v24.d[1]";
  "str d23, [x6, #6544]";
  "str q25, [x6, #7104]";
  "mov d23, v25.d[1]";
  "str d23, [x6, #7184]";
  "str q17, [x6, #7744]";
  "mov d23, v17.d[1]";
  "str d23, [x6, #7824]";
  "str q19, [x6, #8384]";
  "mov d23, v19.d[1]";
  "str d23, [x6, #8464]";
  "str q21, [x6, #9024]";
  "mov d23, v21.d[1]";
  "str d23, [x6, #9104]";
  "str q31, [x6, #9664]";
  "mov d23, v31.d[1]";
  "str d23, [x6, #9744]";
  "add x3, x6, #0x50";
  "mov x4, #0x3";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "nop";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "eor v16.16b, v16.16b, v6.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "eor v17.16b, v17.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "eor v18.16b, v18.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "eor v19.16b, v19.16b, v5.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "eor v20.16b, v20.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "eor v21.16b, v21.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "eor v22.16b, v22.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "eor v23.16b, v23.16b, v7.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "eor v31.16b, v31.16b, v7.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "add x3, x3, #0x10";
  "subs x4, x4, #0x1";
  "b.ne 0x2180 <Lp521_jscalarmulbase_alt_cb_c4l_b_y>";
  "ldp q0, q1, [x2]";
  "tbl v16.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v16.16b, v16.16b, v4.16b";
  "eor v16.16b, v16.16b, v6.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v17.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v17.16b, v17.16b, v4.16b";
  "eor v17.16b, v17.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v18.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v18.16b, v18.16b, v4.16b";
  "eor v18.16b, v18.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v19.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v19.16b, v19.16b, v4.16b";
  "eor v19.16b, v19.16b, v5.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v20.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v20.16b, v20.16b, v4.16b";
  "eor v20.16b, v20.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v21.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v21.16b, v21.16b, v4.16b";
  "eor v21.16b, v21.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v22.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v22.16b, v22.16b, v4.16b";
  "eor v22.16b, v22.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v23.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v23.16b, v23.16b, v4.16b";
  "eor v23.16b, v23.16b, v7.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v24.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v24.16b, v24.16b, v4.16b";
  "eor v24.16b, v24.16b, v6.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v25.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v25.16b, v25.16b, v4.16b";
  "eor v25.16b, v25.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v26.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v26.16b, v26.16b, v4.16b";
  "eor v26.16b, v26.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v27.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v27.16b, v27.16b, v4.16b";
  "eor v27.16b, v27.16b, v5.16b";
  "add x2, x2, #0x400";
  "ldp q0, q1, [x2]";
  "tbl v28.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #32]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #64]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #96]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #128]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #160]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q0, q1, [x2, #192]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "ldp q2, q3, [x2, #224]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v28.16b, v28.16b, v4.16b";
  "eor v28.16b, v28.16b, v5.16b";
  "ldp q0, q1, [x2, #256]";
  "tbl v29.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #288]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #320]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #352]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #384]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #416]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q0, q1, [x2, #448]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "ldp q2, q3, [x2, #480]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v29.16b, v29.16b, v4.16b";
  "eor v29.16b, v29.16b, v5.16b";
  "ldp q0, q1, [x2, #512]";
  "tbl v30.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #544]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #576]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #608]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #640]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #672]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q0, q1, [x2, #704]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "ldp q2, q3, [x2, #736]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v30.16b, v30.16b, v4.16b";
  "eor v30.16b, v30.16b, v5.16b";
  "ldp q0, q1, [x2, #768]";
  "tbl v31.16b, {v0.16b-v1.16b}, v8.16b";
  "ldp q2, q3, [x2, #800]";
  "tbl v4.16b, {v2.16b-v3.16b}, v9.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #832]";
  "tbl v4.16b, {v0.16b-v1.16b}, v10.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #864]";
  "tbl v4.16b, {v2.16b-v3.16b}, v11.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #896]";
  "tbl v4.16b, {v0.16b-v1.16b}, v12.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #928]";
  "tbl v4.16b, {v2.16b-v3.16b}, v13.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q0, q1, [x2, #960]";
  "tbl v4.16b, {v0.16b-v1.16b}, v14.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "ldp q2, q3, [x2, #992]";
  "tbl v4.16b, {v2.16b-v3.16b}, v15.16b";
  "orr v31.16b, v31.16b, v4.16b";
  "movi v4.16b, #0xf";
  "and v4.16b, v4.16b, v5.16b";
  "eor v31.16b, v31.16b, v4.16b";
  "add x2, x2, #0x400";
  "zip1 v4.16b, v16.16b, v17.16b";
  "zip2 v17.16b, v16.16b, v17.16b";
  "zip1 v16.16b, v18.16b, v19.16b";
  "zip2 v19.16b, v18.16b, v19.16b";
  "zip1 v18.16b, v20.16b, v21.16b";
  "zip2 v21.16b, v20.16b, v21.16b";
  "zip1 v20.16b, v22.16b, v23.16b";
  "zip2 v23.16b, v22.16b, v23.16b";
  "zip1 v22.16b, v24.16b, v25.16b";
  "zip2 v25.16b, v24.16b, v25.16b";
  "zip1 v24.16b, v26.16b, v27.16b";
  "zip2 v27.16b, v26.16b, v27.16b";
  "zip1 v26.16b, v28.16b, v29.16b";
  "zip2 v29.16b, v28.16b, v29.16b";
  "zip1 v28.16b, v30.16b, v31.16b";
  "zip2 v31.16b, v30.16b, v31.16b";
  "zip1 v30.8h, v4.8h, v16.8h";
  "zip2 v16.8h, v4.8h, v16.8h";
  "zip1 v4.8h, v18.8h, v20.8h";
  "zip2 v20.8h, v18.8h, v20.8h";
  "zip1 v18.8h, v22.8h, v24.8h";
  "zip2 v24.8h, v22.8h, v24.8h";
  "zip1 v22.8h, v26.8h, v28.8h";
  "zip2 v28.8h, v26.8h, v28.8h";
  "zip1 v26.8h, v17.8h, v19.8h";
  "zip2 v19.8h, v17.8h, v19.8h";
  "zip1 v17.8h, v21.8h, v23.8h";
  "zip2 v23.8h, v21.8h, v23.8h";
  "zip1 v21.8h, v25.8h, v27.8h";
  "zip2 v27.8h, v25.8h, v27.8h";
  "zip1 v25.8h, v29.8h, v31.8h";
  "zip2 v31.8h, v29.8h, v31.8h";
  "zip1 v29.4s, v30.4s, v4.4s";
  "zip2 v4.4s, v30.4s, v4.4s";
  "zip1 v30.4s, v18.4s, v22.4s";
  "zip2 v22.4s, v18.4s, v22.4s";
  "zip1 v18.4s, v16.4s, v20.4s";
  "zip2 v20.4s, v16.4s, v20.4s";
  "zip1 v16.4s, v24.4s, v28.4s";
  "zip2 v28.4s, v24.4s, v28.4s";
  "zip1 v24.4s, v26.4s, v17.4s";
  "zip2 v17.4s, v26.4s, v17.4s";
  "zip1 v26.4s, v21.4s, v25.4s";
  "zip2 v25.4s, v21.4s, v25.4s";
  "zip1 v21.4s, v19.4s, v23.4s";
  "zip2 v23.4s, v19.4s, v23.4s";
  "zip1 v19.4s, v27.4s, v31.4s";
  "zip2 v31.4s, v27.4s, v31.4s";
  "zip1 v27.2d, v29.2d, v30.2d";
  "zip2 v30.2d, v29.2d, v30.2d";
  "zip1 v29.2d, v4.2d, v22.2d";
  "zip2 v22.2d, v4.2d, v22.2d";
  "zip1 v4.2d, v18.2d, v16.2d";
  "zip2 v16.2d, v18.2d, v16.2d";
  "zip1 v18.2d, v20.2d, v28.2d";
  "zip2 v28.2d, v20.2d, v28.2d";
  "zip1 v20.2d, v24.2d, v26.2d";
  "zip2 v26.2d, v24.2d, v26.2d";
  "zip1 v24.2d, v17.2d, v25.2d";
  "zip2 v25.2d, v17.2d, v25.2d";
  "zip1 v17.2d, v21.2d, v19.2d";
  "zip2 v19.2d, v21.2d, v19.2d";
  "zip1 v21.2d, v23.2d, v31.2d";
  "zip2 v31.2d, v23.2d, v31.2d";
  "str q27, [x3]";
  "str q30, [x3, #640]";
  "str q29, [x3, #1280]";
  "str q22, [x3, #1920]";
  "str q4, [x3, #2560]";
  "str q16, [x3, #3200]";
  "str q18, [x3, #3840]";
  "str q28, [x3, #4480]";
  "str q20, [x3, #5120]";
  "str q26, [x3, #5760]";
  "str q24, [x3, #6400]";
  "str q25, [x3, #7040]";
  "str q17, [x3, #7680]";
  "str q19, [x3, #8320]";
  "str q21, [x3, #8960]";
  "str q31, [x3, #9600]";
  "ldp d14, d15, [sp, #48]";
  "ldp d12, d13, [sp, #32]";
  "ldp d10, d11, [sp, #16]";
  "ldp d8, d9, [sp], #64";
  "ret"
|];;

(* ------------------------------------------------------------------------- *)
(* A variant of the ARM stepper with compact semantics for TBL (2-register   *)
(* table) and ZIP1/ZIP2: the standard stepper expands these lane by lane     *)
(* (EXPAND_SIMD_RULE), which makes the byte-plane selections and the 16x16   *)
(* byte transposition of cb_lookup far too big. Everything else is as in     *)
(* ARM_CONV / ARM_EXEC_CONV of arm/proofs/arm.ml.                            *)
(* ------------------------------------------------------------------------- *)

let CBL_OPERATION_CLAUSES =
  let compact = ["arm_TBL2"; "arm_ZIP1"; "arm_ZIP2"; "arm_SUB_VEC"] in
  let head th =
    try fst(dest_const(fst(strip_comb(lhs(snd(strip_forall(concl th)))))))
    with Failure _ -> "" in
  filter (fun th -> not(mem (head th) compact)) ARM_OPERATION_CLAUSES @
  map (CONV_RULE(TOP_DEPTH_CONV let_CONV) o SPEC_ALL)
      [arm_TBL2; arm_ZIP1; arm_ZIP2; arm_SUB_VEC];;

let CBL_EXEC_CONV =
  let qth = prove(`bytes64 (word_add a (word 0)) = bytes64 a /\
                   bytes128 (word_add b (word 0)) = bytes128 b`,
                  REWRITE_TAC[WORD_ADD_0])
  and rth = prove
   (`word_add (x:(N)word) (iword (-- &n)) =
     word_sub x (word n)`, CONV_TAC WORD_RULE) in
  ((GEN_REWRITE_CONV I ARM_LOAD_STORE_CLAUSES THENC
    REWRITE_CONV [offset_writesback; offset_writeback;
                  no_offset; OFFSET_ADDRESS_CLAUSES] THENC
    ONCE_DEPTH_CONV(EQT_INTRO o ORTHOGONAL_COMPONENTS_CONV) THENC
    ONCE_DEPTH_CONV DISTINCT_REGISTERS_CONV THENC
    REWRITE_CONV[] THENC
    ONCE_DEPTH_CONV(LAND_CONV DIMINDEX_CONV THENC NUM_DIV_CONV) THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV
     [GSYM BYTES8_WBYTES; GSYM BYTES16_WBYTES;
      GSYM BYTES32_WBYTES; GSYM BYTES64_WBYTES;
      GSYM BYTES128_WBYTES; GSYM BYTES256_WBYTES] THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV [qth] THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV [rth] THENC
    GEN_REWRITE_CONV ONCE_DEPTH_CONV [CONJUNCT2 SEQ_ID]) ORELSEC
   (GEN_REWRITE_CONV I CBL_OPERATION_CLAUSES THENC
    REWRITE_CONV [condition_semantics])) THENC
  REWRITE_CONV[WREG_EXPAND_CLAUSES; DREG_EXPAND_CLAUSES;
               SREG_EXPAND_CLAUSES; HREG_EXPAND_CLAUSES; BREG_EXPAND_CLAUSES;
               WSP] THENC
  REWRITE_CONV[READ_RVALUE; ARM_ZERO_REGISTER;
               ASSIGN_ZEROTOP_32; ASSIGN_ZEROTOP_64;
               ASSIGN_ZEROTOP_16; ASSIGN_ZEROTOP_8;
               READ_ZEROTOP_32; WRITE_ZEROTOP_32;
               READ_ZEROTOP_64; WRITE_ZEROTOP_64;
               READ_ZEROTOP_16; WRITE_ZEROTOP_16;
               READ_ZEROTOP_8; WRITE_ZEROTOP_8;
               READ_SHIFTEDREG_CLAUSES; READ_EXTENDEDREG_CLAUSES;
               READ_LANE_CLAUSES] THENC
  DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC WORD_WORD_OPERATION_CONV);;

let CBL_ARM_CONV (decode_ths:thm option array) (ths:thm list) tm =
  let pc_th = try find
    (fun th ->
      let c = concl th in
      is_eq c && is_read_pc (fst (dest_eq c)))
    ths with Failure _ -> failwith "CBL_ARM_CONV: can't find `read PC .. = ..`" in
  let aligned_bytes_loaded_mc_ths:thm list =
    let the_mc:term option = option_bind decode_ths.(0)
      (fun th ->
        let t = concl th in
        let bytes_loaded_term = fst (dest_imp (snd (strip_forall t))) in
        let the_mc = last (snd (strip_comb bytes_loaded_term)) in
        if is_const the_mc then Some the_mc else None) in
    let aligned_bytes_loaded_tm = `aligned_bytes_loaded` in
    let res = filter (fun th ->
        let cc = concl th in is_comb cc && (
        let c,args = strip_comb (concl th) in
        c = aligned_bytes_loaded_tm &&
          (the_mc = None || last args = option_get the_mc)))
      ths in
    if res = [] then failwith "CBL_ARM_CONV: can't find aligned_bytes_loaded"
    else res in
  let eth = try
    tryfind (fun loaded_mc_th ->
      GEN_REWRITE_CONV I [ARM_THM decode_ths loaded_mc_th pc_th] tm)
      aligned_bytes_loaded_mc_ths
    with Failure s -> failwith "CBL_ARM_CONV: decode failed" in
 (K eth THENC
  ONCE_DEPTH_CONV CBL_EXEC_CONV THENC
  REWRITE_CONV[XREG_NE_SP; SEQ; condition_semantics] THENC
  ALIGNED_WORD_CONV ths THENC
  REWRITE_CONV[SEQ; condition_semantics] THENC
  GEN_REWRITE_CONV ONCE_DEPTH_CONV [assign] THENC
  REWRITE_CONV[] THENC
  TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [WRITE_RVALUE] THENC
  ONCE_REWRITE_CONV [WORD_SUB_ADD] THENC
  ONCE_DEPTH_CONV
   (REWR_CONV (GSYM ADD_ASSOC) THENC RAND_CONV NUM_REDUCE_CONV) THENC
  ONCE_DEPTH_CONV
   (GEN_REWRITE_CONV I [GSYM WORD_ADD] THENC
    GEN_REWRITE_CONV (RAND_CONV o TOP_DEPTH_CONV) [GSYM ADD_ASSOC] THENC
    RAND_CONV NUM_REDUCE_CONV) THENC
  TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV THENC
  GEN_REWRITE_CONV (SUB_COMPONENTS_CONV o TOP_DEPTH_CONV) ths THENC
  SUB_COMPONENTS_CONV (ONCE_DEPTH_CONV WORD_CLOSED_RED_CONV) THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [WORD_VAL] THENC
  ONCE_DEPTH_CONV WORD_PC_PLUS_CONV THENC
  ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
  ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV
 ) tm;;

let CBL_BASIC_STEP_TAC =
  GEN_BASIC_STEP_TAC "ARM" `arm` `:armstate` CBL_ARM_CONV ALL_TAC;;

let CBL_STEP_TAC (mc_length_th,decode_ths) (subths:thm list) sname
      (store_inst_term_to: term ref option)
      (strip_component_tac: thm_tactic) =
  GEN_STEP_TAC CBL_BASIC_STEP_TAC ALL_TAC aligned_bytes_loaded_update
    (fun _ _ -> ()) (mc_length_th,decode_ths) subths sname
    store_inst_term_to strip_component_tac;;

(* One quiet step to state sname (no timing or "Stepping" output). *)

let CBL_SINGLE_STEP_TAC execth sname =
  CBL_STEP_TAC execth [] sname None (K STRIP_TAC) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

let CBL_STEPS_TAC execth snums =
  MAP_EVERY (CBL_SINGLE_STEP_TAC execth) (statenames "s" snums);;

(* ========================================================================= *)
(* Definitions for cb_lookup: the byte-plane table and its selections.       *)
(* ========================================================================= *)

(* Table m (m < 4) of the comb has p521_cbl_n m entries; its planes start at *)
(* byte 18432 * m of the whole plane table (tables 0..2 have 128 entries,    *)
(* table 3 has 256; 92160 bytes in all). An entry has 144 bytes: the x       *)
(* R-form words w_0..w_8 (bytes 0..71), then the y R-form word w_8 (bytes    *)
(* 72..79), then the y words w_0..w_7 (bytes 80..143). Byte b of entry e of  *)
(* a table of N entries held in the number tt (its byte planes) is byte      *)
(* N * b + e of tt.                                                          *)

let p521_cbl_n = new_definition
 `p521_cbl_n m = if m = 3 then 256 else 128`;;

let p521_cbl_tab = new_definition
 `p521_cbl_tab t m =
    (t DIV 2 EXP (8 * 18432 * m)) MOD 2 EXP (8 * 144 * p521_cbl_n m)`;;

(* Bytes k, k + 1, ... of the number t as a word. *)

let p521_cbl_chunk = new_definition
 `p521_cbl_chunk (t:num) k :N word = word(t DIV 2 EXP (8 * k))`;;

(* The negation mask pattern of entry byte b: zero for the x bytes, and the  *)
(* bytes of 8 * (2^58 - 1) (or 8 * (2^57 - 1) for the top limb, y word w_7) *)
(* for the y bytes, so that the XOR with it maps each y limb z to           *)
(* 2^58 - 1 - z (2^57 - 1 - z), and the value y to p_521 - y.                *)

let p521_cbl_ymask = new_definition
 `p521_cbl_ymask b =
    if b < 72 then (word 0:byte)
    else word((if b < 136 then 0x1ffffffffffffff8 else 0x0ffffffffffffff8)
              DIV 2 EXP (8 * (b MOD 8)))`;;

(* The selected byte b of entry e (zero if e >= N, as for the TBL). *)

let p521_cbl_lsel = new_definition
 `p521_cbl_lsel N tt e b =
    if e < N then (p521_cbl_chunk tt (N * b + e):byte) else word 0`;;

(* The same with the negation mask byte nb applied to the y bytes. *)

let p521_cbl_lbyte = new_definition
 `p521_cbl_lbyte N tt e (nb:byte) b =
    word_xor (word_and nb (p521_cbl_ymask b)) (p521_cbl_lsel N tt e b)`;;

(* The x and y R-form words (72 bytes each) of the looked-up entry. *)

let p521_cbl_lx = new_definition
 `p521_cbl_lx N tt e =
    nsum (0..71) (\b. 2 EXP (8 * b) * val(p521_cbl_lsel N tt e b))`;;

let p521_cbl_ly = new_definition
 `p521_cbl_ly N tt e nb =
    nsum (0..71) (\b. 2 EXP (8 * b) *
                      val(p521_cbl_lbyte N tt e nb
                           (if b < 64 then b + 80 else b + 8)))`;;

(* The same for table m of the whole plane table t. *)

let p521_cbl_x = new_definition
 `p521_cbl_x t m e = p521_cbl_lx (p521_cbl_n m) (p521_cbl_tab t m) e`;;

let p521_cbl_y = new_definition
 `p521_cbl_y t m e nb = p521_cbl_ly (p521_cbl_n m) (p521_cbl_tab t m) e nb`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary notions for the proof.                                          *)
(* ------------------------------------------------------------------------- *)

(* 16 bytes as a 128-bit word, byte 0 lowest (a balanced join tree). *)

let p521_cbl_join16 = new_definition
 `p521_cbl_join16 (f:num->byte) =
   (word_join
    (word_join
     (word_join (word_join (f 15) (f 14):(16)word)
                (word_join (f 13) (f 12):(16)word):(32)word)
     (word_join (word_join (f 11) (f 10):(16)word)
                (word_join (f 9) (f 8):(16)word):(32)word):(64)word)
    (word_join
     (word_join (word_join (f 7) (f 6):(16)word)
                (word_join (f 5) (f 4):(16)word):(32)word)
     (word_join (word_join (f 3) (f 2):(16)word)
                (word_join (f 1) (f 0):(16)word):(32)word):(64)word):int128)`;;

(* Group q of 16 planes of a table of N entries, as a number. *)

let p521_cbl_grp = new_definition
 `p521_cbl_grp tt N q = (tt DIV 2 EXP (8 * 16 * N * q)) MOD 2 EXP (8 * 16 * N)`;;

(* The vector of plane r of a group gt selected for all 16 lanes (the index  *)
(* bytes of iv).                                                             *)

let p521_cbl_pvec = new_definition
 `p521_cbl_pvec N gt r (iv:int128) =
    usimd16 (\b:byte. p521_cbl_lsel N gt (val b) r) iv`;;

(* The index vectors iv - 32 s (lane by lane) used by the TBL selections. *)

let p521_cbl_ivs = new_definition
 `p521_cbl_ivs (iv:int128) s = usimd16 (\b:byte. word_sub b (word(32 * s))) iv`;;

(* The 16 bytes of one lane (index byte ib) of a group gt after the          *)
(* transposition: unmasked (x), or with mask byte nb and mask pattern pat    *)
(* (one byte per plane of the group).                                        *)

let p521_cbl_xvec = new_definition
 `p521_cbl_xvec N gt (ib:byte) = p521_cbl_join16 (\r. p521_cbl_lsel N gt (val ib) r)`;;

let p521_cbl_bvec = new_definition
 `p521_cbl_bvec N gt (pat:num->byte) (ib:byte) (nb:byte) =
    p521_cbl_join16
     (\r. word_xor (word_and nb (pat r)) (p521_cbl_lsel N gt (val ib) r))`;;

(* Bytes 16 q .. 16 q + 15 of the (masked) entry e of the table tt. *)

let p521_cbl_gvec = new_definition
 `p521_cbl_gvec N tt q e nb =
    p521_cbl_join16 (\r. p521_cbl_lbyte N tt e nb (16 * q + r))`;;

(* ========================================================================= *)
(* Lemmas for cb_lookup: bytes of SIMD words, table chunks, the TBL plane    *)
(* selections and the transposition.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Bytes of usimd16, simd16 and join16 (byte positions 8 * c, c = 0..15).    *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_USIMD16_BYTE =
  let mk k =
    let p = mk_small_numeral(8 * k) in
    let t1 = subst [p,`p:num`]
     `!(f:byte->byte) (x:int128). word_subword (usimd16 f x:int128) (p,8):byte =
            f (word_subword x (p,8))` in
    let tac = REPEAT GEN_TAC THEN REWRITE_TAC[usimd16; usimd8; usimd4; usimd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    prove(t1,tac) in
  map mk (0--15);;

let P521_CBL_SIMD16_BYTE =
  let mk k =
    let p = mk_small_numeral(8 * k) in
    let t1 = subst [p,`p:num`]
     `!(f:byte->byte->byte) (x:int128) (y:int128).
         word_subword (simd16 f x y:int128) (p,8):byte =
         f (word_subword x (p,8)) (word_subword y (p,8))` in
    let tac = REPEAT GEN_TAC THEN REWRITE_TAC[simd16; simd8; simd4; simd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    prove(t1,tac) in
  map mk (0--15);;

let P521_CBL_JOIN16_BYTE =
  let mk k =
    let p = mk_small_numeral(8 * k) and kk = mk_small_numeral k in
    let t1 = subst [p,`p:num`; kk,`k:num`]
     `!f. word_subword (p521_cbl_join16 f) (p,8):byte = f k` in
    let tac = GEN_TAC THEN REWRITE_TAC[p521_cbl_join16] THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    prove(t1,tac) in
  map mk (0--15);;

let P521_CBL_WORD_EQ_BYTES128 = prove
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

let P521_CBL_WORD_EQ_BYTES64 = prove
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

let P521_CBL_BYTE_AND_255 = prove
 (`!x:byte. word_and x (word 255) = x`,
  CONV_TAC WORD_BLAST);;

(* Evaluation of numeral arithmetic and of the conditionals it decides. *)

let CBL_NUMCOND_CONV =
  TOP_DEPTH_CONV(NUM_RED_CONV ORELSEC GEN_REWRITE_CONV I [COND_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Reading chunks and subranges of a byte region.                            *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_READ_CHUNK = prove
 (`!a n t s k.
      read (memory :> bytes(a,n)) s = t /\ k + 16 <= n
      ==> read (memory :> bytes128 (word_add a (word k))) s =
          p521_cbl_chunk t k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cbl_chunk] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P521_CBL_READ_SUBRANGE = prove
 (`!a n t s k l.
      read (memory :> bytes(a,n)) s = t /\ k + l <= n
      ==> read (memory :> bytes(word_add a (word k),l)) s =
          (t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_CBL_READ_GRP = prove
 (`!a N tt s q.
      read (memory :> bytes(a,144 * N)) s = tt /\ q < 9
      ==> read (memory :> bytes(word_add a (word (16 * N * q)),16 * N)) s =
          p521_cbl_grp tt N q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_grp] THEN
  MATCH_MP_TAC P521_CBL_READ_SUBRANGE THEN EXISTS_TAC `144 * N` THEN
  ASM_REWRITE_TAC[ARITH_RULE `16 * N * q + 16 * N = (16 * N) * (q + 1)`;
                  ARITH_RULE `144 * N = (16 * N) * 9`; LE_MULT_LCANCEL] THEN
  ASM_ARITH_TAC);;

let P521_CBL_READ_TAB = prove
 (`!tab t s m.
      read (memory :> bytes(tab,92160)) s = t /\ m < 4
      ==> read (memory :> bytes(word_add tab (word (18432 * m)),
                                144 * p521_cbl_n m)) s =
          p521_cbl_tab t m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_tab] THEN
  MATCH_MP_TAC P521_CBL_READ_SUBRANGE THEN EXISTS_TAC `92160` THEN
  ASM_REWRITE_TAC[p521_cbl_n] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `m < 4 ==> m = 0 \/ m = 1 \/ m = 2 \/ m = 3`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC CBL_NUMCOND_CONV);;

(* ------------------------------------------------------------------------- *)
(* The TBL selections of one plane.                                          *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_JOIN256 = prove
 (`!t k. (word_join (p521_cbl_chunk t (k + 16):int128)
                    (p521_cbl_chunk t k:int128):(256)word) =
         p521_cbl_chunk t k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  REWRITE_TAC[ARITH_RULE `8 * (k + 16) = 8 * k + 128`; EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`t DIV 2 EXP (8 * k)`,`q:num`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_128; DIMINDEX_256; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128; DIMINDEX_256] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 256 = 2 EXP 128 * 2 EXP 128`; MOD_MULT_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let P521_CBL_CHUNK256_BYTE = prove
 (`!t k v. word_subword (p521_cbl_chunk t k:(256)word) (8 * v,8):byte =
           if v < 32 then p521_cbl_chunk t (k + v) else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN COND_CASES_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) WORD_SUBWORD_WORD o lhand o snd) THEN
    ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_256] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_8; DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB];
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_0] THEN
    MATCH_MP_TAC(MESON[MOD_0] `x = 0 ==> x MOD n = 0`) THEN
    MATCH_MP_TAC DIV_LT THEN
    MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `2 EXP dimindex(:256)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP; DIMINDEX_256; ARITH_EQ] THEN
    ASM_ARITH_TAC]);;

let P521_CBL_VAL_SUB32 = prove
 (`!(b:byte) s. s < 8
     ==> val(word_sub b (word(32 * s))) =
         if 32 * s <= val b then val b - 32 * s else val b + (256 - 32 * s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_8] THEN
  SUBGOAL_THEN `val(word(32 * s):byte) = 32 * s` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV]);;

(* The byte of a plane selected by index byte b: the OR of the 4 (or 8)     *)
(* TBL lookups over the 32-byte chunks of the plane at byte K of gt.        *)

let P521_CBL_PLANE_BYTE_TAC n =
  let sub_ths = map (fun s ->
     CONV_RULE NUM_REDUCE_CONV
      (MP (SPECL [`b:byte`; mk_small_numeral s] P521_CBL_VAL_SUB32)
          (ARITH_RULE(mk_binop `(<):num->num->bool` (mk_small_numeral s) `8`))))
     (1--(n/32-1)) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `K + 48 = (K + 32) + 16 /\ K + 80 = (K + 64) + 16 /\
    K + 112 = (K + 96) + 16 /\ K + 144 = (K + 128) + 16 /\
    K + 176 = (K + 160) + 16 /\ K + 208 = (K + 192) + 16 /\
    K + 240 = (K + 224) + 16`] THEN
  REWRITE_TAC[P521_CBL_JOIN256; P521_CBL_CHUNK256_BYTE] THEN
  REWRITE_TAC sub_ths THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SPEC_TAC(`val(b:byte)`,`v:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC CBL_NUMCOND_CONV THEN
  REWRITE_TAC[WORD_OR_0; GSYM ADD_ASSOC; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let P521_CBL_PLANE_BYTE128 = prove
 (`!gt K (b:byte).
     word_or (word_subword (word_join (p521_cbl_chunk gt (K + 112):int128) (p521_cbl_chunk gt (K + 96):int128):(256)word) (8 * val(word_sub b (word 96)),8))
      (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 80):int128) (p521_cbl_chunk gt (K + 64):int128):(256)word) (8 * val(word_sub b (word 64)),8))
       (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 48):int128) (p521_cbl_chunk gt (K + 32):int128):(256)word) (8 * val(word_sub b (word 32)),8))
        (word_subword (word_join (p521_cbl_chunk gt (K + 16):int128) (p521_cbl_chunk gt K:int128):(256)word) (8 * val b,8)))) =
     (if val b < 128 then p521_cbl_chunk gt (K + val b) else word 0:byte)`,
  P521_CBL_PLANE_BYTE_TAC 128);;

let P521_CBL_PLANE_BYTE256 = prove
 (`!gt K (b:byte).
     word_or (word_subword (word_join (p521_cbl_chunk gt (K + 240):int128) (p521_cbl_chunk gt (K + 224):int128):(256)word) (8 * val(word_sub b (word 224)),8))
     (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 208):int128) (p521_cbl_chunk gt (K + 192):int128):(256)word) (8 * val(word_sub b (word 192)),8))
     (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 176):int128) (p521_cbl_chunk gt (K + 160):int128):(256)word) (8 * val(word_sub b (word 160)),8))
     (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 144):int128) (p521_cbl_chunk gt (K + 128):int128):(256)word) (8 * val(word_sub b (word 128)),8))
     (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 112):int128) (p521_cbl_chunk gt (K + 96):int128):(256)word) (8 * val(word_sub b (word 96)),8))
      (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 80):int128) (p521_cbl_chunk gt (K + 64):int128):(256)word) (8 * val(word_sub b (word 64)),8))
       (word_or (word_subword (word_join (p521_cbl_chunk gt (K + 48):int128) (p521_cbl_chunk gt (K + 32):int128):(256)word) (8 * val(word_sub b (word 32)),8))
        (word_subword (word_join (p521_cbl_chunk gt (K + 16):int128) (p521_cbl_chunk gt K:int128):(256)word) (8 * val b,8)))))))) =
     p521_cbl_chunk gt (K + val b):byte`,
  P521_CBL_PLANE_BYTE_TAC 256);;

(* ------------------------------------------------------------------------- *)
(* The plane selections as words.                                            *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_LSEL_256 = prove
 (`!gt r (b:byte).
     p521_cbl_lsel 256 gt (val b) r = p521_cbl_chunk gt (256 * r + val b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cbl_lsel] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let P521_CBL_PLANE128 = prove
 (`!gt r iv.
    word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (128 * r + 112):int128) (p521_cbl_chunk gt (128 * r + 96):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 3))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (128 * r + 80):int128) (p521_cbl_chunk gt (128 * r + 64):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 2))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (128 * r + 48):int128) (p521_cbl_chunk gt (128 * r + 32):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 1))
    (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (128 * r + 16):int128) (p521_cbl_chunk gt (128 * r):int128):(256)word) (8 * val x,8):byte) iv))) =
    p521_cbl_pvec 128 gt r iv`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC P521_CBL_WORD_EQ_BYTES128 THEN
  REWRITE_TAC[WORD_SUBWORD_OR; p521_cbl_pvec; p521_cbl_ivs] THEN
  REWRITE_TAC P521_CBL_USIMD16_BYTE THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[p521_cbl_lsel; P521_CBL_PLANE_BYTE128]);;

let P521_CBL_PLANE256 = prove
 (`!gt r iv.
    word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 240):int128) (p521_cbl_chunk gt (256 * r + 224):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 7))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 208):int128) (p521_cbl_chunk gt (256 * r + 192):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 6))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 176):int128) (p521_cbl_chunk gt (256 * r + 160):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 5))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 144):int128) (p521_cbl_chunk gt (256 * r + 128):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 4))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 112):int128) (p521_cbl_chunk gt (256 * r + 96):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 3))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 80):int128) (p521_cbl_chunk gt (256 * r + 64):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 2))
    (word_or (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 48):int128) (p521_cbl_chunk gt (256 * r + 32):int128):(256)word) (8 * val x,8):byte) (p521_cbl_ivs iv 1))
    (usimd16 (\x. word_subword (word_join (p521_cbl_chunk gt (256 * r + 16):int128) (p521_cbl_chunk gt (256 * r):int128):(256)word) (8 * val x,8):byte) iv))))))) =
    p521_cbl_pvec 256 gt r iv`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC P521_CBL_WORD_EQ_BYTES128 THEN
  REWRITE_TAC[WORD_SUBWORD_OR; p521_cbl_pvec; p521_cbl_ivs] THEN
  REWRITE_TAC P521_CBL_USIMD16_BYTE THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[P521_CBL_LSEL_256; P521_CBL_PLANE_BYTE256]);;

(* The instance for plane r, with the chunk offsets evaluated. *)

let P521_CBL_PLANE_INST n gt r iv =
  let th = if n = 128 then P521_CBL_PLANE128 else P521_CBL_PLANE256 in
  CONV_RULE(LAND_CONV NUM_REDUCE_CONV) (SPECL [gt; mk_small_numeral r; iv] th);;

(* ------------------------------------------------------------------------- *)
(* The index vectors: the results of the SUB_VEC steps.                      *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_IVS_STEP = prove
 (`(!iv. simd16 word_sub iv (word 42702100946941297375796029167908167712) =
         p521_cbl_ivs iv 1) /\
   (!iv s. simd16 word_sub (p521_cbl_ivs iv s)
                  (word 42702100946941297375796029167908167712) =
           p521_cbl_ivs iv (s + 1))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC P521_CBL_WORD_EQ_BYTES128 THEN
  REWRITE_TAC[p521_cbl_ivs] THEN
  REWRITE_TAC P521_CBL_SIMD16_BYTE THEN REWRITE_TAC P521_CBL_USIMD16_BYTE THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let CBL_IVS_CONV =
  DEPTH_CONV((GEN_REWRITE_CONV I [CONJUNCT2 P521_CBL_IVS_STEP] THENC
              RAND_CONV NUM_ADD_CONV) ORELSEC
             GEN_REWRITE_CONV I [CONJUNCT1 P521_CBL_IVS_STEP]);;

(* ------------------------------------------------------------------------- *)
(* The 16 x 16 byte transposition done by the 64 ZIP1/ZIP2 instructions     *)
(* (the same code in all eight group bodies). The planes are in Q16..Q31;    *)
(* lane c of the result (stored at 640 * c) is in the register              *)
(* EL c p521_cbl_zip_outs. The ZIP results are obtained by stepping the      *)
(* code of the first group body (offset 0x348) from variable planes.         *)
(* ------------------------------------------------------------------------- *)

let p521_cbl_zip_outs =
  [`Q27`; `Q30`; `Q29`; `Q22`; `Q4`; `Q16`; `Q18`; `Q28`;
   `Q20`; `Q26`; `Q24`; `Q25`; `Q17`; `Q19`; `Q21`; `Q31`];;

let CBL_ZIPDEF_CONV =
  REWRITE_CONV[word_interleave8; word_interleave4; word_interleave2;
               word_split_lohi] THENC
  DEPTH_CONV DIMINDEX_CONV THENC TOP_DEPTH_CONV let_CONV;;

let P521_CBL_TRANSPOSE =
  let pvars = map (fun k -> mk_var("p"^string_of_int k,`:int128`)) (0--15) in
  let zgoal =
   `!pc (p0:int128) (p1:int128) (p2:int128) (p3:int128) (p4:int128)
        (p5:int128) (p6:int128) (p7:int128) (p8:int128) (p9:int128)
        (p10:int128) (p11:int128) (p12:int128) (p13:int128) (p14:int128)
        (p15:int128).
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\
          read PC s = word(pc + 0x348) /\
          read Q16 s = p0 /\ read Q17 s = p1 /\ read Q18 s = p2 /\
          read Q19 s = p3 /\ read Q20 s = p4 /\ read Q21 s = p5 /\
          read Q22 s = p6 /\ read Q23 s = p7 /\ read Q24 s = p8 /\
          read Q25 s = p9 /\ read Q26 s = p10 /\ read Q27 s = p11 /\
          read Q28 s = p12 /\ read Q29 s = p13 /\ read Q30 s = p14 /\
          read Q31 s = p15)
     (\s. read PC s = word(pc + 0x448))
     (MAYCHANGE [PC] ,,
      MAYCHANGE [Q4; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26;
                 Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE [events])` in
  let _,gls,_ =
    (REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
     CBL_STEPS_TAC P521_HYB_CB_LOOKUP_EXEC (1--64)) ([],zgoal) in
  let asl = map (concl o snd) (fst(hd gls)) in
  let s64 = `s64:armstate` in
  let regval r =
    let rd = mk_comb(mk_comb(`read:(armstate,int128)component->armstate->int128`,r),s64) in
    rhs(find (fun t -> is_eq t && lhs t = rd) asl) in
  let tree16 = rhs(concl(BETA_RULE(SPEC `\r:num. (bb:num->byte) r` p521_cbl_join16))) in
  let mk_tree c =
    let byt k = mk_comb(mk_comb(`word_subword:int128->num#num->byte`, el k pvars),
                        mk_pair(mk_small_numeral(8*c),`8`)) in
    subst (map (fun k -> byt k, mk_comb(`bb:num->byte`,mk_small_numeral k)) (0--15))
          tree16 in
  map (fun c ->
         let e = regval (el c p521_cbl_zip_outs) in
         GENL pvars
          (prove(mk_eq(e,mk_tree c),
                 CONV_TAC(LAND_CONV CBL_ZIPDEF_CONV) THEN
                 CONV_TAC(LAND_CONV(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
                 REFL_TAC)))
      (0--15);;

(* ------------------------------------------------------------------------- *)
(* From the group lanes to the R-form numbers.                               *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_BYTE_DIVMOD = prove
 (`!Q b c. c + 8 <= b
           ==> (word(Q MOD 2 EXP b DIV 2 EXP c):byte) = word(Q DIV 2 EXP c)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN AP_TERM_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_CBL_GRP_LSEL = prove
 (`!tt N q e r.
     r < 16
     ==> p521_cbl_lsel N (p521_cbl_grp tt N q) e r =
         p521_cbl_lsel N tt e (16 * q + r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_cbl_lsel; p521_cbl_grp; p521_cbl_chunk] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P521_CBL_BYTE_DIVMOD o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `N * r + e + 1 <= 16 * N ==> 8 * (N * r + e) + 8 <= 8 * 16 * N`) THEN
    TRANS_TAC LE_TRANS `N * (r + 1)` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ARITH_RULE `16 * N = N * 16`; LE_MULT_LCANCEL] THEN
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]);;

let CBL_SPLIT_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_cbl_lx; p521_cbl_ly; p521_cbl_lbyte] THEN
  CONV_TAC(LAND_CONV(EXPAND_NSUM_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[p521_cbl_xvec; p521_cbl_bvec; p521_cbl_join16] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  SIMP_TAC[P521_CBL_GRP_LSEL; ARITH] THEN
  REWRITE_TAC[p521_cbl_ymask] THEN CONV_TAC CBL_NUMCOND_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[WORD_AND_0; WORD_XOR_0] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
           DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  ARITH_TAC;;

let P521_CBL_LX_SPLIT = prove
 (`!N tt (ib:byte) (nb:byte).
     p521_cbl_lx N tt (val ib) =
     val(p521_cbl_xvec N (p521_cbl_grp tt N 0) ib) +
     2 EXP 128 * val(p521_cbl_xvec N (p521_cbl_grp tt N 1) ib) +
     2 EXP 256 * val(p521_cbl_xvec N (p521_cbl_grp tt N 2) ib) +
     2 EXP 384 * val(p521_cbl_xvec N (p521_cbl_grp tt N 3) ib) +
     2 EXP 512 * val(word_subword
                      (p521_cbl_bvec N (p521_cbl_grp tt N 4)
                         (\r. p521_cbl_ymask (64 + r)) ib nb) (0,64):int64)`,
  CBL_SPLIT_TAC);;

let P521_CBL_LY_SPLIT = prove
 (`!N tt (ib:byte) (nb:byte).
     p521_cbl_ly N tt (val ib) nb =
     val(p521_cbl_bvec N (p521_cbl_grp tt N 5) (\r. p521_cbl_ymask (80 + r)) ib nb) +
     2 EXP 128 * val(p521_cbl_bvec N (p521_cbl_grp tt N 6) (\r. p521_cbl_ymask (80 + r)) ib nb) +
     2 EXP 256 * val(p521_cbl_bvec N (p521_cbl_grp tt N 7) (\r. p521_cbl_ymask (80 + r)) ib nb) +
     2 EXP 384 * val(p521_cbl_bvec N (p521_cbl_grp tt N 8) (\r. p521_cbl_ymask (128 + r)) ib nb) +
     2 EXP 512 * val(word_subword
                      (p521_cbl_bvec N (p521_cbl_grp tt N 4)
                         (\r. p521_cbl_ymask (64 + r)) ib nb) (64,64):int64)`,
  CBL_SPLIT_TAC);;

(* 72-byte reads from 16-byte and 8-byte pieces. *)

let P521_CBL_VAL_BYTES128 = prove
 (`!a s. val(read (memory :> bytes128 a) s) = read (memory :> bytes(a,16)) s`,
  REWRITE_TAC[BYTES128_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_CBL_VAL_BYTES64 = prove
 (`!a s. val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REWRITE_TAC[BYTES64_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_CBL_BYTES72_Y = prove
 (`!a s. read (memory :> bytes(a,72)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s) +
         2 EXP 512 * val(read (memory :> bytes64 (word_add a (word 64))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_CBL_VAL_BYTES128; P521_CBL_VAL_BYTES64] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `72 = 16 + 56 /\ 56 = 16 + 40 /\ 40 = 16 + 24 /\ 24 = 16 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_CBL_SUBWORD_JOIN_LO = WORD_BLAST
 `!(h:int64) (l:int64). word_subword (word_join h l:int128) (0,64):int64 = l`;;

let P521_CBL_BYTES64_LO = prove
 (`!a s. read (memory :> bytes64 a) s =
         word_subword (read (memory :> bytes128 a) s) (0,64)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[P521_CBL_SUBWORD_JOIN_LO]);;

let P521_CBL_BYTES72_X = prove
 (`!a s. read (memory :> bytes(a,72)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s) +
         2 EXP 512 * val(word_subword (read (memory :> bytes128 (word_add a (word 64))) s) (0,64):int64)`,
  REWRITE_TAC[GSYM P521_CBL_BYTES64_LO; P521_CBL_BYTES72_Y]);;

(* ------------------------------------------------------------------------- *)
(* The group bodies: 16 planes of a group selected by TBL (and masked), then *)
(* transposed and stored. Eight straight-line pieces of code:               *)
(*  "AX" pass A (128 entries), an x group (the loop body at 0x80);          *)
(*  "A4" pass A group 4 (x word 8 and y word 8);                            *)
(*  "AY" pass A, a y group (the loop body at 0x980);                        *)
(*  "A8" pass A group 8 (the top y words, then the table pointers);         *)
(* and "BX", "B4", "BY", "B8" the same for pass B (256 entries).            *)
(* ------------------------------------------------------------------------- *)

let cbl_insn off = (!p521_cbl_insn_text).(off / 4);;

let cbl_has_prefix p s =
  String.length s >= String.length p && String.sub s 0 (String.length p) = p;;

let cbl_contains sub s =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0;;

(* "ldp q0, q1, [x2, #32]" -> Some 32, "ldp q0, q1, [x2]" -> Some 0 *)

let cbl_ldp_x2_off s =
  if cbl_has_prefix "ldp q" s && cbl_contains "[x2" s then
    (try let i = String.index s '#' in
         let j = String.index_from s i ']' in
         Some (int_of_string (String.sub s (i + 1) (j - i - 1)))
     with Not_found -> Some 0)
  else None;;

(* The destination of a vector instruction "op vNN.xx, ..." *)

let cbl_vdest s =
  try let i = String.index s ' ' in
      if s.[i + 1] <> 'v' then None else
      let j = String.index_from s (i + 2) '.' in
      Some (int_of_string (String.sub s (i + 2) (j - i - 2)))
  with _ -> None;;

(* The kinds of body: (name, entries, start offset, end offset). *)

let cbl_bodies =
  ["AX",128,0x80,0x48c; "A4",128,0x494,0x980; "AY",128,0x980,0xdcc;
   "A8",128,0xdd4,0x122c;
   "BX",256,0x1280,0x1994; "B4",256,0x199c,0x2180; "BY",256,0x2180,0x28d4;
   "B8",256,0x28dc,0x3034];;

let cbl_kind name = String.sub name 1 1;;

let cbl_body_goal (name,n,off0,off1) =
  let k = cbl_kind name in
  let g = 16 * n in
  let nivs = if n = 128 then 3 else 7 in
  let sp = Printf.sprintf in
  let cat = String.concat in
  let qiv = "read Q8 s = iv" ^
    cat "" (map (fun j -> sp " /\\ read Q%d s = p521_cbl_ivs iv %d" (8 + j) j) (1--nivs)) in
  let masks =
    "read Q5 s = mv /\\ " ^
    "read Q6 s = word_and mv (word 330941282338795054662419226051288299768) /\\ " ^
    "read Q7 s = word_and mv (word 41367660292349381832802403256411037471)" in
  let addr base ofs = if ofs = 0 then base else sp "(word_add %s (word %d))" base ofs in
  let ib c = sp "(word_subword iv (%d,8):byte)" (8 * c)
  and nb c = sp "(word_subword mv (%d,8):byte)" (8 * c) in
  let value c =
    match k with
      "X" -> sp "p521_cbl_xvec %d gt %s" n (ib c)
    | "4" -> sp "p521_cbl_bvec %d gt (\\r. p521_cbl_ymask (64 + r)) %s %s" n (ib c) (nb c)
    | "Y" -> sp "p521_cbl_bvec %d gt (\\r. p521_cbl_ymask (80 + r)) %s %s" n (ib c) (nb c)
    | _ -> sp "p521_cbl_bvec %d gt (\\r. p521_cbl_ymask (128 + r)) %s %s" n (ib c) (nb c) in
  let base = if k = "4" then "o6" else "ob" in
  let qoff c = if k = "4" then 64 + 640 * c else 640 * c in
  let posts =
    map (fun c -> sp "read (memory :> bytes128 %s) s = %s" (addr base (qoff c)) (value c))
        (0--15) @
    (if k = "4" then
       map (fun c -> sp "read (memory :> bytes64 %s) s = (word_subword (%s) (64,64):int64)"
                        (addr base (144 + 640 * c)) (value c)) (0--15)
     else []) in
  let mregs =
    "memory :> bytes128 " ^ addr base (qoff 0) ^
    cat "" (map (fun c -> "; memory :> bytes128 " ^ addr base (qoff c)) (1--15)) ^
    (if k = "4" then
       "] ,, MAYCHANGE [memory :> bytes64 " ^ addr base 144 ^
       cat "" (map (fun c -> "; memory :> bytes64 " ^ addr base (144 + 640 * c)) (1--15))
     else "") in
  let pregs, postregs, chregs =
    match k with
      "X" | "Y" -> "read X3 s = ob", sp "read X3 s = word_add ob (word 16)", "; X3"
    | "4" -> "read X6 s = o6", "read X3 s = word_add o6 (word 80) /\\ read X4 s = word 3",
             "; X3; X4"
    | _ -> if n = 128 then
             "read X3 s = ob /\\ read X6 s = o6 /\\ read X7 s = c7",
             "read X6 s = word_add o6 (word 160) /\\ read X7 s = word_add c7 (word 16)",
             "; X6; X7"
           else "read X3 s = ob", "T", "" in
  let vars = match k with
      "X" -> "pc a ob gt iv" | "Y" -> "pc a ob gt iv mv" | "4" -> "pc a o6 gt iv mv"
    | _ -> if n = 128 then "pc a ob o6 c7 gt iv mv" else "pc a ob gt iv mv" in
  let outlen = if k = "4" then 9752 else 9616 in
  let tm =
    sp "!%s. nonoverlapping (word pc,12360) (%s,%d) ==> ensures arm (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\ read PC s = word(pc + %d) /\\ read X2 s = a /\\ %s /\\ read (memory :> bytes(a,%d)) s = gt /\\ %s%s) (\\s. read PC s = word(pc + %d) /\\ read X2 s = word_add a (word %d) /\\ %s /\\ %s) (MAYCHANGE [PC; X2%s] ,, MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,, MAYCHANGE [%s] ,, MAYCHANGE [events])"
      vars base outlen off0 pregs g qiv (if k = "X" then "" else " /\\ " ^ masks)
      off1 g postregs (cat " /\\ " posts) chregs mregs in
  parse_term tm;;

(* ------------------------------------------------------------------------- *)
(* The extra actions around the steps.                                       *)
(* ------------------------------------------------------------------------- *)

(* Add the chunk facts at byte offsets ks of the group a (size gsize) for    *)
(* the state sname, from the fact read (memory :> bytes(a,gsize)) s = gt.    *)

let CBL_CHUNKS_TAC a gsize gt sname ks (asl,w) =
  let s = mk_var(sname,`:armstate`) in
  let ftm = subst [a,`a:int64`; mk_small_numeral gsize,`n:num`; gt,`t:num`;
                   s,`s:armstate`] `read (memory :> bytes(a,n)) s = t` in
  let fth = snd(find (fun (_,th) -> concl th = ftm) asl) in
  let mk k =
    let ith = SPECL [a; mk_small_numeral gsize; gt; s; mk_small_numeral k]
                    P521_CBL_READ_CHUNK in
    let cnd = rand(lhand(concl ith)) in
    let ith = MP ith (CONJ fth (EQT_ELIM(NUM_REDUCE_CONV cnd))) in
    if k = 0 then REWRITE_RULE[WORD_ADD_0] ith else ith in
  MAP_EVERY (ASSUME_TAC o mk) ks (asl,w);;

let CBL_DISCARD_CHUNKS_TAC =
  DISCARD_MATCHING_ASSUMPTIONS
   [`read (memory :> bytes128 a) s = p521_cbl_chunk t k:int128`];;

let cbl_qreg r = mk_const("Q"^string_of_int r,[]);;

let cbl_regval (asl,w) r sname =
  let rd = mk_comb(mk_comb(`read:(armstate,int128)component->armstate->int128`,
                           cbl_qreg r), mk_var(sname,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = rd) asl)));;

let CBL_ABBREV_PLANES_TAC sname =
  MAP_EVERY (fun r ->
    W(fun (asl,w) ->
      let v = cbl_regval (asl,w) (16 + r) sname in
      ABBREV_TAC(mk_eq(mk_var("cblp"^string_of_int r,`:int128`),v))))
   (0--15);;

(* The body steps, with the actions. *)

let CBL_BODY_STEPS_TAC execth n_ent a gt iv off0 off1 =
  let offs = map (fun i -> 4 * i) ((off0 / 4) -- (off1 / 4 - 1)) in
  let zips = filter (fun ofs -> cbl_has_prefix "zip" (cbl_insn ofs)) offs in
  let zfirst,zlast = if zips = [] then -1,-1 else hd zips,last zips in
  let pre = filter (fun ofs -> zfirst < 0 || ofs < zfirst) offs in
  let lastw r = last (filter (fun ofs -> cbl_vdest (cbl_insn ofs) = Some (16 + r)) pre) in
  let fold_at = mapfilter (fun r -> lastw r, r) (0--15) in
  let gsize = 16 * n_ent in
  let rec tac_from x2off n os =
    match os with
      [] -> ALL_TAC
    | ofs::rest ->
        let txt = cbl_insn ofs in
        let sn = "s"^string_of_int n and sn1 = "s"^string_of_int (n + 1) in
        let ldk = cbl_ldp_x2_off txt in
        let pre_tac =
          (match ldk with
             Some k -> CBL_CHUNKS_TAC a gsize gt sn [x2off + k; x2off + k + 16]
           | None -> ALL_TAC) THEN
          (if ofs = zfirst then CBL_ABBREV_PLANES_TAC sn else ALL_TAC) in
        let post_tac =
          (if ldk <> None then CBL_DISCARD_CHUNKS_TAC else ALL_TAC) THEN
          (if can (assoc ofs) fold_at then
             RULE_ASSUM_TAC(PURE_REWRITE_RULE
               [P521_CBL_PLANE_INST n_ent gt (assoc ofs fold_at) iv])
           else ALL_TAC) THEN
          (if ofs = zlast then RULE_ASSUM_TAC(PURE_REWRITE_RULE P521_CBL_TRANSPOSE)
           else ALL_TAC) in
        let x2off' = if txt = "add x2, x2, #0x400" then x2off + 1024 else x2off in
        pre_tac THEN CBL_SINGLE_STEP_TAC execth sn1 THEN post_tac THEN
        tac_from x2off' (n + 1) rest in
  tac_from 0 0 offs;;

(* The final comparison of the stored lanes with the specification. *)

let P521_CBL_ZX_ZX64 = prove
 (`!x:int64. word_zx (word_zx x:int128):int64 = x`,
  CONV_TAC WORD_BLAST);;

let CBL_BYTENORM_CONV =
  REWRITE_CONV[p521_cbl_xvec; p521_cbl_bvec; p521_cbl_join16; p521_cbl_pvec;
               WORD_SUBWORD_XOR; WORD_SUBWORD_AND] THENC
  REWRITE_CONV P521_CBL_USIMD16_BYTE THENC
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV[p521_cbl_ymask] THENC CBL_NUMCOND_CONV THENC
  DEPTH_CONV WORD_RED_CONV THENC
  TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV THENC
  REWRITE_CONV[WORD_AND_0; WORD_XOR_0; P521_CBL_BYTE_AND_255; P521_CBL_ZX_ZX64];;

let CBL_BODY_POST_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(rhs c) && cbl_has_prefix "cblp" (fst(dest_var(rhs c)))
    then SUBST1_TAC(SYM th) else NO_TAC)) THEN
  REPEAT CONJ_TAC THEN CONV_TAC(BINOP_CONV CBL_BYTENORM_CONV) THEN REFL_TAC;;

let CBL_BODY_TAC (name,n,off0,off1) =
  REWRITE_TAC[fst P521_HYB_CB_LOOKUP_EXEC] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  CBL_BODY_STEPS_TAC P521_HYB_CB_LOOKUP_EXEC n `a:int64` `gt:num` `iv:int128` off0 off1 THEN
  CBL_BODY_POST_TAC;;

let cbl_body_thm name =
  let b = find (fun (n,_,_,_) -> n = name) cbl_bodies in
  time prove(cbl_body_goal b, CBL_BODY_TAC b);;

let P521_CBL_BODY_AX = cbl_body_thm "AX";;
let P521_CBL_BODY_A4 = cbl_body_thm "A4";;
let P521_CBL_BODY_AY = cbl_body_thm "AY";;
let P521_CBL_BODY_A8 = cbl_body_thm "A8";;
let P521_CBL_BODY_BX = cbl_body_thm "BX";;
let P521_CBL_BODY_B4 = cbl_body_thm "B4";;
let P521_CBL_BODY_BY = cbl_body_thm "BY";;
let P521_CBL_BODY_B8 = cbl_body_thm "B8";;

(* ------------------------------------------------------------------------- *)
(* The passes: pass A (a 128-entry table, [0x40,0x122c)) and pass B (the     *)
(* 256-entry table, [0x1234,0x3034)), each the setup, the x loop (4 groups), *)
(* group 4, the y loop (3 groups) and group 8, from the body lemmas.         *)
(* ------------------------------------------------------------------------- *)

let cbl_pass_goal n =
  let sp = Printf.sprintf and cat = String.concat in
  let tsize = 144 * n in
  let off0,off1 = if n = 128 then 0x40,0x122c else 0x1234,0x3034 in
  let ib c = sp "(word_subword iv (%d,8):byte)" (8 * c)
  and nb c = sp "(word_subword mv (%d,8):byte)" (8 * c) in
  let addr ofs = if ofs = 0 then "o6" else sp "(word_add o6 (word %d))" ofs in
  let posts = cat " /\\ " (map (fun c ->
     sp "read (memory :> bytes(%s,72)) s = p521_cbl_lx %d tt (val %s) /\\ read (memory :> bytes(%s,72)) s = p521_cbl_ly %d tt (val %s) %s"
       (addr (640 * c)) n (ib c) (addr (640 * c + 80)) n (ib c) (nb c)) (0--15)) in
  let regs = if n = 128 then " /\\ read X6 s = word_add o6 (word 160) /\\ read X7 s = word_add c7 (word 16)" else "" in
  let chregs = if n = 128 then "PC; X2; X3; X4; X6; X7" else "PC; X2; X3; X4" in
  let qregs = cat "; " (map (fun i -> sp "Q%d" i)
                (if n = 128 then (0--11) @ (16--31) else 0--31)) in
  let mregs = cat "; " (map (fun c -> sp "memory :> bytes(%s,152)" (addr (640 * c))) (0--15)) in
  let tm = sp "!pc a o6 c7 tt iv mv. nonoverlapping (word pc,12360) (o6,9752) /\\ nonoverlapping (a,%d) (o6,9752) ==> ensures arm (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\ read PC s = word(pc + %d) /\\ read X2 s = a /\\ read X6 s = o6 /\\ read X7 s = c7 /\\ read (memory :> bytes(a,%d)) s = tt /\\ read (memory :> bytes128 c7) s = iv /\\ read (memory :> bytes128 (word_add c7 (word 64))) s = mv) (\\s. read PC s = word(pc + %d) /\\ read X2 s = word_add a (word %d)%s /\\ %s) (MAYCHANGE [%s] ,, MAYCHANGE [%s] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [%s] ,, MAYCHANGE [events])"
    tsize off0 tsize off1 tsize regs posts chregs qregs mregs in
  parse_term tm;;

(* The number of the current state s<n> of a goal eventually arm P s<n>. *)

let cbl_state_num (asl,w) =
  let s = fst(dest_var(rand w)) in
  int_of_string (String.sub s 1 (String.length s - 1));;

let cbl_state (asl,w) = rand w;;

(* The value v of the fact read c s = v in the current state. *)

let cbl_read_val c (asl,w) =
  let s = cbl_state (asl,w) in
  let tm = mk_comb(list_mk_icomb "read" [c],s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = tm) asl)));;

(* Normalize the word_add offsets in all assumptions. *)

let CBL_NORM_ADDR_TAC =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV));;

(* Add the group fact read (memory :> bytes(a + 16 n q,16 n)) s = grp tt n q *)

let CBL_GRP_TAC n q (asl,w) =
  let s = cbl_state (asl,w) in
  let th = SPECL [`a:int64`; mk_small_numeral n; `tt:num`; s; mk_small_numeral q]
                 P521_CBL_READ_GRP in
  let th = CONV_RULE(NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0]) th in
  (MP_TAC th THEN ANTS_TAC THENL
    [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) (asl,w);;

let CBL_DISCARD_GRP_TAC =
  DISCARD_MATCHING_ASSUMPTIONS
   [`read (memory :> bytes(a,k)) s = p521_cbl_grp t n q`];;

(* Use a body lemma at the current state. *)

let CBL_HYP_TAC =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);;

let CBL_LEMMA_STEP_TAC execth th insts (asl,w) =
  let n = cbl_state_num (asl,w) in
  let sv = "s"^string_of_int(n+1) in
  let th' = REWRITE_RULE[fst execth; SOME_FLAGS] (ISPECL insts th) in
  (MP_TAC th' THEN
   (if is_imp(concl th') &&
       not (is_comb(fst(dest_imp(concl th'))) &&
            name_of(fst(strip_comb(fst(dest_imp(concl th'))))) = "ensures")
    then ANTS_TAC THENL [CBL_HYP_TAC; ALL_TAC] else ALL_TAC) THEN
   ARM_BIGSTEP_TAC execth sv) (asl,w);;

let CBL_BODY_STEP_TAC execth n kind q (asl,w) =
  let th = match n,kind with
      128,"X" -> P521_CBL_BODY_AX | 128,"4" -> P521_CBL_BODY_A4
    | 128,"Y" -> P521_CBL_BODY_AY | 128,_ -> P521_CBL_BODY_A8
    | _,"X" -> P521_CBL_BODY_BX | _,"4" -> P521_CBL_BODY_B4
    | _,"Y" -> P521_CBL_BODY_BY | _ -> P521_CBL_BODY_B8 in
  let x2 = cbl_read_val `X2` (asl,w) in
  let x3 () = cbl_read_val `X3` (asl,w) in
  let grp = list_mk_icomb "p521_cbl_grp" [`tt:num`; mk_small_numeral n; mk_small_numeral q] in
  let insts = match kind with
      "X" -> [`pc:num`; x2; x3(); grp; `iv:int128`]
    | "4" -> [`pc:num`; x2; `o6:int64`; grp; `iv:int128`; `mv:int128`]
    | "Y" -> [`pc:num`; x2; x3(); grp; `iv:int128`; `mv:int128`]
    | _ -> if n = 128 then
             [`pc:num`; x2; x3(); `o6:int64`; `c7:int64`; grp; `iv:int128`; `mv:int128`]
           else [`pc:num`; x2; x3(); grp; `iv:int128`; `mv:int128`] in
  CBL_LEMMA_STEP_TAC execth th insts (asl,w);;

(* One group: the group fact, the body, cleanup and address normalization. *)

let CBL_GROUP_TAC execth n kind q =
  CBL_GRP_TAC n q THEN
  CBL_BODY_STEP_TAC execth n kind q THEN
  CBL_DISCARD_GRP_TAC THEN CBL_NORM_ADDR_TAC;;

(* The loop tail subs x4 / b.ne *)

let CBL_LOOPTAIL_TAC execth =
  W(fun (asl,w) -> let k = cbl_state_num (asl,w) in
       CBL_STEPS_TAC execth ((k+1)--(k+2)));;

(* The final 72-byte facts from the bytes128 / bytes64 facts. *)

let CBL_PASS_POST_TAC =
  let is_lx tm = try name_of(fst(strip_comb(rhs tm))) = "p521_cbl_lx" with _ -> false
  and is_ly tm = try name_of(fst(strip_comb(rhs tm))) = "p521_cbl_ly" with _ -> false in
  let tac72 (asl,w) =
    if is_lx w then
     (GEN_REWRITE_TAC LAND_CONV [P521_CBL_BYTES72_X] THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_ACCEPT_TAC P521_CBL_LX_SPLIT) (asl,w)
    else if is_ly w then
     (GEN_REWRITE_TAC LAND_CONV [P521_CBL_BYTES72_Y] THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_ACCEPT_TAC P521_CBL_LY_SPLIT) (asl,w)
    else FIRST_ASSUM ACCEPT_TAC (asl,w) in
  REPEAT CONJ_TAC THEN tac72;;

let CBL_PASS_TAC n =
  let ex = P521_HYB_CB_LOOKUP_EXEC in
  let nsetup = if n = 128 then 16 else 19 in
  REWRITE_TAC[fst ex; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  CBL_STEPS_TAC ex (1--nsetup) THEN
  RULE_ASSUM_TAC(CONV_RULE CBL_IVS_CONV) THEN
  MAP_EVERY (fun q -> CBL_GROUP_TAC ex n "X" q THEN CBL_LOOPTAIL_TAC ex) (0--3) THEN
  CBL_GROUP_TAC ex n "4" 4 THEN
  MAP_EVERY (fun q -> CBL_GROUP_TAC ex n "Y" q THEN CBL_LOOPTAIL_TAC ex) (5--7) THEN
  CBL_GROUP_TAC ex n "8" 8 THEN
  ENSURES_FINAL_STATE_TAC THEN CBL_PASS_POST_TAC;;

let P521_CBL_PASS_A = time prove(cbl_pass_goal 128, CBL_PASS_TAC 128);;

let P521_CBL_PASS_B = time prove(cbl_pass_goal 256, CBL_PASS_TAC 256);;

(* ------------------------------------------------------------------------- *)
(* The core [0x10,0x3034): three passes A (tables 0..2) and pass B (table 3) *)
(* ------------------------------------------------------------------------- *)

let cbl_out_addr ofs =
  if ofs = 0 then "out" else Printf.sprintf "(word_add out (word %d))" ofs;;

let cbl_ctl_addr ofs =
  if ofs = 0 then "ctl" else Printf.sprintf "(word_add ctl (word %d))" ofs;;

let cbl_ctl_pre =
  String.concat " /\\ "
   (map (fun m -> Printf.sprintf "read (memory :> bytes128 %s) s = iv%d"
                    (cbl_ctl_addr (16 * m)) m) (0--3) @
    map (fun m -> Printf.sprintf "read (memory :> bytes128 %s) s = mv%d"
                    (cbl_ctl_addr (64 + 16 * m)) m) (0--3));;

let cbl_out_posts =
  let sp = Printf.sprintf in
  String.concat " /\\ "
   (List.concat (map (fun m -> List.concat (map (fun c ->
      let ib = sp "(word_subword iv%d (%d,8):byte)" m (8 * c)
      and nb = sp "(word_subword mv%d (%d,8):byte)" m (8 * c) in
      [sp "read (memory :> bytes(%s,72)) s = p521_cbl_x t %d (val %s)"
          (cbl_out_addr (640 * c + 160 * m)) m ib;
       sp "read (memory :> bytes(%s,72)) s = p521_cbl_y t %d (val %s) %s"
          (cbl_out_addr (640 * c + 160 * m + 80)) m ib nb]) (0--15))) (0--3)));;

let cbl_out_regions =
  String.concat "; "
   (List.concat (map (fun m -> map (fun c ->
      Printf.sprintf "memory :> bytes(%s,152)" (cbl_out_addr (640 * c + 160 * m)))
     (0--15)) (0--3)));;

let cbl_core_goal () =
  parse_term (Printf.sprintf
   "!out ctl tab t iv0 iv1 iv2 iv3 mv0 mv1 mv2 mv3 pc.
      nonoverlapping (word pc,12360) (out,10240) /\\
      nonoverlapping (tab,92160) (out,10240) /\\
      nonoverlapping (ctl,128) (out,10240)
      ==> ensures arm
           (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\
                read PC s = word(pc + 16) /\\
                C_ARGUMENTS [out; ctl; tab] s /\\
                read (memory :> bytes(tab,92160)) s = t /\\ %s)
           (\\s. read PC s = word(pc + 12340) /\\ %s)
           (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7] ,,
            MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11;
                       Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21;
                       Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
            MAYCHANGE [%s])"
   cbl_ctl_pre cbl_out_posts cbl_out_regions);;

(* The table fact for pass m: the planes of table m at tab + 18432 m. *)

let CBL_TAB_TAC m (asl,w) =
  let s = cbl_state (asl,w) in
  let th = SPECL [`tab:int64`; `t:num`; s; mk_small_numeral m] P521_CBL_READ_TAB in
  let th = CONV_RULE(REWRITE_CONV[p521_cbl_n] THENC CBL_NUMCOND_CONV THENC
                     REWRITE_CONV[WORD_ADD_0]) th in
  (MP_TAC th THEN ANTS_TAC THENL
    [REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) (asl,w);;

let CBL_DISCARD_TAB_TAC =
  DISCARD_MATCHING_ASSUMPTIONS
   [`read (memory :> bytes(a,k)) s = p521_cbl_tab t m`];;

let CBL_PASS_STEP_TAC m (asl,w) =
  let ex = P521_HYB_CB_LOOKUP_EXEC in
  let th = if m < 3 then P521_CBL_PASS_A else P521_CBL_PASS_B in
  let x2 = cbl_read_val `X2` (asl,w) and x6 = cbl_read_val `X6` (asl,w)
  and x7 = cbl_read_val `X7` (asl,w) in
  let tt = list_mk_icomb "p521_cbl_tab" [`t:num`; mk_small_numeral m] in
  let iv = mk_var("iv"^string_of_int m,`:int128`)
  and mv = mk_var("mv"^string_of_int m,`:int128`) in
  let th' = CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
              (ISPECL [`pc:num`; x2; x6; x7; tt; iv; mv] th) in
  CBL_LEMMA_STEP_TAC ex th' [] (asl,w);;

let CBL_CORE_TAC =
  let ex = P521_HYB_CB_LOOKUP_EXEC in
  REWRITE_TAC[fst ex; SOME_FLAGS; C_ARGUMENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  CBL_STEPS_TAC ex (1--12) THEN
  MAP_EVERY (fun m ->
    CBL_TAB_TAC m THEN CBL_PASS_STEP_TAC m THEN
    CBL_DISCARD_TAB_TAC THEN CBL_NORM_ADDR_TAC THEN
    (if m < 3 then CBL_LOOPTAIL_TAC ex else ALL_TAC)) (0--3) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[p521_cbl_x; p521_cbl_y; p521_cbl_n] THEN
  CONV_TAC CBL_NUMCOND_CONV THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let P521_CBL_CORE = time prove(cbl_core_goal (), CBL_CORE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The routine: save d8..d15 below SP, the core, restore and return.         *)
(* ------------------------------------------------------------------------- *)

let cbl_main_goal_gen regions =
  parse_term (Printf.sprintf
   "!out ctl tab t iv0 iv1 iv2 iv3 mv0 mv1 mv2 mv3 pc stackpointer returnaddress.
      aligned 16 stackpointer /\\
      nonoverlapping (word pc,12360) (out,10240) /\\
      nonoverlapping (tab,92160) (out,10240) /\\
      nonoverlapping (ctl,128) (out,10240) /\\
      nonoverlapping (word_sub stackpointer (word 64),64) (word pc,12360) /\\
      nonoverlapping (word_sub stackpointer (word 64),64) (out,10240) /\\
      nonoverlapping (word_sub stackpointer (word 64),64) (tab,92160) /\\
      nonoverlapping (word_sub stackpointer (word 64),64) (ctl,128)
      ==> ensures arm
           (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\
                read PC s = word pc /\\
                read SP s = stackpointer /\\
                read X30 s = returnaddress /\\
                C_ARGUMENTS [out; ctl; tab] s /\\
                read (memory :> bytes(tab,92160)) s = t /\\ %s)
           (\\s. read PC s = returnaddress /\\ %s)
           (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7] ,,
            MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                       Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29;
                       Q30; Q31] ,,
            MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
            MAYCHANGE [%s] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)])"
   cbl_ctl_pre cbl_out_posts regions);;

let cbl_main_goal () = cbl_main_goal_gen cbl_out_regions;;

let P521_HYB_CB_LOOKUP_CORRECT = time prove
 (cbl_main_goal (),
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(4,4) P521_HYB_CB_LOOKUP_EXEC
    P521_CBL_CORE `[D8; D9; D10; D11; D12; D13; D14; D15]` 64);;

(* The same with the whole output buffer in the frame (bytes 152..159 of each *)
(* 160-byte slot are in fact never written). Cheaper for callers.           *)

let P521_HYB_CB_LOOKUP_CORRECT_COARSE =
  let th = P521_HYB_CB_LOOKUP_CORRECT in
  time prove
   (cbl_main_goal_gen "memory :> bytes(out,10240)",
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (rand(snd(dest_imp(snd(strip_forall(concl th)))))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
      SUBSUMED_MAYCHANGE_TAC;
      ASM_SIMP_TAC[th]]);;

(* ------------------------------------------------------------------------- *)
(* For callers: the lookup writes 72 bytes per R-form (words 0..8); the     *)
(* value and the carried property of an 80-byte R-form only depend on them. *)
(* ------------------------------------------------------------------------- *)

let P521_CBL_HYB_LOW576 = prove
 (`!m. p521_hyb_val (m MOD 2 EXP 576) = p521_hyb_val m /\
       (p521_hyb_carried (m MOD 2 EXP 576) <=> p521_hyb_carried m)`,
  GEN_TAC THEN
  SUBGOAL_THEN `m MOD 2 EXP 576 = lowdigits m 9` SUBST1_TAC THENL
   [REWRITE_TAC[lowdigits] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= 8
        ==> bigdigit (lowdigits m 9) (p521_hyb_rword k) =
            bigdigit m (p521_hyb_rword k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[BIGDIGIT_LOWDIGITS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[p521_hyb_rword] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p521_hyb_val; p521_hyb_carried; p521_hyb_limb] THEN
  ASM_SIMP_TAC[ARITH; ARITH_RULE `!k. k <= 7 ==> k <= 8`]);;

let P521_CBL_READ80_MOD = prove
 (`!p s. read (memory :> bytes(p,80)) s MOD 2 EXP 576 =
         read (memory :> bytes(p,72)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `576 = 8 * 72`; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `MIN 80 72 = 72`]);;

let P521_CBL_READ80 = prove
 (`!p s. p521_hyb_val (read (memory :> bytes(p,80)) s) =
         p521_hyb_val (read (memory :> bytes(p,72)) s) /\
         (p521_hyb_carried (read (memory :> bytes(p,80)) s) <=>
          p521_hyb_carried (read (memory :> bytes(p,72)) s))`,
  REWRITE_TAC[GSYM P521_CBL_READ80_MOD; P521_CBL_HYB_LOW576]);;

(* ------------------------------------------------------------------------- *)
(* The table side: R-forms of numbers and the byte planes of a list of pairs *)
(* (x,y); the lanes of the planes are the R-forms of x, y and p_521 - y.     *)
(* ------------------------------------------------------------------------- *)

(* Limb k of z in radix 2^58 (the top limb 8 takes the rest). *)

let p521_cbl_rlimb = new_definition
 `p521_cbl_rlimb z k =
    if k < 8 then (z DIV 2 EXP (58 * k)) MOD 2 EXP 58 else z DIV 2 EXP 464`;;

(* The 72-byte R-form with limbs f k: word p521_hyb_rword k = 8 * f k. *)

let p521_cbl_rwords = new_definition
 `p521_cbl_rwords (f:num->num) =
    bignum_of_wordlist
     [word(8 * f 0); word(8 * f 5); word(8 * f 1); word(8 * f 6);
      word(8 * f 2); word(8 * f 7); word(8 * f 3); word(8 * f 8);
      word(8 * f 4)]`;;

let p521_cbl_rform = new_definition
 `p521_cbl_rform z = p521_cbl_rwords (p521_cbl_rlimb z)`;;

(* The R-form of p_521 - z for z < 2^521, limb by limb (no borrows). *)

let p521_cbl_rnform = new_definition
 `p521_cbl_rnform z =
    p521_cbl_rwords (\k. (if k < 8 then 2 EXP 58 - 1 else 2 EXP 57 - 1) -
                         p521_cbl_rlimb z k)`;;

let P521_CBL_RLIMB_BOUND = prove
 (`!z k. z < 2 EXP 521
         ==> p521_cbl_rlimb z k < 2 EXP 58 /\
             (8 <= k ==> p521_cbl_rlimb z k < 2 EXP 57)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p521_cbl_rlimb] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONJ_TAC THEN TRY DISCH_TAC THEN
  TRANS_TAC LTE_TRANS `2 EXP 521` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let cbl_rword_inv = [0;2;4;6;8;1;3;5;7];;

let P521_CBL_RWORDS_DIGIT = prove
 (`!f k. (!j. j <= 8 ==> f j < 2 EXP 61) /\ k <= 8
         ==> bigdigit (p521_cbl_rwords f) (p521_hyb_rword k) = 8 * f k`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[p521_hyb_rword; p521_cbl_rwords] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
  FIRST_X_ASSUM(fun th ->
   W(fun (asl,w) ->
     let k = rand(rand(lhand w)) in
     MP_TAC(SPEC k th))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_CBL_RWORDS_BOUND = prove
 (`!f. p521_cbl_rwords f < 2 EXP 576`,
  GEN_TAC THEN REWRITE_TAC[p521_cbl_rwords] THEN
  MP_TAC(ISPEC `[word(8 * f 0); word(8 * f 5); word(8 * f 1); word(8 * f 6);
                 word(8 * f 2); word(8 * f 7); word(8 * f 3); word(8 * f 8);
                 word(8 * f 4):int64]` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* Value and carried property of an R-form with limbs f. *)

let P521_CBL_RWORDS_HYB = prove
 (`!f. (!j. j < 8 ==> f j < 2 EXP 58) /\ f 8 < 2 EXP 57
       ==> p521_hyb_carried (p521_cbl_rwords f) /\
           p521_hyb_val (p521_cbl_rwords f) =
           f 0 + 2 EXP 58 * f 1 + 2 EXP 116 * f 2 + 2 EXP 174 * f 3 +
           2 EXP 232 * f 4 + 2 EXP 290 * f 5 + 2 EXP 348 * f 6 +
           2 EXP 406 * f 7 + 2 EXP 464 * f 8`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j <= 8 ==> f j < 2 EXP 61` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j < 8` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      SUBGOAL_THEN `j = 8` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `f 8 < 2 EXP 57` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= 8 ==> p521_hyb_limb (p521_cbl_rwords f) k = f k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p521_hyb_limb] THEN
    ASM_SIMP_TAC[P521_CBL_RWORDS_DIGIT] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p521_hyb_carried; p521_hyb_val] THEN
  ASM_SIMP_TAC[P521_CBL_RWORDS_DIGIT; ARITH; ARITH_RULE `!k. k <= 7 ==> k <= 8`] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[MOD_MULT; ARITH_EQ];
    UNDISCH_TAC `!j. j < 8 ==> f j < 2 EXP 58` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ARITH_TAC;
    UNDISCH_TAC `!j. j < 8 ==> f j < 2 EXP 58` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
    UNDISCH_TAC `f 8 < 2 EXP 57` THEN ARITH_TAC]);;

let P521_CBL_RLIMB_SUM = prove
 (`!z. p521_cbl_rlimb z 0 + 2 EXP 58 * p521_cbl_rlimb z 1 +
       2 EXP 116 * p521_cbl_rlimb z 2 + 2 EXP 174 * p521_cbl_rlimb z 3 +
       2 EXP 232 * p521_cbl_rlimb z 4 + 2 EXP 290 * p521_cbl_rlimb z 5 +
       2 EXP 348 * p521_cbl_rlimb z 6 + 2 EXP 406 * p521_cbl_rlimb z 7 +
       2 EXP 464 * p521_cbl_rlimb z 8 = z`,
  GEN_TAC THEN
  MP_TAC(SPECL [`2 EXP 58`; `z:num`; `8`] DIGITSUM_WORKS_GEN) THEN
  SUBGOAL_THEN `{i | i < 8} = 0..7` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(LAND_CONV EXPAND_NSUM_CONV)) THEN
  REWRITE_TAC[p521_cbl_rlimb; GSYM EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`z:num`; `2 EXP 464`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_CBL_RFORM_HYB = prove
 (`!z. z < 2 EXP 521
       ==> p521_hyb_carried (p521_cbl_rform z) /\
           p521_hyb_val (p521_cbl_rform z) = z`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p521_cbl_rform] THEN
  MP_TAC(SPEC `p521_cbl_rlimb z` P521_CBL_RWORDS_HYB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[P521_CBL_RLIMB_BOUND; LE_REFL]; ALL_TAC] THEN
  SIMP_TAC[P521_CBL_RLIMB_SUM]);;

let P521_CBL_RNFORM_HYB = prove
 (`!z. z < 2 EXP 521
       ==> p521_hyb_carried (p521_cbl_rnform z) /\
           p521_hyb_val (p521_cbl_rnform z) = (2 EXP 521 - 1) - z`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p521_cbl_rnform] THEN
  MP_TAC(ISPEC `\k. (if k < 8 then 2 EXP 58 - 1 else 2 EXP 57 - 1) -
                     p521_cbl_rlimb z k` P521_CBL_RWORDS_HYB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `z:num` P521_CBL_RLIMB_SUM) THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`z:num`; mk_small_numeral k] P521_CBL_RLIMB_BOUND))
            (0--8) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The 144 bytes of an entry (x,y): the x R-form (bytes 0..71), the y word 8  *)
(* (bytes 72..79 = bytes 64..71 of the y R-form) and the y words 0..7.        *)

let p521_cbl_ebyte = new_definition
 `p521_cbl_ebyte (p:num#num) b =
    (word(if b < 72 then p521_cbl_rform (FST p) DIV 2 EXP (8 * b)
          else p521_cbl_rform (SND p) DIV
               2 EXP (8 * (if b < 80 then b - 8 else b - 80))):byte)`;;

let p521_cbl_lconcat = define
 `p521_cbl_lconcat ([]:(A list)list) = [] /\
  p521_cbl_lconcat (CONS (h:A list) t) = APPEND h (p521_cbl_lconcat t)`;;

(* The byte planes of a table l: byte b of entry e at N * b + e. *)

let p521_cbl_planes = new_definition
 `p521_cbl_planes (l:(num#num)list) =
    p521_cbl_lconcat
     (MAP (\b. MAP (\p. p521_cbl_ebyte p b) l) (list_of_seq (\b. b) 144))`;;

let P521_CBL_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (p521_cbl_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[p521_cbl_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let P521_CBL_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (p521_cbl_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; p521_cbl_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let P521_CBL_LENGTH_PLANES = prove
 (`!l. LENGTH(p521_cbl_planes l) = 144 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[p521_cbl_planes] THEN
  MP_TAC(ISPECL [`LENGTH(l:(num#num)list)`;
                 `MAP (\b. MAP (\p. p521_cbl_ebyte p b) (l:(num#num)list))
                      (list_of_seq (\b. b) 144)`] P521_CBL_LENGTH_LCONCAT) THEN
  REWRITE_TAC[ALL_MAP; o_DEF; LENGTH_MAP; ALL_T; LENGTH_LIST_OF_SEQ] THEN
  DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let P521_CBL_EL_PLANES = prove
 (`!l b e. b < 144 /\ e < LENGTH l
           ==> EL (LENGTH l * b + e) (p521_cbl_planes l) =
               p521_cbl_ebyte (EL e l) b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_planes] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P521_CBL_EL_LCONCAT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_MAP; o_DEF; LENGTH_MAP; ALL_T; LENGTH_LIST_OF_SEQ];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let P521_CBL_NUM_OF_BYTELIST_BYTE = prove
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

let P521_CBL_CHUNK_BYTELIST = prove
 (`!l k. k < LENGTH l ==> (p521_cbl_chunk (num_of_bytelist l) k:byte) = EL k l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_chunk] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ASM_SIMP_TAC[P521_CBL_NUM_OF_BYTELIST_BYTE; WORD_VAL]);;

let P521_CBL_LSEL_PLANES = prove
 (`!l e b. e < LENGTH l /\ b < 144
           ==> p521_cbl_lsel (LENGTH l) (num_of_bytelist (p521_cbl_planes l)) e b =
               p521_cbl_ebyte (EL e l) b`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[p521_cbl_lsel] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P521_CBL_CHUNK_BYTELIST o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[P521_CBL_LENGTH_PLANES] THEN
    TRANS_TAC LTE_TRANS `LENGTH(l:(num#num)list) * (b + 1)` THEN
    CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `144 * n = n * 144`; LE_MULT_LCANCEL] THEN
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[P521_CBL_EL_PLANES]]);;

(* Bytes of a number as a digit sum. *)

let P521_CBL_BYTESUM = prove
 (`!n. n < 2 EXP 576
       ==> nsum (0..71) (\b. 2 EXP (8 * b) * (n DIV 2 EXP (8 * b)) MOD 256) = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`256`; `n:num`; `72`] DIGITSUM_WORKS) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
                  UNDISCH_TAC `n < 2 EXP 576` THEN CONV_TAC NUM_REDUCE_CONV THEN
                  REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{i | i < 72} = 0..71` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let P521_CBL_LX_PLANES = prove
 (`!l e. e < LENGTH l
         ==> p521_cbl_lx (LENGTH l) (num_of_bytelist (p521_cbl_planes l)) e =
             p521_cbl_rform (FST(EL e l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_lx; p521_cbl_rform] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP P521_CBL_BYTESUM
    (SPEC `p521_cbl_rlimb (FST(EL e (l:(num#num)list)))` P521_CBL_RWORDS_BOUND))] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_CBL_LSEL_PLANES; ARITH_RULE `x <= 71 ==> x < 144`] THEN
  REWRITE_TAC[p521_cbl_ebyte; p521_cbl_rform] THEN
  ASM_SIMP_TAC[ARITH_RULE `x <= 71 ==> x < 72`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_CBL_LY_PLANES = prove
 (`!l e. e < LENGTH l
         ==> p521_cbl_ly (LENGTH l) (num_of_bytelist (p521_cbl_planes l)) e (word 0) =
             p521_cbl_rform (SND(EL e l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_ly; p521_cbl_lbyte; p521_cbl_rform] THEN
  REWRITE_TAC[WORD_AND_0; WORD_XOR_0] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP P521_CBL_BYTESUM
    (SPEC `p521_cbl_rlimb (SND(EL e (l:(num#num)list)))` P521_CBL_RWORDS_BOUND))] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_XOR_0; WORD_AND_0] THEN
  W(fun (asl,w) ->
    let tm = find_term (fun t -> is_comb t && is_comb(rator t) &&
              (try fst(dest_const(fst(strip_comb t))) = "p521_cbl_lsel" with _ -> false)) w in
    MP_TAC(PART_MATCH (lhand o rand) P521_CBL_LSEL_PLANES tm)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[p521_cbl_ebyte; p521_cbl_rform] THEN
  ASM_CASES_TAC `x < 64` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `x < 64 ==> ~(x + 80 < 72) /\ ~(x + 80 < 80) /\ (x + 80) - 80 = x`;
               ARITH_RULE `~(x < 64) /\ x <= 71 ==> ~(x + 8 < 72) /\ x + 8 < 80 /\ (x + 8) - 8 = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The negated lane: limb by limb, 2^58 - 1 - z (2^57 - 1 - z for limb 8)  *)
(* is z XOR the mask, so byte x of the R-form of p_521 - y is byte x of    *)
(* the R-form of y XOR the y mask of the plane read for byte x.           *)

let P521_CBL_COMP64 = prove
 (`(!d. d < 2 EXP 58
        ==> (word(8 * (288230376151711743 - d)):int64) =
            word_xor (word 2305843009213693944) (word(8 * d))) /\
   (!d. d < 2 EXP 57
        ==> (word(8 * (144115188075855871 - d)):int64) =
            word_xor (word 1152921504606846968) (word(8 * d)))`,
  CONJ_TAC THEN
  (X_GEN_TAC `d:num` THEN DISCH_TAC THEN
   REWRITE_TAC[WORD_MUL; WORD_SUB] THEN
   ASM_SIMP_TAC[ARITH_RULE `d < 2 EXP 58 ==> d <= 288230376151711743`;
                ARITH_RULE `d < 2 EXP 57 ==> d <= 144115188075855871`] THEN
   SUBGOAL_THEN `val(word d:int64) = d` MP_TAC THENL
    [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
     SPEC_TAC(`word d:int64`,`w:int64`) THEN GEN_TAC THEN
     DISCH_THEN(SUBST_ALL_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
     SPEC_TAC(`w:int64`,`w:int64`) THEN CONV_TAC BITBLAST_RULE]));;

let P521_CBL_BYTE_WORDLIST = prove
 (`!L x. x < 8 * LENGTH L
         ==> (word(bignum_of_wordlist L DIV 2 EXP (8 * x)):byte) =
             word_subword (EL (x DIV 8) L:int64) (8 * (x MOD 8),8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_SUBWORD; DIMINDEX_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MIN_CONV) THEN
  SUBGOAL_THEN `x DIV 8 < LENGTH(L:int64 list)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BIGDIGIT_BIGNUM_OF_WORDLIST] THEN
  REWRITE_TAC[bigdigit] THEN
  MP_TAC(SPECL [`x:num`; `8`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`x MOD 8`,`r:num`) THEN SPEC_TAC(`x DIV 8`,`j:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `8 * (j * 8 + r) = 64 * j + 8 * r`; EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`bignum_of_wordlist L DIV 2 EXP (64 * j)`,`a:num`) THEN GEN_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_CBL_BYTE_WORDLIST9 = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8:int64 x.
        x < 72
        ==> (word(bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8] DIV
                  2 EXP (8 * x)):byte) =
            word_subword (EL (x DIV 8) [w0;w1;w2;w3;w4;w5;w6;w7;w8])
                         (8 * (x MOD 8),8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P521_CBL_BYTE_WORDLIST THEN
  REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

let P521_CBL_NEG_BYTE = prove
 (`!y x. y < 2 EXP 521 /\ x < 72
         ==> word_xor (p521_cbl_ymask (if x < 64 then x + 80 else x + 8))
                      (word(p521_cbl_rform y DIV 2 EXP (8 * x)):byte) =
             word(p521_cbl_rnform y DIV 2 EXP (8 * x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. p521_cbl_rlimb y k < 2 EXP 58` ASSUME_TAC THENL
   [ASM_MESON_TAC[P521_CBL_RLIMB_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `p521_cbl_rlimb y 8 < 2 EXP 57` ASSUME_TAC THENL
   [ASM_MESON_TAC[P521_CBL_RLIMB_BOUND; LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[p521_cbl_rform; p521_cbl_rnform; p521_cbl_rwords] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_LT_CONV) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[P521_CBL_COMP64; P521_CBL_BYTE_WORDLIST9] THEN
  UNDISCH_TAC `x < 72` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY (fun k ->
    let v = mk_var("w"^string_of_int k,`:int64`) in
    SPEC_TAC(mk_comb(`word:num->int64`,
                     mk_binop `( * ):num->num->num` `8`
                       (mk_comb(`p521_cbl_rlimb y`,mk_small_numeral k))),v))
    (0--8) THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`x:num`,`x:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[p521_cbl_ymask] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[WORD_SUBWORD_XOR] THEN CONV_TAC WORD_REDUCE_CONV);;

let P521_CBL_RNFORM_BOUND = prove
 (`!z. p521_cbl_rnform z < 2 EXP 576`,
  REWRITE_TAC[p521_cbl_rnform; P521_CBL_RWORDS_BOUND]);;

let P521_CBL_EBYTE_Y = prove
 (`!p x. x < 72
         ==> p521_cbl_ebyte p (if x < 64 then x + 80 else x + 8) =
             word(p521_cbl_rform (SND p) DIV 2 EXP (8 * x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_cbl_ebyte] THEN
  ASM_CASES_TAC `x < 64` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `x < 64 ==> ~(x + 80 < 72) /\ ~(x + 80 < 80) /\ (x + 80) - 80 = x`;
               ARITH_RULE `~(x < 64) /\ x < 72 ==> ~(x + 8 < 72) /\ x + 8 < 80 /\ (x + 8) - 8 = x`]);;

let P521_CBL_AND255 = prove
 (`!m:byte. word_and (word 255) m = m`,
  CONV_TAC WORD_BLAST);;

let P521_CBL_LYN_PLANES = prove
 (`!l e. e < LENGTH l /\ SND(EL e l) < 2 EXP 521
         ==> p521_cbl_ly (LENGTH l) (num_of_bytelist (p521_cbl_planes l)) e (word 255) =
             p521_cbl_rnform (SND(EL e l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_cbl_ly; p521_cbl_lbyte; P521_CBL_AND255] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP P521_CBL_BYTESUM
    (SPEC `SND(EL e (l:(num#num)list))` P521_CBL_RNFORM_BOUND))] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
    let tm = find_term (fun t -> is_comb t && is_comb(rator t) &&
              (try fst(dest_const(fst(strip_comb t))) = "p521_cbl_lsel" with _ -> false)) w in
    MP_TAC(PART_MATCH (lhand o rand) P521_CBL_LSEL_PLANES tm)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[P521_CBL_EBYTE_Y; ARITH_RULE `x <= 71 ==> x < 72`] THEN
  ASM_SIMP_TAC[P521_CBL_NEG_BYTE; ARITH_RULE `x <= 71 ==> x < 72`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The whole plane table of a list l of 640 pairs: the planes of the four  *)
(* tables SUB_LIST(0,128), (128,128), (256,128), (384,256) of l, in order. *)

let P521_CBL_EL_SUB_LIST = prove
 (`!(l:A list) k n i. i < n /\ k + n <= LENGTH l
                      ==> EL i (SUB_LIST(k,n) l) = EL (k + i) l`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`l:A list`; `k:num`] SUB_LIST_TOPSPLIT)] THEN
  REWRITE_TAC[EL_APPEND; LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + n <= l ==> MIN k (l - 0) = k`;
               ARITH_RULE `~(k + i < k)`; ADD_SUB2] THEN
  SUBGOAL_THEN `LENGTH(l:A list) - k = n + (LENGTH l - k - n)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; EL_APPEND; LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n /\ k + n <= l ==> i < MIN n (l - k)`]);;

let P521_CBL_NUM_OF_BYTELIST_APPEND = prove
 (`!l1 l2. num_of_bytelist(APPEND l1 l2) =
           num_of_bytelist l1 + 2 EXP (8 * LENGTH l1) * num_of_bytelist l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; num_of_bytelist; LENGTH] THEN
  REWRITE_TAC[MULT_CLAUSES; EXP; ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_CBL_NUM_OF_BYTELIST_BOUND = prove
 (`!l. num_of_bytelist l < 2 EXP (8 * LENGTH l)`,
  REWRITE_TAC[EXP_MULT; NUM_OF_BYTELIST_BOUND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_BYTELIST_BOUND]);;

let p521_cbl_ptab = new_definition
 `p521_cbl_ptab (l:(num#num)list) =
    num_of_bytelist
     (APPEND (p521_cbl_planes (SUB_LIST(0,128) l))
      (APPEND (p521_cbl_planes (SUB_LIST(128,128) l))
       (APPEND (p521_cbl_planes (SUB_LIST(256,128) l))
               (p521_cbl_planes (SUB_LIST(384,256) l)))))`;;

let P521_CBL_DIVMOD_EXP = prove
 (`!a r k. a < 2 EXP k
           ==> (a + 2 EXP k * r) DIV 2 EXP k = r /\
               (a + 2 EXP k * r) MOD 2 EXP k = a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `a + b * r = r * b + a`] THEN
  SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; MOD_LT; ADD_CLAUSES]);;

let P521_CBL_SPLIT4_GEN = prove
 (`!a0 a1 a2 a3 k.
     a0 < 2 EXP k /\ a1 < 2 EXP k /\ a2 < 2 EXP k /\ a3 < 2 EXP (2 * k)
     ==> (a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) MOD 2 EXP k = a0 /\
         ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP k)
           MOD 2 EXP k = a1 /\
         ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP (2 * k))
           MOD 2 EXP k = a2 /\
         ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP (3 * k))
           MOD 2 EXP (2 * k) = a3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * k = k + k /\ 3 * k = k + k + k`; EXP_ADD; GSYM DIV_DIV] THEN
  ASM_SIMP_TAC[P521_CBL_DIVMOD_EXP] THEN
  MATCH_MP_TAC MOD_LT THEN
  ASM_REWRITE_TAC[GSYM EXP_ADD; ARITH_RULE `k + k = 2 * k`]);;

let P521_CBL_SPLIT4 =
  CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPEC `147456` (prove
   (`!k a0 a1 a2 a3.
       a0 < 2 EXP k /\ a1 < 2 EXP k /\ a2 < 2 EXP k /\ a3 < 2 EXP (2 * k)
       ==> (a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) MOD 2 EXP k = a0 /\
           ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP k)
             MOD 2 EXP k = a1 /\
           ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP (2 * k))
             MOD 2 EXP k = a2 /\
           ((a0 + 2 EXP k * (a1 + 2 EXP k * (a2 + 2 EXP k * a3))) DIV 2 EXP (3 * k))
             MOD 2 EXP (2 * k) = a3`,
    MESON_TAC[P521_CBL_SPLIT4_GEN])));;

let CBL_NUMSIMP_CONV =
  DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MIN_CONV ORELSEC
             NUM_MULT_CONV ORELSEC NUM_LT_CONV ORELSEC NUM_LE_CONV);;

let P521_CBL_TAB_PTAB = prove
 (`!l m. LENGTH l = 640 /\ m < 4
         ==> p521_cbl_tab (p521_cbl_ptab l) m =
             num_of_bytelist
              (p521_cbl_planes (SUB_LIST(128 * m,p521_cbl_n m) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cbl_ptab; P521_CBL_NUM_OF_BYTELIST_APPEND] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC t P521_CBL_NUM_OF_BYTELIST_BOUND))
   [`p521_cbl_planes (SUB_LIST(0,128) l)`;
    `p521_cbl_planes (SUB_LIST(128,128) l)`;
    `p521_cbl_planes (SUB_LIST(256,128) l)`;
    `p521_cbl_planes (SUB_LIST(384,256) l)`] THEN
  REWRITE_TAC[P521_CBL_LENGTH_PLANES; LENGTH_SUB_LIST] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC CBL_NUMSIMP_CONV THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`num_of_bytelist (p521_cbl_planes (SUB_LIST(0,128) l))`;
    `num_of_bytelist (p521_cbl_planes (SUB_LIST(128,128) l))`;
    `num_of_bytelist (p521_cbl_planes (SUB_LIST(256,128) l))`;
    `num_of_bytelist (p521_cbl_planes (SUB_LIST(384,256) l))`] P521_CBL_SPLIT4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST1_TAC MP_TAC o MATCH_MP
   (ARITH_RULE `m < 4 ==> m = 0 \/ m = 1 \/ m = 2 \/ m = 3`)) THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC MP_TAC) ORELSE
         DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[p521_cbl_tab; p521_cbl_n] THEN
  CONV_TAC CBL_NUMSIMP_CONV THEN REWRITE_TAC[EXP; DIV_1] THEN
  CONV_TAC CBL_NUMSIMP_CONV THEN ASM_REWRITE_TAC[]);;

(* The lanes of the passes over p521_cbl_ptab l: entry 128 m + e of l. *)

let P521_CBL_SUBTAB = prove
 (`!l m e. LENGTH l = 640 /\ m < 4 /\ e < p521_cbl_n m
           ==> LENGTH(SUB_LIST(128 * m,p521_cbl_n m) (l:(num#num)list)) =
               p521_cbl_n m /\
               EL e (SUB_LIST(128 * m,p521_cbl_n m) l) = EL (128 * m + e) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `128 * m + p521_cbl_n m <= 640` ASSUME_TAC THENL
   [REWRITE_TAC[p521_cbl_n] THEN UNDISCH_TAC `m < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC P521_CBL_EL_SUB_LIST THEN ASM_REWRITE_TAC[]]);;

let P521_CBL_X_PTAB = prove
 (`!l m e. LENGTH l = 640 /\ m < 4 /\ e < p521_cbl_n m
           ==> p521_cbl_x (p521_cbl_ptab l) m e =
               p521_cbl_rform (FST(EL (128 * m + e) l))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p521_cbl_x; P521_CBL_TAB_PTAB] THEN
  MP_TAC(SPEC_ALL P521_CBL_SUBTAB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SUB_LIST(128 * m,p521_cbl_n m) (l:(num#num)list)`; `e:num`]
                P521_CBL_LX_PLANES) THEN
  ASM_REWRITE_TAC[]);;

let P521_CBL_Y_PTAB = prove
 (`!l m e. LENGTH l = 640 /\ m < 4 /\ e < p521_cbl_n m
           ==> p521_cbl_y (p521_cbl_ptab l) m e (word 0) =
               p521_cbl_rform (SND(EL (128 * m + e) l))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p521_cbl_y; P521_CBL_TAB_PTAB] THEN
  MP_TAC(SPEC_ALL P521_CBL_SUBTAB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SUB_LIST(128 * m,p521_cbl_n m) (l:(num#num)list)`; `e:num`]
                P521_CBL_LY_PLANES) THEN
  ASM_REWRITE_TAC[]);;

let P521_CBL_YN_PTAB = prove
 (`!l m e. LENGTH l = 640 /\ m < 4 /\ e < p521_cbl_n m /\
           SND(EL (128 * m + e) l) < 2 EXP 521
           ==> p521_cbl_y (p521_cbl_ptab l) m e (word 255) =
               p521_cbl_rnform (SND(EL (128 * m + e) l))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[p521_cbl_y; P521_CBL_TAB_PTAB] THEN
  MP_TAC(SPEC_ALL P521_CBL_SUBTAB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SUB_LIST(128 * m,p521_cbl_n m) (l:(num#num)list)`; `e:num`]
                P521_CBL_LYN_PLANES) THEN
  ASM_REWRITE_TAC[]);;

(* The table of the comb (p521_comb_tab of the comb maths) under its own  *)
(* name.                                                                  *)

let p521_cbl_comb_tab = new_definition
 `p521_cbl_comb_tab = p521_comb_tab`;;

(* The 92160 bytes at offset 576 of p521_jscalarmulbase_alt_table (and of  *)
(* p521_jscalarmuldouble_VARIABLE_TIME_alt_table): the byte planes read by *)
(* cb_lookup.                                                              *)

let p521_cbl_bytes_of_hex (ls:string list) =
  let s = String.concat "" ls in
  let n = String.length s / 2 in
  Bytes.init n (fun i -> Char.chr (int_of_string ("0x" ^ String.sub s (2 * i) 2)));;

let p521_cbl_rodata = define_word_list "p521_cbl_rodata"
 (term_of_bytes (p521_cbl_bytes_of_hex [
  "38407000501818c8d8c8a868984010d898b840e888d0a85030b8f0a8a87010987080b8e8e0481010f8c8c050d0f8d08850f050c0600050889008b8b0688858f8";
  "78c8482838b0f04030e8e8f0204008b8c018a87018086048e088881088d0b058b8e0a8c0f840985878002018c070b8d878a0389890c8d0c07838a0f850e06078";
  "4fe9d9df1d2a663b4c0aba263129bace563989363aa06a928f066f80fdefa9c4c4423d22b308e12b3e4f6a7022361d0b97ce9a3728046ca018348a873a18f6ab";
  "bdd70c1c6506f51a2fd516af9e51f55b4fe83d7fd1d6bdd795d1314d48273c67bda272576b9816f878781a7aea4c6c1153e59ceead26ae22a93e81b2af79396d";
  "f5bc7d2700a80e1e9ec790234817051e49d375987c5fe2ccc818181645c1f27187cc2b68cfbbfb5667ebca96de762fee57c49d40cb56d0f023fb05a39f503bdf";
  "5b066dd1914827fdea353a39fa9ec0809995c3e93c56b56864bcaa363d98d4093e4e6215c682bbda63c13efc3ea05142decc4adf828c7ea68644a1090bb656f7";
  "361b7de9388fafdf6e8c6979f624eda2b7738ebffd47af6fdd745596cfdd9dfc5c12b26810cae69ef50a7538fe8d663ba30dee10d0c8030feb67408cdfd4c2b2";
  "6b4e6e5e57af9be0b7e7dd70995fb8aad9180bce9bd79a6aede307b8d3ddece9ec0900f3cd89b62c4b53054183efe9b18f9f572b0a62b825d73a175971d8fd21";
  "34fae1957331800956bc9f1ee65c1a98111e6c53fc695c50fc22d5de28cc5e8096e1e3a63f800a1e8e254ab241f4fc3881d6ffc41bce7691e0cad6ab80aad9e4";
  "6dd6a83cab11ffe24d46af5fb79470bc75a81ab460afd1e0d9a9a83d0f5c244421afdeb0cd8eb7c45faad6de218aa641168d51b2d1c796705f74e3183769f363";
  "583f0a0f52ae3d43a377fc545ec4acb285ee1daf18df030c8c98732dd595ee1c61215b5833dae4cc137288cafae96910d5d90f09781713bc181622c24d5a4bc2";
  "eed31ae690ee23a9e073677932f3489f968fcbcadb3165d72273279631d2f581ae718d7679bfdc025ddfde892609dc1ba572befe6d55a1b14570e9c4f415ea81";
  "e9c463ba81a2fb90c59e3a8bbc916ba139160a5b65ba9f6531904da3b6b9cad51659f777dc0caa49cf6deb4ccd09da2bc794f535e6bcfeaa42aed5d17430ca16";
  "767291370cf56ccb2eba3b220c240a2fd4f25f4e8e91d3ec3a92e264fac7f12832c008fd4860e2274addde7a9a7614044d671d2b3a4c83538010669fa0391f63";
  "1b170a170b1c0309110d01190100041d1b190905150c0015161109101e19161002150e121d1f0918161f0a0704171714060400090514090e0c0c02151d031500";
  "0f120b171b0b0600051500151c0014061d1706021c141f0e101414021a19090e0611021913190813191c19140b14041b0807131a1d130608151b14150f1d021e";
  "6890f05898d0c0c82070b8909010b03020a870d8c8007090d0f850e0d850a010584088a87890289070f05078300878c8a0382080b87898f8582810f8d0607058";
  "f01850704020f8b8c868c82870285020905078f870a010505000c08040905020c0d84078f0f09838e0688860b0d850c01008984830f01020d0a06058c8207088";
  "c0e004df939d6340889bd0edffd13b31eacc234e4a9cf7ef740831b770ef2667fa55f0d85edb0e31c30484eb3133a27db47ac36ee8e1c16d457ef26c75aa8260";
  "8e32f939194d693abbb0aff0225b5fa92f38d467f82a9d9492c93f5185752f7ee4615c3c69db45d5d71b25538c089c2a5210f762908c18190640c23fa4da565f";
  "0cbb3ff01f973d7e775b03fb1c8d8f2c2377b070715a8e29346c4159ad47be65e81ac572889c4f7d7fd4324cdf5d63700e001a1406b232ae0644906229bde76c";
  "4aa2adeeb5d703baaf7f4df99a5f31e47b3ea774284c9181e91e5df004d571a3a6eab843c6cd62f94ca965baa79a392392344c4d61ace042529d44cf80b70ef7";
  "1f4d741e84b776ef2558dc63813a4c8a7c897e96e6d4a21141ece8fa92405d5800dd4b6f34f2f0f47488710976a698fc0ffb4ae04432bc7e8599e199d02baaa8";
  "4a0fc194b635c0a5296c4148567449bb7b25c28694715165edba88130feea032a38cd2b0abcdc4772ff0bb5a610ea8588cf09e77da17ccd8064c5b1bfe406cd4";
  "6775e0c749fe671d7cd7b9f36b50dd3fd91cb9a764f42f58fc3bd68e1e5dba10420ccc04f01608a283f167f4a290c7a9bf8e5a74c5e72de36c16463b9288e4e1";
  "8df32921e24d2bdbf63b58f506652131bba7e9d62615c9cb0f4ef289b0ae0d2989328716f077b29bcd648312e72360b7913991298b5d820f9b054a9e4f32709a";
  "9265091c194be0a1695746f003cfb48a368257b1258bf3aa6ce39c13819d6860754b9d1779fee3ea66f7af3d94ada6c8aa9fdbd9376274e572a2bd3f7da6507e";
  "ac257bd3e9a0f40ea436182f863315bf57f3a69986a27bbab8500e4a44fb1055c3f72b51e022e82f43eae8511b06322690e90780ede26411ebe262992f4f411c";
  "a2a346d0c0c0f951b285ec8c253eeb6e7f1607c64db629efb957bd3546ca4e98caa7d67b9615034fd2138c3f3cd370ffb8179b16acc403908f39a4f57ded9515";
  "ac5b127584025806b08f2ad21b721f9ac994ffd4da27828b0e09ef9e5c459ef53f8a471a6f4feeb8ece9e3aaf2d0508fddf160d226a09a35309bd86901bbbf48";
  "121e1a1c1c17080a1e0a04021808041d0a0f0f040d021a0a0b041c070415111c1d171718031f19161d0d1a171a191703140014050806001e0b0d170c0e1b1613";
  "1301111119190d1f000f12001c140c1606160a1f120c0c0a1404070a020800121702080803051c0f12101009040c0204120d130c08060b1f06010a1c1b19010b";
  "2090a8000000b8d078884038b0b8b028a000f0e8602848701838c05038b838f03838d0d89818e89048a8b890402040f03860e018c860a0501840b000a0a0f0d8";
  "9088d060a8e0a06848c848c82848b0482830e898604828f888586060c060c0209088a888c8f8b8400820c878c8c098d8c0102880784858f00068a00008d868a0";
  "8f35b754701ab27362cc09a6fc835e996dcaf163d784335845965eac1b1c1615707a039f41e3181a8ee734990e655ee33cfeacacf5830f4766be1485c1a67eaa";
  "8c961aba58c699c1272b61983304494b08372a7a668202c0604cad46cd0a68f5f1d79d2b8cdb5dba6c19f8e2ed54b481ed2f1d3bc3d7734fe7d50c78c5a2405b";
  "186fce0d4b3fbce2134b7b3601274f17ad25fc59ecc77dc5cc734ad09ab587e2c2d11e23733dd10a351041de8e205014f9f70b0e8c432770c99475b83e8d7c08";
  "9b7f37b70965e960bb3bc0ed1638e20fa251f70a5af08fe528e02666e28d138a4e6caad43e71633335274021f20e61d9cc1b26143ecd0ba17744ab9c7623b379";
  "03da3ab25066d516863569c6ec9608552de69012c54b9f07696172277577508be04c2aa2136e6134fc1cc1e75379c1219bf059b258bd4171ebb2a25eebf8cd2f";
  "14e04668f88ed6efcb7ee68bc577c8884ddb765d3361d2477434beb6d47dcbb2187cf23c1aa662280b370080c8b47266827322bfce6cb76fbd5edcb9816e4567";
  "d041fe86316ed097f13c473d29355b5c2682bcd11e05bd9853604e12c81378e3c85fdea2736d55a8fec847187e82fb1f975a537f9f5c636306428f6d7fd2fade";
  "647ae0aa7b45802b72b7e8af5b531f9b592a6a6c78d5a60a8ab294401f60fedba7aafb5fcd0b75929ef4676f63f410c333f44dff05be5aeec4fb3306671a6209";
  "8e4762601a72d6e5b312cb2ce7e1e23af0528bfac3ce08592a71fa4d34e5f2091356b76d242e76f7c2028821e4bce0c1a6ff54b1f43abd2258446f03945dc8b7";
  "7e01acc59938138a584036121a2bfd754cb37d8feb627a7a7bec4974048a475a7b47c104f42f2d33d6e10796d4e7d4a6598ca4316f4f4e5d5516caaeac770772";
  "6d15ae1ea7fa47e49941d69cb5debc1e6327c0a80cdc5af315aaec63e436b0d20f038b7ab9cff3ff7abb7418871c5dac9c3698382a7bdb2177093efb23b0c10d";
  "df4f6389fac3af1303bbf1ffb5ccf726a5b33b0c5b9d8946206bd2a4845fe357244e0cd7a5bbf2718323e1896e08ab8d793e1cbfd2b38ba8cefbfeb1f31cf912";
  "170f050f150a140413011b1e1715071b10180d1101121a07081f0e020e1f120410081f1a120d0515151a1e0b1e0b011400140a041b09031b1a1206130d08111d";
  "1b0d0a0a0a0e011b0f1912150905160b1d0d1e1507051e09171108061d19010b110c1419110b161a030504080313131508180d14071a0a14031d0704090f020f";
  "38f828c880688060c8307898f8985068a0e0482098c8e0c018008838f0d87060f8e0e80010d0c8c850e048b8c0b8d860b000c0584810e008381880d0385060b0";
  "f05050e8b010b0a838d84838b0704090885848981808b0c8a84828d018804818e0a8b808a818f808a878d8f828a000d890b8902018d04888a0688048a0b880d0";
  "10c7f3bfd74a8e7939a8f4dfa8cef663a01f764dbc755bae1ee601f2533680b9882df507e6d44a5a5aa441091916ba80d9e564946d633960795b187ae46a776e";
  "d3fc9209c69ffc81d4d50e75cc8a82be171e4e255902a5c13a818fdfa743a7ffe614d42bc76276d9c2ac099f3b1745074fe392f417b5309f76bf005211792feb";
  "996bf498033e240b7d50d9dfb9f9eb13191d6d45a9c494a8d82c087f8108d06a916d482817c08e771fe7c106fd0d4cebcc4b0039888137b72ec68a35e0347c05";
  "2b00aee2857c703f0f32134ff08c07e3e2736f038ab17571e55b682a02365954e8b5d4a736c974f71d94bf7419c9cc065109fe7f5041ed04543cec3e0862a6f1";
  "19fbc78e0d0834a58756588e2ef10e8738cf01169ab6bdd6cdd63df3af0fdbfeb7c57f887ea3e195a4af59056983398dee0d7e5c94e558f6ddf5a7e66c00284d";
  "34a3bfeb7f53732df245e7b0290e4240d15e35f8042217aa4dcedcbbf9ae3c0f708be74e82a90f61d0e2d06e14a349f0692abf3b89bf2fe54c09d8be631b1a29";
  "c8d53e768bb61ce5d9c97a9669205ac165b9d2759db42d0ccf77057b98dfc6df44909f5522172979bffefbe8b65a4bfc74ee80e7d1f56e8e612e07844e0f1169";
  "bd9305f56014053942c6cb237347186ea90e1931b5b6204bab83af1a9d08362c7486f899b5102a7ef4639ee0d368a3be26b9abf022ea5fe6cf6b5e2ecf527f44";
  "c988f2d877a988c69b1ca033e734cc83a2933408ccf0d04e432cb052a557985d4b151709b3b1db8e94de7e6dee157a5aac73efa99b83fbc604a41f910ef0ebf3";
  "b459b3f38812a61480f067147611646ec3b377e3def75fffe5a0f9ab40071a2bd5e27a6b0ef94e5237f8532ad6d180f6068fe11ea3480d8d6209107189ca7a14";
  "b2768eae8d19ce128b8f47168fd57c4dd2d6302164a417bea407d2037ad267077bda2e7dc94f3b9b82e1b793ac73c174cb254abde87bba22af634e39f72b2598";
  "864b7500cee3e17d3b18b2362e69e1740687d18a3518937e5b90ce700f8827a5f37124e3d09f898d955d408b1b87ba12d274b7005fffa3f3818f60d599188700";
  "13051b061e010802051a181511000814121b05050b16140e180201071a1e0e15190011070b1d051d0d12090e0a0012191707141d011a1d0c02011f111a091a1d";
  "12020406031a1f030e001d12040c0904021c101408010a1f1b10081f1b00171d1111080d1c0800131e0616160112070f131e150b161c0f121f0605050b04031a";
  "98b88020689038c800b028a01820f010a05880908860c01010b00870f0a0d01058a8082030c8a09810b020f0709060e0e8e878a0e8b800987068108080e828a0";
  "c8c0402008b0983010e8c02820c8809038a89080b85098a02810b810a080a01078f808a0f8900868c018b8c8b038b0c0107050a860602028f8e078d0683038b0";
  "7bc7c4e0482cef25f8b0870b2097a00919ccca0fce387c2739ebcb70688ce09b0132160ff8b8adfc16da51acf4d23b16a3794afb95f9091d9f50c16843110415";
  "494b43e8164fd254447aa1dcf2830493351fa44c2c3ae5fda0aad69ddc7a9558f9cfa03db75eb789f77a5a620f660bd044bcc21d7ec9381a6cf704bc932350f4";
  "badae4e86fe5801d07ea029ad24d4360eff4c002772e925c4a7f03f2baf864d3b0b920b184d955565c972fa0264993dcf3618b62e84e78b3b83c71ae281cefb7";
  "f56f8b230b15dc50f741471de3d5acc62f563e785adb2d64a66fc6c646e2fab72b56860f94ba434aa82ec4c0263217e074fc6f3410d9a85fae5216f7fd2dadb4";
  "766c4e3ea612d732b17f0791376fae4a49d5d1c7a7d33ad0c08f3587a0efebeb8f1cf8a4b080c71a1125baf9b64388dcbb7dd3708b139c8d4f3e0022b4ed248a";
  "1836dd8b00728af6c1d1b0f04ace1b654219bfee6617966dd03c9ff1d465c6efb3407138e9ad9b8b5a50524442c1ae53be106e62a3338ef222e4cfa0d105eb59";
  "2bc02da89835cf3fbaecce9d07e75c6adaf9619f9ce6aee5a38eabef5c7925bd3a50c9b6c840f6bb08920bac8bf840865cac9559f75e439e5f24f12ac933331c";
  "9fe9951e01ccbca836868a16c35c079a04ec921d5e81b1f39d4f8b0113a7bf8ecd1c4fa562099058e3ec9120f9b64e4dc77a7f644d5d2cd7232c778164dd9eeb";
  "000b19f3f0888caf34c733b40c6c988c3693d051c2d62c3ced75dfe5dc1cad6ee9cc5e3e32e5524f53d11fc2243f7b4b6660c5c24d8ceee1d1337a93645a5a2a";
  "6079cd8b8b744237dd694f43fadafe2a458b0646ca0bd7cc892f2add957fab9ce04871fb07f7b4ed10be9bf1eb8acb7332dfd81223d15e4c79754b0945f07065";
  "c89e7acdee8a63a2deefa52dc6458e7b8fd47e42812a8d1887ccd62d0241a727452247a7f322592a495bb64d1e27e8cc20bc9f6c7840ccf4a778c871a03f9db4";
  "c2ea9d65d5a5b4fd8fa55e642fdef46d1a6d4152477e945d0d8e4928e2ac387bd42ff62aa9298d9a037845a64bd93c985b0c83868ff53c47ea14407a153782b7";
  "031417030b181c041013120110080e061013110f101103000807180c1c1913171b121e100e0a0f0e06170b111c141f1a0904020205000e07130e1a1a1d01100c";
  "1f0b061a121918011d0a1c010408040c1e00021700120a070207061f111902071010111f16011404121a000b0b07151d041406151f181e1f14011b1f1a0f0b0c";
  "909030a0f0605848d81030385818b04850e0b020b8f8000868a8f03068d02070b090b020d878a840e848e838a838a84030c8a8b810c0b8e0e0d8209860a87850";
  "e8b8d880d840d0e0d0881808b8607080d8902078b01888f04068a8f88840a8d098a0609838f0c0a0c0e038a890e090483030781808c04820707858f830f05040";
  "4a64f18431b54cf762d986072a6fa5532ed21dadecc0adf48aaf929ed3f20d95a508a8f09a0c9e7c523480b10b06bf9dcb68f12dc611caade89aef75f2b3e891";
  "d534fe86a70540216790d8801431d1ddf54daee6d4a04969749dce6bf1f6c4f9cff2fb150766f7a9dde79f6090a94ae8c24c3bfccb8933f816361eaee2bfd878";
  "ff023499e94228396bd2f75a90cab4255b2b6e61a7caf51dc95584a966c38387b1c2f5cda76dead25b5d6bd98fa991d4780b9f0448941f17c42f2ee7d8680e87";
  "60ed0909f8db98bf4002ef7dfe7dbe75d35109db7c61f54b67d10b20d80c75b5532819a0ee3ac665a0b6555c502a5017399ffed5cecb3bd2dd694608b13a0dff";
  "bb21030fb4d6898d8a3f699def5e1206c1913f0f84b5a50593f5abd8769132f9ffadd923b0295ddb73fe82e63e1080382f5d829017fbc5c9ea00f21c7806e56c";
  "a7a0b4a1d2a61c21caba0aaff7ee56f173cceee20f51274cbd782c08ceebb722266bf21518ae654fde4ac993de69e3428c5879ce6e720e8ca9c4cb28affa3b28";
  "8b47ecba5e66d351a5f839095a54fb06c13e2658e465b803947dc77b360940eadf5b83eccd0613a728c950d6170180f4aa91f450c8e83197451fc9076c6022df";
  "0e4ee34e667961861eeca8e17c199d530293c114481afdc818300e634aa6919619cdb500b838cbad74ba435b413071ac1c49c1a0e0610b743e6083c8e40da551";
  "eefc33c65cc7025edee529df12698e6513db3a773f4fb7ac821ce7267dead6f71fe0dd1c7c989a325340497215e2b69c2466f0fd86401c10b64d9718fbb115a0";
  "cb8f34c49491db87a79f3f1578f4a25fd3af3f890d1d3e7d39056b2cf23b007927cb3acbb7a5f599e7c0d517a02cba4ba1675a335335ef86b30cbe9170796481";
  "d6996baf427f5fe8e3ba987ff417430b71fe95750b26c81732e1809deae7d9255b07aa234150d8c4ecc9b79bccd4e38eecbb450c0e5fe9c6b56b376c9e619e8d";
  "adb3e36f4f8e51cf9d02c4c554da1c64dfcdc882bb4c77472cb044e25d48b80deca912560d5eae30d31cee1a5dc1b588e74ad76173ed08772f5268740d918004";
  "1d04040613000b0b0f12061c130816060b010e0a091104091215110f0006071a1c05000619130c120809131f160708101e171d15120e02071c04080007130d01";
  "17151e051b17071f0911081b17031918131b0b1a03141b1b1b0a191b130c0409051e050e16041414011303080a0e081d1216111a13091508190102091e121d0f";
  "f888a8c060c8f09830f078a870c8f078006808c87028e088b02070e0c060088820f0d860d068d8a020b030503010a0383898f89030c068507078304000585800";
  "d0e8e8e04048a08838a81038c090b830d878c098f89850e888d050d0c0e018c070b050b8a80800a840f0b0885870b080e870c8d8182078f0e8308858c0f83820";
  "cee0675c80a29e9fe0327ac53387c98abc26d8ba5f00d2f9559f2df7224f2a49f5d02efe834387cd476cda21a1d8d9f418d332a777db71e5914199e2bd257a55";
  "1b52c7487267e4048b24fafaf3a8856c3de7af39c0b587d5c7647b8ab573da7e10b1147297e06c445df590e385fc058ea2840c09869504d2afec9624a6872650";
  "caf28ac0384866eeef5603b1282a630a6fd691418fae3c2229d8daa17a4137f7c430e09d1153cdec627b6beb35b0ff0ff4baf2be1cd41b1cb557aa9c9bbdb0b2";
  "403fd310ac11b091c7430be76a88a6a9435219b40bf99de2fe8a5a77cc755fedbf2e21dc220f80ef9fbb26623180de844129205c1280e6e7f3eccf7a36a588cd";
  "a8290c880300c34fafdd7fd7152e740b4c77a803ae06dc8e0850a411c8f399fb0135c899438e6d7efe310766a8ca52108e3aed8cd9de6554116ea71af53d7bb6";
  "dca7800c589bf278c8e8805d1e9c18390d76d9a47444d92ecd5b24af460a7898b08e17eaee009e4f545eb1a3839de7faeacdecb03b9a527a53246b0e1059fa21";
  "2933c57aeb7cc472b604548b9ee72eb8ec11045e60b2e32cc25ffe7226f9e49aa06517be99978d0a2016f05718ba1facde25492578eebdfff31dd5815af44a97";
  "52ec7e90ec3cea5210efabf330a7f9a8b6d6d8165d592b07f4b03f2b739fbc2313b2673dff363f814647c04803a2452f2f38f4d9077da3d419da8d3c9405037c";
  "b1e715fa63dd1c1c36f131608e287abbd0f961f8f84ad16982f6dab75a9a7c0db71f22aa6e295985ac003b9b721eef360af5b398d36c76ab80abcbcdadd93d7e";
  "f9fc28782baa3935bd8c6e1c31fa59979afacb54b992e115cbacda0059d5bda862253137eb69f6bfed040067a9c9c59aa5f13a626bfc6d26e5ede7fed234f6ab";
  "5d0f36a175e8d218679b4759c878b37586bb5ae52311c13e2d89a3d10a9da68247e0700163a840ae6470c9a170d9def18cb1016fc897f7535f6a9a93b8dc1909";
  "38fd83ceb99aa327003d23d176ad268e6bc2f4bfff371461223790f4bdba6f3d32da8b55ed886ba727d47222ade1ebb63f33ccba165293a8e7ed1b7d77ed5ad2";
  "17040313020f1e0719061c100d0c141a1d08000306110b1a030a04090514040f0c0503081d021d1b18190e1c1a05071b0506140e1a180a160d14020c15140312";
  "011c00011f091510150617181a1508001a001d000200081711120214010c1403161f13000e080214160c19011d001303150c161504181402040c12110e040505";
  "f860a8502880e80088088878b098208840684890e028f060607020506830c00010f0988050903080f828d04070d0d8004810b0e8883008a03828b8c008203808";
  "b020e070a838f0b8d878c8b8388038e0188078e8904868985888c0d8f06048a0a00010681838288030e030b030c00860005878709888a8584030188830e00060";
  "18d8ffa7a8c0ef7d0967136ef4b439a81e5f15c65ad619f8912aa1242aeb4afd918dd846c2cc52404f19a704c22b478704c281f0cc257627bc9679a957f008e4";
  "128135edea2692fea925c6782ae45511bc35d0e5f12f120ba4c4edb578d135b6f69f89d7f8498c34a72d0cf6d06b2b2fd7b8db659fa1cb25e0d0bc7be5881099";
  "ec88e7ebe889b1d96ac8db4bb046701d589a16c2f790a2f2f897e4c09258b9305012f99a5626ee04607762b4ed143e506ed4fe2d406f9169e0c49c89ff7fd685";
  "cdb649cbadaacf0c0faf0fad5fd3b3b6e1b31c63dfe04b7eafdb28a027ff260b687b6e067c7b135933af89a8a59a6dc0c91458b35a714564a9ca9d42cdd4591a";
  "903e9160cf1d4c8d1010258117e209608d0a4d82e848c42b1f2b02bca0abf7be7fd2152b3d65641b2a5a4ec09468032f52c2a8bdc062d0e87704b0c0dc1f6233";
  "659ea727948e42b02dc6b29ed108da344f1028cdac74710517c36dfcf31a15309d71a89b34a8311ea56ca31637e64e9c2bd09a0f768efcef41c5868c5be1ec0c";
  "a0f1938703031fb215487426b615e99c14687701d7d8be30a06c5dd8c518ecc8e92e37a4e598c2882ae2a40f7726cd49330d67faf9da981d9ff1f328ab0384d9";
  "e478b879dc9f79ba7f9cfb9250efd8a9f0237149c1192c9ae225068603e5bf590f151186534609abb4ab4969d18bf9926616c443e748db2e32e8edb0b714a1d1";
  "7123313111b134da07cef7198b83d01c52c9d2379eb142d1f5a2998a0487d56c19f6a076633d73a8d16f6a707fce88e21f270bae8a5b4a405c53ea279fa5fdb7";
  "ee05a028cf33cf88c6ba0e4af0135f4f76d56fad6a2789a640e2d1a2bf0ca76c6e14473d360308a51499ce8a077bb1586a4113c500fee05fa14cbf9afd6b0a91";
  "371d473d09917a48e2af251897e7b5836d27ff8b0ddb05fdc8b802186393c07e62d92838c0d1f21e1a71c0d540339ef56313e8d47c55247a69ac6c0736284e27";
  "5673f657a86ab0fade24a8ce117f1ad2438384471368566750116ba26b7d0743dbc3b67a557f6a4f24670a1f1806616c4799eb624dfdfde400c3b28f5cd2597f";
  "030705060b0d010f0f000101010a0a040d0a0a06030f050000050e070e0b060605050c0707080802050a080809000d0c06000e0b0e0304060c08000108090c03";
  "06050e080a0f0a0d010e0709030e050a02020a0a0a08000f0f0e070e060c0c000c0a050c050c080708070209070b0800070e000b0d0107060a05050f08020702";
  "98c80018083848e8a06830f88058989838d0a070f0c898f85868504868e81858a8e010e85000980860e8e890d0b800485048a868b8e8a02870d0d8204848a818";
  "b8d060083080702870f8f8c0a8383008d0a8289858787058a038f000b028b008d0700060c8c07000b05098d050e048c878e89070604848407850e0c810a868d0";
  "bf7c9848115cace068bc284d171ed63ea2057c7a6ecbd3aa69cc7a954f9886267e4541da6f3ebe575b7b912881a9da8da404b9b1b86d4100c4ea17748192813d";
  "b4d48336e2759e0bfa3d183594e7a47e8d9b999217f1643abc58a96aac6128e76389c5ba02be35858deb737800e1e1fb665f3488c407c572cdc1981ee3468217";
  "7b5b19a671316bbc886fbe61bd10c53f0194cf6aaf243eee5a63a283751a62fd44977e23a54e727031df45b7b86581750a6bfa601de8f98c3cb38b4323e0130a";
  "0617b8182a1f611e0ed30edb2a7fe9a5315a29ed6a84b8f03d080396235af099a374cd67b66b0a383f47f6acf5a6ddf3d4175ccd9a5c1536a01641a1c8057ba4";
  "ed3317fc44d3c7091b30a6624faf75d1c0ed7e1bb6262253df557e96e7bebfa5421c7268883b30ce1946b5a2c96e5b2388bc92706d61e4e6aeafeb83144d2626";
  "97637e1a5e642ae43be594f9ffac3e27a5433c9a77f1ff8f1aafad4d143cd83560f386fc84a1d582cc5cd493335b383503c44688477bfc9de61ccdeaab2b9919";
  "ab3cb92d348e2d727c2a206494868a6e42b8718ef9d00780a1b1a2502c9bf79118247d9e6b29456223825b21845590ae0e626d9d869cf5a2386760c8a1903c06";
  "8f103c3aff85a6f1026ece6aa079f82262dff7f65eb13a908f20cc2f5b383d7b87f69b08333841e92933342c429d15951e1e973510e049105a95a605d8613399";
  "2d3374d624b45c92c28d6eb7834e7c45934d74c925a41860ede899929294cb0e31772c649879f554adf7f9961a0737e8679b76f994349c108898a5bcd6fb9eca";
  "9545ced0ee861cf49832d5aa6a3ec72576cd15b112f5e18864321cae5a6d2a54ff36dc80638208d9c8772dd531786da5fa36af034e707312474e22155a1c4b62";
  "9e2bc6d11c99e6d569340d9a5c4ba430747add73ad1a49bb0c17d4fc19b9ddef939a4481e0e2f12554bcef9f070b0d485d8c14335d91251c2ddb917b097db327";
  "ff3e76dd506d190855c40394bedae90b33d879d697e712e38906d411eb6827d9e9b7b0c474b576c9c529d3771a00ffa5309e9fc035e5e22a6913be59a2150f3f";
  "1a160e101c0b0104121f1c1a1f0b1a001f1b0d050e0505130f180e0d0819111b091b130d1709061c1517011f07150b0b12190f060d071b031310151c1c051904";
  "0e121c1d13180c041e150a0408180b0b1d1d09150d020c110b1c1c110602140105101c141916081b081718010f14051b01051b16121618020f1f071d1e1a1711";
  "f87088289880d8f8683010e8a060a82880a0b0a818f8c038880800e8e0d810383850884838c8c8202040785020188868084040a0d078b0108048a810601008e8";
  "a87040f0b0288010689048b0c86850e820e0a88850a0e0c0687880e838a028681010d878a870b8d8982890b8d818c8a808888000f01800f870f8a810700000e0";
  "56c1548df6aa9465f2f4c02c52790933a856a13b397b2bc32b4048f09cf627277c216e5e0a311e452ad6ed6fdaaf512a576db5ef7e0dac11d5afc55be11e4e00";
  "bfe61bcb1f4cea96562ef0c88548e2202308d66ee920dd4e61496cd70cf26f421c777c7680256d237226fd4f8413548fbbe8a207043c79b3016f098174f98527";
  "dbb4e7a326b140eb822ddbff093f5c34b69845cac405ddf977ef9903f525b57d72d8ff85e2c3912cc0f1abb102f569c63e212f02cdb70d335b865310c3552dad";
  "2176668fca65c6ed13ee138aab5c1197b36186c776bc808084e820b86282e04671a129df5975bbe4197f8f7624e369cd1458fb9f1f55dd871cfc5b77320d2d91";
  "75815ca5719865baf6328906c7211385fa047dd5b381ce32e6a383a2ca37cc758e7c35da01cf395ee55f69c46a479a3a9c53813b692b025b025ffa1a0dbcc7a1";
  "bd36b4470342866c5b022c56acae11be7a907c873fba9dc73ddd89bb377d585876ddde42ad02847502df2d9d292e737684d883d0f6b0ce5630a203dac97296e1";
  "2bf332c8f4150917c0a1e89fef55facbd583743c9fb6b528bc102b82af0a32c568a081cfb4042ca62ed721391da9a9b1c89a9e9bf5f347bb996c15e30f26ed94";
  "bb784ce2b86b001b0a8bd70812b017596ca9e615d3156a1a0f4426bbc277e45402f99b8a94b2bdee09cfc863a93a06c3e95f9669490e6238dc613e37a803821a";
  "3880fbfd59ff6d8fbf4e061619998a0728f9e78fc8819ba02f821e1c29f57aa0f1c6656b4631d2369c841c756fd68a9257d9bbe7d72a84afc7fb69d0cd58fce2";
  "79d0c3243c4c0b3db5d7708949d49c8bc6ea1f88311e1023f65e2206484bb486f5f999a78ab31f652adf403e32943b96109ebc4af9b0ce3655d7048a681f8bfc";
  "b3f3f4f46cd5fe69c849bc324be9668f8a89ee06ca9f3ca9472d812d40285631dbe0b4bd15d226e8f7faa2cc165925847781c5d0b8aaf05cbb6c7aa314e315eb";
  "c0a1640a7d2b17cd7b5bc6d1a6a1a4ea51c78e41bd4fe9aadc96e97419c3dc50d8564be33bd524062dc368ee6b581c9393de0fbb36c8e3ea1662319fadaee922";
  "1505190f0e1d011b160d1c121c08071e17011714161c16110e000f1e0c0c14090a001f060600090f04101a0f05150c1407141b0706070a1a070f1c0a040a051c";
  "161612141407131b1f131e171f021d08191103010e16130100050b171c1501061f180b091c01081102031909100d170d1f0e1b011a1e180e0f14171612130f13";
  "b0485828888040088090e028e838e82000b8e8c0903880e89098481838b85868b07020f048f0d0a8f0c8e020a08868605848b830f848900058c8a8f0a078e080";
  "c800b05008908038c00848102060188898189060b8d0982060c818783838901888a8704018a050406848780030609820c0f0b0a050e890789838b84048b05890";
  "3506c237c296132c34da4bb2be2778627bc3923170a1b461fed3acfcc03837b3dfab1e9a736bef50703ea128db0a1ebd25c6df67f4c669e349914c32a4af0fe6";
  "86f119fadf0d02a05c1c9a60891c9a009a7fb1eed5967d996d51c819552f7bb21e343da36d97b3622f25e3e1857b9fd665f9d514d213c5c46221653e83771823";
  "e6aaed6a9457cfcc5e5fd0e9ddeeb444c9093d3d60cfab0137b88a6a16c1a1d3b78281cd55776916cd9a44cc7c8cab4b3c798b015c7ca937751ef361e0fcc5f7";
  "71a99f8c958b70add0717f79399b16ef40c753d9a6f0214f6e0ebce171acac655a4d33254cc55e25097b631944f649c3a2b2dd9f66870859a134d8b1576100e7";
  "b723c922937a53b6d0b0ac20d25ff58a2d67a1a6ffef34c070190a6565cb32db64eaa1442a350a9abafadbf680177116ecfa1b199591231490acb44a26b7c392";
  "40e1e00b638ee010194ae2dcbc9176d270f0df808f141a47fb922d1ca0250ddb011076cdc79ae45f9c04cf32d5ec348ee231d7e43cfe3c8ca24bc17a850f01da";
  "7ffa70364e4b602f067cfd1c231aeb62a1f6492b69d7478941ea54cbeee0036b6a9104d78c549e7e09655d515a9793cdcb34e2d26cc70b51ec6ab0d1293c2cc1";
  "5e7d1c40686c5aa18ab415a42eb17e9f0bb99082908c55e31f7bcd00a36e895ab8a4ef7c1f2990fad41ae033ce790e40316045b46babb8727b87d6db66563b8a";
  "e6dbbeee876170d9256d6c2cff516befc812a61556563dff3348ffd1e4daf522524c89bda5beb7b89215d52a9c95336331961d1cb2e3bb392e331e1e4ee08fb0";
  "257b71d7a013ed9341efb45cd9dc7369c99a86ded9525422fec20cba310ca1bcc9629f9f4091df4ca0a5288c3c6b56a9788c700c9539cf44bb80539eafdf6ea8";
  "cd9763a1a48ebef28bbc06f197dbd99f696d5099493d727d28f7810642dec03d6cb531c0bf15bd5bf5567d5b2f54dbd7791303500333f8a9a6a4696c425382f4";
  "78645ec442184e72a01391dc59faba62f5deed397431471abfafed1f87494b6a3857f190b93c7d777dbffa7396642508437b0eff34f543ccd93f435242c2d3cc";
  "091113171111091c1c061501130606180a061211040e031411190b160a010319171914010911171b040c0e1406180708111c010e11080404011811130d1b0408";
  "05010a1f010d0e0a021e1c191d1f100300070e01181d0b020809161c060b03181a1d020f1a0000171f0217110c14110c1901010b0d111d1c10141d1614141a01";
  "2890b8b858a89878f0b8907878a0a818e00860a04870e8a090a0906850889850d8f858302060f09888785880a060c810e8f8d800d890a818a0d0784820a01840";
  "70e8b060c000c0a870b020f840c8e05818d8c008c8784020a870e87000c0806840c078a8780030d0b0403848608838c8f84050f070e0f8e8e0b8a0c888006088";
  "d9e07c8cb0b70cbccd463996194bc1ab8606c8251c5cdec605bba7fe2509785e55d6ff0804f7d8618de3487d31ce4376a633fc5c19e5d45329340a4718630e68";
  "7689c9302c528e8409762ebb2b8808c15bd9d97c8aeb6771fbfc630c1639364c298b326805917549a365f20fe629ad93c0757b11014c6fdb4f8731a75293c6ab";
  "9da1135d67ee1f271b19d434104448369486d9a9a4ee6399ecb56a41529fe8e382df1171377cf9969030ac2f13e4b927a9ae2689345fa84c1386df094f61c0c4";
  "aec9964eea839e8df8d76d6ed6b388faa2e160a3b1c27eb11c2356a21a19603bfa0a1905a93b4c56ede7bb04ed7b4af7cf3f1d3351cba3ac5b08bf01d80f810e";
  "773c7a227c0ca19d7103fef46ca308910fe198ec22577a43884190a4b909253f2b2333dd083aa26713adc1330b27d016ffdce3c5fdefc694e44ce012b229ac5a";
  "05d74e328969e26cb469fa6264be2750601802813aa9463e6131475d855f65cc482f96b501c5c1824d7ec6173a0a184345396080a029b927e802b23f43d7ac98";
  "76e8188fdc304d486eadafaf80a8b2b302898805e48da26a9a7d4e9a6324d4858e2ee9e4b8d3efb0c86ec2dd24b79f6ee8f4da66ccd6c47b597694e24d396ce2";
  "19567e3f40bb39a5bdda55dd881d9512b907893c1346ca226bc73fb92168ea3a34210d5e39f9b39faec5621347df1bc2b33af1f82ee2c23e5105c5637d1c5f5f";
  "0085065e46fe6cf5dae285aca962438ea6e2ca1eeaa68a635dc56b3c9924b9c504022833293958921c43b221e149da4b054380dfd538dd3973607288937fca98";
  "438c2d531d1244505a9679e55a9c06ea8673b2cc2c05194ce978fe0915f5e8b474415c4453e30d1be9f5549f8d8b8de7558f31ae16570a401a37be1d30636839";
  "f3c58b8cc32382e78c6aba5186ba82c216f6b2715e93b51c42f9350a4c917e606118c439c2635f0121f4b675a39902a602bfa899619aafe186912daf47c2c66b";
  "0074d5e39d980dc64a56e1e52c8022b1b3b7814b0e6bf020e49d36e28b23b31579ebb0690a49396106620d8986b26269f7257c66b09830f50fc7acf605eef8fa";
  "1c131712131e130b021007131a191312180911131b0b020a041504051e191b0f0515061513061e1e0a17030e0b0b141e09171d1c0e0b04011316140b1d010c19";
  "14071b1d050a0b0e0e1a140c08000f1b1f0514170012020003011a0610081b190a1d19131b151c1b1d03170c01000b01111b01110314130e170900150603031d";
  "d00838e8207030a868b02080281820d0c8c8e0d0f80890a0c850289068900860a84000b8b05070f860c8d0289820f8a8306890786850f058f06008305850a0f8";
  "f04080e8d04000f800d8b080d02898f808f8c8587078582000082098c04080b8e020f83050f0a8c048981828b8000040d028703878d8d8f0a888e08868505080";
  "5137bf408984bfa4427f8074c0794c25f90503ee58bb647ecdf3ae8e7bb6640fae2326d74e791997b33012afe852cbb3be17474c5a5c3c1defbb9478fd0ce691";
  "8a63f4a7cf837fcdf9b2484cee8f0dae443646a4f8c10baa9290c9ae3acfd710b6d3301f5a2662a0c7bc812c560a86e673d75aa1b2d340e89f2b62e195ec6df6";
  "b511e974b81b86ef82c49fae9e5fee88e99a8fe7d6a0a15ee2fdb8b6f591a333ecd191202e2b4721b89b2ae3933dc68bb98fafe1cc17b4c6072d782505ccb482";
  "3abff7d3edb2adb933a1e2ac9f236e4e2c246440809e72c9db541c40bbf3615e9e17ae02def8e0c976cf5a9fb627ddee2069b8f0340b5c21d43b986ffd711243";
  "a70c4156754c07b3e8cca7e8a6b61207940809969ea57015305fb9e829c61160c3f155b914ce5a640b25f8ca45bb27cccdc08cb3168f4533aca7d49ddca7e0c5";
  "f28baaa9175cd47468aaa03e19c34843d0dfc2a1968f6c137676459dad490aaa77a02530b5b9a6e135c20cdcb991fa257fe5813fd7a2705e6b7eca63b2b66534";
  "4686a777035fea79072602554a9c374b70a11ae661f079385c7b0b1a7d9974943381a46de5c1d712a3cb988db716fc08b3035459504f978195b64859a151d106";
  "fa6946d6fe5a7bf0f99f0b2b918e1d766e6fa02e56326fe4eac9c759635997e2f663b1d2d1c429c3a711fd400d7021adbfc9c5918fe620553b480496b44a8a37";
  "5a08804b2c0700fa57d3f1122c02a429a785915026d48c5e4ea76a438ae34f84d41ec87d811a70bbf75f4633e5d0744843ebe2b3c549c725113d8dfc391b5dd1";
  "094baaf6a1bc37e410b2580a51315e956b4c3d7c94573aaec4a7ae9430db0f13912effd0e8d3285059ca68a14dc8043e4e4896eb77eb5a43ee5e12fa518f2b0b";
  "75572cdf632b82d9404688aa1c4edf2961e15cb91914c3211975c405239b4b0b60b316acbac637dce573fc2329773a85e4866d16217948cc434b2821d905cf24";
  "8ff9c18a9ab3d4f82ef1a888408f040f7ebb0f163d322de5a4c6918d51f3f8b17c40006bca41ecae8e9d5fb56d1799b8b483cf3a07e5b76bc3170ef7b59d0160";
  "0b1e1c1d0c1a041b1914080f0a051f0918020e17070411041a1603160d0c07181401030f151617110910121a0b1b09030b1c141100090f090015001a0e151c07";
  "0f141d11091c1b0f061d061d05120a0402011e061b0f03070f1708060601101706160612101917011e1f1c0318090f120d03171419040a1c000b051e06171d00";
  "08300870c8006058b060c830a820c8382020b83058e060680880507030a80890782008b898a8f080c89058d890d00050a080b0502810c86088f0e0f0b8386860";
  "b020e02818b8f010785850a090a8b8d02860c8d860e86870c898e05088181888f0e8e820c0f09818087878108090486080a880584870f8485028c0780820d038";
  "c14c026aa21226fd24441545f418a6547e23e61e05a3d2412a1f075bb549fd45baef5ef9ae2990c1f7e7a829c563b266a7f76aec824381392011ff642e9092c2";
  "8256a86aeb2795ac35e8de90e0e349265845e8726a9a31d2e3ffc6d423c0dc26c1187d67f285734abce15f48517f26e47336e70410d13efbc20bcb8d0776603a";
  "ba112014d81fc1ebfa723d5cbf9dff40b7c946b3266b4842c1445855bfbf8768254cc95a7986dc23dd526effbb421e29c3ed754c195032c0decb90c5892bd9ba";
  "a0c80289d0d6e85264626b3c0458d8d2a4def00bbb2780cb5f5845127ec03b2c4d9938c3980c34909194182051684110ee78150365a970868d272f5e57a77f6b";
  "97ff7e31890b317075839fde8c502167bc2c2936dd8155609d8f46fd4da11e95db12d9961a3b165da614570945a5728a26dbbb3cc7aa60fc1d5dd519631381e6";
  "31d7d0f7faf2c0cdb7588ec3b0e043def16c76e7cd84e4b20ed4f5b40ebec11df2a4cfed709a8a2cb4bba7133b7cf92177b8a61ae099c93383c94eaa52a90f55";
  "5c22894225a8d8fe690a8544e3e0423d447b7b8318663fe483271c044a539d374e6750734c180cf4b553c2f95ec946fdf8871062227ec7aa42e843d1aaec7469";
  "cf061334f19474c5fd25339f431cf7dec3173d91674777f988be281a9c55cf8d22de389e02873c0449b2eb21ccc12dd729150f6a32bdf90c35acb17c258ccffe";
  "2ce451b313433a992cb432fcc2b18f7c70fbf4ba918e34c7600918134a34f2742b7bdf02f7da58c4cc40cd679895633875ddfe6ddd37c3ee66d7ea2f90263763";
  "10436109a5555dea45a9140d4aed701502f41a2b22ab2670fe3be601a8dd59bf4e9e0e92db9bcae021d721d32d026a43a4089b6a4d87e2b13feeec596f15c65b";
  "3f28081a1a7e7b727475d3b973b27604937683f73ecebba0101daa9b0a89ed50423251df09b3a6c8c38b9540ca24bf67f430c2f73e80ab37edcd3ff7fb4d0a40";
  "7fb471764b933e8126ecf53a4af32845c6898a9d5bddf94a023f90011814c3db4d9f1bbf9284c897bcc1de8a410af5e6def842dff24e6d1ebc70f5f91ed7cf6e";
  "000e14141e1f0d131f10160f04081008051d0200171c1313130b1c0c131b07120118120704140e1e160d010703091f0c0200081f1211001413110718160c0c06";
  "07101712081b081a01020d060b000d001a0a170f1b02090315181d0e000c0c0b090e150c0a190210040f1b0515191516000f0a0101121f0e021b0101090b0f1b";
  "985028c8a0c858187098d8f8e828007880687028385020f85810a058406858c870b0c0f820d0b888a8100030a058901058586008b040d83088d8f058b840e0a0";
  "5008a8a898f06020f8f028508820a8f030c0c8b0a0a8003850209878c060f038d04840e8f8a8f0508810b8208038303820485050d888c0d0f0b0c86030500078";
  "b2e6694a3feaa964101cc74593d80222dff5e4ff81c3249a081a7884fdc8cf7c746f1be76b0cf35c13f55a13689febdc8957a6904e39d0a41d8942a30b7d5896";
  "8bad0f787820ca8c59d90aec055d0e019725e368a78971a8a50ed663b46dc00dcd76f9f9255469ee4c59b62af33a3ff14fecf4e67a9348fa96807a9cb00a19e9";
  "c9432c775efb63fc2edb84b45690da91191c9b4268a0bb122856d13916a027843b01e4e5e3be729cef1751c77d2b00883cb7c90dfbc60713efdad95a825424b4";
  "35055eb992cb50216ce7767689f701b2a4f8abd7e59fee56cf1909111685abd4923e4aa0b85ad7f216711e8584be537afb21c7f061dadf81cdff81cbd2e7d806";
  "b1605aa41716dc2e16baa2debcce043447fcbb5dd32c72a1d21e6c17302ef4f90f466e47965c9b24a1c68768bc3b972dd937ec421a471b1304f18ac774036ed9";
  "21016f06411ee56291a20dfbb9a686139134d5af6f5cad96d58279afa2adc0037b8ee355e0ea7682a00c7e2f3037b7daaa6ea368e5a14d817443c98f0a34d4e1";
  "f76dde149e9ab32c5b32825f4637b1a4ed1515faf137b75e77a844dcca394b97955d4f1efa3e1cc3c10c92ccea69288e7e723140b0eac5c8716a6952a440451c";
  "ff39c92dfb905b1e61977577b9b36c69debd5dd894a12d5170808557cc4dc80818b41f01f5bada804a4a980ebb4d36b80c7c178ca28840c088aedfb28ba1becd";
  "323bd1704a2fbc80f00a79240acb672e262f013fd9af92daecaf02cf8f2bb25c40aadb1f07aa6e3fcaf7d5ea296cf23abc5be270563b4d13f40695c708e70b8b";
  "1165fecf79e51ded2657b8865683fbf3631e99d0fd589c252b001da1ff467d6aaab22bb1d79107c785cfe6068d253b8ff54cc489c18208bb81a991a554381253";
  "4cecaef7f1bf8395672854382566a3906962438d1579f33a55a35ddf466061e7e34991c0f91db9ccdadd1fdb5e9281e32398cc4fc93cacd588324d9e1c4ffd1e";
  "f6a1fae104e93a90b48497e11b01c6814cdf243ac5d0774107fe9e066c74394a6cbe94d551a435ff9c426e9a2eec268487a087aee1126369eb3401df7ec8ccd4";
  "18010a1607171718141813191d0b13071a1419121910090018040b05191914040610090a0a1d1c14031907191e1a0e0b0e191e151e090c03080c1e010a090b11";
  "0407051f0a091a0f1a1c08191b190a130a061918120b050d0301051d130716111e1619161a0b1b0e1608190b1c1f1013181c06151810191104021d1b0d1c160e";
  "8818287060c0d090883840f088608808d03840a8989888281898f86048b0c8b0702050f8a000f0c06878880830a020f088c89878405878c0004890e0b8b860c0";
  "2060788840e8c0505078807040502858a0d8f07858b82888488830c8d8903878a84820a010c038c830200058b820a0e8100858d08060f820e040f86048d8d028";
  "720a184d72989435a53ce7c1422bf3433e3aad75534856ca068deeea1eea1bb8bb3dd5da835e09f7913f48f7e7254059cea3b83ccabc0b20736427b668d9f1bc";
  "a901aea92c2a22e5a7f7f53664f0a33dab19e5c06ae98c276b972c12cad1d294d188bb424f2a6dd609cc7241bd6e8c642811688832399e268d20e288f6c82e25";
  "168482d130ad67751a7f6f7c1fc11d9f22c9bb4674a5ff258c40a7f1bc2d6651a73f2682adb2a137da2d6dbba6951405154a07f67b9e3901acef59b0bf579358";
  "b44c417a28126949a634f7786930a5aa2587c9071ea11fb824d23ce77aa5e7ec74199e7f60063efabffe3c10f63b6762e20a74ecd17f50709ee19df4de08e594";
  "a378f41241e62c96967516d36cb3af9de5e531fc1c014e641dfb6b1a2e67aa14fd5c37d4dee2ee9e295c8ac9ce282d9d6201409ea8c18ced095e7d75d1e0317e";
  "f218a2c62f842816ea7c489a15f5c55cd0fb2760a6c4e93ddf2f9874005e07c674e3852586dd02f0eb0f8c75c4b8f6328ae02dc6a4f64ae76ceae7d58379756c";
  "434845499288a4388f0c37a92bb3cf1b237d9bceb671dceb2e1c794dd49d25b7b6845b1f0de5795fa17863e53887bf13923bde29c8e74c94fc86c0e1a1efa40c";
  "6ec91bfc91260c406de9102b1a1446fe980f31eba2e040bb4a991112fe7242f1b9292e1d1c94f1fa60521756a9e6f3531e549b404cc025f29dd4a5601e6bb3d2";
  "3ecdb6e046e5d086060e18838f8d1be692740c4ddb64f3a13c99a34190bf8639e78c8de109548d31eae0dbee164fb6e446ae5ee7ae26df761da19af936a7bbc0";
  "27e57e3308c67c7ed285fa896f65d79354ea4a91a0d80061e8f1bcc9911c0ad4001bd1ada8a45301cc5929e9bfb1c19b1b7f738992be8a37882c2d821886ca03";
  "3f4a8437509b4e47ec9114d066acda4ec67d8d95bf17bc006c19d0069bda68d78cd5989980b7a9d367c0d7e778ff4cb966a24a1ec629d1bc3bee9fc55b0a7937";
  "08880fb51105a99c589f34416951b4c648b57f2b742723c1f08e90c9c00009a19cfba772767b86e14ed9e70a1035ad7b76a88c435d56879e2425a9c5cfa4abf6";
  "1408081a19091f1f0a180b111c0e1b050114041b070f0a0f1b1c181d0c1d0a03060b181b0a19000b120a0f030f1803110c080d1c12171212181e190414121a02";
  "180f08160d1a1411171f19101e0a1c1c141d090f15170c19101c0e0b17190c0b1b101c0817171f1209140700100b1900150618091f1c0c0418031d04191b1b0c";
  "b0a0305028383030d0f8403038489808080860c0b070c800a83878a09808d0309848f030f858600060e8e09830c0f06858503858e8b818e8c808d89888a848b8";
  "a8b0a020d098e0f8e8d8702848f860c04040a090f8e8b0f0a0c020b8500848108828d0d0f8c83090c8d0c068c0f818d018c0104848187090c0b8f838a8387020";
  "5510cf0e9bcd5c2690a60edc701d30dcbd4cd0742aaf6d16204e1c1c878eda1c10db6f6a9572b49d862ff9e4cbebae726cc637f3cfbb3f38923be21f952a9e88";
  "90f06ebbb1c8f24412050555b873787445c2dd58893175dfde26a196c10f6ff3e138f064480767220c1d478faebb4c3aaf5bcf32219a69e435db693faa1dd8ff";
  "8fffaa764a8b11bb502afafd4b15c31dc737cf736cba1d1f274aeea40db1417773d917a309d456a74b6eeccb6cb88f951915fc84122f9bf86c44ddcda2e97b5d";
  "041324b7425dcf0ae73d8556a7472b0fcc9f040b800ad2922c7b46c93d8b80ed99c02a04977bc0e349eb75b21cdc28ed85c8450ca12460cba7ee34434939ef7f";
  "e785cafa360d3a5c94cc12a66a6609e368613381bae4d8fd379b05422945424b394af45cf2b39696befeaa262a76d730ea58f193be6255403e93a5c7c2244a9b";
  "f33bc65759dddb9bdf7852615fe96f05e23850da7b59247c6c42cce8d372368bae0f3eca6b6acb59d4a2598aa1ca9f2638ee376b576fd9673d8784bbf53708be";
  "ba592b2cc58689846b1c3ab24797ce7fdb5f2f30aa315ade735b31f5e3e0df0c1419ae75e02dda0e410130207f79e8e2e8f43fbe802b27eb550bc24e6d891efa";
  "a8207351ead836119881503ce3a4375475ecaf46b6ac6f0c954696b4348fa026ab01a7ca71dbc512b8fbac22538d2c3cd9e0972618e63af2aa3647c38cbdfe5e";
  "626c5a42622eb2d91e55e45feb990fb8cf1e0d32ea78254a45bf20f66a45474a48e4ac0bb13e135add459b43784b35fe0f8c71a8f02833d792ebcd40c9cf30d4";
  "02ec61a0595980f4d52eec82683ae2b0d1245b3ea05e743a21102e4a7fb6abaf51ade6afc50d378e60e6a3d8b08684f8a6259771d7a8b0e76399c0b8b5e7b9dd";
  "6b7f5c667cf9046c8efced1716b9907f1a81882716cbb5f88f75705ddd0ff3b804ef0e0197e83495110d039980dd44643f60b6d20643b4b87239f2679b40c81f";
  "b95b95d5ece0029ad8fe3eae8ab3b6f9eb5f5175bd8c0dc245ca2723bb48ef7deb1da62d23f20da6a3d282ac54478eefbc7ce3b23143e3eba314a276722f658f";
  "0b1116110309140a06071d020a1e16060b021718040f0b03041a1009181d040e160c18111f111d091e0a1003080f19170a06140208161d1e0d131a040b1c1206";
  "08101d191d040302050319040e100117041b0103010603021d1509000119180911011e18001e050711021f1b0f0e06080f1f0d0d1214070205000b1c17130e0b";
  "8868c0d0785880d8c878008818d070f8f08080d0a0f0905810b830a018e0f070108020504888d030c0c8a87070e0703858e818980850c8507030e8c0806888c8";
  "f070f81820885068a0984000e8c02818d838c0b0e8f0d09050d85808a070304070782808b8b01808e07030e088b8c860703028a828f068d888d0e81008984028";
  "891a82f1c61d1f1a514ccfbda893ebf15bc2f5f606a6a94aafa5e90b33e50d61604e5c8ac51a182910efadfa18dfbe60d1157ade97d0821af1c6f87725876a39";
  "8a19aa074704fbdf4eebf4d93a171b7b2a0c0865eace09f8542cee0bbc14ffcd87762e227c963dcba4e2ec3f27184d23cacdfd153a3d9d50534fa8bfea6885dc";
  "f5869e830c989f5ea873b8f01c73aae8c3983d28b895c328270d8699a0c27fdc2f0f7393bff0844a73732486397f041658ae5a10d5631469b7bfdb85c49875ab";
  "ff416d2a5ffa4c535a31ba2788f21717d672f0232aa0aa76b2530019edb42023d433b55a03284d973913be90f726131e304675c94bb30be6c88a24d23645dfb1";
  "cecdcd73fb4342e45c77869db37b0d44aeb2de429ceeced771cbd891151c9f1adedb718ce6315d5d3b6b0569b7b733b97f0f69e9eb24e291d9ccf35d5b237cf2";
  "cb25da74fab84b522d645aa359159208007bb3dbfeefb24518c7fb6a99c1f83c7ce75ca3776a89cbe4b7042fc67e7758b62c3012eeebcb427f0e75576baea54c";
  "136b8f4ad7c327647d21b99f3d6060b648f7e714b918e4b2dcc117f4d02f9995bcff9d0b71cb584ebd70aa84c8660f599bc6ad8023c59f7640decef67a2bdcd1";
  "25cd1067726338c44de1aeb26cb8efd72ec542facfb6c9984d5cae912775f893af16d92bc0819ce745e17d21519cde8097486cc5d22847bd127b79782f86f309";
  "9fb1d9898435221db8c167e80156fe3ec6f8c9fb90ea16b0e30966a5ced56f5f2e8530144d1b5509a25e0450d6870c39ba565ac5a538b50c8d9ddfa6f2f29b4f";
  "20cb36258bc9da93d56a1acf294dd10047befe078a01a8592c6cb9ac3311cedabfbc75f6c0125701b126d377f44b4f61f59fdf551c3352a2dc96bd77a8231801";
  "682335fed78096fbdf0c4949f2963af2a56a1a91b34601506cb0f15b5d16ba2c660fdcfa696aea2c72d179452f7b57502b6c46211fcbe71b398c3da62948b6c0";
  "7d0428c0331fe877b7d84cb9332c9787f4c97bc9a8ed4b2cd18ff718ca7aff2875b0e1cf2d757982bfc5074366c50b1ed887f24ba49a01ff756ae95518eedb59";
  "0709030f0f0c0c00030b06030005060d060509020a08030f010a0f0d070f0c080f0109070505030b020a0409000000080f0d0a08020803020d01020f07070d03";
  "08090d0e090a04060b0f0d0c060d000b0d010a0a0e0e05040803050906070f0b000907010b080b060f0e0a0c090a00060b01080c020307080e0b0b070f010303";
  "68d06880d0a0e870e8a0f8f038900058c8e00810e050b838d8c8b8a0c8c068e8b8b8608818f88070d860b0b0502898b0786058c87888e0c8002070f010f800b0";
  "4098a058788028d8e8f07860d830d0687038000808600008509048e078283888e88060501848685038d890403050f8a070886070200878c030d01840e878b068";
  "7559df7613dc51e27290141f0aa814150714d071081fd37425bd56d9b8972fc66dae2fd576c3bdb6353b9ca1b329b952a7815c088f6e38c4cb2a6ce17dbbd03d";
  "07443bdba72b259bea3a852fc2a08208fc2dcad33c94855438be5e8f75454ad0459fc45412df137e95e1d71a3d51f0b0aee1d5c366aed8d16c7673d1968237aa";
  "0621ad3fa2566d50ea9a25a7227eaabaafb7b272112e1ae0f334aeef17a9f108934eceb016e21ac1cf748828f42e97ebd331206e9f4437d221477102a74c600f";
  "bb9b691c55644254958a641959f4da12f600e78ccfa5f6822c51354b52843d957cfc4d4ad095c3a93aa772b25fe39e510986e1d78c7b93922666a60395c29414";
  "fb0d0f8f56bdbbb22a714bb957d3a6e9e094334b6851f87dbbb93df595f8211ab0462959ed47ae72cb086d78b1d61855a4693a452058936d402de03b4d2c7bce";
  "566cf31d11bbf529bee95f30481678f5d2ab1f0ee3fe424a91aa4f9bde35494f0f0adaba8ce6d4259b0e082f11848a916c173e5fd1f363f67cc483cebb1d2107";
  "c7fea101974c0ba21d3f6d8e8b357767651f02478fcc4b1c79b0c73263d453efb26e8e9e7791fbebb638e5c3ac4e142fec66effdaaa94a61382ef722978c3db1";
  "3dfc71f6343129a469a4c2c67403dc9ab8b2acbdb09db231f412cfe6baddb279eb02a6ae68524b055eca9810f78335d54bf72a5ea773f1cbca39b6ac7e0b3b16";
  "570b8b2305202f128b7bb2ac6ad44a7fa6881a2d459c89651e0340c829b15695e855c59f287bdb2a29e52b3d3de5b6bb8fc79eab124cf4dde7df98c472c2c708";
  "3f01172a7aea5519d16705249d5dd662393b8443c27d9f20d3b00ac450db569fdff499cb28afcbd145013eafa7f20dc8a3cd3236f415ea93aabe9d51500accd0";
  "01a81755a3adfbf0dcb0672cc1cd14fb296c0d8f9c882edc6102041d373e8ec8b5b4a147bd1927edf80e20819be66142a938a14002f55bb68b6f2e05c8f616d2";
  "63f536a1f654c4a32876a534db877076e723d328e88b733cc7af0e9f6b70cae3a9c638811ff971cf676d43c9dae4ac39c84ac794d21814c9b65727297d40b67d";
  "140913080710071c0412191015071711091411051b0713160d110e030e14001a001e03061d1a011d0f100115051b12041b0d1119021e09111a12171d09130715";
  "161b0211041b1506120b1500180016110f111e1504120512120101110600000906040a14030d0d190d181f0a0605151e04170008060702111d1300110c130100";
  "1890f0383838f888b8500860784068985028687038902848f850f808b8a8c058c02050785830e0c018903040a81830c0b0a8086018a050e82860b8e8a0d8e030";
  "d000b820088890a03010e81818f0809040080010407008c870f890f8889040c0b8d07030e0d08038b8b8a868d85870106008e0d8009858d0b018c040a0c0a8e8";
  "53b6b57acebd37327d57c69e495b16ce66b1aabe0e8a795f1d6ecac4d88a13092a5af4165dff16d6ceccaf1b05b05c38ab55ba59fd4cb5b2009eddd16e9cb22a";
  "bc397c03f0cf5cedeea2b64774c26ce4e0e9a047be440b5e7ed1ac8d7a4dcff5b2c306e4a1067971147602e7376a1585a680a37b79b9031313e0188a1c6946fa";
  "eb2e006b03ba1de845a99a6f76d8c9d5fcd2435cfceb676d7a29710c1be8df2d057dcf1ed1822d91d740dedda1091c595a400fce4057bc6eb502bf18149e43c3";
  "83e3e66770d752031e95bffeefe46f8489390951732b835bfdb185166dfd6d48fe3f74c66193b83c023c88cb2c2cd391e9e3b271824816ce54040430f0ceac8f";
  "f6ea51eea100f21270b66768c36f950a978b3a97fe1c17440a76b086b3d6654c0fa53d425f7abaf0a60cb5cc12ccb0ee6f54a4696b01ce2b8f5c05ae77634105";
  "22e2640778573dcc4361c7be9a8e52a91a6ca3bc75554aa851d5cf990f03e393c214bead4e3714215f068c6c9b12ce7d512224f4bbf68256b0aa60e01d8d9bea";
  "d213cfc027ccd84ad39a72bcde5fbadbd2560503e9d2280e23459a98cd1fe3324a846fa380cef4fce3bc056b0e28d0ce1ffbf18270a891dff0838f59973edb27";
  "faeefd881283edc655d5c0f6a5632df2d7d0873295c0ca629423821cb8c1bdb474a1740cc49914c94dda23ffe168f008255ce291d2774a1cdae1d95b659603f1";
  "54df8b3022d8913c3990caa7913d445fbaf43a7aa8d6c412d4c260eac21b1258508a58230730402582298ccb7a39f5d27bec5b62781714fea32533b5b46c6e09";
  "a405434ec25856d4a4efc221db246b7542fa1762cb8e24fc07b5461bb0395f24785311e0715cc144d7ba68586d673ceb4d59d790c51060d10fdcb6c5df4d6270";
  "a70989eac4ffbed8dfec2067d0dddb621821249b473f37d4193f475d3918d26e85c62f2a9212eb97c548dd52ccb1e713dfc649d86fc11d7a82b70232b61bdba8";
  "59533222c3edf2ce5bda7015a09b9ea7023c5fb26495b76a548acbb3e10a95cfd374a39952379108f15f4e386887dcc4c824cbc499f12356eca73a5ca82c1644";
  "180b1210111a1e1b13010a09150c0e06001f091410160b0915090807040e010c171f171808190e150a08081b0d170613050209141b1d0f1c13130b0a1b071218";
  "0e0b070a080d0d1f07181c16100e1b0f121d101f0100160c1c1b130a1a0c1b100403020f0e1801040b141c02070d1f06030f081a1510020f1a101b110a190416";
  "5020f0f8686000c02860b86038a8209048f868c84010c8a070d880a0e89890401030b88070181038e0b85840d81038484880b0d82820c0603010484828e8d880";
  "98f8606048b010a02808f8e0085080d058f0e060d030f0f8b078d800b8c8709058082830a818f048b018e0a82890b048c838f81810b00890c018483890a8b0b0";
  "08ee49a0a91f7b7d538e81e731ffe87ca3b26926f374a5b18ae79ea49961b3754f2088f213a844b1c907684fa042d84d6aa8cfed8443fd015c7889bb777e2790";
  "340c5f81f3f2f2b3c74148ef7d52a5c1382b8926ba3e28566a4f31099b403fa29546fe8e95402ce3371b346fd59ddc58b55148e0d491b36e9c1b4613c6ecfd11";
  "8da5763c88616f75b2491b72a6c2e67b7cf1e06e7b44357f5af72ef735d397c0448718695ab7997a075bdc7ea18300a1025e94c71b8ca7cf69fdb5c07c4c96b5";
  "22c1d8ce9338a1ea8891f8cc4f34bf455ff951107ac018376dc7717ad5cda349280c2328384467933375f53dfc6cf56dfbc5a2acfc6d9d4d8cb8ebf265e18143";
  "10bc34a020a6e9e5821cd61d85a45fabab7c209219330d18a5c1e0f6b15f02dfbbb63c6c6829a53d56797c50d0e7b243d1b926e9ab7cc38d85614966f28219fe";
  "533e9d815ad731df8e7fba05cf6116a59bc97e5f381029f8b856e370e3cbda237fca6aba2d9bec74db2db9f38b9215cd61e567d98a769d67c1d5c64edec5b399";
  "cca4acdcaaeb6863e298cf4826619543b13f32f43f973034028279a5200815e7c876c75549c676c963877081f09a276bc81e8f4d1443e8335d911d0669a9796c";
  "0f24958547614b44b273c2d80c42c2bd0fad28098f28e37bfe82b428cbfa30b5adadabfed9acceff26572fceb24e905603701399715e9f41f85d9fd0809f960c";
  "906759f692df63edde8067c5c61737ec72a6c4fd1a68052a293781044b343a37ceed5ff278af54b9628872548af57f9dc0c3c71325ba7c727bcffb119ec8290e";
  "b4ce9054135695d87b1bf05d5c0519ee4c45ac2bb1f90794fe77d6dca4a8be5b224f9690a6d29bf7e6f16320acc7b6f2018b7a0504bd44559ebce85a39d8d7b9";
  "e27ad86944aba3752ff05442d857399d43a7ecfbef5e20deabe38e7f3932b8106aef3bc7c342400f77efe8738aab5bae6eb9f1b622916a311cf52bde2962eacc";
  "2d01371562af6ca2e037cd3c7290b3da33934622d4bc0a45d2645dc6f01a2099702144955e2f33b4443b2bc5122ba7c783faffb33e41a1bc3c69e73f76b1b019";
  "1a0b0911130f031003090c0b0d071b09050108090200090d1c110e13100d0b0403130d1307100d121818070602051c17071616060f0c090009031a0905160318";
  "0d1816060503140709011c091a1c08140b0c0e1c1614010804151013100f0702041f1c19131a0414060f1f1400171e011101040e191b1307130d1c0c0e0e0119";
  "38d020a05808a8503898e8309820608808f09080c8e028f0c8f8f8d8f098503098e8a0d00880205860d0b0a0e8f088483038186820d848d80058c00810b85080";
  "6868a83848d07070b01880d8d81038d8c0f8f8e8a0f0d0b8c08048b06000f8781808485828f820c858c0b0b8b0206098b83028b090f0d0c00068a028982810d0";
  "876d74d25d4dcb951f3c7b809a00b0c9e4c06f63c003ff7554d6e707143f856f21d8c0a2038d79d131d7d857dd89a3db6afe4102510f40514ff31807e3ffd57f";
  "10d5e5be4cf668cee685ea17371382cd21629b267d047ef554718026ac278ae6d0b9ad752495ee33fe0d6ebc88bd89b2b9513d18cafe902051fb36a7ec958ba1";
  "7291c5bcd9eaf3b1d07cad358eacabba5d50022038c881015acfbbd00c6cf3d9622ff9f7b3a8a10550e2fdfb1d2f8470d481d50b10f56d4df1df2a8a5cbc2180";
  "58ef65ef6205692cf7cf97f74811918110693062c441052ea9b7e6e9962717e5ab350168049e0afddfd96c44b5c77c2d98fc2b9ed43e1e2d272402a865d3ba19";
  "e0c113e03d8fa81350c9759d948f790f12ff1e39e0e36d8f3f347a0c632115c6c2e6d7c6781e9c4c9b117a77e04787cadf1fec144e84c109bc9c293a47ac368c";
  "cde62931d99bcf7208ed8a535ac15fc95fd255e7e5ff5ee21757abad342a35601f74632e01deacf9bf4483165d16354c0ae570ad3d6299fa39a5fd7897b70791";
  "22443b39e37c0be48e0646b25bf0e755632b92a2f30728a62eef37a0f83313c0e86ec93eeef18fe8e0d802153748596b2aa656be03145d3d30c2438622fbc51c";
  "c9ec177bed6c2ff36678b50203e1937de0188f5049720a24664c243026a01ccca8defa05e137e7dc20de665b025aef0ffc7187209f76c5569a071adaff849ec9";
  "dc48825844cba6a4ee4081b6e71b5fba22e2d94896f5720038d6a34f9c54218800519aae03ac289a2b2996657ad6da9a1c29df7a0e53011baf51ccd90c7bcd93";
  "c4efc411aa28fe09935adb9a418634a732ecdc1572db480132726073e7cf2a4b54c5cc5fd9eed2f4871045ae676861ac45934105adf31a13b34eaa57d105484b";
  "96ce2d98f4f0509a0f465e528d948572f4a20e077a31a3ecd014bce917662d78d6452414e31afdd62eb3037fd34df94ce79c2029b27d3df1d0b101079e93e710";
  "274e3aa3e9902280bd773e64ed3e7be4453ad756b2140fc2fdc7542f69c400710f9f1fc2d8c5089bbf752179b15814c0430fcf5a0abc4b8983308c93262767ed";
  "0f161b1d0b0b0715090b17021f1f1f1516130c06121b08100c19160a0e18131d19000412070e1605050f0015100907161e1a0b131f05131e0f0e000f1e050b10";
  "01090713120e0a0507040a170308100504101f1104160e1f090417090b091b1f1b14121604031d0915071c0a0b11040d120011031d1d0000020c17000719141b";
  "e8b00878b0d86878f038a018f8a00098d05860b830e89070b0d8f01028f068684828c858b8f800304068905830e83028703090a840f870607818681050008060";
  "784018305828380068a078d89838288800b070f0c8c0c0e83040588830a0486040a848f018e808c800c0985030f8481848a850b0b0f82880b060e01878d8c020";
  "3a5a554654ff81d2080a06e1fca762bd0e7e6a6f39bb3209030df79a1360e26cc3a09fb85efaa26cb88a34f0bf926ac6271a4ac33e02734eaaba1ff0e65a81bc";
  "a0e30b6cbfb1d2c99f75d534ffdd3d9035e107b05cfd3865f42287744ec7bbd1be91ba94e660d3b5ee5e603806037261a1cedaf0f2cfa3897e06e13829ea7a84";
  "21b6f35b26ebb1f43b209e81ceafb4c5fe4b035aab83e3614d7893d39040c15793fc88124813653c58445c7eca4489a975221644dec01da4a76feca5164be380";
  "fe1599066451d36ca6535bd0695f68da58459fe5580a2461c02d7d73f95c8f084b241c4336a419b97d2c3de1bba11f8425d19715ab9729740201f60e325989ef";
  "0d66471ccef92e1c5617d37bd81af319d9163a806324b7e92c491ea769b17641b6942d49a93b12ade31aca240fe479763270a7cad909d5550be027a8940892f0";
  "ee2e8bad63e2cfd496dc741dfba400e56008b8e4101fe4e1ba7c285828cf532a010076d086e9bea3e399c046bfcf775dfa4cce9e1729b9eaf05d33dab844b288";
  "f7cf6a5b61e054a21d4b19f9153d5f4b451d649c6e6cc13ec5a773e3fc97d60193eff564328cec45b63782e2cc6a9eaedb03d033ddde03b3283fb6dfc4b785f3";
  "9258e724807850c79cdf4142d1731517dd76bf3bbfb2b83ff9e28e5c790100ffdaa922d39b33bb93355dc7e7fa2852b612b2c5a062e9665e0513224680df3120";
  "114cdb3816399fc18fa3b2d0bd3b761f5f6a77d57cdbad6d7e36b34befc07ee2400076149353dc3494e8dac22f1f06768f34c522b77e866e2697983b62b3b19b";
  "ff003a7243c0332ace17e30f1a0c210f8c773df48147eecfdfff5162a5b1b7dceb747672fe3ceec0dde2c4f4ab0d0d40d07831b7b4d777522fc6dfcd182b81e6";
  "b28957fb5c31b9015f24e304c7e736df64b659c9520f23133fdeaa86cf8389e0760ed7e0c6e379aa1271f4500bcbf72058c1e3a4c31591beed892663144af7b3";
  "128385146b38eff4991a126b63832540465462d38f9c5975ecfdd48074d8063c01e5ffcd939fcc2d9bcb86dc1744d480a8d490f92ab9112c1bf4c4fe86b4aced";
  "13111e1b0c0f1313081c1a1611050d190d081f15181918180c0f1f11060508051e0b0f0d120b1b1d10100806171c02061208171d130203181e1b1e011b061604";
  "041603050f071710130d0a0300101b060a060e1218000e120d1c0a03131a140d0712050f0201150801021f03171b010601050f1c0715160a0f170516090b1102";
  "9038587880e810e848089040f0002818a05078d8a0d84858c8d0302098904860b0702820f0b098a0f838e8585048c870285000e0c0d000204048989858c82878";
  "782000087078b060505038206840e07880488040b878b01838a838c0b898004070486838887080b8607048c8382850c810b8c8b0e0e0a80870d0b8001800b8e8";
  "6c7ec389ef3ad125a0778287f35205cc763a62b68b614c17e9b4e0536ae52fd6ac40438c60848bec0177afcee3bec019fe3d713308a23d106d2f8aca5e2f0ce4";
  "506266ff101593d9a1e291288375ec0eb64004ac268994581ce40be6e57ba969d84e9464466fa78c9408997f47f9ba2f72c7af25dd8c112f7583f89bbd6b13c2";
  "fca06df367110850b7f30ade58562571b79c60fda9c11d24cd068d27b57f9a5738387d2e381196b6e84760563c5b3d4d2bfe40d7dd848479c1a9bec5157a6e5e";
  "88d2afd90a2425967f6e0ab8b231c00e393d3b6c5c51430b2463266aba9a166fac71eb0e3155b063e20964a2ce39b7f16e00f72e64afce758f3225497c1e1eed";
  "16fdbb672f88ea3836832f411f6a1e2a445f3bad2d13259bc5fbc6d63cb798bba3cd3fa0f3034a421060144260867d8fe827b8875c45b363886c1fd14ad9ac4f";
  "e76387273b8a6a1015b54a980f3ec3f43888a9bce86e61cf6485d28f58c6fd99f67378ac03044b5cc8073dfe4dd9c3824e34b701dc3d2f7d13552386ae77e231";
  "6ca991b9727e62280c124d0ab9448aec94a59e524ce933c817eaed1f381944e9000c1b603757c9bfee7bc42ad628d93210040951bcc59da5b83cd4651d1560b4";
  "b49f272757cf3058de8e56e3f1a2287127eea1f1eb2ed8a8b28a43fb756d0baafe88e499a58ba36d4f2c0535eca59014a1f19c39867c6ad171b24e5c53f358a9";
  "288967c813319e1a69cb63d94d9cb06f3c0b636d5e04e779ffc5166da65716824d8e21d74addd7e8906a887ae214130dde449eae948e31212df8fd67e170bdca";
  "3aff14529746b11173971ef3a1f6474a55696132c3e85a7d878550e91a2ebb64dacc435dc7c8e479eddd20f02fafac934a03469eeb3771f6867da357062b9529";
  "90c906b14461d5a487a1ab63076e04bea07d1b3f0dd8e6290a0be025fd228dc6dcf292b8ca01035d50cde4a97712dd580ab0880a42c3642d0a9ca218ff2c3b7d";
  "d17d27edd2e4c4310c2f3457998d66099a8aaeb60b57ca97c3283369817bb92b11e69db7b854a4b7eb2fdbb2a94b980b5add0e2b0eb13c5a8c7e9ee1b8df33ba";
  "1011031905150e001c14050d06101b0d0f0f13010813100901070c1e0c0f1b121b1013070b1c1a171407040b021c161910191e020e150918161114000a070f14";
  "0e0403071f03170f1203110f0e0518021f190b040f181c090a0912190c16101b1a1505120f120c130a171102061b11101f081c041e04060203081f0a02081803";
  "20a0788818b028a828a0e8886068b01088b8b8a850981060f000b0c000a8a01038f0b0b8209888f810e0206030a8c0885888d0d84848d8c0e8701070f8b068f8";
  "788050d04850e840c8383840f0c030a8c848487878802000e8707848a0481060b8b0d80878b890f8f088b0f89058882020f81800e00040402878b858f830e080";
  "9c3b86fa930dac3036ec6bf4cc77bff331e3447b71b77c6230644278dfc9fb95dee0fde9ebfbec655390dd5b2337bb502259a29ff9b8ad77a142ea686e53b919";
  "2ec710eb3e69b59c8c5391161525e6fd67ed935afe70168fe3a72ab3fae0e6bb26a9e1676b7f532a5e8165fab3df33f33adaf7732b0a8cc7394d15a4b63ef548";
  "61ba806856da35801aef1e3b53d300699e40f2723dc17a5d836db4962544fb7c02a2f63fb2a32960dba23f6cdc8968d500956fe7ea7182a0d824a7529374fdeb";
  "485e04c0ee1019852826dc160dc3fb349e48e19baaa732a13a96add6d6cce86cbccf03b314766144fe4b2d4156555c35406abaa7c0367d47c4f81ad365bd4ee9";
  "0324cd85ffbb347f55cdfbdc49e6bc7e3f952a6ecf8c835f64208052df65c2aa3199b445cd28fa9abf8ec472bda8f8b910fec41901d74159368d5e71b5ee22d6";
  "88b0066344fea520baf83ee8d326fcb15a13286e195572565cdb2d5e8a8a9a3340c1cfd8c59436e3ff521639e87d9599bea64bf663629d4312019d0cd6ab665a";
  "92037fd5f56c37b804f781795d6a866e04cdc55b5ed45869d027c9472d886bd968a40fadf64a22cb2e72290783ed3d5bc00c634a96dd5050adeddb79e61a180a";
  "51667932df511d2bdf6776ab0e45815a2d3871eb4dbc5832614d0f6a107eac2c64cbeed8e77705283d4a4a898caba1256bf65a3d9be51a206d7e89de37c2e6a3";
  "0cafb8fcf772837cbc0ccd0837372d326e6a519bcfcc6cd4f47c71dc361103ada0b394c97a13e0d269076e11accb02ae03cbebb1638d88fb144bf8db62a62c92";
  "ffdcece2bbc4aed3dbe19325412d264ad01e544ae6c773a283421f128a7975c1d2bf339d1c6dfcf1d9d3aa03495d01c1dc5f3e77a259ffbdd48dc9bfc39305de";
  "5a89ca692c71d1fc50b80e7c9a32bf1e531e82850cf6d0ce4d9b1bed403fbc1fefe398701cc6b0f6fbdf6f25196f12d7c7101a59eadfd15c409adc8929d278d7";
  "8ffeeeba1403626857f568285c5df13692245ab24f069ce824e81aa9fae15078ed57f6b883bc416d58dcb766a64b6d7385c5a87ce52e2360aecd29111debcc25";
  "000d0902051a13171215100b160e100c120418080a00021a0e0518041a060602030717031b1e101216140a1f0d1815071602071c010b160203181908150f0d1b";
  "10011d140b0815130e0707111e1c1b01121e16110f070f031d1200181c161c1c031a031e0e0f0515180b071c051509081119061a081d01100c15050b0a1c0a0c";
  "6850a0e0b8f09058889858b008a800e0d80888e0500858606060000870a000a0b0388010a0e840b0d870d898301070d0a0806060e87800c060f0805040187868";
  "a0e81878c8e87078d0d0601098b830f8a03870c0b860a068e8c0c830e07028b818408898a81860c0e8804090c05860f038687070b848902090f8f0a008f868c8";
  "a1c5e5611f6415414d2acbfc8300773c761ffba35208a1f78a844695e63a101218e8286aca6f75ab708f37e650c5dfd4f821b27bbfc917a207fe83759db7a57e";
  "2a4cee2985b547c181cbfea1f93d46dd776fcc2a198dcabcb00ce05802a51b98384df08fcacaf6cbe8cd56c5d0170ff88dfaa2f2e1e9fe9bb88d1dffce531280";
  "e573e8f29900386f210a85b6d3b2f5e40d448eafa19e46895e01bb5501d8b221be438a22dabf5a61573b1fbf49cb64086773d350d614473a6bdf71a797b85561";
  "cb4c40e1ec7d70549e2482d224506c4f6f58b1dcbae1ac4f1c702728ff3f4355b850bccfc71b5f37d36782ade7894c8c2a4cc3138eeee1b303ad08195eb36325";
  "7d7791ac6c495c318162da3af66b20b97a5720c8d3b87553aed39c4ba05fb74d33cdb381b10d1eb6d1406a30302e01a5f3cc03247b0f9af1588f73efb0735be0";
  "235ab532f1c5aae235ae00286ced0c1436f2e74a1f97dde24f87ce2581aa2e111271d93016857cb58eb152da9dd7c4eca0e1c972883583bb3431f8f7a9b01d51";
  "09d8eee792b0b8271bdce1978fe4673c76a6789059c3842796464508c4ac03f9b02537103ffba422fbe68fd57ece05646031aad2b0712cd031035a0b5f0f49ea";
  "c5b003c691ed442d00b57a6ec58abfdd5ca978b39c93b36200257f6bcdd454b51c8d93b88a1f0b69689e7773559b10dc3be5ce6dff713060fc1e69fb30e3dd6a";
  "5a575c91c73eb58c37719b8a32aab5fc23a1b4c9e54f63f29b45dcab59b4f596b1d7e9221e4aea0bc7b627d4184d597c7d6d42ba47dae17fe2027efe4b8fa723";
  "edeb622acc40da9b2fe1b70785b91b3c85a4d259e0cbd43ec10d5365e459aeeb7a5374a0df9e86348599a82dd543fdceea48be555d06c562d911bc4bbf5231f8";
  "2d7ea7ad0bc21835c51db755fdcbfc14a7d2debd04b025c34666918fc50b3224355805f621b8951c24ea2a50e67861bb443b368fa94455f289e476b420dd7f6b";
  "3d1deba6eba480d57b86abc38052fb63add2e16c84792a788e16008fb34f04fef3057b432e16a57db856b455a81cac4cedb87a4f9a8a2631f444aca711f2c57b";
  "07010c030c0c0304090d080b050b080f060408000d03000c03090e080a0a070a0d0c03090307070108060502050b010d0d0b060f0a040300080c060702080f0f";
  "0f0707040404050d0c0d000d0b080e020a0901060a0b0b06020f09050f070e030e0004050206060a0703040c0002040f090a020c0c080106060c0a010b080103";
  "60c0a0a8781850f0e0c880d8601870e8f0580810a0e82018a88000b0a060288090600028a008300850c8b00058e8287880d8488048e8f078707078f0c800d040";
  "30c8287870d08018185038c00028c820080890e8a878b058706038786850207080d8f0c83858b868c8e8c8c04098e0b06068309860c858a0685098c820883098";
  "6eb8afb287cb0dbf3a36ce0cce98969498042b95ed800b7e6df96d0e5ba41b89f4d726ea9896611de3f5030cfa063c8c9d37d94f7bae3fa63cc54053fce09d69";
  "2d239d004c434d331966e002bf1d4275c114c1bf6b9831917b0e0e4492de358f0a658e15351e95ac147934fb70ad165764abf08e1ab575dcd54c53c0e0c1dd4f";
  "acc22e4e5f6a0da83ca6d0f0e911ce0df8c13ae0fec59372772fd1bb960482b3fa78b2a3f1894852a8e59f1836fc0e3681ae812aaf1544726111fd81d360e1b5";
  "3d98d48c67c35317d938320a84aada52331f5f1ec72e58e8e8c846fc6e59a0b8f3b234694ae0f72e8ed433d1692c54b1ef30d1b5361b7d14951133c5d2253e70";
  "0d4d93a18065476c514a92afcde82134edb0d95ce8639da2236fe58c14604a82321a46e981b5933cc4bc4e1598cd664512c7eb79cad886c5dd74647fd68156f7";
  "713eab73428e90df6212dc4f6e304909a80f6c4b0c09d9c3f83dff53ea5cbd3487a87687e6937a2524212f2cf4712ee7bcb187976b04341334f32863ee296045";
  "8714e55c0d55e1ddb9094b69db76e90ae03c8d1e1c18e25bbbf511f345c294c1d40df30998607f193fabb4e712a4d4d7c07f21c2909fe75ea9086d35a5d794d0";
  "9de9c3d2485bacbac492469c33e142b550e8a024fb0477bf97854ae7bf6d12dd47c73cddd5ec3c752d569595d83ec901065c47bdc10f722c0fcfe99f2210a6cb";
  "6064336e520d624919ae471228383f581b25a19086d5b16dc31dcd7fe8b271ecb813200cccd46b2b0946ac26550bafd1c04bc2fef26d6b4e0823a3eb001d65c5";
  "90e94e16e587e5b144e28841665be2bb609ff53c58988af56063292031b58fb8c1c05893cba07efe50fc77c5efcce61348a9167c063fa4692342d332660c1269";
  "8802c3db43a20d29f77ae5e5c352f81bd4fe404bcba25462f29d119e07f647f4e11671cc19960dad7b8a3bc3e683435962b76f7735c687639bf49a9df2be6345";
  "d423f9f5da9bf5c8724f54461e528d39363f903fa939414874150cd06c5a263b29f9723436d53b9d410e2464bc369e6ea408b8c7fe9244b22fa6685af5470345";
  "151b0113121b10010a091c14050f01081e1811141b021917191e181c1c041f1808000c0114150f1303091b1b1b0601060504041e191a0d080e190906031a0f06";
  "020c0b071d040c08080110150a001006180e131d120c1209000118090814091b17061c100602061f0a040c15111e061c1d16190d0f051b020216080d141f1810";
  "3068285088182880b84898c810805800c050181048186038603090a898b83860f8a0988048e0b0d828507068f0e838e8d840001060a018f8a038f0a80810e0c0";
  "387040f8a890a8d8002010d020e03038e8d0b0884818385860d0f030b0f820e8c0708090e018a0302070f0e0f8a0b860384868c8f0e0688800f0a010d8e89838";
  "a6d890198c0cd3254d32f5978b075f0edd5a2eb1af3ae9c65ec100a5880904e163f5734f8ac18106aba9aa6cb49e88ed6851efef9e72e3f2b013b0047c14761f";
  "ae84a6af2fdd641924c23275d0f5e993cd0880ae4d2bd3e869f867959c54b11d79e4f468d3f022fafbfe88da611ee09d0728ff5495e2a0eee4f1756947a6547c";
  "1953cd75ba6bcdc0874c90a9e3c753dfdee73c194786610c1ce803fb94bf60cf9367a8ca01afbe7735967a7376a7ae1ec07316017dff259600033c373c5adfe4";
  "63d59d79a1d26c22132f97f5343326488b77d0dab6a192760d4adbc5376115c893c4f8de8ccc6af7d054e04023629c4a3eff1e376620d86a9322b59947a4190b";
  "26456283c9e48e2dfc8d636746d86e94feb142a28306365283ed4ab0bba445b2306cbfdeb88379114c1f0ed56d32c71029403469a738b798e6764abe675d877e";
  "b7e6cbc6e793dd0a038621b833a19b838b635bec23f10c7c02a7f065a82ebf724d962e801f58658cbe449929a8d2e09cd1fd757234e4c0eb39eb724e093d7849";
  "cb1aa1d9d91792b05e27575c373afc9c86855c7988e73e6d16f36150bce51a8c4270e819b33bde2b73bc4344dc353d32d162f3f208be365467a2cf21afd54725";
  "977968aafd98541db4e1d4b8b7276877df4b60ce77bf5d62df3e2372af4ba0b7fb34b281a229ff30cca36132fc7aefe7721d86ac3e6585748ba921f8910a89b7";
  "1cd99e0227da637c56143b311e739f7137e4bbb9318e96e8f1295e433064ab4209572374e59ea5d282ddcbfe2136722f90edfb33fdd3e2f723d24efa67cd8523";
  "6100f1f626ff946b90b20c0ddc06ee565dc2f77948fe760b1cbc7db48e7367b7864e13103e5231d8d52a7a95874cfcd6eb3aef3cf41940cd860073af4c432b68";
  "7d5fcbad5a83857d0bcf8b0611f21a945024d3195d81294757a2a4a1655020ef84d19a3ad27d4f4d9975702d2eb6192d358b3fec5eda07b82742d43f74d7cae0";
  "8a6a2dc68a5afa60993bfd71c44226dd846f888eb9894593ca2f5c7bedc6dfc77dd99b9c26b94897af9bda04da8ef2f8bd77a41632a3ee867fea5385db10aef0";
  "06170c0d0f0e02130c0e081d050a07070d151d03031e0409190f070c051311140d04061c1d1217170716170910031a090d1708091503120d0f1b15021a030604";
  "0b160a191f1d04180e0216131301060e13000b13070d150f1307040c011d131404091806151a0317171a0d1b0e1a0e1b0b040e06021800151a181c0f111b1605";
  "78a0c80800485010f0204088e05800980828783890e080f898d838380838301098c0401878808888502890a88048f048f89828480068d0b8306028b8482008c0";
  "00f8d0e0e8486810f8b8d09820986050c8f078c010907838f8f098f87840207080580070601898d0f8e848c0387870a8f870c050f838c0f088b0c8c0b8408890";
  "e8e7d8e8ec2f617b1d4d118416acfb32c47ef05f45cb4be052d371b4412424970328bac56f0a5421635659456b11575cbbfb2db73f928c2b2eab59c851640bc4";
  "ce0a5f5678c33282f8193a720cb6a21cd15319711da8292ea0294c231ef37e9dbc54394c4c6cbbe2185be1b94622749a08f0554c984e4259c96c30c03850d38a";
  "d85a1d8072dbd90e147bb4013b070f9adbfb9e7e2890404f87ea3285d47f9ba2e0850c93603ce8c73f286893288b77a747deab99d3c914f657886dc81010b651";
  "a2fc1e8681dd10729a57ad3b4aa0392b535f94d1662a187079824e30f3e2450499ed52970faff4a5109ac0638f9f443a73911189b4879ee5e6df87fa98e527d2";
  "7dc66df2e3099c6f17d93115b40373d8f6169287b18a8b77c01ad17890821db3a414452b46344b739217fd0f53a25dda8031536cf3e4ec595ecf43821a1bb645";
  "43ec959ebf2d1e1d8ad1d31402073bb3ba981f56e5a432e1d66d18136b5d24b83690f12bed014d46d4794fbe9951d839cce539fdd548c6d9d17320bd585047ed";
  "74a86e6be004eb2e47bbcaff42bf010da54233b3c66ee0065b8f15743fd857381e19275a6ff0f9be257a2741e052362b067949b0057c3ab1cec7385e3923eada";
  "c0302e729557b4b9f16b06fa7dc96e9526fbd6ead0776f4abf7af27d21ce1c11ddc3d830ca0c6cf4493c319acf1536b629357334ba6aab58b63d18100a5c7f4b";
  "044f6d5b70545be313e9f4f30c87afa8494d28453b7c30b0f8062ea96ccb112a36baea386c045cb2ef7069f9eed98f38eb8282021ae8f1f597032f8c25491c40";
  "33c12d000983b0692e026197d0e02962565ff15fed824a6bfa63dc0e20f65d5248bc0c045a3e9e2c55a8e316ab6e5b5819377056d3b60361e79607d9d09bd131";
  "abb86f4d95d02166838a655685e05d33bc9a4f296a977b6916245a4b39f7074695a0dae81004e3d8a5220e29c93c9993d8cb94fda999483447733b31a02498ae";
  "6dbd378a68d80af5827f719da786aceb3f6c07ee98d3a9af01c2c8a015a3f5aaca9c32c6b8b1c8ee6299ce698d159454e3677fd32abc7b59cd6b1909ee70524c";
  "090b161206051d1f160104170a1d0c1a1f16070101061b18050f101e070b1206101c0817011906170303140d0e0d05161c1505021913000715191d03021d0a0e";
  "05191f080a0005081b050c0108011118161a080202101b09050e061e1c0a0904171516191e1a0705131f0218101d1e12150601060f02150d1f1b000109050512";
  "10f0d040e030507038c048f0881820a0b03098a8c890e828307000f8e048f870b048c8d838782820606020d020d0c0b0282000a8f0685020a858b098e8887820";
  "f880f8a08878e0887840b840c00030b080e860a850b0f8b0f8101058f888a8f87880c000487868b8f0b010083828104878c0b85008c068402850a060f8b090d0";
  "af705d3c434c3cfd56c594af63496c135302ce5698e0621eb13c9fdd69b0e6720776770b07e4592cd56c97016eb1012c63b27c2d817d8f7151ceb669b908e166";
  "0bc4500b1377892af4272e0a87fc609f749469b6aa64d34e87a8ebaea1fa78ae1d8f1c2ad7338f7f755a99500dbb1312d97c3df855ecf18531a1ec091928f80a";
  "60e69586cc4bc74ea1c70832fc440803e2a6acae173f90e7a1842a574c364c120542eaea0f7a2aa6bc25741584472770159fbbb61be9513da2b4d4535813f2da";
  "3fa5650e1b6118640217806d81abd2b79b6a7521af3de9c7ea1bfed52bbd3b21ec588c40a04290f694f5d4703ee9e36f6e519f351768de6a7f149e790897e256";
  "0aeee67f6e35b48d18cf490dcd020d3451384ba44e072acd475ddd3e2b91a343bb421966455aa177be49561176ee5a83932c0cebe26736a69ac98dc791bdbc11";
  "d90e2972c56cfdf5824002ab3ad61bc2cc79a8723d1ffaf12d9d2b42f0000a3107d62e9908db6a4d05f4786bbeea7498976aa6d725a2ba013be1f99bf88f077c";
  "2179384ec2e0acfc1980937432158f346f0e3f280079615d0a61b7e831cc50a12034ea0354481d753bd3f1379ae4ecf62694c54fd2c44f799a9c1c9794ce3c53";
  "22d5847fd5883f91aa65273b5102bf401975ab17a5bf6b6ab5bce7558a18ca0de5b1cde7ef98f5813012336c390738b24be5172ad061c3170bb181a439150c4e";
  "14e80d022d0613f77924f8926e97262f25247e4f86fa8a39243a90b6d29fa29232181fc327e1daf65888d21dea6ec3060093f22ac6bebe53745c410e7098fc6d";
  "8d19b23481bf5474b030baf9de4bf5898aba0415b5b545de772cd4c2e9f82810f4287a9c5130944a8f727f9f70545c54d8b7e871694ba8209dbfd87a1e682f47";
  "b8c878582f082ac6c1802de4d2005a17fdff3477c72818353f8605dbc580daa624e195fac9712c8f9f60005d76b6438368fc36ad937a5b5ecd82a672a91ce1c7";
  "fceed04812d9161c9686305c8a052f0d005b16eb5442dc5233d924e53e2f7d82ec2c8824780bccd459e0ab594577d5dcb76ab6f2bc8d05ba44017994fd3ad9e8";
  "001c1701121a0c0f0c0d1c1f10191e0d0f0e1a050f091113091b0f0c01090a110f1c130e181d1b1e01180503071c10040f080914180d0d1f171017101f010b0c";
  "0a130e071113011c0b080c121b01140708070b121c1e1818021b0004130813141606151b1005101a1e1a0a15160e1f191010000d17161a05180919170d111109";
  "c838907008e808d0f0e040b8c0285838900050b0e868e020e02058c008c870d818f8480860a0d8e800703078e048605868e88820b00898c010f85890b0b0a0a0";
  "1868c0d84098300860d888c858b8e0783810508820a048104898a88888c86808d0884050b0a808d8a0d81048985898f85888f8f098581028d080e0480878e048";
  "0db05609243358fa185d15893c8e086810b0f6021f4c039a9f3c8ff7fcdbf1b70b4575c7bb29d3ba6e8022df7ac626644cde37565dafddbbd37be5d8ffa467c2";
  "8a252cfc35e902034622572292598f407bb81dc07b18ec6dbdff48b37ddaba9b2877bdb47919281b84fedcefc57bd5776e342866d8efa6930788ea51d532b789";
  "5f76c4cfb1e620f5b1f118fee54fe4f00e2546524b24ebac0e8772c4efd1c4edc38b2a0d3ef52f7a7b002d60542ce10878394c93825bb719eec9ab417e3fc607";
  "ae2ec2e3cf31877ced1b86134f5276be1a70d1c88df22f6862ebdd5fff0dd6a44d7401231146b82927399aa1350ae774de466123df0385e574cf9592498978a5";
  "11632e79c4c7adf947532f5fd919a34c3026c5001068a2811f214b5b169975d60e29f47ba8aeb65c6f0558b3950944db3e4595d9d79065255659ab2529a4663f";
  "3f8cdacbb8ac5c5a13925c84ec239335019d60addf8759f1a7b14ee90620d03213d6b459c3c7d903062a66ce5e30c87f508723d0288a9a36ab9500d6aabef583";
  "ba9f2f2311d7d3cc7f808d0c36ca738fd9457df64ff71fe72b444da1f55ace6037d2cc58517402777943ddc15a7b0eb65844da86cc66ca0f08406c4cd1a77dcc";
  "dac7e756d0b631a77b9a154d47e3eec0917dda6008b14bc662378c3a7e730af9ec849a1c98b6bd24ce7bdc035645f2543c635eb034691c06622f4cc3bd36cc29";
  "4b785cf81230b9de6246127ae82b64142cf6b866a0ff28addffb1749e3a77fadf20209754ae57f62574cf829ef1f37da96057101efedccea119fadb358736ec4";
  "fe39b6a3a475f06f562dc6d9a8134fe66b75c33b5f87099cdfee4ae64de70b7e6759920d24716175b0555fc7cdbb0d3e60ea2b05cb92cac913696f5189230144";
  "11f254daced9f69538c03ad4b686e9d043721c6896ab2ce1635a1bc087876641587dcac61c13af2db2bf370983a4d61b387d1bab6f62dc139dec5c4c36c726df";
  "75cb96a0cd64f87fc97c9dfcb464fa3f7c0ba8724d75e92b5c34a57bd2a96555a965c8eb112b8a90cafb0f787710539b299d61b54669a64a6df2f7e270d7eed0";
  "04010d151b10101110191b1e0a03190e130d1e040d09131810030107061d03020217121c07190c00071e0e131c08100200020f0a1d0a0e0400100e0308021118";
  "1b080206010f090403071712070d111d0c111b1c0f04110f1f021c11091f1a1e0d061d08190a1b0c03111d1c010a0706031a160e1701121005030c051e05070a";
  "20987050c87090088800a85098e8b0e81818989010e8e8e080d030804838b848e0e0a038709068b810684830c08090906060e038201030405898d88880088850";
  "b8f838a8c0b8c81888e8c8c80038504000a0b08808a89888b83028c8e8e818c83098d020405898b818d0c008d89040684010a810f0302050b0d05810a0d8e818";
  "64eb42454c01cc46bdc2ee244cc26897a78b6d483b894d145bc4e4651fe66d7e1a9548dad2906835b6c12e7e64d38af52254e2e0336891ce169de0e6ac09d300";
  "fc93ba096513854ff7d863de83ebc183a749108df96125a085e9428b00fc1ba5b2862da4e5d93fab78103693140b73ee72bc6d456c4c3fd390b7fbec6281211e";
  "bdc80dbb072a4fed3d35e691b1f31c93fe210fb6fb99ab78c247f32f1727ada37d0749d584cc2587ba8feb9d3f09f3cb07773f502a08ee0bd8a595d9bccf5a34";
  "7a08ba267a94d59d4331b427246450f5dc2c92a2b81ce51dceacacdfd9acf33bb552908b192c2a84492a28338dbbaa4d5ce20af00e964184c68a52fe5a14276f";
  "fdcad4389fe7e479ddbdbd0d238745ccdcc4dddadf81955085decebca6a479281fc87a22edc8f333a36298ff5f940afad1e245d80db53fbda0f75c749a311e7d";
  "8ae1d6ab14921ba4233deea71aa4db773ae69bd60e6c42754d27b7e6ca58aacbab0ff39c2be43160008239a14f331d048f508f977bb168eeac99219afc7f2f0e";
  "b481fda76f778c43baa63786499a4b4b1a5ac4753bbefafe6d5b9187ca760670d770dfefb442f5c02a2ddd3a8b45b6077c4faabf7697faae8aeec0ef150347da";
  "2f8afa72faa083d538817186382d7437cb7a64e9025e59701c7d98a5fca552cb6f5433fe8d04467307a3550442cdde80f8e13bc78d145dddc790fbc665c0f63e";
  "7029d3ab51137048a57458d9364023fe20d32ffca1f3865a9d91adaeaf8e97acddbe85467b855f83e2ab5a573b93fcf41d0a0fff8e8eecc810abf9fd99d920e1";
  "92eb96eab44e73a6b5eb6577e09ddd5fafe825fd6c0ca2c0509b429dbca2610193b30d5779dbc011975d84d228b6aeae8498694a4029f3735f4eb3fd0ac530e1";
  "520df114026cc4bc74b7af509c21ba3dc8f53ca1a3c15d31ff3e0932bf7ff29f65acd12545c534789356c090aedd4349e3987335e4112836869d11de9b91bb1b";
  "5b328f95fc0cac38ec7e21309af8305ab895107af924e654f09df59f2f2929afef679ced21e49f0ac0d30c410e827a1dff8f2dc1b8eac3e2bc195f16566fce86";
  "101f090e050907050d0b150005100d151517110c060403051c1b030e1613121618080b150b0a14081618111f0e0b000a0d091c151d1907051110181707071107";
  "0c0c17111e010a0e151c1914051f01170115141a1f051c0a1e161e1f171e180106121910130f0f180e040a13170a051f011f031a1d010c0311031a0602160c04";
  "38f8f0c000f8b060001000600020f8d8a02000a08858903810587870f828680840a0e8907820b0a0a8281010a8b82838d0a84850f86840b8b808e04038b8d850";
  "a840f088b8787838f0b010b0f81060107878e8e820d0c0709090407010b88028e890984890e03020a8e85008b030e0607840082860485890b8400888400830f8";
  "79282995b7a212cb00ae4596ef0f95c12d100f77b17a5380737f2067ac2fa9d80e862d94f03edcfcf19d62ffd9d29437d8663e8b8988102b5dabcf6106aaf64f";
  "8cafc349b9caace06e5be60a3f4546e8b680f1e6d8ee6ad25c55e7ddda9041bcc7575d3d5061679889f30a975010e8373c20f0c2275a5a87c59b47dd113f9ec2";
  "0ce9bcdd1c589cdd2f38fdb895f20a18e3d1639b28425a4c2ba30d0ecb5700b72d7c222509b0c46b4d029915d5a6457f68fbedc1407bed13d68c61c977aaec44";
  "ea4669911da71058a0c6d7440a24ca990db1b7bcdf7cbe0e7dcb47b8a404509dfb3ba81b00c7cf221c884b679d90280ffe608bac8bdab10a1003a4b71dc77eb7";
  "23232434d3db8fd07dd254fc47a4841f8c8c17141bc2cb2c185f43be38c8a1d9ecb920c150839e96ece9d1e55a38ef45fcfdd1ed40db998558eea8534fbc164c";
  "6e5450d1ca6022d0bb9fa6eb60fa7570ac23d3d21ef32b146413c392281b47391f8fcef86b6a16ee54e2b46fdf0f8051ee7ccfecf36bf3d3013ba0145068d5ee";
  "921d60538ebb27203606475c5c35a83092ac08a093d0c548e0ca55f1a1ff5ce30e8bcf6b01e6931da72cfd6e8440b105eeb07eb51c5e02af521f24a1cbb2b3f4";
  "871dde9b3559dc2f64e64f27ffba08bfa0490515cc92bbb9994844c63e0e750cbbdaf542618aed76b0c9850e9d5faaf5e71e11e7355be720a4e40903dd49f7a0";
  "446dc57d35bfbea4fb985f0bd1ced632abd3f744d09cd5cab781ab56cb8eba1cf13823526379c4ebfeb9a72c4a4ec6bce3998c08389a1a7ff3b6ae971ad7d2c2";
  "f3273459e7c2c1c10c249c3fac34c3bdad9487034a5d5009404261e7f47b432278177b9f4850bb270179ad067a387c8a7e644c5fac3d3ec025a9c0b4a1e837b2";
  "b704fcc0b0ca419195c15341e4926dfd5193a3829a9bee9ebab497f556a99c8868f15b4fcca68e286c3ff7c31a4b2ca1d0cff74ea37889904ca8185170b47096";
  "112fc0c009a0cd1690ff51d963278bccbabbf21eb02f95ffee8124fff080e1607d0c770a5715575a6b4df843d9aca22b3cc37b9937d7956a4c15e130137b3f9c";
  "0e0d1b180e080711031c160d09020c1a0c18150f1e1b1c111e081b121308101e190e0c1c1c100c081714081f101f051f191b0f191401100b030611170a1e100d";
  "1d0e1d0f05051f14151d1512150400090a170300190c02150c1a1f0e190f161a17171e08020c1c1c0c1b151a0c1114180804170506081a130f11181b0613080f";
  "90b8383878782060f8e8a000d0c028e8405810401048d818d8b8a8e09018f8e8a8a86848d0a81018b06028201870c0b810b8b058104078c00078d0c84868e820";
  "a8c828a8c8e0d020f860f868d030b860a860d0d068706800d050f0887870709030c8807810089090a8704820203088f08808e0b008f84030b060005858a0e088";
  "9f95c83745bf7fcba7b3d550a8bc665864fb153e8c400d0af7b546103c2f30c0ccdaff747132d4222e617435e00d0c15a8eb4917f508baa65f2e9a399a02d6c8";
  "3b38678729fe46dbe8a8b5c080f706f02d7381311ed4c9881023f0775c1610603244680a2ea1b2950daf335129fec6f18854df48408dc95609ad9048d14281d4";
  "c2811a52863320c32a470f7b0bcf17215b94ebfd4d3466e247a428d2a3d0b20fb7400495ae7967e4e579ef831e7845a4180e5a36d79f9ea29b27ff69dc8b8dac";
  "99a2c171ee490651a5dbdcf59ec377cb5f03b93996f409ccda7194d7ddc6dd483b4f2c215b4f6a801cde5277205d8a94c7671e0cc7f115be4d7f1285ee5b4a18";
  "322997ff58979d32b98deabfa474972d716caba59f49eb9739a524ae2d355c8e8638ee38c8065312d5abcba71c86451436fabb54cf7f4954a6145bec0f04888d";
  "bcbc14eb5dd1593342fd5f46bb13a368e7c4ff8db922781b072f9a0259bf0f65fbf961ddcb1b1079e9f3139c07da983431466fd25bf3486e29f064e6c6671bdd";
  "06c2f38b2d0a45029b5e23851b89d6903697f8354d4009348b97c57d133242d578c969fd422847d1b50f748fb6c735d515443b75fa7ecfb789b03e9e5e56164e";
  "ea115e2ca556fa88250026202e94096e837aa9c05d94d968a75fdb8a65a805829aff095c176e0f42128104dd25cfbccef49a3c9af09e261585b0e5673ba5b206";
  "95e9e9030f1faba0ff42c4789a6a00ae79c14801c070b9b3cba93f9c19bd3c51439444314f4ddf66b26d2a8e00942bda0e12a830764e5ca2c71dcfeec8575fe5";
  "ca83faa1427b5fe40de98944da8e98b5c160eb51145a7dcdfd528bb4a5e55bf6780f3bf76b8525e97360108f71c82305b73a987344c6d93d863c7b79465efff4";
  "4f472b7a4ae04a31514ab75c15ea2605c4c875ca26b897c9e96b4155275930359ca112cbfe0462ac498cfb3a1c7b7af974518c6c93ae507019f28f3ef4424aeb";
  "fd901e64dc6d8c9b4c60bf33da3325d7ac4a3f459fc6f9b340c3578caf8c5cc0c475ff5330a47d2112fca5e3ae42f61e88bc0735cba2222de2109d6aac92da3b";
  "0207080d1f09140c1e18060d00160e141c1b070e0c1c06131312071c150100141c14011c191e0c18180c170810181107140a0a0100171a050f180d0b1e02171f";
  "0c0c120f170316030d131e1f1b1f1e140f0809161800071a1e09090e13191200151f0403080d131f000a051007141006140117061713081a1c1a170f091d0013";
  "4820b88088484830e810c81090a8a8d800c0b040081068602840280028b0d0b0e858e0f838405050e8b8187058e058f0c8d008a8b070902860d0589060f00050";
  "38c0781010d02850d858583030a89860e0f07080207058f878408898b820e018d018a8b8e0d870c8f8f02840c880b83058e8c03850182010d078c0c8f8b02878";
  "ee4c4f672c18b264f3eb9dcd74d12b88b13b566d3ffe5f639aeb0bc3a0c919caced8f372ecdd7f3b49f2c5d27513a42e1d0e09afdbc255803640ab383d4cc363";
  "9b75248c74006b4f01f855880754a313aaa51bc108d672d5c8dc1d7161199526babb5cb34c237818cbee9e950810c93ac770dd06dc93044298c287d5b42238a2";
  "86b86414f20b22c0344b06f213551ebddd2802c2e3e302b9c91f798c8edbc70216789af41e73b7d80e85f077e2239da2ec7a94db7c1166a3130841e73d54b38a";
  "c3b7a218df15f7d2e9529ae7793997c201065e2bb3726779cc3e13a89a4004990cefcfa04895d2f5cc835576d30b43fd797534d850d45e43ad29da9d93470cdb";
  "b00ba4adf81e0aea54fddab44e50f7835d20710ef6634ca148a1d2fd0c6038aa24652b53fd1ad1c469cdf0e97f4184d3f7ec2ac44f836dc49f6d36c2923c5543";
  "226f13be1c70d9c1f36b7418cd3d2174448993f3b7721e20b66513658ade3e02345ba882bf6bbf329a0816b6d7361dfc1159f22e27c664b1a853a6b87d5c1a78";
  "87cf60fb15b9e4ab62848af1c8bb79a755bbff736c4f4ed70b06eb577b7d9b5d549b895188efdfbf6a31e6f86b7269b4249577a136587adf49536c0730629318";
  "7b81ee5473a0bba0fc313fecfee6523a0692707358ed535dfe1724cb0085c571576b4b7fee2a58e9c9c02d8e0374604566ea6e6be0c0c407ddab0540fe836f2e";
  "99a8de79a517ec8170e0160b1a7341b207fcdc2cd6adf7160d1c10a27a27728409b4976306b6f1b2aa6df10e1943bdb1f1c4f93c9a5b562c409ab3a1a32e841b";
  "e1d050875aa50c499731e00c4e91048e478f19aa1a663b8b7d780657c0c87fff7ff9064f902469d3254675903b1ab76ec3d873249497c3350adeec73d63acd9e";
  "1b1d9f14804a8064b7e0786b3fe5d1f7faaf13c5f835bb273e0525e391f6cb69f36aa511b9196c0e57dd1e8fe3cfe376af19774adb8e35f197f542d6fef2e794";
  "2aba1587ce00093bce7db7d7202f8c4fa13027ac95a3a10b19e8cc9b68292a63d158780b3e8bfeadeea6685b7b74085be2bd9bdcb06c15fb6a12557f9f54863b";
  "1402110805111a01070b1b050a17190d14040c141f1609150a1819111007140a020c1b0a0c1518090f0e1503030f1918071706121b0702140101090108191d0b";
  "1212131a08050b1d1f1401181712081b0d0c080f1c000810111500120f191c0e1317111a1d1f17081200070f051912180413131016161a04061b0d0d181d1f05";
  "50c0a088f860d840500838f828f80058e01848801880d8a0a010b878880048e808185078387878189018a84808a80850a048a0980060b0e86040f8a8a020e048";
  "c0e0f8483840f83818683870f010c02830e8a8a0e8f0c0f010c8c098f038e83898780860d0188858a040a8e8705000f85858106070501888c8b06050a84840d0";
  "611db8a436a01876c146df3d899d8ab5a063b8b4ed5a8e24ba9b7aa6d947b6604eff9035b3335256f6099e35295a5de142681ace8583561bb456a6c651a743a0";
  "962db4d0650cd9583c75062a2c079549addd4cfdedfcd954fd3d2ef407ce55cbd247c6fbc73a67041019ed960bfe7f39722caede4e84593a6ee3ce91faf15b18";
  "0d7610bc7a80fdd68b84d7f71189965c084ac2c6837a6e96555eb4904ad80d11ebce1f6d6d53d194fe64e29729b44a0edec32ad092e412cba60b13abc5794a1a";
  "5d710079fb3d11d7d9793105e021cd0e048c245318c43ed4f29b1477c8dc8bfee65179be77ea4108a4391b082cfd6be1a46b2af7cfc994595dab71d252c77934";
  "d342ce3ea953bb04391b73c6c89a3fdcf1200849787311076661ee56557ecb9a0b3cc1bd97b445f47d0b08bd8418e5786d521c8fadbe35521cad164ae72615d3";
  "03d9b46b424ffd9f128bb09d685351d107e055a3a75dd186a705d91cf4160b66c7be5bd2771ddf594e5058a739b815845263072f07be807c495094c0be25dcd9";
  "cb33cee1739d58b5e168e6a5d52b85b61e8e325249fc092ba1027c43d42bd24432434f432e248cb706b09b11a661beb451cd592d0147266737a35989742a606d";
  "7e21d9d4ece05bc971d751af4a93facb6c6a6b45e9d683929630a276f2999e3a26e0c5f8e0c6dba34c4a0962d06a8d0e52f62105fa702c97698435cab1596b1c";
  "a3770977eebd54fa22d93c3b22861f0efa8cfd8e771722abb52de58df29d376e389b1da04c31c069989001a34ac5e4ec677d7ecbdbcc540441b77f3f7c250530";
  "f3c3b9ec84bebe3f8c989165b1869d4c1bc210b27373ce0a706bce58955887d9be116a55b355f55ffb47972b0f71f12840f491b83056936b4668b3a10dd2b18f";
  "7dd67a0b230a4a49fbec2f01b783d38ad50711d51e16611b2e7f238b97200293cd978733b6a2de59f9eeba29e5dbc064c858d1fe0babdb8e80b2caab0498251a";
  "e3ba805c37ecd8daf3bacbc32f8f8207812b9095630f4f038d27db7f8d707a4242d20435f91cf08cd1a998346a6a51004fd30a9411c7421582b24627a28dfa4b";
  "0207070909090c000b0d050c0c0f080d010f030306030702050b0f0f0a0f0b09060d09090a060c0b0c0b0007040b080d070d0e0e04000c04050e0d030d0a0b02";
  "0c0d010d03030300060a06050b060e0508050d0b0d020c0605070a0103020b070a0f000005010d0407080d0404060905020f07030c090703010c0b050b030f09";
  "20c82808203010f860989000e848c830887020b048c868b858b888f008780058c0f05818a0c0a040882038b8b858e81090988870c03058b87898a0f8585878f0";
  "c0c06010b050280030081080e850e878d89890c8e8f8a09868a09878b87068b0784018d010082808c8406810706020c8d8b0e8e090506090d8d0384858189030";
  "09353f8e94f2515aa4f2080a8102cf4a63e76e9c6f63588a7a2554a319f4ab94b49af9dbf323053064e83a213a36e4020e5f67a0ef76f86ad88831d85e5f8cdb";
  "d66191661ca9bb43e0f8461b3a50897751f0eafd0ebe1547c95c35ce489b8f86da1219f292f48b67db1b3dfca025e21c6bd2dca88f3d60e1ee7159af78b3b8f9";
  "11d5a22a6bc81e417586993eb41b42948ab357ae0dbb5d1937e78a1809d9712eac777480be746cad41c612fc8faacfc3f092ea3ef931c9a3b56421caf3a2c7ea";
  "8506f1f7bdc221e2c77573c13e132a457928da2e01603aec6b6c16d11c01089a8a3084117553858d52cb5d48d833ad5f52318a9b93961ec5d8aaaf3166537fe5";
  "060ad26dd300834b92943d4cb382a1ae7a777b2049b8ef8c9556dd3b5cc8e0cd5d0b2d4938492718c4bf46df9e453c8f1a10a4d1a0f2df1304de8c885e04aad6";
  "b9a020797b4a9a818817475cdf5afd002fa21e6e17180ee6987880d602e51f34b9a9e471bfb29779a2f919e37b731d2d6c47f54a76c8eb1a74d31493b651cc06";
  "0e1018ba43c32a9cbee2e8322be64623b04b505339975e7d1da480660229a1475742ecae144ba935904027bc37f3f06ee614e90fa2e5a0be2e0807158338c6ef";
  "51c94e7ba5ae63e505c30c9b420b69157375b3762ab40377028f4da02a28d01a18bd9d230fbdebf79b1bf0f1d79cc222d5f9f2cab00c0051d5dfd31fa76080d5";
  "e295ed2eb902ac76e69257e2b7c05f589cd7023ff2f17f0f82ab624d0b531f40c46a679fab90ce34c1a5076651f7ea4b3483b0cb656c869e7beee9d98107c0a0";
  "ab65a582cc1e433ac814484e757b04f8d23e553181c4433bc2d6a5b8181b618dd8b3e9a4463cf50b6f8c3a8876713423bc2aab17c343d43dd6048aa7920ec27c";
  "9dac1a35a0bff73844e7ee1a94d527a55493a771c1ffdd8b6d81fad3f406fcb90c15d6783d67b30f20cfeafcf91191e5d7ea80a2cfe73eb46318b0171b7b30e2";
  "e96da289726f958088567bff1c40cba39bf39ebbd484701aee7e875f3cd10c002baa18f6caa58d84642e20ae70f321deb06078b437e99bd111c376d5b196a9a8";
  "080f11181f100e1e1d1f02041f16121f191e0e01060f0b130114010c1a0416010d1b010305011109000602070a0f041e081f12050e0415011a13160d0d031801";
  "03160f13171d151f1110181903140c1b17171905191d1d15181c1c171a0b0f1e0a1a00070510091907011104090c0e1802010a161f031a050e10050d021d060c";
  "70d0a030e0d8e8e868f8d0d0b0281870d8f820d0f0e0e088f898f0d828c8909838d840f8b8100028c040b0585050d8e800682088e0c8b8f0b0401058f868c0e0";
  "9058009850305018802870a8d0809858804040e0f05028884040c090e0202880e8506860e878209010b84808f83800b840d0b078704008c8b088c8f000b058a8";
  "8a94c8b12e385b028d2972e57624d63afdceecf659570493993dcd6be1a3c7f62a678acef3febaa1dc0583562475128ac0151c3755b5e7a9845beef840b929d7";
  "2819567e4490145d8a45595f7a73a5a3fdd71d4454f4cfffffcbe00594aa4198d1cf29e5598673da5651a7813dae2abf391d7d12df9534a9242e2d5228d452f5";
  "b172161e1e9c6742ba08a29f8c0263fb3b35dc1c49de79ec31238fca3d68de48bf2aa27a45c6f070f2ac738d70353c6245fa4b9e90a96c967a8cc1e3207b9f60";
  "37a24e016cf53f6124d7c73d26651488f81e2d7639d26b7d62e6bbe0d13775bcdd209a37fa0464aadc469c76411c107bc87484367c0c0958c4e61b020d22deb2";
  "914ba3826644e5987a89be0b757077c0281a79ad3fb8456ab781cfa65819beab04664d563f7028920296232d9cbec1d98829f8ab57b25d9893552ef9ef371e9b";
  "d55efb9f7b0200921679f2780ae79f8ef41cab30947d22c5eed811a0f99c32c1043721deec988373f66a3ebd658daa25b88d5c654c663bf9f5210a38fa1f8abd";
  "857177edcc655924ed141515cdb382ea8a479d0a8eb93b283e9b3f7de95a1ff52708378a16e27eabfa1fb665926570fba34df203015f31ec1781df9779d3b29c";
  "d7bf9da02ed36cfdd70fc428cdd65f8d71470f86b9a524e8f2d9f0079458e0cc366d847c8b83f986266b3a0cb5bd4a3560656b3734fd0b4bdb2b2d2ed406f9bb";
  "bd4f06317da01515ec14948ce80760e222b1e758b2fba56a5a51cdc4d0e5e12439b988b4d08ffe6b55a2dc6e9ff4f2161393330b6458e62741f940a8266cee46";
  "06acee8efcf832900bd85c5ec4f9f42b7bef7190ac8e7381cdad80703e932024f3d787d40997836cc4fe6527e25f6ce6b1618cb22fd5ad802e8b117f461176ba";
  "8b59f9d0b5b4d37bdb41453180f98d1fa4c5097d747090d28dcd2d047ff00abc35bf2c96fd79ea6390a78b596b469ce7c400ad39041f06cbacdf05964d0f318c";
  "944499bee8c415d2f215243d40e582c7b429e7890b7c6f6d4f742f7f76fc9d16eeb182073bf5d5869bf5fcba9546ba8f3be1fc83e5f7a23727d0b8e8fee3d57d";
  "1c051d0c02020a091116030c04130b180a1a0e1b011717111a070e1d0a0c1f1415100f111f1e14190c0115170b100c0001031e03140c06191104151e191c011a";
  "17080c080b0a011d1912020b1f1115161f1e100c1a140c011a0c181d0a010601190505040e06161a171d001d0118100b1b1d18070400121814001b0010011800";
  "d0c0a8481810d0c8285080b8e890e8985810782090b80860d08810007048583050204038b8e8b870b0404828508060401038101048c0c8b0c810808038c0e0d0";
  "600838c0b800f8602800d81848587070b018f83840681810906888109870e07018d8b890a87028b0f038a828089868f8287898f038f02018e8c8788018781850";
  "6e190b6c273b3c72ec7fe8d068d7dbce89fafaf088a0fa2e86caeb2be852436ce5ab27a322e61c8a342eedd7326ee8ba6d6297e105d4341ae2a885365d625579";
  "7d2555db037b3804884e0e65126bd531583b3e9c70bbf807158733644381f7dda9ce8fb438c38851e88b197bfd8537122b9d8ef8843b8840a000dac4051661d4";
  "1833cff8dfab5d97e7ddcf33e72c068ae6b7d4f3655008b0693d263c4ccae88d55c29538ef64d849bf9d1737a186f499e69899c1d4aa541dd5e2d464c3f1ca46";
  "9423cfda090f03d6923087900934c63a15ad7c0a281e237945fdeeaef6f7f5a3d2976a06bb338cefa91d670d402725b0b1a0aee0ce8a3a09528784c418a21eaf";
  "855b688fb1005ebdfc1592311c3124ba18f1a54e3c2fdf5f00e13f482424943d6afa8e8c4e76e1b34b81b518b4b9d9b27a3dc554a659ab9d4bb886884ef86f48";
  "7e0d4008079b58dabf3cd3da27028658f7f2e0eca4638cb588de220d9bb950b3a701562f5bd52e115122bc1f3dba6d5e981a0c140fdf1a0f9b2d6233de967480";
  "938d92b2825c356c2218f06b29d58457c4ab705c57fac1ebf7b1db15c4861d686d9a030fb80ec887013a153f5fa3b54e103b83e93049c9027716886463d5815f";
  "b3e687765e498e81b8c049426ae67ed06595cb5f466b5f07b02222201e924aefd28b69b960521f65750bb42d7d98a65ddee58c74ec8a67aab9f209a8149197d7";
  "ee4041edeb0ef858050563a78ef918b4872eb28e980563a658dda3665242badc8a7bf62ac657bb21fed55812fc17c1eb9acd200cd072b23578b09dc38120da50";
  "ba599114a91e72c01151a8c9b3eb7ecfecc4212db47b18563d2aa3485410c64814cf095826bf131363a61a64a49cdb6b2a81a5239250f73cdbdb33679f8c7a0a";
  "56b2c861bfc9832eeb4dc82bca8137899c575a2c1c320d282298dc19240fdbcc9ffaf0c0af46a279ba37a1c7fd8bf6a94cc40435aa61c9c84c280db028384cfc";
  "647ef5b7bd17938da7fff84534c11a693efb8e5f7a1095cd57c306a4fc8f9d77bf7ef1638d722b31d59e01d23ba6964d841e22601127a4d33d288220ef5f511a";
  "171b13081c05041c151012170d0e0f011e0e1e1812191310110119110b020a1917091d1f1a0b0c0803070a0006111f000b121f131501060913030e0c1f0b1615";
  "01010a1b1717080b0f060b091416120710121e0f130c1307110810031a1d02191406010e010c1619091d1803010a1703050c130c1311060a010508070f011f1a";
  "5088a8985008a0a8e880f87840509890303018b0a098f03870e018d030a0d890387890080858e0c8387838f03008b03888e0d8b0c8f0b898d82090d0387800d0";
  "80b8484038a8e81870b07868f0307080e008203060f0702838785018d0e868b87080f8a888f070e0a8c8e8d80868b0f878f0509808f0d840d00010907828e078";
  "294bd099adcbcd4341bfc54bfd617af22d185dc7779c2c33dfc599bd04f9608bf753d256773dcb0a170a997a562f14dcf502bdfdc1548f91d58be08b74af2c18";
  "249bcaad98d194ae31c34694420136f0d6d120062906e3cbb703169ff149ed853587714da9b6cd023bdea34b6435929bbf583b88862367f268b2dcc23ffda09a";
  "ec80bad385f19b483a8dd5a4f89fc65911bafbba5e1e1fd4f5f19a42267cea52a7a93c6b918b3634c8cd60af8d85617682bd0d23c9be74552ad86a806dc843d5";
  "69a52945ebabeb1b27dbc8171ff7f15ac47b48eed79936a5b53a4259d93d246451b0b4e8f23b985b6a7d4a660829dfdbfbbff6d478ac1a9b6ca54077eff58587";
  "faf77da256b3e5b2c44fb545e9f3ae2507457ac59a611f09febb6d1b5cbd1f87f0c521858eb606dd69b17d609f15dbbd745eaeb64de69049e2b550f9c8d0df39";
  "1ef4bf89f25d9b7bbf24c8ac7064ae79ad7cb4babcd05da87e24c99c39b20cf0baddf84ca11946d5745a62c3bc0f205ace663ec998ae707837718d123ec0b6a8";
  "be2f9b72a1c1bd8c4d48e7511d936477cea6a87032874487d8e532b77dda5931aebbef368985276780b3752c0583d35170eb3a6163bcd781ebd15634a6a2daa9";
  "2dac655a2f30fe908de6f39f3ade9612b88a0c69dcc6e2ab753de7eb32fd0ac5bdf63cdf225750117a3d8d2bef6f0b2ab4aa75b4b58dc5946509d7508500f5e9";
  "7668aaf980af5e8332a2d2c8af05ffac745a716680cf71b0b0deb045aec9764e179c9a067380514a9a0309c1db334ea1fc96f2382df2a5350e8f3d8387382f1b";
  "495b5c772f19378cfacd178eefa82b8fd654113e770fc09ed8ad793e647555042be5b97099ef35d10e0c851ae9c60c33da4b6bf2b2b812a9252c5085c7202845";
  "b7e81541e6ab90d99c402a24777994226161b4b170d56e7590d52f19709bd4a438f569f24fc56d3e824e3abfd762d28e116b5a41f84b40ce42411fe8e8bf671d";
  "e2a58063ac520849e8b94b66be79bf3022f96df85cc554b113c8bde1f59bd24b116e11c41bb9931922f705686a12a7757f91df4f3303e1c3968319abfd08d835";
  "19150f11090a1d1305171b1c151b1c0e0e121e1a1c101d051517011a020911101b14180d0e1216041d1c161c041c040d081d0d121b1b030b071b18160b05030f";
  "160d000d050c0b07111d080c1117041601160c0a140a18151f1f1014020c1e13000f1f101205060a161f0e1c0e1810031507011c17111e1003000a1c07031c12";
  "3010d060c0f0c050503880886010102888803020a82840e0b0b8b82000c818d0d8b8a040d860f080e800d8b000d0c0c0b8f0a02030a0a040007030d8f07808f8";
  "f868502858b0c068308800d0b8c8e8102040a05868c89888f0c8a8f8f0b0904898901098206850f078485878f0c8f820a848785030b888087818a87000307810";
  "f62a86fbb2bbcb004f768ac62e34f2d9b9c64613f3b18c3321136b886b27ea16b880f89546d17153c6757c5d37dc69427abd1a8d4d80c2782526e6e573eab7e3";
  "4638046c518f4cc20561777d3eccba52ae92c4a4198bd88d4d51bd66a82ef78473cdda4516114d07ca28f3d56f734cdcf27138d8d53e57456e28dd613092bb4e";
  "508a64169c83326c810ef25818d0855d4b77e6afabb6a773c13eda9c05e7d72fbd6a3a3710a9dcf2654a95e30963837fe9262e72c087dd5e2f37c41a177721ce";
  "79a66d9bdea6f06b97e3e5fa209daaaee09a4dcd76b330cdd4fd528d5131abb16d72f249fe250987badec1039866987742eecb8450eb68492a8ef04e0e6af9f8";
  "5a75a3025f94ad133d99b66a0000c1a5787b6406ca52e7862988d2069687a5d2ff0ed1a091e923f8051d054085233137f02bf44e397a0937da0b3dc43e5f348e";
  "70d0f584b2e8ebd5ab90833b17fb57ea8a0da603e84c0ebb4f22b112281c67b28fa8ee7f705fcd2a451df29d328fa2d8f461a46975273532ee3b2bea11aeb3ff";
  "cd5a5eaaa8971ecb70a9e91dfb9ccd790afca4e3cabb97362d18258fd7bd72de9d5fe8e02f4a39e4df717c72578def9c3f76fb98359e5f1c492503698e23bfee";
  "743cb39e46a649719291184d1af5e0dba740af8e4d2b9dd0231db5e55e1322378004979be0e7b8c9e756253ca4d35744c72464793da662004a7b685721693a66";
  "b979c96babdec556476c7b648e6d73b4b09ab3e50560ca2c01e5b363d9892b27c457f36b6e196becaf12854ffd3ba6b65599bd3cc62829e2a16401b6c1987de5";
  "f79f66b71ef450880eead8f8c19b712b9ce23cd0e9276879977fb66fdc6872c5ec3a5818e57a1f6648e2c2da642e3c7b47395ce3945190cfaf9f75dcf668a9b1";
  "1fcca2711700ec3106dfc7f302885438627cb5bb10c69fdfa2fcf9b50cd766ec9c7a04b692759f573504073b43e87305e9b8cbd1d007dbb9700720b6c22dd843";
  "5765a4a9ca9642b3600887cf7a5ef6a028363ae6161877c6788383cfb093e6779e870d3ab248085a8e9f01e0ab06316f2d596001ea94efccebf3dc698993208a";
  "0d0911010d0d1a0b0d12011d120f1c1301060a0207150606080d0c18181b0b13060416120002021e0c140c050516090f171d1c0b1f1c1a15071f05001a000713";
  "1d0c111016021611041410190f0813040a0e15071d13121818160f0d130c161e15171e031410001b0c14091b131b0d1e1505091c0602130212150c100f0d1b0c";
  "1038102050a848e0187808e8c0200878d0e0c820e85020f860c8e8b0703088307840104090d898803830f0e8f08048d8702090602010b010600810305808d830";
  "5878a860b0c080e8d8306840d85018e868b0a058d86038a850b878c8288850002090a878c8d8f8b860e8e8e0301848f8f818d0f0d05090b068705858d0500848";
  "8269cb5a040a6ca638e39fcd9cdab061a18ce6b1b5b2c7245dd0bf32232e50065c0f920802820ab64d03dc07375f854a911cb139341b3d81dd98b98353e26fa2";
  "48ad920334b602616c57bdb2204676c32b62f572ad1f31c5213e1a88f682be12df5aac43896abda46b1c1fa7137a431565eb0fb052931a17e6e145b540c3af4f";
  "f0224f40f6105fe8645e9c21378c0f6167763c901a6503dee98a73e3a122605f3450e681c10bdf4b730ec37152c6775dc3f6ba66311230dbec2ca05f7ba6c785";
  "bdd076fd3c365414925f257f48ef0eb9003b02a386d16d98056dd9634eeefbd90717b992a8fd94eeb4a4afe99e8248d7a661cf3cc8a6fd5aca122a7d65964ab4";
  "c2d2a6b0fe5d2dc1b2841e982fdeb102bf92f526d381c5c2393069c15fd7157029a69bdf61e5cde1a2fe94160ce55fbde6654cbb8df7399330769d409c9fb5a6";
  "926da737012a08140893c6ca40bebc97593da67c8f5bbccf8a346cc06762656f1d159941a76a72981f5a5377015758b34bacdd5a3d3e933f6d51ac966a28f95b";
  "22d3f9282f86264426ff541fbb3590b7d7ff6056978e2a21a003b0463b35508cba62181e896f06caf0d9293797e30d13e7de3e9623fec54742345862dd06e1d0";
  "4075bb985f7e52c38be9889d0a4bd0bd6966faebbf5c31a0ce3c966f30161d459040db8f3141cadd45d94fcc1ffdc115082ccd0efd88b25d7600e63a79a87a0c";
  "abdeac69a8d8bdc680af65376b9d550778705a4a7b8504c59d7cdf434d7c6bd2172b1e6f98e5a0e25fed5ed233ce9587a5ed005c83d1881cd33e692b3c0755dc";
  "d13abb82dfb23eb3ea6cd9c01fc524115d4ec2ce8c8dc40e2b06908068b8620aae3ee3e65edf44daae6a5b1521cd05cb766d068ca7959133b4aa16f6a352810a";
  "a615eeea651b6fc08e56241ab51ce536e7e3510454921b0742b2cede114a1b9ff87df5d179448b557cc4906ceec34f8d78e929bf02e5b3c4bb79c084c2a6b8e0";
  "b83e33cb7c769deb867dc72c80a192c6261aeaa326f410a24ee2f9612ea81c4b1c3da21fe0bf3150e77961bb3703d8340dd9c134af7efec0efef70d22aa2f2fc";
  "1f0b0f1d071c18151a0f031e0919100d0b12081214111f181318180c0a1a160f1b020a101c0e10121a1c0a121c0a1e04161d101d0e111406020710111e0f1216";
  "1306130103010005130e0f1618140a1b13061e190b0714051f0911180b06070f0e170d03140a0d0a011103091c0301050f171012120b0d130b021f081018040d";
  "e88058b81090a8c0e010f09810e830f8c8505048d838b828b8a0d8e86870a810e8a028c0c0c090e85820b09850b0c860d0e04888a0d8c0383038305898903828";
  "d008788800a8900890c0587068f8300818000090d0b828f8981898201818000888386070c8c000e0501078f0e8f088e83858805090709888e030203858c8c0e8";
  "36efdd1337737c74def9cf4c82f33bfaf7559f99899c96fe4ff843f974bb64c8252c31398503d41de7a083de6e0bd7868693b29a03e7436c975ce7ffed6b14d1";
  "30cbf7c1d4fe714aeea5480138bca99b52efedb4a4bb908cf7940007070f4b99595d8acc32c562d5a854df4adcaacba1abedf4b523919746c3e7d5770d8e6274";
  "4d0d95b0bfb1052dd7d32ae1ce3cc5cdbc6c1acc03b876892dd9733c620ccfcf1e103061ac96c385a06805ee36b1aef2fc6834d4a855f3c5aed0a361ac60562c";
  "06de5dd7a940bc7014a10f5595205cf4657f6d61d21dfc8c3fe9b81cdeed8007e7fdc26619737b6c5cf63dc84edeb0cf9002c6fcf25ceda14a74bacf1cc54830";
  "36caaead302517fbbcf979a1648153c423ad54b845d78832acfb4f887db5313c232b6b25ec66e890790b31e9fa11f1d8313548185cc799307b82c5d491bd14d1";
  "40d1673b07d31b480e7b8bde894ae3b87c36aa458542f5192b50efc4eacf3680024738e438941d3313abdfefa1118306eb6b3f0bc28dc8f2fe71eb9caa7c0e59";
  "9f9563e39edab9e5b198e907e145cebd3760fc9516e9210313f0ff909f431f73c949f60f7e86fc0f6925af8ca890d0ff5801a86787eac2c754778097fda56f18";
  "f6988f2b0216ad725fa2f21a7c4176771fd8abfac60a75b28f4465c34a88d07c19a9b8323e2736b0c8987efd1a665aa3ddf8f5f02215104ef5516d852b25815e";
  "9620d1668af7d6b5c3462e7db8120ccc09c04a6e89c4fe574da732cbedd45d121c3c412a7c19bde0d968dd797fd47851dcb553eb0cca0cd7c4fb52f2b878317c";
  "29c4c632e690bdeba82824a1dddb98982c2b6a11656a68a313e0aeef75c9e826864f2eb88ea3f6bf0310744c7c7dcdfc6486b5df4b573cb3b27c2dd6348cd9fb";
  "50a627b3b74c4ab4d4314e7d8a4f85dd5d7d51acc45e0f721ec4f696c9fd03950029d672770402e9a15e8787cc6ac1b22c81d8e34e6920abc4cd7d029b903eb7";
  "32cd52c384947472597ec58524eb1d3490673c605b7e180cff8325442bd9b40d3dc81e7dc7317291fd051d23a9aafd68c8bb547848c0fa74ae50cc90d6d46c58";
  "1b1b190f0c0c080c1317090c161e1b181718101b011f120a0701101a1f1d1d020206081c17160a181216140d00040819061f081d0f001e0d030601030e0d1207";
  "001c13161b190b1518020205080902030003101e1a0c0b0a111b0219110b071e10161c1a1e011d11070a1c1f0f1c071516121d0315060d0c151d12090e011f0a";
  "2028d8c8a0d0684868c82820b850106028b880783078a0d88030608820c0686088886020f0a0b840e848b04838e8f830a8d0306060c8c8b8d0e8f880209838e0";
  "6800a03838e020f820d80840e8d8d8b0689058a028e07828c8583800a81090e030b0e8e8a838f89020e828a060c8887058d8587070e010882088d068703860e8";
  "90727182dbd9ef96f8273a53640ff0379b21f3720d9c47875292a43215f62d9fb5c86780d0f0b669a01e1bf9f305351d2eede5db92757f0d8110425e69190cd3";
  "5da31c5d89574f50969442a8c07ab700a0347ea8c2afff5d864ee64f9d25a2267dc78055c418bdecd7e3c23da1e123dd70f028760c18df7164f214f8f44ef316";
  "91dc8a8a7ee9281ca1b95ba8a56bfbfdbb82a5e36957f8407a61b0925170a1a898eae7b9435b74834c98dad37624c60099c44f08b04e42340f36b79bb261a507";
  "454d465ce39c76bf039f63fb018a1de53c3961c22384f2902c1369714a99ee4c117f84a07f9773f0746db42f8abec3c7998e4e6c886f1c3b5f53c97e767fbcf7";
  "c2605073644c45e537cb603d398dd84c69bf09a582764d12be18efb136dcc6af6c4bc9fd6dc551aea696004cdc0b3e2f8966d602df4dd707274e9a444cc7f02e";
  "dd1f0f6627e2df6734bfa6bd43a5261b652d68f47cbaffb273de5848659e8a6d04aac46424f105e26021b812e7c2fd523e5cbd59a4a34f6616e960b1924ff754";
  "06494c5c933d70dcacc5a5921eae49529c0f227544f4200d3a57b1aa5598dcfea197bccf8ba995e181be1205f77d982835942b585b517cf62bac7d4958d720d8";
  "29480e6f2245123b05f5ef638a1cad1644412ae1d077ccfdb1d833d502e621b7b46e589a954965ddee313eec8ebe828b36d93763ab1ab157e16b4b491e782463";
  "2473ca71ba836f0e47ba6c5a3ed77fc345480c0195bde09373b4b5b70aab93d0c09ea1a2b69de1363a43e8eabae027afe643012317c8702e9b9360a165163b30";
  "578b242f93319d9eb1ed9ed0daf4e1d3dbbbc2c477eb9308fe41619368f918d17a96d660d41599086819d4ac6c637a26705d340db94a181bae55cc1fe7717d93";
  "263ee77c14c8b3608e77d2ed000392d4bfd13cd14d00202a3e5cf1f95e10c1f1479854dd154413134933a6007b79ce4c730942e8ddb04341283881da89430bc5";
  "5ecf9ba68660b047b676dccce93873811b693d0def0fb0cae3f8a2a38c6e04948151a4daa83cf35d5e7b7d27215db61303e885bd1f5ad9f5c553ce2dfabb5deb";
  "02070c0c0a09080106030a0001040f0d0e04020107020c01090303030d060e000f0c080f0c040b0a03060d080609010d070c010a0d0801040c0b0c0805090607";
  "070d0a0b0f0308080b030f0e000e04070508070008090d030e01070e0b000304020802050c0c03070c0400060b050a0d0c0a0c0d0e0804020d0c05070d080a00";
  "b0d0f0300850d8980850a0b8b080f82098b0708068f88838601840f0682890c0a870d8d85010c0480028f080c8b00898604820787010d0c0a0c850a8d828a878";
  "d8387078b8e000c0e030a8a890905808d828d0584868a0b0a0b8f07020508800a81070e0703828602030c8f8e088e0b008e8f01080482890482808f858583030";
  "5ec62c00982fa3315a43e297fb22dc786c1f346147e0a6161673484350228be8821beeb0c7b7845e126a53c1efb32c408795c697586eb68f29f85b9a80007a10";
  "abadb9f0591557ad25672d90c2001cb649a9cf3306b555d92a587d2fa27e0deee81881a705720c9a098ee1ff97555e8bfe63e7e3e71dcd4aff6137d421ca0402";
  "f4e52aea31b3970017fb0b4afa0badb9ec395c620e00e447a7dfc9a0af44079a145523b5385b107a7dfe45d31b89b2d2ec4d48ba1282227e96c245c181fcf983";
  "f7717070da8891bbcae06f9210aa7f939f0bf886fe3608bd1e5127f59c91162209d7423a6813e7dfe123b8b1d249f2f5d5026c8755b244dccb8a081b2e507f84";
  "f55620242d980b8d73306d038ece1a5af5066f1ccf5305cafb5c22f094e1843538ef8e758895468504d5d4b8f35a8860bb2ff9ba4af552b5a2983411654b66b4";
  "d9a19d66e0f7b5e0821c7ee41ba250d181be7d5c8aecff40af79f3deb2e77d966006b84e543d65174facf03acb5b33b1f5eebcafd7a3e58427848b38a7a51ff5";
  "69cbef3350cf4aea20e60462f417c587a8dba9beed9bc6ded70984c85fa19e30d44fe9e4d6ffc0d8c6367f48b610221e8ef4c3b4c2acccc1ad19f2f96ee3e11b";
  "647b838c875469ac094463525511cd82281b16539c35e64295d755e489dc6001356c92f8e442c1fb63b1b05638b4329e8f9eb898298cb5d359a83f7a2ab3f4c4";
  "f0c1b4bf344c36afdc3a07f10a124dae79dd5c6ed2e11a229b781257ff658091e0f20eb770a5c54ba8f3afffff38b10c03758459596b1e52bb5e9306cd7636c3";
  "f0950f8bca1ee432dedee6834e784826eba336b5a04c00483abfb97ce16fcdeeaa89f185bb80c2968f1e3c232561654f362d3bd78467402617a57b95c93fac04";
  "7fe41c1b379fc30278106a708ab2bc7f2f64235db0bfac1bb0b854c916e4bc328cfe16226f0ba9e4c92ea6061a0477236c582bb4a350b14d6e2ce1526d60e443";
  "10d176be42fa7b250a2f5e93fd3026662bd4eddb0aba3474279b2afb41772f611091a0ad760f66efe3e4ba9cfc813295a01b48391077d54ef2740bbc86648179";
  "1c191b040f1c0119010510160914101d11041c051d1619021a1f160c0c12111a11160f130b181113181914051c1c10030f1016121f1206040f1918090a0d0504";
  "001909190b0d16191b020a0c101a0a040302190c1a1b1d0014191f171119101c0f0b011b1b1c1d081b0f141a1317170704100b1e1c131507041d0710131a0200";
  "100878a0589090c84018700808c868e018a8b00898a8685838380808703090709028908848d0b8584060e8e888e0e0f0c0d0b8b890b088b008e8a8286880f898";
  "a8607868f8d07828b87850d8007098b858b08030a87840d0d830f0780818d8f858d88880c808d05048c0e8c098c040d8c0d8000810f0a0888098987028d03860";
  "3242a95971098084ae057b1935f5171dd946d360c86f6cf2261ec6d35d4094fd240a486cb0c81154b33f0bf6165730eac6450bf488d81bfb983a0d26f8ac51f6";
  "4f902af18ad781235e2c0dc90fd0958c9ec5ec14a4f78527d9b3c7833bbad8acda96ea44cd9352f43f7ecbb212ec18e4dee6eeeedc890e24e54afe14cf50639f";
  "db16eb384f2bc5340ee5e9c966d1bdc7658955cf76aa1fd7abfdb4fb743b928877dee788ca115015c2dd84cbb2c40ed98e144dbd7e4eed877128cb72e08896d1";
  "7e165330225d51b38b7f75bffe21ba863975083705c73db105dce02b20fd732db09a92ca649bd4ebcba3218f0b600624243d8ddb41b9566aa6e94587a6f47d3a";
  "f9cba5bf905df31cce7858936285bafe5e4ddd4189216ca27cbd08e8677bc158690873bac4f040fa6d6ca3b64fcfb56c300261f82fb9c936390a30823c1a2caa";
  "0f3771d7ec4349e465ea164ba193479776783d7de4e52929a1d6f920c17fe78fa7a20d2be2fac5ac3599a1bccdafc2fe1c71d8fe6d5f33df5103215b1151c451";
  "032eb4bc4dba6814ca04ef395a6a7a184e065d744310f4298fb65c260bccfe520e71510d59e2544f4de45faae659a3bcc42cc4912ed61c2bae51f3bab63feb12";
  "65959c3f56a730bafdaf002abec8abd9dadb39978a3161b193e45cbff9498b9eb87e235fa73b68bc36b699e0bffbcdf5d6ae9a327530dab4eb5415b75f425943";
  "000083d8baac4c975cdf0c1be9e059a64ac19a6d4fb5f88013d407783d3caa2f50d18ad08cdc2600ba231917891eec7ee8f4779a82a701dd1c0405ca975e1084";
  "04532ed47564dc3becbd3def2ea94f0a27f6202a66db0988f9fb7f097dce0cbd923529c43ba01b98ecef39ffc315b7d66cc9f773ebef7daf02eb4ef0e6316deb";
  "959efff7aca4ef422c322910681b20a42ae98b49390ce8de6b32932ab74c915c63701e1ca624bdb1faf796a326786553da39a4a10eb8892565bfccc1e59816a6";
  "adc38227d27cf689511e6020c7e89da455af2f00e5eb0df240233248e785af52b04ec3bcd27cb8a0aae2c08f35080c6a62618484e9c5d09c0f11497f0bd51104";
  "1d12011512160a1d1e00111212121b06160203021318001b0f00031e1506030b030e1a1c011b160c101213130d0a100b071c1a0400010b1512181c1900020d1e";
  "160b051e14021b15070a18090816011c021910031c0915070d1616050b050819010d0f1600141310030f071d120114100b1718010e161606041b1b1200131612";
  "989090900098a8d030502880502008d808a8d060284810009078f8a8b850180050b8c0a0609818d8b8e8f8c8a038a0f810b8d840a0e8e0d018509028b0780050";
  "90409038706868d0d870783880c8d8c0f0e0a01078d8c89058f8c8e8088848103890b8a0406820b0a0c0c80060b87018480868b8c840083848c0a88098f82818";
  "6a6e4ef443ca96c3102a4eccae49108feff4e89cddaa91cd63867c9a04454023ac387c005c897efdb297bc23fe5a9cf30b3e52fe90a8e9f6cf2eeb24cd9b04c7";
  "0bf2315254b0a75c91ae8011021b3d74972884f4650b39703d2381105a32db836b651c542d97d58601fb0756879f77f0726ca57a8bc956941702eefe6da8bce7";
  "caf3be6779fc80848fa7bd1dbb6e53ea833c811107f8943fbe6a84a63e20d60033ddc5d3793e19d007bf64a4eb602bb5f95a970f911020853db991264a2274cb";
  "91c12befd6983a4caadb27ac6dde8e48d75c45b9a07f50456c1c3b8a4c9b32dc58ae89a4d668de7cf3c42a6639c4bd082e196d4be73e5963aea81572f93b14eb";
  "e233ff53294ce15ba2f34e9358591dad6e51b8e651e887a7b5b7c3d4de51b1c9e5b09e3139f7979b1c4a27ab84e92df8ad50378ea7f2d3c9613a37f81b21707d";
  "71fe96681286162f477842e7fee7fe960b75a25649d9afcd85dc48513a349a152c0f500356b40a71447788cb511d8fe4d3a0ef4eb69f952f25fc9cfec139214f";
  "193ace08e8eb8e910f9db1d7eb71af4ce3f972d88329315915f4dfb4238a8d947f12b3157fcab0e724200d2a69650df21913ad32b8b9443cbb0e16133885c32a";
  "fe8c305296ee7902c113a5cd444c2acc067ac3859fa9705d73391c5261c4627b341b3eff4b0bf47750b3bb4a6ba5c56a86d74cb27e2e814e9057835942ef2293";
  "b0202c362c884cbf7adffbc6f0f5b6dc971d415e29e624cc9d08dceff173c6224ecc8cd4695655a2410320a66c84cbee64d9e771be540c33db76516bfe7bc84f";
  "3d09067c027fa2e362131e4318b151d08898479719245ee31851a9dc95ab74a9f6e7cf1794fac6ddbefdbb5b8b9818926feb99ec2dde2b67080f3957c9a87264";
  "d8eb9da481bfd610b138b454b04c87ff34ca9025e10a0912cee560a855a78daf4b53b8a2453c272c67e01385ccfb1f63d197bd5f1f198ba07cca0ad5135d3f13";
  "f0cb82da880587e032220a15f76915d5c4ee7b57722317231a094b47c23360a89b7d5c0257bb8d47d2c8d8fb690481286de24d622733c5b7e89f573e971cb8f6";
  "00130d09140417120f07071f0f11011c131c18151913080413001913040015080205141e1a1a191a1b1e060a0816080a08141e120b04170e0b180f0015100b0a";
  "1705060d1e1f0c030d00031c15030a05071b1f1516170d1417191115111007061f051b1307140306010c191506150b130f1b010c100a0c14020b1b1515170f1d";
  "a898b020a830b8f89848f8d05820084880e06000204868702800e06088284090184000c0987048a8a0d898b800683890a020c0d0385840f0602040783800a838";
  "0040b030008010c0e898106878d050d07888f048c860108038109880f8980850e0f880f850a0f03040582078a84090f810c890d0d078488070d818e85888a058";
  "10bc2439208dfaa80aa3d85178e85672fb947165b32cde3261e4f1738f054f8493fd160e94ee5ae371de8667121843369059cb19c4a733c5b51df2e62eaf28b1";
  "e2210dea9da0bc8c79807d4fb5aca154d7af614ec6e9842d6ccca77d5d392bdfb0b536458ee9c5e8372b727579112002e44c66fc71a7436b60120aa0d65a34e7";
  "d1dc82f78fa9d1b6610e2fbbe2228992713bf8098abf3b47172462b97d06e60798e20e61cbe31ccde11a3cdfdbb46396120b2df42642ba4c2628cc72ec16b268";
  "f409d37570bc51084b3c78eff37f5ce8ce90c4f0dcf6ffa4e7f311f07ae82c91debf5230130924271f97840cdbc64243fdd9f1ecb8db96d8873854a1d2f9f8cf";
  "6a730f8e012b1d7ecfe8a3ed4d9d694515331e884933571efe14b6c3dda2e54de96c265fda2556227f19868afb9c5f4bd69342f1cf813fa90dfb1b4ef8143112";
  "c026233ea111bc77164c39bffe8738cbcadc97b1d3172207b34a6cd4a942d50e9c5d0ce3d3076c0fbb55cc22313bc08b18055266157b050a025b30b1c9bb4fc1";
  "a92e015fdaca737b14b9b4b50a199403b12e09eede26b73d66a13354e0066ef18614772388e0c42941c3d8e98b41e4e078ece07b424b9076899e6cfa8fc8b108";
  "f0177d0bff44fdb53d258f37cc86ed8dd1038d60f8bd8f0f9e259199c0d8ab1fd32c53765a9a347b4bfd5545bd99f37844dafcce2f2ede7a4b0ad9bf6c8bba03";
  "ef66bd8ced21713af3b67d14336ae8eba0c73173611920b9a11585e90f843eb975f321760a0d0439e17c200ee7ecd8c67c4d37f04fd08d373ac8527d522cea39";
  "f05ca4f425c02fb3147c299de5766d09014c888883777fb115c328448b7c7ac0f2b858536e90f14713b9a67e43c20b48b13fac0c4bebd91c09139c768eee6568";
  "b3dbaa6390c61b979b9b8bbde5208df97bcbb3eeecd48ffc3e5acafd6288c6eaeb43dba1ffdfad47562793b5540a5dc59a4776778678cc1bbefe8f3961db5882";
  "cdc911a46c5fb8b032f43099a4a9ceea2e6c1e5684d2f04dc0fcec9fe7cd9ef771fe6b5f2cbbc73cfb09b1de93163bc75b57041d2f9b18d28278761c4914b269";
  "0d130e01091f0e01170a15060a140412091a040a0f09151506190b131411081b120310180d1a0307190318040f04100b1a0d1f171b1207120a1c141906020e10";
  "090e0d130a040c08181f1511170f0b131c0e19040a1b1f1c160a0f141200070e1c1e0b0b10060414031f1d180e011d0d1d081f121c151c181804000b1100170c";
  "e810d88010185088c8e06030882050e828183090a800c8a830b090b828f0703048c02018c89808780820681070689810783858f0a0c0280028c0604058c80860";
  "889888c850e0481838002808b090a0e83060a0a800680068d810e000a0e83860c8f018e808e000f09800386048d0806870785868785008e870c05848b090e8d0";
  "6b79c84b3c0088fcc6665e48135287da13f793da019efda9a52724c2ae43e19542a99024a96516c41420dc52bfe9c5ccb7e73fa48ed459bfe994ad40e3e24f15";
  "b7397f85550c34afa25cb849ee938ca1bf8828d43dbbb9cc45f4db822cd63a9ec5c9ac126fd9edf8b2edb1d97e671e6315c52c78596abede9dc9aaddaa180f7e";
  "5fc589fc72736e081a9480acc8c9ca32e699d694e5f2bee4694603fa9d26e3d9579e31d38cfdf2c30c98b278024d4512514cda052c66c254607f37c07b057823";
  "ec77c5dd64b7f6476fffdf923ea68d7e0da68a44534f712d3e86997e4b1b715617d6d4d1e55bc819fab85f04cebfb97880ae3f348c6946c1c9c87e1d13e332d6";
  "674fbb67f911dbcf2a6eff14fd2f2b752457e21080e5d93a3cf2e6bb59eb9561c70efed11c22b7e301fd67fe61f878b1636478e17bb2f394818d42f4d77477b1";
  "c059717a43eaf13edf5118396e1d0dc39043916df43ec8f2f872da715356ebfd2a7d754d9a11631adbf05e6feefe5e10d308222c3d60130804cba08dedfb0b73";
  "757e81e01294645afdebdd42be1de220fa412d31cb00314605fc8bd905f1ba75b8219352402b20e504003cfbd1960b8de9a556c382227b0451e2f8477f4adeb2";
  "7ec6cbe2dc3ed2c2800b2d09598be922113030e209725464b0a966691af73d9c18ca788812e769ae582c09926199789142fa39f1e983e2439ab863fde700eb5f";
  "f2bb14d206f63c3882f55b5e4fcc3a65b28e5f0a8d54308e9c4cee8509f0bc06615e114e7daf2cd2a02cb045f249fd2aaecddc7257d0716e1a49d16abde22839";
  "23a22d2a4669f55ae59e0953e5a26eb58018e32c5c26ca0a70e2a55e6e2c3f6b4ff0d8bf040cada1a59e2e2428d50d2f32ab31ef5064ac77b43bc48bd4671aec";
  "97aa8c2719b64406b946b119570e480f1568ce8b9cc4314ca7b068dba9ad577ab70612a3d2666a3280b10e3ae4607930d67e1d2d8c00d459d49b9ba4e1308b13";
  "a46e0e2dce89118749fd8430f74318ed1e1c64cc346b193c272953762a65edf381448c7362fd91598015d6400df4053ad5aaad303ce0c9a0938081d28f3a2c6f";
  "12131d0303081f08041100191d05110e0c1113070a0a051a00180a110c051c1e03161c030c0f1d18050e16191f1a111102011c181303071a1a031d071f0f0c1f";
  "170a09060b051918031701180105070e101a1e10080c1d050a010b0b070c1117191f1b04120d17060316110b0808041c1b131008151210111c07030e01080707";
  "50b0f0d048802870c8d0a8d0e8383858084868d8f060b8104830c000a800100898a0d008a87020f058d83858e030403008d0d08860a0209068b0f07098f84008";
  "c0b8b8f8e868d0107890c838e0b89060b01870d0601898c018b03070d0a808687800b08030a8985848a8a850a83058686010c0304808d080b890604090b08018";
  "911d652d0b2f63e08a10a60a9b309c407b7205aea7143ff9ffe6cb0b9d991f6df28ff51f8f09a5c614a6bccd79343e47db96e149cbca5a921908b0230b0de8c0";
  "a13234bd6777ec4565a5ff713658b4e26514299fa16514985088c2368f71749f3d85c99b6fa83f7a9c4accadd45f4981a44f866708ca41a41e673c7a228ce6d9";
  "2d0e1b7e351b0ff3b45029db471a0ce35c96dde1b01723bbd4f5cc3ad31aa96d78ad9ce0c74ca5b9ba18ef68134dc4c0bca0d12445a5afdff58964b08bf509d5";
  "53989019637a607f54d45024970fbeba994db5dfcb171d68c945223e8601292cf4a01076dde7d543349cc83a6f9d3a9883c18360827618c6579acc05ca7dfbbc";
  "9d32011e95b4248e9cfc019d62ae84476a8de70cf8d05392b404a0bbe20b0bf2c573e05c17a1f269acf2481cc3d16ca82edd8fee581a1ea92edb8e9c278a576e";
  "52cf3e0c278e28b2faa3b8bcbcd4168b317ad61059b7be694d09f0ff8cc1ed6287a16f2a2b49f88f806c59cc4c99da8aa2a0fbf188e4c0e420d5ace34a18536f";
  "12ad39146d90501a8950406f54b2c29146dd71b8b5d9b6e57fbdaf0bb00440a305bd749a95885a5eafa0e15e1f37eec74262bc939aa212b7b32f9bd1a7ec544d";
  "7b9314b65cbb38bebf2b91d245b5d2be7732becffdac32ad29097c3cd1dbfb31197f4664620ff391cbeafa9803cc1347619bee858c855dfa17c1f0477ccfff02";
  "711a350d4a3c899f2886b286d06a553811a917f5dbbd25f562a5175490c077cfd46f99a1f9c10fd2dea1e87ac0ca51823e8f0025c11a75f2667a9a16783b20dd";
  "c6c30df030406679c9a0fdf74221830d07596707d1fc699f59e762a3acd7c091f38842ece303130e962ad034477c4c1d447b696b8ada8d4069fe45edf69b424c";
  "966f800d66e4f51c566ccbf563eb288e50a4e29419b8488bacdd374ce6895a3466b1cc4614a58f66408e67ce6b89a78ab216dc9bf726eb27f5f87141ad458208";
  "5935c39b1706227c6e91e80e27483c9aeda679c7613655333b9ad9408fb1ee2d39cb1bc25a7b1b399905f4e46f6ef8cbc2ad2e88ab6fc3a0365f598e9945408b";
  "160e01161f19100c0116080b11081c1c0e14060a05081d0a171e1d08091f0119041112061a1d1c03131403051918070f0f070e04010416010e1002090b080518";
  "01050113170515171d0e161e14191b060404141c020309191c10190d160c1f11110c1b1311160a171c0100181f110d07140b1b1e0b1500091907181d09010d0a";
  "00d0e0088848901858980078780098e06028b820f0606038c8980030007050a850980838588850f0585880d0e090e09800e8b060c058086070f8c0080018f860";
  "e8a8c8283098288038884078380808a0b03000f058d040a0a8a0d0b01008f868e048789868c010486060c838e0587830f008f0104028d04820d8084060b8e810";
  "6731b2fff639608d59f4f598761803c9246dff21f8cc3abf9d12728a96622a24945d618b9b6ee8913debffa755c379fdc86f3ef9caa9b943947b3cebcfb84a4e";
  "73c0cd30e5215442d394f1459d4043bbd2bfc4238741a9eacb77635d579d5351a99825b6e7bdeccc46aa027bdb97e5e9a59e3d006202fe31c92e384cafa6ceeb";
  "c4a544830bd41d4d1861a68e084e0f5f53a21f5cb07c93b99f42a666d3f1f8df3ea885d43ddf78755acb201ea0cc5f33fa90a1683466478f2ea20c22120425ad";
  "0b144b35d172e890ef4362e5e704f293d5ecce9dbb4a9a005f980f037853f9713d88265cf39e380711065023fcfa95b8b77c8750fcbc2dc3d3a7734d2029da54";
  "c7b20e1155936040d133709cb34d1e0cb0880a53bf88bceeb2bcfe37f71e01cc1395c7e23549ecdd7b0948bc9adcd9f254777f877e626268072b6f287951778a";
  "c0e247e7f48f494eb939dca90e98900b5a49bcd4b2b61a533887d5d7afc8073ce80a1b30ae2266378a5c11efc37e671551e3ae9f4f2fbf85ee58806a76d6211c";
  "a36e1474df07ae13a6578659a64e825d271979438d82f754b8953dbd815f34b5a31f24ff3bca5f81334483c5e3354c30b358226c2b23f919676fb9e2536ff745";
  "f376a88c1b9fd5cde1119ffb55cc1d9b50ce6c5f30794f2447983599701e63160086f864b934d1e9ff8ed7c39b9c721ff4b20f9aa9dd577d86f986a0afd10ab9";
  "efd5f6a0c4e2ebe87fc02e7a80673653b45bbb00c5d0935c7b91ac0f19529732eddd5a6d60475e4bfbbe1892411c2aca1530e453edfb3d43fd3a4c3618d6fa19";
  "02013a1d90210c7337b308fe647dec7c3ffaa1bac3b73763f4153f3e77deb8165b78b2523dbe8852cbe1ea2dcde307d9b5ba53f306983815db51296bb4e76828";
  "e3eca3fe9d809e13d089d384cece8e094877f2023c67e406dd84ed4bb1368d1e7c909e2d24c0833fa7730282aa38ed461db060f32e802d2ff960607cf3f768fd";
  "639a390fa3f2c86438f0da235e5f2c50a8e118c6c9313ef1894050e26c2b0153fd7957041e3a55f7651226b32f8b71a1fc0b50707f1af091563493964a0d829c";
  "19000b1215090413090f100719051d1b1309191e18171c0f0c16140e030c04160d051919171a10180403071c1209000b021904131a190a020a06011910170813";
  "1a1e091905110a0e0310151c030a03100c1b100304010f1f0c0106121912171b150c030b19091f070919050215140310081e1f19120f0c14031e0f031310100a";
  "d808308038c86080f8f0c8e84808c898a81880c8f0d03088a8c86878f0d868a81818b8d090188068c080e04050a0607880f0a0b8600818786020406088e05828";
  "c0305868304850d888c090983050e020c81090f860788858184038b0a8283078b8d878706058b820182830709890281838d038f860e890c80088d0b0b0884840";
  "5e314820046602555502623c0cf9dab9cb7a1cd940732126e5048089ccb5754e8e993a8c6efbd3bf1d69251b4a53b83e05b35c4e027b4e8e90fcbaac0b1f3b8a";
  "0f3d11e24fb795d650d8534bf2a2fd91d54b224fcee3c17a442f42af146a9b3295a8ce0efd4f1dd918ce31e9132fae14bb816cc456ff1a6b5abbec0049d37c03";
  "824aa39d4cd586b83bb310690583ca92db4853d319b5c11eeb97e74a02fabf56e870053922bb8d76a87e2fa6757384bda9b2254175ec14a375795c8af7161c6f";
  "d70dd65fdcf634e9145cd11609897020678a89695338309fd6368b410ee940b1c3dada097b14a633278cd92d0426831b360fc9501291657893f851a848e0fc8f";
  "4b243bdb086fe9ea7e49eae0cc8bc1a7367def2b0a8bc98a390330c85df5b16434577d0e3725c374cb2a6d79f45387aadce8747b5f9c543ce2a801bb90b0230b";
  "be92581b36edfb7d5ae9ce7f4a537e9a63ead0027cbe1a8dc488f3722c0f3e89ec31dd7a748e58da360587baa6e0523c2a9a2c3ed6b632b146cf65209c9ebe87";
  "423ac0306660beab3efb093e0524c3b17d46803a452e6551a474322d03a6afd2f7204a9477ab40c3c9b0dbfe43ae3a28d06ffb0f167062e44d6a0aa7aa038fd7";
  "485400eaeaa5d9c4e6807e85874dc628412eb699ae1d60a9519457cc336d5f5436c9f2048150e5f5fb58671b383c0cd501fba2f9d66bddb9a567cfa9ea574b36";
  "9d8ce728ea2b96afec9d57f784e64c31830636270d8a3feb0028df362f269c7ad0ce79f6a7cb69223d0210bb54efa4e52c9c65ea12e48a1b4498f5046796b466";
  "7235a8099d1f2e290df20c56872cbf95d5ca1e526f006716bb6d2db3bff00b3dad960f5d6d4cc1b4e190a338503b26bc82922ba891f21eaac779105c769f6a54";
  "ceceb0cf463fbda91f9e5822b28ad375c6f16d5c03dc7fca597f4edff5e5ba29ebea5a724fd52c4b6b2f0f13a5980b7ea46eae88f222e5bd733cafdf62ffab5d";
  "2d1430f7ccf65eca35a6ee5467f9bb4117e0bb3af8c153ff5b099c29ebc801719e17e6617413e93841b68a21fcb027ede0610aed8ccc6f8dde6f3ca74e438a22";
  "1b010e0a14141f09141d0e101309110b1a1f100b06141809151b0102110b03140210191c03120d0508181207170b101a0900090101090a02131b18031f1a0010";
  "1e0a0e0e13070d0219150605010e1014070d000c171d100f1d0a0713041017170c0f07060f000a1900131c0c0f021a14151c160a09061e070306100f08061e09";
  "00700020109028a860085878e8a888409000a888b8b0902808e8d02858f0a81048f8c8708808b810e0e800e0800898580078f830f830d008082038b8805820d8";
  "c8c868e00088603860c85048d0881818b090c09880f0b028c078c8089068e06008d8b0b0581058b0b07080b8a0d8504048d8f8a050e87800301060d888509098";
  "7e47b7553336d2b9706f022631705e016c394655eedb9b01ea2eed4931d463a392cbd55f094fc96fa380613a6d81bea91332e94c650ba7bbbc0875c85f8b3137";
  "9f9f802f196d715eed45a3a17c4683ef953c5191208f8a8473da95be246980a15f1d9fe3203ebd9ee131b00cceb30625dd833d36c8b2ccbff2e68acdab1804ec";
  "34efab9102e26adb9de36d385113d2f277d4276c89e7295765d2fe8ea27b983ed00c0f2cb2e35199c52e92c6c466095c2175a41aedf1bf99455db57e21423620";
  "eabd212de00b9f6dcd034f7ae93347700dce487f16e1ba09eae4d568627e7fc0f693a18f92aa832af46f6781a8c0c6c7fdc9aa20e0fa375269e8d2aacd5ed75c";
  "bc94428ab32842613ee95fc946949f9b0f1f149ee105007fca300be57bfc4ef18ef072909c8c7bcbb0157930085802c795b6db42f7815ad707c1f1300c1832fc";
  "394282bd9d3bd7138e80af4674efd9725be8d2f5213313e910388dda841b8a599945ae375542883c9aa7c71de1f3d44e511072fc3c9367604642407f45151bcf";
  "7bdb53d898a73227696d961ad764b51ae2d7ffe7d47096ca688857829c655ec31f2a185e98272f8c41ede47f5014197e7d947fc5a2b96dd9356a696837679fcb";
  "de76d49120d16dcd85dab55cee5f8496609c40219dd0e29023536e9fe2e2606bdb5cf46aca6cf8c7b28cb95b572cdae16ef067c64c47f3c07d33b234f97e8339";
  "25f755a8bb63b231738b9b6df4aa289ea268c176b37a78adc3da7ca65e60b3cfeb077d44b3a9bf42dd0ae1a1a0645496e320f03f57e98e16b86a2116458815db";
  "12dc8cc3ec4bc6f4fcfc29de2b2c52b685855f9eccba20d5d072db1a89cf3bbb865ebf107444748850bd861c08bb71f66a2c35019130197c96b3beec93845618";
  "43e17f7a7e9fd50809f6bd71a5640aa9a9c4dd92c35bb47f58e366a9197983b8ee34a5630791cb68a48416538d0bc0fbfcb87877f46c6431adb146e26907e539";
  "898a168bfdb5ad23aa94b30f079ad2edafa549bd22c71d35369d604859236b7a71afa4901e32a32b25e85a6dcc7f68f14692802f6aebfd14df76778793115d59";
  "05050c19090f13081400131f040d12170915081a1c061f1c1911171f111f170a0602031f0b0e0001011c180716160f1111021f140b1a121212140a0713051d12";
  "100d051e1c09100b08001b1008071d140200090a0a0f1216170c011a1d05141b19051b060c070b00081f021b0d0e130f010217180e150f0b0d0210031f0b1015";
  "40e88878c08020f888901800a8f008c838f8204090689038e078a8b888e0806888e840189808805850a06898a8b870a0482830f8c82088d0c0c0e0980838c878";
  "0038b8c86090308890189018d090a0a810308890987838200070780050880008c0401848607040b810d05000f8b888d8904080f0d80010702058a860402860e8";
  "2e4ab21636df52f43058ac33dd704b051b663580fc164a7d56237dc7771491fd8ad84781f8016832c723c2b8728e20444393122624b3a8d53658c9b5595f9022";
  "5b38b6f7f1957a9a4ab3df3b46f0a36a61e3847c0321b6c05121a3f1c2dd7d9cef269d7d1b5c9565341fded68809e83d275b5782e38c777e3a5a4ab55c3b61d0";
  "92ca256e8dbe1d89bd6228be91cb0b24fda1ad57886babee2a20a1ece033b9a4f0eb46854a6fbbf274f61895f9f16577ac5e6f3f7a89e7b9e3f4af6d22484639";
  "82c0d10298f18e299b9ca46b4a83cb5765d0fb24e97433a83e49f7d06244b04ffd6f9dd73e825befd067895a4cc7968651108fdc7d74a7ca00fc7b42dc0009ee";
  "44ca54666b678bfb8ececd7b537b379823d43f40e06dfed646920a5af8842c35405fe0d413056b07e2ace5397ad880ae52f6d5ee23340a5370cce457ce73f895";
  "80df212022ae3c42df28d31b49e25f033506b55e2f552c1875ec6d34396d6a4bd5529e27dc3d25d0f4c84d036b42d703eb79294f0c7e29a4a80b97266d400aed";
  "04f6a5223b29f1a379c761b294e1f0fb4ced30c331adb896335fe29accf608882b33389dfbcd83bcdcf0b4d7e10ff55d37f302d7b7469b0d7c6a504ea5e5d33b";
  "8e58e105cf2eaafcbaeb4b1dfd23e37056998f9ff0b894ae968b256a91dd16af6f2450fb525558952e703e083f4708b530211d762505a295f4388fbde28e5d30";
  "49d7ba5e8f4d5519f175618a0eacafdbea1e216cf9bcecb97daf6f1e8de24e75a65992ae01438d52a5eae39b41008853a415681c5381f1435ad7e43dabbf5c5b";
  "a6d3a38bdfae3010e9519469adcd5b07c43c9f0b01f4bb7d89c68ad9d4d2b3bf4df0b672a156ed2095a957b06f1243139ed7e31eb8dd20d3fb0aab572dd0ea54";
  "4eb0365ef871aa9fbcebf72b63e63fcf7da137fd4d2a8d91b69553168747314bbc3c989c9c1053147a2b3a9c8b58eeb9643987a1edf02cfe9cef2fc5b273f76e";
  "734b79a16d3f56dcd06ae4c5c7f8673b53854aa204b09a75c43ba4582f0fd02fcf00845ec1fcbcc215a067f368fcfb86e30e848ea19b194ad4f8ae4caabc044a";
  "0c050f0a0e07070b0602050f0d030a030c0e02060203080206030901030d0e02080408040c020302010204000c0b0b0e010e0c00000d0e0b0a02030a0509000c";
  "09010003020b0a04070a020d030e060407000e0e0d070e0a01020f0c0a010c0f030c0108060c0206080d020203080c0e0a0a0e0b0c0402090401010501080003";
  "600080f0d0208098d0e8b030a03860c8682030c89008f04830c0709810604088689018d0a0608830b8b84850d890209878c880a06078e810981860f0f0d008f0";
  "507028e070086830204868c0c8c0b8600068a00068987848c840c87078483878e0e8f858e89090d09010b07888d0502818006870a050d850104818f8e890c808";
  "78f050f8f8704008f038c088986828d8d8f040d018a808180880703820c0a040383048e880b890e06868f08818a820c8a8206040b8b820287030c0c8101050e8";
  "70b880c0e0600038d0a8f878d0c0f0f01060c8b010b0a8705010a06820708070f050d838d07828d8a0583878b0c0980068c898b000f07860b0f89098f09028c8";
  "38291d90cae261319b0301b695fd53470cf0764e26c6fa5d07de823c99f102cb227277325a3c7916e0b462dbd38bbdb9b75be430da11a97ecf43db6f145215fb";
  "526974bdd07f5e149a8e0b2f59c06acb40e490158c4d74d2464df6dd90e22cfc483d741ec0d65af07c4a31d16327920706ad329c1bef06c0c9ade7cd3d8adc07";
  "3e9d612122a37fd20b6f03b3ea379a7cc2fdebc8c23e8b5ee22ef772954086c6a36549c415beaf029dd06e723412a19e7cc1d50fc5ff9e99347c335de67017c3";
  "9baf8ba47ad9ffab2741bc20a11f9fa401142a53a09b1b322419eb372d00a862af6790733477cf2d7fb8d66015eb32677e146f9807b56a0dae939911ffacfaa7";
  "31f37a31507b009ad2d1fffc997f07e9ef398bf7b604943e0588d83f37258cb3a0a0ecbafb9c2a27b180db88da4c5bf67ca1a2062a1bd91e855519b325ddd9f6";
  "b7c44c10ef91fc946c277e7f9fc224069e0cf61e6c2ec62b8f988ae25b510b2dc577ddd9349e3e6632343901d87593bda7c40c661457af68547bf764f9cc0973";
  "f12ca947625b2fb079a2954ad55ecbf6e56e9d77e5800fab0d6a2e209f25b234cc0f5d65083b20e8e45b9fb1d89f38cef0a878cd5cb8ccd5c0072ff56d2d1dae";
  "427b9c5c3bcda004d3c4ea483e8af418ae3dfead13fdec40f6655490897fe86f90894ed7fd65165b35ae392a0663d015a87e555c4234ba11c7669354e98693e8";
  "a4b1b02957e8b923dda6992465dc0bd37ddc4249151d2105b56ac75e629492d96b0f86d94d28def547b45bc08f6e6ca81992e3fb0a44a63dc6289d8e1c72b247";
  "919f937f527ab9b235d1fc52fac7321519db24f4e43cfb9a7e48a5edf650ca140b097689e96a2869467b1ed874ef8f104518489571a33c81e8d804d4c0e8e2cc";
  "50951aa5ad080b076a5acf23f969b08dbb9df9e9a8e649bedc82db3f6f21be7f24f3a3ae3849cd91a44510d0ccc408b246daed67b6dda4e34c7e1dd81ef98bd8";
  "bd437bd6efdf54d6248a2700b229d55340ab16e78a99470910ab68e7840bca3fa409f5585fadc26390cee6a74693573e507ebece018741e3619cabb449822ac1";
  "dd5faef49c17f956b29e4b27d3f5fafdcf58fccef6459af5b3aa458f0f3e2f113c78ea7db496777522e28f2e1e314b3886f08c4ade32af81f229969b093845a1";
  "d357cb64752cc47e42253b05a2cd4122fa856fab3de692382c08785a6293886d6b85a3fff5f757c88f2f69535d46df0ce92585ae17b10b79ac41f57baa174289";
  "bf6810fec23ddab04a2922688c8010633ddd3eca883b9ee4f2bd3e1f58b991e417d9f32a39345278cbde4329697b22a5520550bd3f4c4684ce1a4eef6f0ec8ac";
  "1333d67a2b9efe3a164b48cfc0e77e410e2888adb39cb3532ac74c78c28418115e361b659c57746802be5e0320323ea11f30915485945f3a4a1f507114b679d0";
  "68a95758c8de21fc1aeb45d25bfcd211df1c74330592c725a1d6349454a15cc73e70eae95cbf6841926a143f189010eb6f3814769012c266c6ef5dcde9809a8e";
  "579140354660155b3ed03f5762c7732d1af3841923979b52bc0ac1e91d84a834a847d7e2176f412dab9cd854dd5ad5df70c53b99fea34daec0da5caf0e580e4e";
  "65ecfd7020e01f6b86b2096e46844d3ed30db707dd1dcb4486b8139887c626501196e6635ad6f77864b3d64e071a4f8f01bf3f0bcc41f47247db5fc5fe215309";
  "dc5e8bd32289c19f67509d6a8a2b2798b11db9387e5015a4b9cf4e1cb7b488bb4395f63551b5b833c342a009e8de3033e8f5b46e230e201e48a101774fd33598";
  "463039d0868983deea46a8bca5fe6c420b0b3e93b4e18e16cf4dd444a3a18448d8cf4a39878aee0f7a15fc7135fae7f3b4180f85e59083f487a61d529a678241";
  "7ba47d368c3c91268388b324311f153a530255cba5c13c3d4877b25f55922d14a3725f0ed58c0c143feb64f58b7ac161c0d0052424e7c962d021572f6e05fe1c";
  "4efe9867be4db6dbe1799c6ccbe020ac13ad195eb19bd1f79a279057c498dc7e1ed56d7c7aab9ceadfb44ed65868d51e73ae8dd4d5b7665efabd601e545ec8c5";
  "cd775f3124ff99a4145cb761bd01abb896c93c5fd6b464710fc1a3cd63b9cb508f80ea6f4ea45d44776966e78253098a3ea83b70688cb161d558cd4f421e88c2";
  "171d1e1c1611171d020f1c010c071905040f151e0b13041e11010a00110e1f001c0a0808041a1a100b0f081c161917100c0a0e0e1e1607020902141708180718";
  "1109081a190c0a09021c16161b0d0e191012001c170a131f10030a020f171f0b0107021f0e101f01090e0104081d0c141e0e0e0d1a0c1c130e1f1801000a1201";
  "140c140e05151909191a1204011b1104161d1d0a0507170b031b0d1f1f0d0b020606120412071b0711191d190c0302041308000c0d1d1e020f001b1e0b0c160f";
  "1f01160d1b0c1b0216030c070f0a0b0b191a130e04110a0c0c110f14190f110e050f1a000c01190c021c191f1f13161f031c0512020310070a01011f0a011e0a";
  "a8f038281898d0606828e8e01880b050e808b8a8c8a89048e0e060e0886828b0a06820f8b06808e0a060f0b090f808087888608018a83860e870c0a02800f080";
  "e07028d8588870582070d830e000f8d020a85010b01090e078b0d8a0f858a0d85840d8f05848780030d0083830a058a048200060a030c890981858b0508058e0";
  "10586068f840d0e8b0707838b8a8105808a0f05890608830c8f8803840484880889038b8c070d060f8082848d88888382050587878c8003060a0d830606880c0";
  "b090e81860e8a0188038b050886858d8b80848d8a008688098a8e830087038e080e848c03000c8d0f878c090c840608868007808c81858f0d8c800f8f0b87878";
  "51154aaf129a5f49c95324d611b19ef9e793e21fafdd85e5399c67f4912feb39af19c94fee4fc03868f2dd2f0345308c973f46d2f07f30c06fedf0ad29fe52c8";
  "69cc7b03571cd8848c8fc72b34b46409d531e433f88fb0087462cd66013308d830ade91f853fe5ce1526f529aeb7663cd581050cbc30686676048692a3c33b22";
  "8e16fdce3f04f7cc8e7a19f73b625feff8f28ed535b39c22b943a5363009d0ebbed783b00be26754d4414fb419c0b6fb05e456978be02776f34cbd18f2ec91c7";
  "91591b706fcf947fff45de6b4cc3bd88defe71c5d3dd338e4c049e1d4c596271d9b93586128f95dfa81fd6d8b9c0012dfc3742627ae8e47519c4335473ce1b42";
  "484d13070045ddf3cf593511278b58301b9e8b48f10efef4b6c93249e89e6f150f5efadfa57bdb22dab68bd735a20c6455c214a039958deb9c3f3b19aabdc10c";
  "b3a57d06ee65dbf07a0cd23a3775df694d030b05ad68cd6f4a6553a272e5892a4d2b35bb1b5e35ea4cf945d1db0661f3ef8d1bb4a0d6741c84c7526871aa27c5";
  "f37dc3d83d0defeee6419e5fe07c97ab9d4251d5805a3fad2520660c2fd84af11043961938a2b1ef75f7344fd230026346c8d5a9e70b535da257d949b800103e";
  "5c9cd48213f61fee55e97cb0364659df8c70d84aec36a09506e29cef7c39817ad92436c21043de649719fd1ce85defbbbd5545f0cd9b9efb0ba15aaf5e279128";
  "125cc8242904ca2fa2d3fba7a40dd1e12e5eafce5d3c8063a1289440cdc500f7715cd96da7760c5f4f8602aac062d499ec7f59dca9d4a7e6f0f373371c17a54e";
  "4fa48b8ad0cd1e571440ffdcf86acb089447aeaaacc0eb2717baf187f7368ff829788c80805ca6600e6a74ce37d0c3482d19d50a763699606b0f39c39bad55bb";
  "1a0e7cb32d83fc69c029312cc3e0a49850aeb6239b28e8331f6d7b3fda7b709487db1f44568b32d023d5469b1a5379f20e2560785f5206e6ba166b9effb8d827";
  "9037d099c622dcc3fee930e5e90e8a8906caa1719e4e3d5b017c838b0a647d4b836d098c1b3c5a9cab6e40c51664db66d11101bb6a7525cb422521be4184f97c";
  "fc0df0758b7f33bf8a869493c96d17c88883d202bcda49ea6d25e02b40b8a5683ef86bbf142f598ad77f26bdd1cf902f7dad7b70094c4fd0e60e0f28ec6440dc";
  "4d0b8bf788df0032040df1d556bbb0fe498028ee8fcefa2a31da76c2b51c3956b620ef331eb0818382fc4404bc1f17f9828fda44e0bb230a1b16e4f8f67db286";
  "8f204189f041a1602f225c9ac0cb65eef92f01433088254e44ca1f4dd4a02985b26408258b8bf07aee260f773704c329b93bae784fa32ec7cd7aa9eae2dc6657";
  "eaefa385ca50199de1b39d9406561085b2fcab70d943b20829fafa5d48d968e8f67b8e4d3276738070ed0bfa3293e2d420fa98a8c15e2dd145ca8bb786737790";
  "496998e140033e6806235212ff59eb5171a9ddd6933960f3500bc966b1cf2197360b472b7745954045d53a9dad3bb1e2ee9c7ae701f16400f02545e1f83011e4";
  "23f8f120affe09b578d659cdd8043ffcd903cb776be60b0db95a1a5876acc81a3701431c2ddd89b3a74994d90370b2d3de2465ae7497e79bc82c56fbeeb4fdaf";
  "bd2f4d2b306e684e86e081b1353116d330361af86a9dab3f30133ece8f80cce588b7e808728969c449efcd3109d4f85fc9beb25b06b39a7f564ca9e487cf0491";
  "6d07edab5901742d25f06d63e0fc5c12089e0ab3e96821cf612b9d64c1c51054907c5c6bb5882c63af75f641a0c933f6f81adb2ae7fe5e25bfb23b65eafb11f2";
  "52505be6573e02d773e67049bd729afe749a1d162eb650489d1c4adfe44c62fbee63f3d6b2b47ea5cc7e2cab143a5b024bdcd4974ea16d030115bc365259567a";
  "ed9e52960102e476421ac3e3ca07f1d7627c75ed95fc02660c0a76481b2de7ee46e02bc7f5f0823a25667672eb19ec5e6892d212ce654480ffbc9210e6776a13";
  "1013c556d12b50c802ac5686892a132621ff56e830ae82855013b2b504ddea9fd61eec3f3e4a36c535a3f69b54f97b747374be201f67017569451722c27a59a1";
  "be715195fd4d8dfe9b1504926449b60678297dd4e70bc15af4f5befdd43a9d0a88ef18a185149a8bf894c0630ceae5f8d75414bf7113e87675c265e463b2fa8c";
  "0a161a0c101e0a100905030c03081d11180504021607080d101f031012110208161f07050c0d1a0413110c17180c061a010c1e1c0e011a021e091d0e07121a13";
  "0f1f0d09071c01191f071904161014160806171a0a1c1f15051d06081517091707061712040f1d17040d1000011a05030a0a181e1d1f121e1e1c020b1d051916";
  "0c03110a17061f100d1d0215061a191a1a0c1b180017031b0a0615061008060c1b1c01120f18140f0d011e021f1f000f1c06000f17070610011d0d0e1814170e";
  "1e0013161a191c070a04111f180a16190904180601000512150a140c070216160102051f1a1c0e09121910171a04070600151d10170f041a1e02121c05181e1b";
  "78e800489888a040307850d8c808a80800e030806888b0583810c8b8709860d0781058c058786040b8b05058e0a07098306858081010a8200080a8b87060e038";
  "a05058f04880a060a86040c0b838408048302858a03078c0e0a0187858f8f8e07030f04078882808d860c0a8e0d09010c8c8004038289848d8c898c8f8f0c898";
  "d0e82830683830c8c87010f860a0e848a0202858284830989870a8301848382840b038f8905810e8607038e0f0c0f07810a010c0e86008308828e07048688840";
  "f040d0c8988810a0b890906818f89000c86898b84858507000e88840b0985040b0f8901060082870b87010b8381818a0f8c8e0b860a01838f85840c04050a8c8";
  "1382962dcce2c4ad30f951c6752d427fe09aab135d4a57729b64b934e1d6602c35c5d4650acbfe467e3d1a07560c20692f66868dbe2ff457125125c7d4fd302a";
  "17571c37e6f06bc32f25ca9ca450547a20e9110bd65858f824cfd1e9159b1b34caa51aa275b50b82a8f7329082be18238a6c8a57a69911548a54a5b076deeb3d";
  "840f04127c1eaf2400e989e454d90a194129e47270bd0c8f6f700645184bf06587218649360e89fe66adf0c15dbbf8a49c5031e2ef8253d457b3e54da1c5affb";
  "8de7bffeefe264488023b289bab303365ab795616b3f0457bc712040ca1ea3c038481b0b9e41ac384d6b3994d59bf2cdc9f916693a0605919cc34789336f28ab";
  "65f4e3538b5735ffea13aab41a4258b73164bd61ff8fa341044ab20da1c67aec99a71e1643c99f275f38b0e36c3427b32ca762f9b954ca93d6f7263fb1825584";
  "1690661453fa9f6514e16e3ae9a394703dab715946c73f44ba6d850628097f6ce3ceb569c4b4ffb5355bc4a83ebdf1fcb1e1e66399cd8c85adb0d106ca7d02dc";
  "4a1198d005e9e6d8f12d78e9f221b9357d7554a630968ab86cb73799141e26fefb7911624051f7a0a67907f49b291b6eb60a66a37a8fcca4877e7e614fca9afb";
  "4a752764819454719381b20d4098a2ca0655df46d4df22752d00f916f58206ca3f5bf567f9b30a6b24f5a84a43cff5f6a8c2b36607aa8734bf5f9fc8c46e611c";
  "a279e0ba66f9ca231427676593970cf7f7c0d694277547f9c858b5d13e3d54c1e7c3553d8c3655248dc1c5a3b20d37ab38186cef6d17e329edd6b3cf59b66ee5";
  "ba6ef14c5e204b421a2d320ad89eca173a37803ba703c84a2ee9b69f860a7947b92848523ef5fd93865423a34b40963a44a4a4a02f786020fe5935d5f9959cc6";
  "a3ac05581e8e241239ea9fa1ab96f50d0573479a22bb1838730b5fb4c0f84ea7f9fc5426d7cbb217a8227920eede66f7f0fdcba99c56eccb2ac9930209db5d08";
  "9c18d01625e85ee9f3c0c0d15371e3fbb17ca4c5f1a482c645f2078dfc75d361364c0a6ae5a13f83a052f4ee11cc7465e67f1d226aa26df66b2d6e8e25696d0d";
  "c775d185a8d15c1bfa7884ff7d33cb6be482bfd12ee8cec0da64c1ad2c29a20eb2ae562bb6bff37bbe79abca7ec214ab1d6f10bb47e0651a181c813011cafb0c";
  "79fe8deb9551c8fbc33a161e24f04b823b807c53f5240fca891b1a82469bd73aa4300f7e8025532b81e670e112e5594948aee86262249b10f7ea05bcc0c21d31";
  "978d025a5ac7e9edb41cb85b11d6f8ef79ea98f8425aa70fc27893364baf312814670f2673d1b5f3c124c7bc2b24389583b6ad6d588a9723dc5b41c0b02ee608";
  "6071c338658e09526430bdbab6206c9bf840cbb808e327e9829cc5183bd511a9e87227f1142305aafcbf189a66dc0d778814e25b9a86cf67ef4de759423ee783";
  "09a2571534eef1c3f6c0ea391502b6444408f8ee0ce6f68261fae191df91bc1cc46293ec40e8d90819aaa5de665687de20564dc65eeb5e6a4aee9cc3074215a0";
  "08da954fa1c6c3d66e94f126a51e8a62db0b28dd16cf65f5b218d1b4c150f5b874c4487ac7927ca5a98b7a79d67c2fb0539bc02b29aba925c663cbaf326e960e";
  "bc857c037b2f97f16b8433fe2498ffa11ca5b581713ada34dbe42f0612b5365096975bcc936eb214a7ad4d8c66e027b08d48911d307fa94e130d6e848a6f0183";
  "e01b95dc543de0111f28e5a9b08eaf449d0cbf8093c14a099774c303df6b211488877ac61eae381c403c07eae320a90d83a367dc571b3def16e3ad3f4801d845";
  "847d5d3f2f175c75a014548ec2ce36f9d7119b8488d33ca6303465da52f35f041a0886b9efc2ad419e8b35f866a3586f56c2257ceba96aa80cf710c2dc9f0ffb";
  "6172221e4715991ee753d31356de88f3a8bb9d7dc06d5d5b54a9c914cfad40daad64d48d2d1541fb5409920b89d404c36081396f373d73f75537653bc492e455";
  "3914a739d8a08f0768a06e99b11648decb68c8a6ec787786259c89b2fe42be9de30ace1411cd6af4bcb3b411129a087e8f26aabe11352739d7ff6512a55e1bc6";
  "101fca1046101dca844cd26efb4ff9ea6aaaa1ad78f9e81aa3dfc22c4b0c7c34be572859a1a16fe402b015bfd12be9f6012d5d26cd2887556d41ec424c876bd2";
  "131305171e151f0b0f1c0e190808021d12151e051f101c1f1a0511171b06191b0801181602101201061604061a1a051b0f17111f0b0b18191f17161b1f1d0800";
  "0d0a180b151b16001c1a1d1f181d1a120909190e111c0d010b1d011f1814030b071d180f040a0b1c120e12030b01110e041c081a0c110605031d0f1516110413";
  "171a1106020a1209021018080b101217020d1c0f1805120618081d030f0407160306151c18151d021b160f0402190d0f0d13071b1a05120a0014120a171e031f";
  "1c190a1819080a170c0a06040e1200011703171a0717111c0417130e0115171e011c1e190901110d0407011b00080216070d08181c140914130111121412170c";
  "4028a0b088d0b878b820280860d0702860c8607018109060a090a8e000d87038a82010384098a070783000408048705058602080188048b878084000f8503008";
  "704038c030a01808c0e890d070c048e870f8b05078c0a018b020d80060d0e820b888a860703818a838b840d0d0b0c858d8901038a008180868f0e84800681838";
  "80189038c80058a05060f0d020586848e098b89060809838c8d0b020b078c8788838007828386090f0086860c070281018404030e00838f83840203858303828";
  "58e060583068303048c8687038783018d000e8b0d8a008886868a8d818983878e0e868f068a8e0687838a8e030380000e830f098607010e0b888880818309098";
  "bbff2960aa6d074d95efc85535e00739c4698fc96460419008bf770f6356078279849b579453305d31c380dd49c47ee108ebd92ed4077bb1a10460529e2ee27a";
  "4f4b7968e62c3a1f6c78cd6feb0e4f711e71390c5448de82e2ca941de2a6304273ce47b88cdc7ecde4183f9dfaad2e78c4fb11ce275afed79f6b137a59a653ad";
  "0b22135640fbce7d538c2868318935fcf6a5d2648fcd25b97bcb95e2fafdb426c3a992ef17c2d48628e9eb741196c44932be9e6d6b582ef163cd45fe853f33f0";
  "ecece9f79787794af633850f3b01e577a139e659699f18451e87d25a9b9e92c86d7cd1c99e6338a779ce5c8b7ce5b2f02e1aafb7b6b47163be5fddb36bd3bc1b";
  "03d0d13e055ad454f0f6e1f29212ef34ae6fe9ec15418b24b5a9fc3381c3343b505ce3852873aee2b9712261361d3f52729fb64167127c80f7edc3e8bedbc93d";
  "62e2347b579683db5bebe08f08dcae2b2a7e15d4e7f3189e4233d277896a0adc77bfadbff5e0a4a8467e7b3e251f934ae856b5a52b4a789126bdf6335ee944ad";
  "a21db81635141e2782fd8cd44b260afcc300aaaa43b23fd13630cec3638e80074939cb65fde4cc8ddf5a53bbcb8316327a1edd602f6f0ab1ad0c19a194a97359";
  "a92c08c9ff07c80c2847f377d9cbddc40250df88bedf8411bfd497ddb5b8141b70ac8b4a5141f33e35be65ee04f0e3b429746c3eac0cd523db0880feb487eeaf";
  "d38d2fbf3c3d896d23b1850a0bd3cefe1054018a6de33b188c8f0ac866a4ca52a3864041c62a0ac5aaff401d473ca23a52ce4f4b3b590083576523125915d17c";
  "548019a212472e689b7b97638fbfeb3cabeeca177fc04303568fde4d0115de4b71e5d9a15b990b4cd99f345548964dafdef49c99499652b2f593d4491bb681d1";
  "51dcf54d0a6b16ae338906bce868e3f4dc7e9a2b96cc048082872a662c1e6cfe3f7102d46ae1a9d99508270df4f3b420b74ac98b46ad491559810d34e80d0d72";
  "eb3cedd4279cf629ddf41d59f9ac52f0db000fa70a6fa75f2e2bf6f0e964b4a50de91ed845e86a3bb3a962d14fe5b7993cac730427ef94ffd6b3c48c99cea0d8";
  "c506da9e53275bd27d14ff1b197293d58894178331f1688143450f745a4cae9f62fd5a895a56e3f5d786696869d5636552a75c852cafdeb000046d5442062a1d";
  "82ca11cf0a8f69ce4114f8e62358e6530eed129e547de273eb6c7ca0c488ebc24724220e9e37780aa9f92f275af7022571a79356833677ec30bbe3cf7ad36246";
  "289bea06fcbd9170d3a532b7c6cccbcf995056e315afeb7ea80c6a3af33b82074ceae96da1096402d2efaa6e44a1d2c6e591d60e53ba70bca36c01887461af54";
  "39f47da87cfbdd2bcf486556de15c9307eb60de4358e1efc56e8697f302512ed7a3b835b5f08fa850aec4fb7fd0f089fe275c73eaad12624770272a60996eda9";
  "fce39cc9d16fa7e49305aa258f9607202d5c28fa4e7bf85993af1fbe282611534a8699232f80e0b7b022b76d9c47cbdce5fb21a66c09a4641e0e4ff19942b9ef";
  "ae8cd8aaf0e8de4dc4deae6f4289888b04adce18222dbb527d7210ad89ad0c35694bfb2e24ed9b76373a6fc7834278992edf0c7cd2c6d27178968e42fc8af988";
  "b1217ae3d2f1f9b80714d83deb406a25665069ca99e60a179f21e2484bc14bb22cd0334fef112a7a07a77649951f310541f422aa0ea43c89031be5738fdfee85";
  "74a24c6010537964ee9c6a121f56fe1e2b700b4e368448a96e0cfc868e80917fa3e88b83b72edc9b3e70fa7e83ad800fcfe5e328ea9aa99a12e4b045581645f0";
  "b67289cc9ef408ecd5ae9db1bd5dc890daab811afd899c16a6717a00c4b8ebb38ccb1493239d1ebf8e07220cb99775c47de3c0ac510a092ab1fdc88787ff01d5";
  "f6de821260bbdcb9b164ec2bec37f21d114de5a386d98f7b771ff63a4a2091da876061876d0212204cd8ad968eee211cb5f424c80902105303c21115e43cc27d";
  "7e654759dc9550e4a1be7388535cbbdbcb6089221174071b77fcd9a4b7abe1950ee39fa359a5f24fa95eb4d722737baca6a6c5c0b0b444863c46f79c4b75d09d";
  "35654ef9a17d0d50747bb4bbafab63ad58dca35dd459c0fed114d3a9f312d3ecca4dfd830fa8e46dfee1fb3ede0e02f425f08cb5df25e8c894e9ce5bcf50977e";
  "091c18041c040b0901020c071819060d0613121c0a0a0e1012140e1e181d061b051108161c0b080010101a0c17070803071d1f0f0102070600150f1e0501081d";
  "1d1f1a121a0e1001140517071c14091c1c0610080c0f080d171b00111e12141410190e111201020b030a180b1e0d1c0f0d1803020e11141e041a1c0317040e0f";
  "0e1a141203021b0d0a1c030708151e191b031e1a171108191c18061a0314161e090d0c020001070e12050f1c081b0f061b0802001a0f0616180b1607050a1d0f";
  "070f1016011b02080f11021b091715131d0d09040a0f0e1c0b1b1d001f0d061e03051a150c1b051201021a0306080e19110a0d0d161b1e1412161f000b05181c";
  "88e0307030d8e8c0f81818d0a8b870a818e8f86880e8f068e8a08058c800d8b0300098e05858d0b0d09858d8507068203848e0f860f8b0b088a08880c068c8c0";
  "78e85888b8103028d0c808f8a80838f0e0d80848e060f828a8f058c04858783080f0c020a8780028f8f0f8801060f80078d0b8b840f0c8d8d8e89878a8a058e0";
  "48d830b0d00060b0d8b0c000e07858d0d0a05030b0c030e898a8c8a09818f86040b898d870685858e820b8a8280088f0e098e098087068883850e89088e840f8";
  "90082010d0b8c870b0503840305040e0c040d030709848f8801890e8789868d0c868404840401050a820182018f010608018e0c81808d8d068b018e018b89898";
  "0d6ef1d4e8512371ebda43fb0dce643e8d55f5a62b88d179c25bd312ef77892c46b2ec08d444ac35d6fcd26b2517ba26b229ee2083cb6e62df41147883390fb2";
  "15461238bfe6741b52085b643769b7e64450bafb682fbbd0223cb3334aa6c85daead73ef3d0e2ac50a49ceef8de81e65f999ac5ad3ac151ddc4a34dae9f34137";
  "7b093f3162586c6c954443d9ccc6b95091e6ddd065d161eab0b5492f88eae91a3454f2bb7ce00d68551398dd950c5c3a8e11e8a08f7df871789b924929b22cf3";
  "682e35383786ad18355417f493c3fa3ea9b753ed1d25ea0eabceb208c75b5817c8bce90e1a33f35ac315a1a95f5dec5638dd10a1bdd9f5a0e1892de21dbeef2b";
  "2ee7205cee4113ec8cce2268ae7b3d18d3010ccb4ec45c5412dc100792d13c43a7ca973b5f9cbaa6c60a5b2fee24d2f494f92da6180f3640632a4940f2b7247f";
  "692c72dff6cac5a3886518dc7cb55e47490514b4527f5dfeb2df11d33cb4eead3311320eef139dc963e1bc9940095ccf1bb0fe880c18da762f62905d2175bd69";
  "bbd928ddd19af3ce61d02c86388825eca727ab7dfa5f9b70103fd692d15fffd1a3a651357b2af0f68bf3d7c41970d733c1d246ea55deea3c2789be7a6aa5d8d7";
  "796306256c322f7f7b9e642d8c16bcbec0a65984b4e10e02038f1ddeddd9db5a043b0afc659677818c22c25e449660238d58a4a945c98d72f1263116eb0f8f18";
  "6fa092cdb2a186ad08e9152e175f1dae6678b3eeca502cf611c495af717ea96353c4e809a8875ef2e1d9d7d9251cf32b687189bd0b265d3472ee7a0103f48a1c";
  "afaf3fec8ef062389511e859e567e12a8ee5eb254c28b3bf38f09dd5d6b402cda1010d872822887049f32de9f57a4f656f264f1c80970cf8579bca8f9c8e897e";
  "07619b515981c13bf574bfe91203403ec95abdf9f33ef90b1ba4e9f3ab42f8e3bf096f7ff92ba662b965d25faf00f7a18ec17a8851601c25e5b451e3eec24cc2";
  "b90e8170c22245dba5560630723a06fac526492fa1cd61c0c1ba6cb4a20c50ff34afcf372197240c5dd3ef126a9905e843e81866448aa1658f272acf36fce0ea";
  "7fdbdfec78ae198502f1a97ea2b12557c621e7bad96c3a70fb41c94cf294189314f277db5f6bdab47d65e6cc3e7dd8ef9973d7d843be690858bd4bf60fd3797e";
  "71053ad81109928060292bb6809da6a566939f2d98ac28b2a9771187943333c83fa2f9b10d48793c2530b93e51f6d7d9088c5530abedbd9e19e197da1dc3a69f";
  "36e2713725dc1cd291cd9a216315e2668701351bd4ef55dfed9061cc04ee06d66467d430bbf143f29811d135c58bf358dc70fbbc8abc00a67ec036a3860b775a";
  "162b3737e134a928a052406658258aa9505ac18950e036b58347cc75cf352e7d7d22481eabaeea2cbf9e69a7eed5432dc9fad00899817316e501feb21efbe5a9";
  "7477ec04c870cff76025dfd72ed8989af9866ec70269b636593b9980fd3d15cb4d927053aeea2fb53ccfd0f71fa3000a6c699b2e94eb4a58c1d33afd28952d8d";
  "5806daa1b66b899638c1a57c4567bc8de551e0caed6a235d977dce9eb7ff7ac0d79bb0c6aa2535d0d3d78b8ca60c8ae6305c20ffe8d60fb12947e03933ae3c3f";
  "68e5fd63d014cd84287a349edaff51e3ed566bbd7078cec881440d984f652bdc2575e6e1e06e1ea7d0efa067a937a667984535794c08de34f48c1b251b0b0f63";
  "bd34b24d6c59b3fd50e4ed3ed13878e051979e5805ead66bbf07bf31499d42e68ec00434799931341942e6ea8d106e09b139c03fe7168a630526704050edd266";
  "953c4a0bbb1efa73dc729744e2499d21a6cd098bb2e03a28e488ad0312d4463b68e8306493eedf7ae4411d6bf5a972c6e97ebade1f75779f409fde1910f93ceb";
  "4671301807711802cffb26068c62968d0faf379c1fd1f8e85b5a6a5215d6838d0f8f56db65cf7bff2c8253deec200e023c9f0ecaff27201fc2675368a5bb5368";
  "ba8473f236fc8b58710004debe1f7fd17c6658847e95fa02c5c793347e32dd38b37200a166d39c7c7c755c8e4f2e7b10a4235cea70ab5e06fd4031d3f54e7a5d";
  "22ce7128d566b19242196ec53db295a1fd394c7c5ee371cc55e65e0b70a99f5cc97f0b39023498488fc98e0fe6d2623693163a8a03efdcda09985663b5272023";
  "1310051910101611090f0e0a101d161e051f12040f04031b0e080c0a130b1308121c0e131a020b0d1910010e16070e06170f0c0a141b0b0a15131a1d0d170e1b";
  "1d0b1a1512020b0207191a061c1e171f1d071c0a04110c170f101e16081d151b0b1808111313161b00171902020a0c1216130b0706100f0d1a00051604131b0e";
  "00031e131c040e110f0212021e0f1502101a050d1205020e0908101d041218070f0a0d0f1919191e0614041615130d171802000e000a0c151204040106060013";
  "041b0d08060501110812171a060c19151712000914170e1f1c080a01110b04011b080a0b1f041b10060a0914101e061d171e050c1b190314191e18151e181518";
  "803078a0e8182828f870a0c870f0e8a850d8d838187048d8b810708050a0a0f87850e888b0904028f0b8c00088c0d84868b8d0a84890f0c898e0003828088038";
  "98b84828c82050b0b8e0e8d8586870a8683848b828c0b090e068884010d8d8987830a0a890b0a89880d020d808d8703810e8f0a8680038a8889820a088d8b8e8";
  "30b028f82808c0a8a8c0d8583878e880e028d0f82840c8c0a0b830d018a018505820488828d8b800f8f0a078f0c038007080487000e8d0305810e8a808d89078";
  "a078885870e01820f880d0a078e028f058a06870b8e09070e848f85880d0083878d01800381010182808f0f058d0c098102858804848288828c0b8f090d8b0e0";
  "95af01a1f77ba4d4c3c0fce60c15b590515c960e4fe91530c8606dd78b8632c67bfd990c3c79882c05b90da5a785a57299508d9da20c363860f89ff14fd17642";
  "9e5638e1a31ed2c88f9d193b79bafcc2f50cf5c25ecfb62a3b6f5178305c0fe779f0264a76368676419497964a102853cb1753dbe8e011357e110367a8a99313";
  "be9768109a9363f1745ba94bc1809252de8c58ef1485d58e0b0768fe613e2aa5f047707d08041638a3ba2002c4cc478f5461210cf84f42ec8d5041541c5643f7";
  "94cce26ea6ef6350ba7cd62e1af518d1532408985380beb61a781509def3241a32631a3666a2fdb979a0828bad82718baf27ed7675f35caa64c2b4da2de6ae7f";
  "3583d7dfb5c55a6c4b5f759177db59c96f0469f002991aa878dbfa02b69981cada777c8751a329fdaabd6e7d7ef57dd756744c67319c08e2f21ccc1ee1560199";
  "ce41f6cba64624507d0dfb733a57e7ca73416e4e87e318ca4a62344386d56d91c29084adb98fd0b7891d5bf2851af1be2b1fda3a9b2904f70540800f8bd85709";
  "c5fe7517d835f8c742c59d967ccf26800a4696c054a0b9700668c3b6d272fc2ea5436787f7474ef11b4521a4b7957b70dad1b00f1dbd9d61fbc54beb62b66baf";
  "90a9f09d5d1393167dbef314b202f5e6a4ea297fc9b58f2791611928f90ae2e90455422cda2cfd657e34e460f16c35985cb2c7089cb174741cab1d85c187983d";
  "3ce3851f68e3d88c31394413434935a095e1079d6e18e949692fec803ad3f0d157707f86d5bf0ae79a644b7442c36a2acb50f660769b884586317397a9f410f2";
  "deefad101856a66f072bfecd2f7eb34f5893229ab46e96f0616f0218736e67e128796346238ea2135f41f568b3c62e018b414f73cc8899427d1b7efee0bc9979";
  "97003d17ef6a1b788df7e61d01f0cebd1a4a90aecc63699c30615f7b6552a8d013b5b67ce0b6f2383532e7bcd5703eb8816b49764387a50389ff1209d578840e";
  "489b50523eb207ee1e75846072bd3e174ca0357808f9725d7b77c72b4ca1f642b7cdf756398b535738c29d2ece351b39174723845cd3d28a5cbb53317ea9b8bd";
  "a736f179311fbfac5880643e818495f6a5757504ac79227583a80f163b69cad2c627ff186835d2428abe23c6a290681eeddf892a060421426c76c62dae5a748b";
  "3a42eb83b0158121f1e67ba66dd770e461a67bbb2e8a428b637de2e697d7f4bf307ead7b982b36972489eb6f7c4cb3128a8065727599515bce715f7aad007951";
  "311112a89ae86e5b8eed4ded228f5205fcc99ec450f99a063beb3b212cf978abeab602acfd1586680d015c155312e16787b08c0ee1ee4bcc5760e15831757812";
  "b14519473e47a1db0b644ec462465e7affdb5fa4255656c0957b944e50cb93643cecafb11530ee2a167df92662b7af07e9eabb11f60608ae8ca7b13ea4651686";
  "08d8b93e85ba5235f2985fda0467fd0ac5c35e627befee9f82caf1b26b33cbe7084f453ea8448026a617e30e04266563881d880c611e22e560ee1a3139830539";
  "5c2142c4f7d21d8a30238c2a0414a3b25149e32fef6ea7d89aecb786d32e3c4f456590a0d385e15dfe6507ee697478e80c019bd48777828be786349656226c50";
  "e410515dd2251a9e64f05931fff74e3ffe1b8cbbc35cf36789f75c704ad3e6189d04573487eb755accbeb9d096a6175ae075bdffdbf60988da3cb6ea6b78f4a7";
  "b533da518239fa10ca26478361d1f8033a11c53657846f8fcdd8c7cfc279a55231d008da843ca566d14c6e772f61d97167459a9fffd32df66a3ce27c80c934a1";
  "d83c7c0dfa552809a0798833a4f977e08037c065d171949d6424efc9c129e08e8a49d4b61c1dcdd5a84b86512dace01dda2f66a3dffff6d31d0b23bfedf54e6b";
  "fce315cb57ab7daa9c287a7ef2454d743e5f1da248440b7d389cb42a70e74a81673b627d968fcb7b45153bb723da7242aa4975066cc78b6b8ecf7cad8accbf05";
  "064b1a11d89e7a8cc891cfa91dc93ade7ccd4bd0afde554b5db693b09b2d55cecc2ca6127683fb1773846bf2bd47c24d615eaf0142f16a44fe81b76c4054cd8b";
  "22f00bd34747967d39991a3948500a1e31d01df4a8be8b921080c539d005668f5fcdd27d894951037afc9cc23b06127e89f0c82502d0d1f8de7309ecdfb89558";
  "16010e141b080d170b170c0e0c03001b07001b110f0b131011041012061b1009070f161117121f0e00090e050018141609010a081a1c1c031a0f001e09030a1f";
  "1d0d170a051a1d030b1d18040a09100b040e00131a001c10041703060b19180d121c141e1f0e0507120b03161c090d010f130c1d1214180f13080f1609101c06";
  "1810130f0c180f0a160c100a121a0f1c191e1b17190d100b1f0118141c10170103141c0c050c180e0f16101516020f020d1400041f1f12061100180414091511";
  "03080a160f1d150d061c16081213130b1f180a041a060b0a1a160908140f1718000919191c16020f120d00041b0d180d000e05060b1b1918011d071c0f1d1206";
  "88009828d8e838a82038a0a0b0789008c8d868c0e89048e0f07830a0d040c8f818389058b0f8b8d0909098d8a8f8a848c0002810e04818781020b000807860e8";
  "08d0703040a058f82080b0c0600848f048b08090c0f828a0202020002850c0a8503040d8a840f86078b8685010609888d010a01048d8a080b0a800180858f870";
  "d008a080e8f0e00800f00860609838103078e8e098c0e80080f86840e00888d0983040f0b000a83000e8a8688878700080205030b8d85840701820e048301028";
  "3820287830f0d0e048807838f01828c898f000e03830283888b86850a89048e8486868a008f8d820d0b058b0200838e0e8b89040d0d83848f8e8a818204080e0";
  "a9683e6a2306bf7b2a932e4524f83f0ac86a94dbb113810fc73e92ab5e06c23f9b71f0e8380b5652b38d361ca97da3cbc1b946957c0a9f930b7768c36a7159de";
  "8e9eb2b82bf5edfc9d19e4c55b5dc52b97f7fa5828fd1d9190dcf31a39470e908e172f2623904acb2847632e72805f457d4abf6f610901a8ba8b7596c3f513c9";
  "4c6eeb880023e05fa6f71a6c1aeed0d263d679218d53df3b589485a521377c1689a11622490647b8ede0ad2a38a1aa06cb65cf44e5275757f28165bbe7329bc9";
  "30770744571eb08ef368a92b2a9da5b686927b2a8138d9a20670925ada0fd885ddaed32b24afe3b1339ad54bfb35ff60748049c67bb11b949e7d0f70283c4b56";
  "572616435905849c4e6c7b9fcb94c05c7bfb31919b79c3ff62e9ae9322eb8ccfd440375861da25c269c17989cf8e1aee17c6b846e2191d57272f898f7c32315b";
  "06f07ca1b63e23472ae37747bfa5dd8d77ad338caa05023a88659a7df1735ba9a000d7193296d1c8e1d76da9c6902808a44facabcdef04ae9fb547f2d2f74cc7";
  "7a1495732571f189d29c6ff6bf1c8e02d56362b36fcf9c9ff003faa0c43d6ee2241df4f82be9c28e24d3347a263c1d87f2729f4ddbf19521fbdac63addb726a9";
  "2c874d7327ee08486ed775cf8bb958e8e8b5c51df80618a2830a03aa5676c1793efe854559ff96478ca201b7d91eceadbf24f2c002fa66cff3c38b2854d1a12f";
  "85d547ebb94164e45bef268388724880e2d76b7bea0f903bd1de27f04d8a02f229f866fb9f1fa15fb0434e0cd992ecd357cf796b67d8de211dc86c8253458c44";
  "88d3c1a128da82b6b905e786eb41b5c6035417a065e45beab9883b57e5812f7f1e6e92335dc2e350a20d242f0ea957501d9c096900affe1009b9567b61a267ab";
  "80453289b143956d4585b70eec87522c614f466eb20567a86a8e0a518010219343ab34687bfc016bebf4556a0a08c3c969d8df27ad72e577a816473842bf3462";
  "6fedbfb6e588672adfd7a9b97fb5bd0b02f74a585bf56f6d0fc5af9b0159c94b2ec8c6fe7e7b7d7f345b81040292618ab258f82da8f3875a72a07d8bc89a6ee8";
  "ad16d4ed750fd5e3192d4f844837bbe2b5821a6d6de67896e3d6f282060bc52fb0d03ccaf2d3f1afaba8f767926803fdc09352db05f817a7a1863df46042a0ac";
  "e1cb198ce536d1df0dd1095787804cacaa86fb8ec0eca02750e53604d243fb780a40007cecd8e55af0899ce8a1b5186ec03468af74002a51bb68bedd3e94c6d3";
  "0ca70c70e5e1ac83a309b39f545fc6e711cc46f279c2a78bc0c0f9bed9c4c643f421efd93fa77668800d065e6cebe118120975860980dec7bf70b1041e21844a";
  "aa9d600aa5b4815155c9d8cf26f971f1109b08c0bf768744f17757a460de726aa9de9aa609322bbe63bd2a12ef4790206ad8c0ed4a5d0c5b78a916be475cbcde";
  "6fec16e24903de9282a1c8a88dfac8bf4f1ac660a0fd6ff29f84d82e1f915f5a28f4d5511280fdf2df72814627f29e576bf315cf42f0ab74f03245e4013dbe2d";
  "c51c1ff852c8d8ca9441888b3b6832fd933e6b8ed82a5f2cb92ad226708aaa58273b9d3f56bc5e7c584edc0c479094fd3630015404efa4acf30dd418eb8cb52e";
  "0417d5d9650642a146c635e653cd2efbe336c109d16d041a280242af82d1d2270d3ad29a9fd856ed51557064066f1843a6739bfb1d8244449ef60f09130ff8e7";
  "b7c948cc8efd2771d7f3866ac46b9d467bc35fb7691bd8aab641b146ce2101cba0d53b3be4a5d9359b4d871221c175c390e857bb3c2b8ed4151bd8415be00f82";
  "015bd8df001e87b3f715c0fa18a1c82d1b3d217bec3776b3e6188ee6eee6f1385022e24d0861a286dc2b617f634f21b183c8f8786c81410c5f3153fa7d655f93";
  "ab505cb1607de3818043735ff13b0c4cd100cd5e0f33a585eee187e43819cd52d83974c87be39b34ecd83d20f439e23b8e9eadf7eef3a6b347b88058d42d547b";
  "43e416c370efb369c8a1bf309127c5433c7adc19f5ed308427ed43840011d3e69399763202e64cdf39b73ba11c78ab5f1eb95e94dab699cd8b68868c808a6df1";
  "eb8ef40b77885b602b11762d00d2eb2c4caff17a034722e85c0c2269c652337310ff713c3cb99247a4c8078169631d921a61675abd4876a0237e083a756c8dc9";
  "0f1309080a080709011f18160712080909050b061817060b1009091f0515030711131207111f0b1e160f0309151c0a041e0512021b0b00100c0b1f0f1b090307";
  "1d1f12181b0a160c0d1907060b020e0f050e04151d020f1d06131f190a111f171c17130e101f061e1919031f1c031b120a12140718121c0f1c0c191b141e0c1d";
  "0e13070608080f100f1f0e040e170216060d0f181214021018080a01050502011b1d081c061b080b0f1310011c1c060e04000b06090b141c0602110b0f1b0f18";
  "1b0b0d1f0c071d0012111d02131916020d1f0f090a051f1500021605060502050b131c1d1105080f1515121300191d151c17060811161d0d1b121f1f1b0b1813";
  "c010a8c000f010881848b87800404058e0f03850409808a088104820c01000d0902888301090b068580030d0e09850b8b89878b8b058e86868c00078f8d0b028";
  "28f0d0601080c0a8e88010588890a048a838686898509070f058f0a0d0b8589050f0705870c8887808109098a0c820b028f86800a01018a86050d0c8e088e878";
  "a0b8183878106878884830e0583020b8b0f0187810e0c8c86040f0806850c0c80098e0e8a03090c0b898c8e0c8985068784840888828d0d848d0f8a848980818";
  "00d0d0b840c81088d0b008d010480038d8a0500878786090d010d8a838e0c0c018e070b8d0f8f078b8f8b838f040b810f030803018a08070c82818a8c0187048";
  "d6f6a53209abc36331d57f2435943e8d642deb7e0f0de48551339da7f952b0a4d53204e03a38acf9e2772958c9368bc34cce6dc2fdd5e8667ae31d097093812a";
  "42d7e8cbb5233dc02059af1ef6b1e4fbdb394d2acdc7168adf5689946690ad727a6ea5e3488c28237799bcdb0fb3e5d796b8d14ff204dc46463aa6a6052de081";
  "519875960804eb176b0f884b8a82b8b899c0f09ad2ef7f3a1d45f70d46c9c25c3429077e8e5d65bfbf9a865041c20f83dd92cacaa496bfe99100dc71910d43bf";
  "f1d9c89e706b51c4d0998cd9c461e720f21ee6129e245576bb22abb64c18f462d522fb2a5db647cf9cb82ad29114fd7574894a471cd6b1943a0f6c7b35620cb4";
  "87f21d7296f96fb5ac6131b1198197595865dae91651bb816d308f5353bd2c02b3e3d888055ecc5000f361a21b4a2758d32d151b2d6fa2e16098b348a2ab1488";
  "789919498d48111d14a9d10575c252cc7f754efd17795e769c98a0f0087c37d708726badb2f5c5e0b7593f8f99807e462826f3727268db4b97f08a72f0b94cdb";
  "e7315ea2817558c4c515c7fe271a2807b597e5d5bc6ea61bdd2cafc873c002b2bb85709499518ac1c0a93b02c32ee09252a6804d882f2df2608268c859263001";
  "11b9e70aaaa81188f5b2a55547659027fcc59bb3ec265761a07c27133dfa030c25fe3cd5ae92665c5ad82469600bb1af1063c32d80c443b4e39ac0400513e9d1";
  "3a71083c78a6a43aad777430bbafbfacb103c51f66374aef26ec9a80c9f0e97a998b566ecbe73f453ddacaa53b6dabf046a430adcb05768e866699305db12bb9";
  "ac9b238120a9896872a90da8383e46317145f5718ae44b1f13065df02fd9ef58dbeb6e3083b2feee384031b43f5f543b34d64f3234482ceca6f7a4b0cc8d2ec9";
  "6901baa6cb39611efb3acdb26ffe2dcd7a90571e958ccca9824b90c113b24d760efd75a249703df9fb75afea89deff553e63e8094f5b7fb70407082721c525be";
  "439259db5f1500981cb0477e387b294261fdf93fafc0513032e92bef6b7e5fa76e86089f52af0acea8794a51105191183b1f8f4572b3b92a9696ef8c2280fd96";
  "f45dd208bf73811d37040a7ce0ceb4683de96783d7c2b7943b370c5f5818d5a5e0ed1711b0b9af82f8f0345d450afd08573a41c8c90261589d89419c43293550";
  "4d9d496ff41d4ece90f3501a3e1c4e36b69b6329d50a487a07c1e317f7f5d35ca356ff629945881c66b9d19dc0248f98306f624ffb7df81f8664c2efa4893ee9";
  "3fc9ac51a1a66270c9b115a221897b1637d44313873a9eab6115048fe0bf9b9c86a3cf60ea246693258eedc7109259dcfe449e2b09e058ec80e330e70945a13b";
  "29b79ee00f36f872bbbcc9be1907f0b086cf4bb3585c7ae789f67809e19f338ca07d1f1358127834b907857d9987664e04d4f709c3f50d7430af46547b9dcc36";
  "5ab2163ec46ef127d73424032d58a1bf4a0647601b10b94fe84dc9c9031446a04269fc876a45dd1e7553b03aee9e7cb8821a8283e348cd2bab6ef9c17acbe330";
  "ee2eaa8b64e03cd3672fcd684e024f62a9d8922d2fdd52942d69a49fa98c1806cd90bf5e335d529e6cf740d8d788645c933b8cc541be8928ad728ca77fdbc523";
  "6c514e2e769a4994ab134a1c0f58c6a86efcb8e5a1b82d52ef662ef8683c637ed244e0e39d486f95d0ed198569828b369c9132a9784a7a8d61e23b76671c3aae";
  "9a645f35bc082f9052c957ba89f8898fd2ea219ecafa3563fea995268bbab89c5663e45e2904d0951f31bdf703ae41ac3a4e7ac1f043bd89bcb6a5034c995db7";
  "edbcab8bf25d9b3bebd3d694d5c828652fc4388fd1cc2a9e51bc1d289905bc85d790154f10399d3381df05712ed5b95f75e50f35b431b50f86e4524fd58d7121";
  "ea4d0ea49f8b8ecd07aac4e6e53d5267836b8a97be30398b80fd58762699edde8005ff46990981ad1b19764fb78d14108c7765cd803209adaa3f03a790fcf419";
  "fd4a17ba3cdfc0fff983a4028ea7b92fca8b9615a566cafd0db185c3e9fa992774f3571e3fc94be1a67fa3a8aba7acf4fd17933f19a9a5c13fa04a33ddb5437c";
  "e844e5a5c1e3a484858f41291bf08ca9b068f96ff08fc39f20c9651678dde3d8b1239f9102c7da7c8f225eb67a06e2946d1b73d9198b11b90e9f9e503a9af015";
  "05080a0808060f070d00050701050204050d06070d080c0006020c0a000606020c0a0a0b060e020401090a0c0001090708060607090c00070f030909050d0001";
  "07030e0508040206000d040506060b09060d0c0b030605060c0a0c0f0f0f09010e0c0d04030d01030709030c050a00080f0c0c000f08020b0103080f010b0200";
  "030e0e0e070b0d070d0a040604020e0c04050e0904050002090e090207030f0c0404050b050f0d0809050f07060904010c04090802050d070e050a060e0b0703";
  "01060f0b0f010a0406000c06020107030f00000e060b020c030f090805050d01020d0c0f0e0f0b080b0f07070e0d010e0d020100010b0f0a0a040c0705020c0e";
  "70f078d07838d8308008f0e850600888d098501848b8c0809038b0d808f888e8607820c81000d8204860e878e89848d840b0981898e8d0a0e870888048d80808";
  "28c01888288018006870e86048d0408040a88868c0805028209058808028a0a80818d858208888d880b80878d0c888f8d0302850a0d05898f028a0601800a880";
  "2090a8c8089050606898c0f088807038f060b0c028d8f890a0407008d82898f0a02820b02028989040f8b80868b05058185878104098d080f848c048e8a008d8";
  "90d020f85018e85828d8a8205018e048f820a8480810b008308850e8a0885890f8d0f050a8707888a0105838e088a048e048d0986028186868e080f08020a0c8";
  "0b20598405c6626aec4c618d8253d8764f0b573d5619f670edcf6cb158472b83e9d618b650c5bbc98bb9f810923ed69a2edb6674661b9291b46624d369cc429f";
  "4376658fd8472ba6245def651143451d7ff556cc3d674cec9099f66b0a1cc1f69daf14efb0bd04f5023b9b96aea0932bad5c55efa8e293d11202eea3e600f229";
  "41c767ba6860b7b784e4dfbd9480d63ddd32507f06bf87acb086ea6dfdd4b616a2e225f0f2835ce9337df4c6f4dca9311c1e933a7d6339f205d20390524a5de4";
  "ced17fc41ac466fbaa835c533b1997d0485281ce2076121af970785eecb500fad59fb4e9689fd8b0afd9a0dd5fc21abcdf7dd85dda244c76e68658b21dae1bdf";
  "6a603903e5164d3100d8589e1efca79fb34a501541f83a23bd9503a94ef7b3ce351a42ee6f19afc51436a2a689689aaeb92b98c1b90cb8aea5469d9ea991bd28";
  "38a6bdf9a28d182fa2da045f2a5fbdb5f75e56b8bba4f70b6e208acbf5389a6ad67175748368f88b9dde9639b2f6975593fc0346965f16eaee6f925d36aeb660";
  "25b3b0328b74ec80e977d15109f8f1f325ca11065d308f0a0f010de8718f2c451daf564797a7970f861668a96047af2c470198c01c44ebf23e9018a067ea60bc";
  "1529ff3a35dd6f6f6d730a1f20ed5942bf7e8294401bf7756fbdde899cfcf175a9d63c621d069d92a4fe5d9ff47893d7658844cd94142d9c8b64a1aa720e121e";
  "79a3dca1539fa5e83368e1ac499c14adbf44b35e4c35d97905e4a506993cf03030ccebc268ca469ee6a80ac8ddf3d0a5220cda35597fad54839da2064b7a3ec1";
  "04c3db01b446d64051ac0544fa7979a3ff9a61581531528aa2e4aec9edfaa619757d5d8edcdfd26dd230e49b933093a2af6bacf6a11c2019e33a830f0eec49a7";
  "c1a786232083dfdbdf4af233bafdb074cb4ca4eacafaada0cd65d9ff7d6d430470ae26aff182386ca2f7ce67aac6cd8b8013ef7e4a8c53d358487794ee6af3b9";
  "0b3f0d43f56296e3ef317fe7ca747ffb1ab1162d2f05d455ff1568224a96389eed58a9e864bf35a18f00b046c1a75e6c5bedc5abcb00cb88ef40ac7c7ca7066f";
  "aaca58521c77cfa43bc15a35303ad0816f89fe21a6e82719b34c741f694cb8b9fbd31e38d0451533db861b51aa826475b30274fd7e6e0b143972d7e869b7ac52";
  "5f96a3d4b101ca00682f2fe826daf23ed9d053b9f5a4ef6e93062ff0d261776db35ce0d4b40a30e8962d466fe9250875081978423b9564b4ffb2d7484538dbdc";
  "70832a229cbbcd74805bb25b3425379206e3bd31491f74aa23d96d5fd135f6055e0fcc0956ea4c92cc6435fa55dc267a422282ba5e66eef10a5097486038d1dd";
  "db6a20fc1026761ee5fc832341fa02510d14703a07177c8f1b4430d062b5d66c4f92f95effb330e6d23da07f278f3fdff1349ef7dab13dc65297a6020a8378cd";
  "eed5cdb50cb6e6454b15a0a01a810156040c387f86026cec62aa2f7ca5c81b8e15f05fd8a47e380982eee0c769d681ed75b6f50e997114c80f597a9498e9ab25";
  "5df366d87b80c39145bd74d4e6f5779778d99e1839534ec0a1eb1f527cfc3706a2a708f4e63bf4f40c99e112a245f6b1085bde1c6001f347d1b72718015fc361";
  "fc50ba8aaec712dcbfe180e0b92ac4df5452e7d820a47f58356c40b6ad2f583b61ddd9499c53986b46ae5c053b545107e7bfce58767250e370e998d1442a4b59";
  "79a720f67f34d1d7e7005a5931323f09d9b7e0e1799b9d5162cc482616ff39d280ed53f586e0a2c32b78deb6c887ba1abdab2f356355d809b169c8d12e0d490f";
  "5fc4f6f0f22ebedddd3e47b0055fb394a9d846108673c6db5852f2968825030b3a0fd2f7553c54037c218e13b9ec391c30662aa70d35ed2433a77b68f216c00a";
  "9d9442d83ce4492abc78a46316a25f749d3ca95da8e656f05a468b590ed0e044757f4ce6cc19b2668cc9d52820b39e21f4c20ec2099e0cfe179ec4acae9ee1ae";
  "60439af41b07711d7770f1c96a8927d1efad76c5ff560f7a61bb8e57e87a58ab299e451da67809874b94bfec9159ce73835c79c01c41546b0f7b7b34674ae9bc";
  "729abab3fb55d71bf4da0f4fe5dd31cad0afefaa5bb25129adee2d7c95be482911249ba30df16573ddea8d30e0778bb087961e20557974684665fd5d24365ab8";
  "0b111311010a0b04130a140d1612130e0b0411170a05061901130c03080c051500151b1c021815081f1f0f1307141e021107150b12101a1a1c05030b020b0213";
  "0f0314170b0206021f07081a150b0b110d09061b05091d121c0610000c101b17141d0202050a19151417110c011d181f1d0b1f190308061c1e1c160d02051d01";
  "0314090b100403061b12171c0c13150307081704141901080b1c0a0d0b001c0a0016080e130e1c1e1d02101916071e19191217091d000a161f020e130f140608";
  "1a1d0608140e1a1c061e181a170c180a0112031c160a1f0f050b07171a1f070602020c1c04170f10070f0d0a1f1608010104050009100b1913051e120a0d1f1c";
  "c8b800300010b08088e8604830b0a8d8089080881030e8503860a090f8e8b81038702858b02850c888d090006848a83810d0d080b8e0505890f0082878c09090";
  "b84050c80060d840305800f8409008502030688858b07820a0784820d030a870c8687090f0988850083048c068a878988040f0c87848087808087888287870c0";
  "4038c870f068386810d8d848009828a868d8b06848e0a8a0c0a818c0580078b0d02820a8c0e020b87080a0281030c8e8f080f8e090d800d8c0b8e0c060283028";
  "48d8a078c850b830d08090b0a0f8b8b8d0b810a080b0102820c0b048e0a068f08018f0b88070b8e8e0185878d06000405808c8602058d08068504080005018f0";
  "afec4e9d563385d15432c87039f49e1f374e36d3002e004a2995aa4fe40da3c6c9be713a333ef819edd8aaf7bcb3856af78b6f2f5ad71f4775fd0052672997fe";
  "440efcc836e09559ab0491c2f2707f4019b31f63014629b360240168e152ab75baa92ab0b8328ff7ebce5d9a0664b8d75e1438b19fe2ebef13acddd2cdfeb867";
  "42d105bc749a7f8c6061fa93419c33860095a3b7349c5a89a0be89b278ef5a57654f2cf5cde8389a5f93f18958d9baad028e15be3119535981106a9a25d951a8";
  "2ea7296d1650a25b3754192624bf61bc8ea29b08f38ae62f8e65beb4f462ad18f04fbfb5fce990839fd1dd3a1f98ca0e1e7a263175a6bee1a8810e8d75fcd4c5";
  "0f5080a4f9bf082d665220e7ce661324f7647313fbb9be4ffb23894986717c67f1bc5deeb20515b28a295bf49f35bb839257af07228a73e4441a5ba654b87930";
  "11ca437e3966d74d002269fc9920b7d8528429e6acb750031528561fb6538204fdb7469f7fef55d10e223a7fba7ce2709f9bc9c3e3473fbcea1c6635459595ee";
  "ecc8425445675639ee09a826b74672fad4fc895105264775b75c448f62831514abef457526effc9c702faa792f800cfeaf90db2f1e5eeda01c9d0ee8d7e09cd9";
  "35980fc840d9026ec303aab90b13da843855b6bf3d5e3d35eb51b57bf92bce36fe78581e15c6710a8fad45a0f71ed8a6d46d18e041ef707179095bd6656a8542";
  "a4d6bfc3900e02d14de7fe699637128fc3e75f8d99f8edef3210ff8314448af653c14c3c71a616e196e29931654ecbf2f34db04778be5cd544e97beeedcf1f33";
  "f62bfc5deddaaf90a3ea3b07127d3e2956497dd88c7f36b55a117fbfb13fdf78bd2fac88dd0e6d257a839b0c67e98921322e9404b0a43a6552cce9d89bf4fff8";
  "8a8120e447a97fa1199e3f741f3c573a2f80470a2f6773c3c00a3ce23ae8efe52b78724f10c4f318ff699b867265c8d171ceaa99787bc0edb4745bbfd00c851f";
  "77e0c012ab859bc3cfaff34d63b20f28322010060c682c7c481878d124bdbf949144e7809b43efc06dbe549bd19d7a85ba5c2ddf01c24b159637e37508fa5bea";
  "1859fb23bcbc241ba239cc3a89e2b8b2eb82e37b53362905a3718146308eb167807b972852667358bc91b3182885845d02ae643950cfae71c60f81f7f7050ff1";
  "122c654a0129252cd3734d348e426baeed6b8a8a55bb957ba58dee29bd35de4705ca498e9c1caf058df27f084b777dd91f0e9d11e806b2557613e6ca01103832";
  "44302becfa0e31bbb90e2dd082e607bb6630697b5f725302eb6698b681d3653e476f87967d09d526f62eee7d42cb065073effa2f4064e9773de126cb302b020e";
  "1733902f967b709b19f93bf1b9ede2a9170ea1e7bbe731026e6679fa0ed7ab2813b90e8d36aecaa46fc10185c4cd9ccd4917fec246b4e08b9b2a071802ffa5c8";
  "fa3b066c9edbed82ee9b4010c5ff434a0246381653cf6ee3abf94ea33c078a27eedfe64e277cfba855b67b1b7e5cb320a11c8e56e4a015f0a9119a4528e5ac06";
  "4e93d4ac20c1a8bf3a9efa19de4e96e8bb01addcf0d55ad1efc562f3a5715b613c31d9d531caafa8e8cd559896ccb3a675dc300cd0ba2faae62bb9a8b6fb49b4";
  "d09688cf4ef7b7813d266af535877907a8a58ad6b88d60559653cedf20af7979f9aa466ac02b649ed72089763a0f07c4c7cabf5916a4c0ea4e04f3583c204aa8";
  "f651f34f2582a40b2d87e97dfe7a96ffeb5410e6851f869d01915ebaf99ea42f5a1fc7694aa6b350de3fc64422c6e528ba97c544cdb9c4f5aa259ac884b2169f";
  "347d564ab4e01fcb8774731efb1bfeb80058bd38404268b2c484cb5b7cf64c50abc42f4307273d53a8d964efe1726bae865bc03d51c9b136936e3ece0f358d5a";
  "b6cb5beb27ad735a42c278efe3bf4aadbaa0680565e811c8a34b9d74e6395299fe7f46cf1829120850e69b3643736237bae810ba385cf1908712cb65b4bd435c";
  "bde83d6ead280d9d90f8368313ff5973d9769133e8cef700695ed05d24263348125bfea03da5fc171ce6ca677d87d58a60ad71fd3ad8f19ce20e1ee0ded5e38a";
  "6fa97b60bdf87b8e7ad5c5a073c4f110b6a3df13a9dbe2f99a8d01ee08ad77073cb263a1c3bbe4a497e5bdf0ee0829e4a3b650783b8879748457eba8b4083d1a";
  "17031f0a000813150504101f161b13181d08191e0f120e02031b151f1801171f0f181b15160c0e031f0c0a1d0b1a0f011c061809150b15160e101b040c130206";
  "091d050013090415001a05070c00120f0208071a101c0216071219040a051707041f1e0d1c091d0f090e07031a02101c080f131e17191b190c1117071a001703";
  "1402110e110a171b1f00000e09011017061f0b1e100e0511030c0a0d00010c0817071801140118091601130e0e0614130e0d14180c0203040616011d0c081f15";
  "04070b1108161d0d10061b0b1d0b1e091215000f161c091f180b041d13190310181914120f110f05100c050f081b15190f051a1e13070e1b08021305091e1601";
  "60d000d088085828b0c030c098504848e0209050f0a09868a038d028f018a0083868f0182050e008083008186898488028282808b0388868e058b0a890a0a0e8";
  "d83048c8a8209860908090583038302000283870d87828f808188000c8a0b86810d8e8785048c8e028d0e838a000280098587098c07058c070d8287810182098";
  "3088d060a07818d8d8481830a0d0c8f8d0a0a018f020f82850e888a870089808587858104870588048e0509088c8f0400008381028f0c8b880b03820f8e0a028";
  "007030f0a060c8306068603860d8c830e850980060500068e820d0c0608858886800185808283880f0081010b868e840a05008b040f0f8c030f050c0e09038a0";
  "e7a509f080ff4c31a36865b3f2b5597cc33ac46364a549e85de0bcb81ecf7be1ecbf5821d059fa4227fab8b0d8ccfbece1ada995353b99390c368c80a1899ff5";
  "cde8575c6c5a54f51474d4d4a758f8572deff61d8c50533957b046604852470138df3bec349c8246de315c184dc82fd9a608382194c0cf8d1be46c38c47f31ee";
  "563a8bb56191fdaea141109e809a48e9791c937d7f5f1d8ff112678d9b7e4ed867a089011847ead10beb1cfe224c34f4e1f4cef13764e22246b907cb36be102e";
  "d1935371ee37a247fa41777cc15b0a702b459a701244146298edf5ab695e941e9c96891ddc849e4818a6900ce3f7340d0fbdab1d36370ea35259284a0b1b796a";
  "7f96572f3dce8d51a96328aa81d1337aac7ea90180774d6193f722dda684dbc27ad1423b5c95f6e70fe116a4a6c1f39fd3c7f8c5778421153e128ea5b6b93b7e";
  "dc20c11eead9280f48c42c6edb0cf58f1c6e61e9a60af0d91c0c717710b51fb6b60945725f65bf340015f7f5d26a1e4b369d9dbd33ca98885575222b152c7928";
  "26d5a3a5f23c12a11bf87e62a16341c5e8a7a6b8a59e062d6a8adf6740d862f85cb92e3b40910a79a65639d49066df63b2aa0fc43dcb2f03460ee741f3b73487";
  "c289c81ba9725e16e2c223e19ea1248226a2baf90e9cfd28c5ee9d59b81af8a19f1dbc9d0c908a385eb3aa7084c1c14927a5261d39610bf38a245155218a32cf";
  "b3e03a2acbe96a9f90aaa7a0fe3396bafdbcf28f3c965221390491c6a841a9a4c73055d522169be25a2528534d6e8ccd11e6ef65892cca18ae6b6eb4494064c7";
  "25e481bea7d671f4f85f4ff9b5330cd9cedabe9c486c658d7b426867beedd74cf028b38e678c411c271629e6665859d1326f9e404985971e6602468cf1c7c39a";
  "c8779dc566e098752c627686f39d38072a080377c32fa46f1e9c957a5b1c519a78b79e4d282990ef6282a0f886286a3b10926c0fb36a8649cd145550932eb346";
  "91d55e04f07604f64801e0d9385a14aae12354e20a1c3dfb1eda2d69093a9e1bd575b8fc31658cf78058098e3452c39bad373fc04ae2bf083a4d36a7bd04c5a4";
  "0d5d8b48694a21910426ed8b7d596c5a6941038badb3147e5bb03dcb8e843c9f92e55b91d8d643f3b78a73bd050a85dee4110952c884378592400fcb493abc07";
  "0f79bffcd4f6309f46f06289f3239582908acbadc2628ed1372562a50d1484142f1b7aaf36f03fcab459ffe8efbe3d6fccfbf612d1025b6381ab3f4cf1ab76fc";
  "88c740da87976651bd4d6d82ee5d4c6cded9a4ac2ee103f13702dff4a9f7963b96cf879a297c5b754cb0417f4829ebb82cd4ba8a7e4445da629c6e25d53b285c";
  "15c4000097968ab898026d2a823676ac5ab5fe4342c0e96e294373467d77273aabb8d2971b26721dc4a31d25eb24ff3c047ef596c26461c753a834a51a2d208c";
  "bbaf8370bd19a2f376e5283ba4dd535b036b5fc232774a1d80189a5f5d14479593294a1d8e7d234874b8c9021a0489a2ad216007cb195f9fa09616e3639fcd58";
  "6b703374ec084d60bc6edf0d0b44639fe0c3b30f2cc5333f8abfc0ef326c605ee50b18a36eaedde12f17adc2439586c475c345c034cf4bb27cf25d8807541fa5";
  "489d4d116640b3bbef2f43c606d3692e047e93137f46fbf290e2871721813231cbc203893850295c0d36179c5ae75acb06f2d720c10d4d6680df576ad14871b9";
  "d08a67af8a7a56775bcc7f14bc331b9caaadbf4a3d237802741dcfe48fe8fa9a63bbfa9365b84e1dca7ce4081da6af79525766bcd59c09da7dea9beb1f6c6900";
  "dce2ea2ea81fc5eaf3a1bde3a3b082feb3211db0b39b68a52d9b74daf98bf75e79d847c13b1496c0d3a78c1703ecc0e1be184c3ac7b0282f3533efa4feace9c3";
  "e317a3f1e973a84fef2605d727f1d04bc08a44606b60d7ea6c64958feb23baac1c2860e374d156a9bcc798b641a1f1489a078f0116683e02b0d0b542a01b4aa6";
  "6b85e8fe94646bb700a1d165fe97b20f551fed3acbecb92bf74d0710e713077627be31b7afe93e727166ab22bec4fffd3c83662e7af803b8c26aa6f60db943c7";
  "b578b8afce7148e3256145200b88a991dd3ff5ee5e1c4bfb2c8478a1b53d4548e60474ea0f1f8c29955a573e31a54d95d8dcf5918395831ba05c33c56a059664";
  "0c1608011305190415010e1a071e1806131003190416130803131b1a0600001a140a010e04191615151f10121c031e121b121e1305170c01151306191d161403";
  "121d0d041a0c1406071402120c0219001a08180f0517110c1a1706111e110a180216111004040b0f1010090216000f01091d0303160f0c0d1b1f1e080412141d";
  "12151b180e0207170e0c04161914011e0514190a0708160c000c1d06000f0b030f020c1b0e130601130909151f070f04050a141104071d000a131a040b151a06";
  "1d1e07130509130d1d15131401150001021106181412140a030f1f0018060101191502091610181808120711120a121d151c16141b0b161e01141a0309111d05";
  "20b090907820f070580040502078b088a020f00878f8881068a08850308090b0f8c080a01060785068e8487848d01808b0d0c81808a89878309008b808f018f0";
  "a0a0d01098d0d0d070f860b048c8a8c0482818a8e03818c0c80870e01860c84898d8e0d0b8a82000a0885018c098d898d868b010905028b838481830f0b82898";
  "d058e0d0981078b01098303828787000b0285878d0a8f84080f848c070602830e89838909010b8a87000e00850c050e0f00810e8784840785030503838c07858";
  "581008b8183808705828382828c078b0906058902880f8e83048e05868c8b05088a8e8505808c0788058688030d838301008f890a82008685830e098200008c8";
  "3774976fcebff6d4ab6abbb0cbc7ba971819a6240031dfe3a43e0fa483a99ae6488e37764ed96c78b90fe33a281aeec33edb353f5be61d8cfa53af63a39ad710";
  "dd0229839434bdb8203f0047d7e8970a6d3940ce9169250b178e8b84198ce3046de9909b53acb4c277edde6f4449057070b335cbf856796de6ca887fb123ac2a";
  "d2d4ecf89efafae837697b2fbf31d0676a16c285ceffdaafc066a18bf2cee488904c7a00b38d86699449edca13e14a99263869f71d8ee93b532429cbb92371e7";
  "4409e1a7146e5ba480553baff748a2202c8516f69d94f75b5985d5caad99100fe19def84601486837ac9d6f8c030d5927be303ee0e9f80d25d09043ae7534f2c";
  "0574d363a4a21b527dbe14f463f06e713a949baff6500d989818f7f72f8d81e18eded115b282d15bc190ed0acef4f5517a1b83ee350e8d779470b706248541aa";
  "82a1b245d87b81179a23d36e8e8ff841c23e7a054dc6dc06eeb969039dd43550dff9097830d57d647e0b3554ed374ad47c2851115e01775dc648f1355a48d85f";
  "b9c9e1cf7c7160691fe72d59e66eecd1d87a0d5333eb44842cb4eb47ee2e57fa45d82d36cae49d8f4987352131fce9d195354f01c1b88fb69d3a3e490370f959";
  "b0d60d6bb395f49a491ece846980fca0e91bf8cbb09a9899afc25aab770e8e42f56920d8b1d084df581ce9644ba1ba55911071ad2eec53653bbb5d26d446e19d";
  "042cf5d2b1244e05d6b88528cd213ad32ac653eba2ca63cc161f6701c5a55d196e5b9f4cda68b2352b4a61d356447b2e7e3a5e87ff0ae2f8c602e10e8edb40f8";
  "3686259d0f693570f6b1ffb75d7a1332609529a3d013e11e26304662410f8ffac756647965e960e39d79913416572e11bee11a371d2eee85008316a720fc81ff";
  "fd0a6f27880efaaad9de2e7c452547361bddc3d65ffb1fcd8c5013cae3917eda835ada61acf4e9c24ee68b68f15ea3f59ab0006799f4083db9c6d5a2c06a9499";
  "75b6fac5315bdbaf3bb88ed729507c150d4974eaf5301614f977bd47982c63fd9f3e2b9432b9a4a5db1d09b21c47f29b635fad7a34dcef5eccdcb9f43a38f839";
  "225b993d056383603efb3e108f14434eb2e0f8a1e231228759da55bd12ef7be9969e48b38c0b04de3964f385dca281086af0d3fd2df46cc50b8c3e5918c1e574";
  "1e3ad1d474ac0c0a948e44b1cde8c86c3981ddd29b34b1b596af7727384043f202b3f384efded55951132fb9f16d1e44ccd0a724f3b783ae33a1665bdf709fa9";
  "7f7fd642f6418009ae9e19c81402788233705d259f40e50f713e0f2bd0d75fa8a3be5f82057b725da722acf0bab813582e0273c588811a8f771596accb0fd84c";
  "9166fb1d72a057dc5741f958312e4e309a7de2dcea5fa74a67915d0747577f20a34d8cf8307a7e7a99182b4ad762d612a85897dc929e564302208c670d935238";
  "d9b7f07b6e4077bd5d825dfaa5bd1843366de17970672f116a026b678c1886b7588fd5e5d7d2e4c09e299ecf28e09d5d4fcc1384a478d2031b78e8a58d66af39";
  "38b356b45f97be33b4617c0af8b6dc901f212920b9d69203f7b36e7224dd41d3e44cab62cea4aa4d4c5a51b312e397936cb9c7fde7a84f9bae95dc383b446872";
  "f414f936fdb59e75124aac38a3217bdb5305ad49bc1de38dc1140ac9f3831b859e8c478b0284672e5ce54bb0d25c982617a870a731451c3a087fb707edd9669a";
  "b6f128d0d8e5731416b501e9e9d2a28244fad5c12a9c6ae6d38c995ab6ef9fa52e3b7bdd896f563e4f186a20b7247a315d7028b08460d3822f597746f66d4d77";
  "51b91ebe218e57879b5341d24d6427a48535dcb60d7d6ba2fff93da0f03e462540e8b3de2ddf8e11c555c2a0c9c1a4f98c8877b8f36e3142ebfc60113261b6ae";
  "b67cf7ee34e811df026daa8b75cbc8bc837cffa19bf0764d75c2c94acc32be5902b3f225cd6c4b175642ccc998c248745391a5f90e31bf54d59c740b9c71767a";
  "460c82213266196b47457a53c6c5c81abdc640e8e9c7cbc187a2b2b265a9efd481da896ec46012ade059c90dae6230429e47f4abe1de94900167d0d6a76c4339";
  "503a34167deaac7892b54116d0d2a3e4be7c7a9d3e3939575dea74cb0a50facadad5cc7d6d13e54bd12c0d19cec2e56612c543c4d1d5128045b8580960748514";
  "081a0a0405151c1608071f0e161e0615080c091e030f0113150c1b1d0f081918121a1c140c1014131704130905090a18050e0f14001e1a0a120d0b001e181a12";
  "041b0b1908100409100d041d1519050d0b1d0617110a0915001a161918050d140d020e170b0a1116021d130c17151b14120208050d0b140f030e1307060f081a";
  "0f1505061615070a16160a0d190918190c031b161d09170f151f1312021309060c041a1f0e190f1f14181617050b1f1207121d090c020d080612110112000917";
  "071c001819120f0a0a140e1f050407160d1a1b1301000f131c1f02081500011a1b14020e1f0109180d00011e14120e1e1f05190312011c0409191a0717171511";
  "e008e8f008484858b8e8b84838e8f8506800b00808b0a0108030900858c8d0301818380020304860a8a068086828d07828b0f0c0f8f8b07810f090c008705018";
  "a0d83830e06800a0c0506098b060e868b8880828789800a870f0e8e86090707058b87060503820d80000a0b018a030d0d008a8b870f0b8701898705098508898";
  "d08818e82870d8d830b83888704040d8b0f0c098d8b000001090205810e038b8c8c8c018e8c8d078a818480890f888b8308050c8b8a0e8f880a80078c0087830";
  "201080985848a0d0485818b080b0b0c8d058b010a0f0a0085808889078d0b0c09038d088e0d86818f8a8b868906068f800603000b018200830304060c8301848";
  "6b06ad2b7154deb922ccc77c10e3d30ba8cb41db0addf258d9bce4b413211031c168241eedf75ec353506066da81a61a1ebf43fdd75e28685d48428fd281fa0a";
  "a536d4e4e04135b0f561d6e1df5bc8ce166a1b16524c6d9ca22555b06a99a22d80df6853799abb7ff2a5be833133e18cc780ef4b21d3975b730d08709b3b5428";
  "914bd42ff7abcc77fa0df2c3b9c39d64b37b491b25939e988e845b1e52c50bfe0ddd079998d38332987614bfbb33bfae615f4e5928a2f298669e76d09a8329ef";
  "cea79d4c74392d606fd1d03712aa0bd240cd9e1c225b3bc1f3410905127fd75124d88665fc10721a4f48076f2dc39a08fd1f9ffae0010f42bb258c9d7c2ef32d";
  "4458b28a192f8e24577555d7c03e73c5cc47e0f4425d440c14b4f65c1297334391f32468d2dcb95d273612502da9ebad5c80e5d41b4234595043f385143a13c6";
  "dbfdd4a74bd681c733048ed6a5651d305f30a43c0f5e7937c1900512c48e5032ed7613f1c3a04e237d7d4daa3b682dc117335853780ff10615da84572427bb8b";
  "eaeff9c4f9cbb9d0e3f926f28da9a4e2838fcbddbd199bc869d981912c076aee8ccd3b2170d1e13abb8b02e7a726cb8bd37065bc7535edf1582de64078af5b8e";
  "ccf7e781279f7b1a0baef82407a2a6913b59d699eda61a7babee0a84216a97b89ca537ccfb58fb4bfc425bea5ad8e6b999b88b0545006cd66bc9e8993c19d483";
  "e1594f7bae54dac48b449532532ec9c5105b3ee823ae0ac69a9108519019d8e69f1614b69f977eec82a801cf4ca677482cfca40116aad3ad809c0d0ec14389aa";
  "1e3f79a001500e567148fc4fc4ac49106809f1934231047fac557a668a924176979003eb6644b6e8fae51e2aabcbcc8c1a17d7da2cdf051a64304cd22870f8fc";
  "d400e443f3d35ab0f00be06142582c7e9311c601396e6fbe7f02bd156ee57b622f1ef81e6bdf4984a0a37d0090827d939171256ae36569454fb7e100328abaa5";
  "8ea03ade0fe319b71dea6db8fb105cb1e2839e410b8b104efd56dba0ec437f246d009d7e277ed8e80c8362c1f5e09c94634d4b7463fab0c16614b1eb1e8f4062";
  "657780f5d8ff45ba3247f85c1d066df0d823593715c3d48c66fde8a1dbde9c1a196bc3b81e7c7910fe96222fbf0bab5fe9e98e272d4f0a013295d5b2679c33d4";
  "1f87438838c919475196567edd3944a37dcbf8547656b74158aff1ee10592ee739f64c06e5c6f2352586c7ddd6ba4d96442d4b8b88007ad883e73862726afd8a";
  "016964b8d53994ad0ca9c33d70a41513c48361b26d4f80a6e3bd291858901a4db7a614364b31e4e09e6f1a6350a446361288b9aee4d6c60a18667d5734f37be0";
  "3367b8d5715ba34e1a75836547a2b2b54be933afc2f587eb65be8386c9172c7466c805a879f235bd3531367b1f2a84c8edde52e097083bb5c06b16e6f1f570bf";
  "36ba60d8ebe8cecabec68235025894c3a1fbde5422b76bfb80a77ecf6d0b20121fb7565406f1ac5180aad1d22a6c69b41a947da09e28ee4b7f5f30d1e7247f7d";
  "ae1ca04d9e7e11d47c12cb66c584a701825c4bdaa10599d6f70ffbf262838d68bc8719d218075c5dd23b4ac2d85c935afb0877cd1511ee8fa64dce4b5205295b";
  "35deb56af12dc3b8b6d7a2b7f087108c54a0d253b925d05b92435cb9b6ccaa9bd8f70e9424d9cc7e54db7fb8cee281dacc54492e0baefd44e2325c24f26b102e";
  "ee7d77c499fcc14c9c26726588ffdeb67824d59bc63845a60bcd1f24f3ce78087b2f263071bd3d88037e60ee1d456f7cd2bc91a238a41a3c2d7535b617b084dc";
  "cffc44635ee12cc181960587d1585f6c0400155a7feb647f5bb0456e076e49d8a45b90f7cdf322711796715d2bba231e819ce96c5206ac3f5f5cb58d4a019a00";
  "ac7e5c2f62740cc4a22ef7b67a73fe11c7191470dfa426d6b2e0d99c5a8725ef04ba5530be5763de0863c127e0feb670196069d1d9bf27f44a35ce85a05ccd8c";
  "42b2f77814d43d343fca9e31eae409141da204999f223f6f4b2e43d461a040e2e3e83c598e9a8955f295b7d848a33551b52b7b5961e6416aebd08c00c3a9672e";
  "43c5ee7d66428c934a41d546a22c91cfeb56ffac0c18a01d4c74c7781f3d1c0bbc02925cb5ce91b4ba7f8dadee243d37ae25a72a8b7119ca6cf229cf96fac406";
  "1d160508020d0c17130c010214121c1d0e141f080f070419170913100d0b030b1b100611071015061502130909061f0e1e0507041713011a030a0a101b01191c";
  "141711011413081d041f101904040a051409181816020f00161a171106060c050b16151112071f111500141301191b1a0e1b160e0d1516011016031f0e05080f";
  "07141d0a0b0e0c0d011017130a001f1703120b130f091d0c11120f1e0c0600031a12190114051c1e1c0b1805050c101b091c1402020b1e1a06061e19050a0e0d";
  "0f000a190d16181a1c1911151008191b1c070a0803081815170c0204110d0a03001b02021404101d1604160a1817021808180b1c06061117030f160e1f1e161e";
  "b860a8d098f800d080d840b8c82898181028886860f0c0b8486098b098e03898e060c800f88890c890f8684850304030a83828489028b808a8c810d028a0b068";
  "58a838f050101088d068903828b8a8307008880818e0205050d080a8f8f8a088a8401868c8682070b0704000d038e880f0e0c8884890b0609870b00088d840f8";
  "50a81040f8f078b060184068f82878500830c0807860a8d088a030f0180888f02898784870e01848f09880188058989028f010687860d090b878900040701058";
  "e848508060c82030085018d800a858a000a04890b010c8602830c850a0b0c81860f8b8b8d8e0a0c86830e858780018604800b87820389818c8d02010b0d02800";
  "acfa99072881f6ee277e62a057731933a75a321d760646fbdd8f9df14ff07b3ca2c8db54801e3dcff9e622a863d899cbe6c7dd8bf239fd7474174674882f02e8";
  "0b18f06c64f7065e5ae006f65ac32814502f51d069fbaa8266bb26493c10f972cbb1f1ab458aea3a8adc2a60abf862aed92497cd59d29d8a2a5d22cf766447fd";
  "d9222594f852c8af4fe3f145c8ee8d843c593a183d47c6d83d0a321558db9b61deedf8a0075d139d8e9c6875568734866aa55a016b6f1d029a46c1ab862cd11b";
  "c87ae6f9fdef29d9a9098e9c1c4f8045e5283035b7bc9ce79398649f28161fa97054454c0b95492990f9ceb8112759cb8bdc9ddee9c9114e94ba8e96eb7e1796";
  "0e80b62bec219436444220e56c2d81daa2efbfcbdfc1890ec439bb848461fb0f510c57337eba2c6aa47b93b3c4d008402a07a8da4e7e31ddf6edfe000776ae49";
  "023bc8f76358bdfb6fa7b8f2512f7afefb20e140b707b392a878c6a9366ea06c65dba6cbf506df18ab98c8657318a62b4abb7d55b39cf2a223e9ffadc49529a9";
  "6b402138872a92e89c9c65a251aa1761020811220baca156505b3ea9efb17525b2203ccb390887ea4d8dfb765d8d265ebf7d35a51edd5953e740bdce19eac4c0";
  "d8df0d408947523761bf7bac916d14e383f1ebaa810c48d40381dc63da21c8234896b1095de3c840ad1079d0c41a05c723c15170561163231777506a66cd8186";
  "632e95bcd88f863d4d66cb468887eeed70e96f14cd2f035b04cc7beec82d465da800f9d908ebf4a3818b4dac6c65ecdac2f370429058f1866fd8ca351d2d7eff";
  "fd5536d3a7c8f52256fb9ed0a924052d0b734529133cd44f448008b40a6e0e9405f353bf8af856d0312adad2af5a9128132190f612fd84009217e814ce5cd477";
  "ccef3a6a246d10ec715e54ce5b7f38a5102c276c4817817a8fc42d1b7458f39656ba7fa3d4c1650e9826bb3cf4029ab64ada14d74b9bddb9d240a31b4d2f0294";
  "ce6fdb863aa0e00fabfa796a926bd30bfebc76572a36cd8ceccf4a58ef6b64637228e5292ef83615bc50c28cf37d92ff920f1f190b2cc93dc3d5b323e94ce2d4";
  "8fce7c7c4f8734b62c9f1487191f9f165afc3cb579ac6f10ba9fdb6bbb7a9417d843ed512116084de92d41ca8aab2524e1f3fdcc82c24d891fd4d46b5d333735";
  "223b0889c12a937936161f600ff9ae1581e4165047731a37879e222aa3d38cbad9959be8ec5baae688d9c121a2a63a46dde0b27440d086f8cb6c01e1c84c54ab";
  "88cdd391c90ebc8f7bd101ece75f9ddece31cf34ae511d6efccb1e106b6dd7d02e1edd8a27eea5264e4968ffe807ad12f8c1d2157d696baed1034ed30ebe4289";
  "3692f7a9f933f71645fa8f884e6602144ffec1a3cedb6e5e01fdd1a9d08b3248c9ad80f55168fda0df996a6ced617920ea4d80a74f61a7efef7fa058de52a89d";
  "90e93f54d267f45926f06f64ffdde10138bb74e9b6cee3def373c03bb86499e6c1ba5a1ce9c50f46f0d36390deeb6658a910370ed8bdd8ce35e9421a49de4f20";
  "c28b01e75bf85f3a7da50bf6d87ba7592d71e45d56098f37a31475a0aa262b3ba7663fa7256a154f3927137076b822d525a7cab5158604391659b1c3ef33a3d3";
  "53e546e89bed3609a24bec00ee5139a5cb19d4dcb0dce56989c0acb031a5ecadae40ed7f9e559ebb7dc6d90c50f54452ef47c3658d47a457a4f61e85ca60545f";
  "ce242da86a4f17a048453b35fbd1f546624112180a05f36a65521778117486a26dd5dff76b16a22d5a67b085a37792e4c911f8ff3455381cf39768dddf66689e";
  "851981e0dcda6411a4d102a600952b77bb93677c5a631079991e13553a58d0e6e47ee18ee0d7a253fa38b100b27995cbf6be6b02ee053404b27752a6995aff65";
  "0885ade2b3d12c32df40100f96450f47fa3dffa563de7f5f09200519519d877a052e18bc093824a65a875cabf5a796d6d0a3329c56e49d43b08ea7b0f482d405";
  "22adcde83b6ac72e467ab77feb9d359d8e19231e95f126df985b8068c9dfd5bad1d58352111dd40b0e64a0db929e6d40eed3e3ae8a0acae0b717412d2ccf34f0";
  "a40064322c3519cbc37914886ab6fd6e068e5e1573e8a21dbe7adc61624982214cc26c7eb41f755fee3b7319a916a68221f8eb87c1a553ff2c9a9d0689b4f9a2";
  "151611120f1316081e190202171b1207090b1e1b1610120e01161e1706161e011200041216140a0d091e171d13080010050106071e08181302151503170c1210";
  "03000e1a1f191d1a0e071e110b160d1f10181b010a16191610051f021f0c191216130a170f1e0718121b080a01180109121d0506031e18080914181603090711";
  "05111f09101400171a0203140c1c090d041e03030c130d0a1d060f1f0b0301161f141e080b040a18160b1718101806060a02090a0c1d0c17051a011d1109021d";
  "001817151618011f1a011f05171e1d101a130d031715050b020a100f1009121e0503040f0b120d14070b1818070c151f111c111a16011f03151a08161b19121f";
  "309028a0c890d0b00898a8d050c810e0f8a8105830f8d038602020085870d000604848d8a8d8d09020d8b0a08060c070700860c828e8a068d0e87818d88068d0";
  "28609880309060f838f0501090a8e8288800a8e0000868f868e070d030e848304888e0e8c0681820b04840800050d8e0a08088d8e890c0d0c8a0a0f840487840";
  "48f85858a8a8e00078f8f068489880d85098b8d8e078780810f050d030f0f8c8308850b008a878a8e8f0f8a06010f0c8788018d81078b088e078c01068307810";
  "f810f85888e06828c0d810e0d01048b830b8b0c8d04858003038c0b870d040d0d060a0c07830c06848e0d8b000382010d0b030c050f0b8508880a818b890f018";
  "3082a09d9b6f78ee8af971058a2027ea3c56d78ebcdacc164efabaa62b987327953ed23723ee71339fc0c2c8ffb31bac743cf748359cc2777955ccb98252c71a";
  "76293aedd56261f3a0d5bf53d73cb709f1e096f5e8598e7a195e72d9020352e45f0c908e6f6bfc6082c25eb02603e741d34d10a4921e6c74b83f3021fb4180ff";
  "d1a3b823d65927115a5f1775b39bf73b66aa2ba2f4db4f5e4d55ffa2860c2880f9cd0e4ba64d686db141a881aa9059626d036a6dd892e3195a49a09440ea1c25";
  "d2b7277db64e67834f483c5d7d572432eec85c9ef61ba56149cf6cc5b5c43298058c6a9af025c6ee393104aef65190693d17230a886cef903b46ea43ba8d5867";
  "e14b331bbcc1bb5eecca786cd228e26056338250f34cb926f1d5bc079884920a8aa8981047ba17d7e86da6dc51c158a5caf09bba56bbf318f4280b9480f0d379";
  "13a6c1e21073859d633794907837255fb1198474559455c5b9c9b1921a98176d5a0d6ea0604b7cd65afd5cb797add56fdded714aca24d5f33940f58c72f93a86";
  "7ac4c329f3e2588ce809983f46036e5a1342c0c7048e5efbe9f85555f09ebadd3358c7dd82bbefcd61dc809479152cc7ed492eda0624c6167be2a20c8f4a4b16";
  "c96085b6701577a2e95d0b04e6ef37b2479e4a21d775987a8ab214f8991b7f1b68bb1dbf096d092d3c53e5eab15f8efe5edac5db686ce58ec495487f51e9ecfa";
  "556b69a3b253fac3929dce1a3dd12a6a8016eb9322568b08615fe0e564a06dd3947920b97bce30cac29ee6ddd1e8c013f93fd3dea97565931e95be98523a41bd";
  "96eadb1a41784f71afa4a8a328f663562d35b640089f55257e4877b7122e9c44950e10af92e658077ebe9e361ee8c91956382ad5a8d9d39220015afe3654ed34";
  "12f247f1582e3ded58e676ac384fb1d3dcdeb083f2b2f202321b34629b7a7f8ac3b6b2be6949495d4d36807ef5f8fcf38f045826c49e332c16931e6637e0142b";
  "6748d85876e98ceb83733692da3a25a628d998b1d9254a537a65865069bf65ca0180cc3e4d64d292c4d3265207bbe3193c9f721452b0a00adbe6eabf51464d45";
  "c72f0c1aa984fb30104d5a31a921ac70b8dd1d979b8c95e67ecae91c9208d2dc0555c0074686bc57f597e808f925d828d62b5777794d4c0e45bc1809b9bfcd98";
  "9301838335aaa0b423704acecc597a13eb000ffd37ca3aa6888dd9b998cdb2b5d09b1f847eb36d0c5c4735c06be4abb5bc0ddb06ba08a994669c4a5bed86c99d";
  "149db5d8e9c4053d712ae9753109bd4f3384fb728a18368665a8cb5fb4011b46ccfc48ea43e9ec8de57f1ba338b44bc1b3fb6828e9142a10b0e344db8a7df253";
  "61907e4d61c5e9c870310c8f8983bcfa97c42f59e2e74814a1afe33b805d547bc778186d2d2a63907d78d4e6fdbbc94e43471d196a688575f2b15ebb4b174b92";
  "dd4007b397baed704d566a76fd6cc2bb3ab787c421d5f9d54a9ceecace44a51db1a29d6b28e571539384701411e23e0c3396745c242462553ad284190fd2e8ae";
  "87abaa6def00ec0baf6e9db20dd1cfb9bd0b65d9fe592a55c16fa65cd57d572fa30620cdcfbc1eb0acac20cceb65538116924f3b6970a3b4820e0504a30b8760";
  "5488f9315c4c1b3b5a8e9f954e426640eb799dcffc78cf6c8ad85d08a709062b5929aa3d6b3c4481e521602a329a2cacae48f36624f9809ff83a2bbf287e9b86";
  "b71de7425a0999482ebe5e456d645c782f24166121ca42dba12234a27e42e8526357eca414dc53ec899dfb4a0a7395046363ad5d609eee342537ade358f39c8b";
  "6d7e89bbfb1e4a8d9b6031e2f75b21f44e3ced5e0ca8a99410b2486e71a162796dd259a13f841b27f2ac846d356e3315216c4dfef33d30607c86c294ceb4917b";
  "b49c2ca6d4bd853be6cc31211d4c885713df9c497517a3de2c8d07753486df29c8d08d1585fe4f7ef97e052dc4745a2e2b171a4c9406601f55f23922833c8979";
  "b3c8e754adc5b04ef357e66ca80279b7ff21fc39420d2f5d698c39b0992ed0af811e58adafa1724b6735f64d081554ad9c5dcac2c6cb45da15b63daf7415e6cb";
  "9419ea86b5e5d65c0accc729fad0c9bb01dcc901e142a5a377198e59dd433b031ab61de2901ad58f5dbe61502dd9bcb35e35940b797d5d571f2c529aba31ac7e";
  "0113130e1e16040c120802050b10150109190b0e1204161c12000a071a02151a0f031112070e0f17030c191e190b181e19091b190d1f070b1610140e10061503";
  "1a00021d1e1b181a0211120c1c001b06170003010211121618140b1702160305150b1c0113110f01010a09061a13190b1a081d1a1007131b12031b1d01040619";
  "0d1e1c160c181f18070c1d060802090b13191111081c03170005190709060e09120c110a05180d1510121008010715020d001b071f05110c060f11020b151401";
  "190903161a081f171d1b1b0419110d000717131a1d1b131a0c0a10150009000004160c0a020a011915190613171c0e120515171300141015001c1919121b1415";
  "d020b8f088d00810902010a8d8a0b08890906080508040d06010182848701018e8f800f8b078e0402838e0e0b0e018d8c8005868a0b0a8c850b84848c078a810";
  "b808b8b0c028f05890a0e868302868d008583890a08858e0e0306030381020a83820c0a0e8b09068185080a8a04058689860803828482070307858d850601800";
  "20a078e858c818383098e060e02090a86808b848504040d0480060405018c088584088f8b078a820f0309890080060d0f06080d8f028c8e0b0a0f8f83078d898";
  "d8a0a068709098a878100890881058c8e870a8c0607880d8f85890708830b070908898503008c080a8d060f0f00898e0b858c8987838189068f8b81060100870";
  "ca3032014136411b177bbff1fa8341b1703898ccf61d889926f6e372b517725c2ee4639e737fc9cb48c96181b6d1d1afc409f084a74dc721c8108068c815c5af";
  "0a16753437618f12b73dc12b92ef697c44f90465bd3bc704a230344b5e6aa16f364e2ab8e078c377ed8b46a29dbca9e375df7a07f3a2862eb71f3e95ca17a61b";
  "960b9100bdedb7cf34d5735dbd217672c6f49d06a0f2408ce89580a7943d926c372e7ec79cbfb0a928ceaf3fd8e81fc3b8aeff0fc92d9896d304e050d8b1924e";
  "f95c1d6831a89a32b49bbc957930223eb94fdc3256a9d6fc370b187eed8261ebe26a21a6578f7336fc62e0234b43a2851c1e4ee6e272833ef4dd0113f952ffa9";
  "9a794c0b600bcf1f098078646f29ae85cd78f2c1008eb2b0edd7a66080ea271037a43bafe19585ddf7faac00c45eca0cddfdf5e34e3a3b93949284b44ca5bfbc";
  "3589dadb5e3166c0ffaaf2f13f9fceedad185f82746ce37098e0eba009a0d78119aef8161893195b0828789d531c37ee7d8b610d12f7de0d23912114d55bc7fc";
  "7c6ebbc339f2c291c31dfa28259dc8a1f2743b6efbf91f9499a0190e7cccd73c23795ed91d6f35001d1a2f38fa7be136162c30972800010a05a82743d834e9c8";
  "86c5857942f9fe122acbb160bce542f0260cfd2ade3af3603f97d35a42d1df05b707f02b14b52dd3b650442b49c2fb233a0d5d988a046bdf4b3da1bb2211bf0a";
  "ab6b9764ac695a9a50814953485ab98dcf23c2f12484e7294304dfb115146021487d2d9b26f225a4845120620f3ce6683401722bdc58cc3abc07edda544c4eec";
  "fc4582770c413227fd4590ea32e6385616f31f0956649ab82b71f2b8800d5b1486351ad5710512bd8b7e9b5efcf7ac04f7b4afaddbdc6f9a528e8aa567a1e87f";
  "78ee58ef7916d57772558dcd5d2666862090368ebb956992defb60b7802b2f4f94d1f23656f97318af6a7a35322c1f3e7dbedc8296b078fd57af0866243039f1";
  "87ee502efb0b7f7835e87090824a50ad467e316d5d6fd4696db566a6a2e908f7b9b30ca7d67543289742a59c1a3845e3048b1c5f705c52e0da60973bd5fdf2a4";
  "1a9bf30d5d68d3f005c460ecb3c9c7de2e31862768017b23fea9f59b29777e6b2bd2a35576e62b2926898f861312480f8c6f8b996061d5cb6271958cbe358db2";
  "a6f434954307ca70c78ae78f640d5256af00d853a557d11c255911f4b01f3541687f9d22b23c8209bb110e9f893e26887bbebab5175c8b14e24dc36eb9743e7d";
  "9a0498c7735e0bc4202716030068f2e6fa8770160d6e873457b93530b882b131775d98cf2ef3be59a14d4bac6955ee69b7104a251093688c084cf19f72bffb1f";
  "686c7d640c95fa960b5f234a469f70e6d814dc4289be305339615f199e3adcb5908d32e631b1d94b393ff160a1c5dcee4248848d1481e2ab954b44e434a1419a";
  "6893fffc8570be6c86aa0f8f153ff3d1c130745c6656aaf4f314628c3cb4872b110f895460556ec10adaf98a176cc0e73c15e1ac7536502195c9ab7db35283fb";
  "7dd5383deb032a02f0658403622849cf7c7dfa51d797534f1d28345f807af5772e1b4f35e87b718f5dee0c1a7f5e5e61f91bf1546150400ba87c17dc7de584ec";
  "779a91c8410d2d7e89ae466eca62ceced61553916434b291e417509bfa4c55456b1de48eadb86a6195200444b731e63ef0e95093a66249e6437b4d4ae472513a";
  "b93e6b2d3839034d9a253e9f6977dc82b262e34ef5868e59dbe1e5d9f8a673ed0b67038d8e867fc4dab45556c513f1956d28d18feb36c8616d6dcbfe979b7453";
  "ade082056665aaa2248efdcee0fa9d4e36d8b1ef84f4b196b0a25a3488d5855c278f4d9e9a87acfcfd07846d38525c42a04c96f8f467fd83dd5c431bf4fad6ea";
  "a9640b34fbc8aa44e1d3f1e1cf9a1ce960b8c1f98a7cf95060381e9129c8c90a52995d328d140c7e33d7eae281be343d0a8dfb92b1d42de4d099acb71fc20d0d";
  "930c96dd8359cc79d4101ee21ade885bfc67254157f8dfc7b91b7cefb4274a9dae7a5a2bc46c858a7829da441f545fdbfe29dfe6bfb4df3bf0b46c09cd483796";
  "4b4fa189730e76c6bfe75588cab891598f3d1a2e270278d9a78fe123c48eac7f0dd1cec7b6c1a7aece510649ce178acbfb40ac8a80054f5f491a09543f62500f";
  "091c0f0e1d0e0e0c07191e0a1a1200131104151c03190e0512180005050d1f011b0b0a1f1d0f0e070003121905031f151b00021d101b00060b140a1f071a1200";
  "1e1b0e080901160902190b011f110c1c0a1f0f150501091a0a111e0e16060c0d10191305121f161816181c1319071906130c1818111a0610071c0a1b1b110109";
  "061c0807190a1f1f0c0f0a08001c161c000c030b021c040408181d16181b16071a01191b0516140a1a11160a1305070203011d1a0313051c031609160f1b1f07";
  "1f16191d1f1f19181300160f181e1d03181c0602081313131c0301171f0d02080d091b0c081c1006131e14171f17150606170e060100171d18091816141e1706";
  "98106850a0a870e040f8a868103048f020285048989040b8381060b038d0c0d05810a870b818d860e8785838e08068e8e81808883870c0001810984818a84818";
  "c098f830f8c8e830d8603800100028e0a8289040f8d0f010b0d080e81800d080f8c08050783830904000f8901038d07030486050484090d860f0f0d040186820";
  "6868a010e0a83868b8e87030d888c050106080901890b888e060e8285068d04840f05040e8e0780098d090a82000b06868f890a80038d028884068f838981020";
  "6090a840d830f07098e820c0a03058f8600088f0409858c818902810d0d020a0b000f8a0a89000380878602080c020a890c83098b83848c0b81810683878e020";
  "834d53197bb53ee77a68534b78f93c9cc14f514b2fcd63769245af7fce3b74fb8c707bcf9f4d3b414f7c2f09fd54528bdcaaa3da9d48713f585fe8b8be23d863";
  "1d799781e4991eab70446754586c479185c2d6113e51282c0974aea8300a23212008da8a6fb371b0488b3e34111b41033e4d71b0695d5e22084ef04da2fda8b6";
  "286a9bf0f86e3509eb8222c57b68bbdc69e863bea92fcfb67331b33de1116d7335687da7fc9b830f014918e0d7b5411278807ba15de51ec80003b1aaa4945e5a";
  "2d112d13f9e3c2ea01339748edaf7170f2453014f4155511fedeab1fc0d17b9fb2f0e7fa1ca5558dcef6d23f78f01224098ccaa9a2a394441f3612b2c6812b19";
  "8cdfef4324cf1edaa3804583741ff77cbc3f9f849b0027a61cd2fb144227fddc58e56d099cc5c5b2aa76fbaea31cc8c0867b6448e1f92e6ce4885f7d2a4bdfd3";
  "dfba24106940d846f267a1757c9ac2779d893bd52497aea3e2f745bc746ca3dee30f48936267e7c76fff77429bb4c3bf33a2f5ba441dde9f65315545404653bc";
  "bab75ea25006abcfa457141ca32f860eaa4f58679febd229435a2eeebbaa67871df6a918096d3927eea4ea639e39961df599c5d9ca01ac66220353900c8fd287";
  "f7d4e29737f4c3c4ef3437566150d4ba8c11b07c290d5332ac0040c433c3d9d5c9d3ba61865a16a7bc71d21b0812800085607eee3ffd790ad42cb5e0dda16054";
  "b86f2546e1d2855de6c7bb051a534b519fd811987bff9a5e017901019bdaa97ff7a2fecad3c4cd5d741c2d2e1ad7de063c989fd10b08c5e940a839f555f902d2";
  "1186e68e55e12f8146371fd4aa9276fd49b7b3bf886abf8a5218fb48004015d0f2fa8d77e4af7ef1382b6d4364fc0c77dadee8ca4131ed5fd768c3e921ddf835";
  "5bf236174da83cc860d0cfa5289991a60ee2a32e242958c931387f1a316f3262474e5e2a173ccbdf6c6432d06d92de3eb9ef057d0abd04f449e3c3f482070097";
  "5354ace70f2854f2bb69d73a65b6f4a7133f197c9dc68a0c85e7cd78adc4ede918ccc2ef7858460ae05945f39ca579ae01fdcb9f7e37487d8cb5d2376a770c80";
  "1a3863c3079961bb49b8be382eb22a104a0edd6a7dd86bff00c336b5c513cd15f6ffd75cf6f86ffd4745fe3acc4f4201239e636b9b876b1c2cdc568c6970664d";
  "b865b357535085ac00613da06e32746d9c110f2d178ad66fb49a4d86d2e2621188aab38b26130cd773e8d35f8c5e3e3a4b75bfcaa3c6af9b78e42f24a5c5d733";
  "6fdf5ee52c8c76a400a211350b9b4431686aeee4ad6182c2e82f6d613edd9c15e8376082495972b4d8844ac88d3baed2e08add396ec1d4b2e32a181c188b3340";
  "81ca7c9eb557b42243cdd21cc3c345b882caa5d618ae7589774cdd8b788781bd3e27afa7ef5fd15694367705bdaafffc252b5a0d88851f4f824bcafdc3befad7";
  "f8ba01edbe36d59c2a6707b978a1ef5ce9c89459adf7509d051325b162adeb63dbb1b4490e20a28dabb70f31a49eda3d78f68f414a56173bff8c8096b09b3256";
  "37bfd24d50b5dbb5635c8f1664473f54398011063f2114844b69c3e4dd9bc024f1d3d117a82b157633a350f23e4bcc88daab2db51a19cfdb3b0dade08fce6997";
  "f6235e6235bffce92a7aec223d51eccc007ea3b5d3f17d45b4f64c0430eacd94ddd14164abe8f6d65c0dc15fb98f149e2e8f6e9cd63484efdfce6cf97d52ec36";
  "f6a9aa80c810bb983640a1fff6d11fb7c3602d47b07ab1cffc06bee021b70a666a84af4558f8295c03789da2ba6a7ca08055045166287122db8d30f2a58f0ac8";
  "86151f955cc6a6d11dfccc08883b31aa492ef47901282cba40f39c7bb3b253d9f63fbf94700cab747bf710318d3dd236f11f423913d281168a8b31b62af6777d";
  "78d7f99e3630155615febc91787f19a7ff9dd9c01bb6fdcdec8648d21103258220fc93508782c2ccbb3557d2f4372fc8bffb4639a2ad3444b4c6ef9378aadacd";
  "4a4b07c888f620b244c76880de85dcdf87385ecb4ab3c8a46d4649fcec9ce6e4dd74618e3dae1b6db3bec497550ebb4618d421700807c8dff48f5fa937bfd124";
  "b86d31b4b9600f7c596df4b6e0115d25f34d204eb4ac1729cebadc8dd66221491f0b49dcca6a32048922aee3ed8cc19ac0ce26d92bc4d8652d35b53e788a7a3f";
  "14131f120212021c03001c12041206050e04081d0a1812090c0a020d19121817041204001b1200150702150e111110151a0810070a09141119151e1a08051a10";
  "0d170414180e1e02090b130c12190b1b0105111a021e140b010e121d1d19160e1110001911160710170f100005111903021d1b0b0b0a07140a0f171c191d0511";
  "1d080d1f00111e11081d1d00170505171c181d1318100a0400010d0a0b161f09051805191002050619170d0505061c0117030e031618100505090a1f020a040c";
  "021c190900141201050e1312050e12130f191e1a050b13090a160804120d180e02101a1d110a000e0f010c1d03071713170e001a160801101c1c0e0b071b1103";
  "d08098a080e01888904098c0b8e810a0a8684850280898481810209868c0b090104030f06028c0700098506030c0d018f81878c03028305010e8b8c04060a0f0";
  "50909828b0d0c0d85038b838e0c818589810c03050381078e028b860108070f0b81860c8281860c0088810b0a8886048187088f80008d0282848d85848a848c0";
  "f0b8b088f8b078a0b050e070a8107898a828d0101030481828200878e048d820481090301840582030580088d0486810b0e8e8b068001808a090a85860205828";
  "5078a840206020c850f8a0d070a84858d868903018c8a808f048903018d018e8a8e8b0b0683850c8f00050b03058c8b088005888f018b8c008e8f878e8887080";
  "eee42cc224bf9880f66e0ef2a2ea7716192ddf9316f6b4dab0c25d63177ca2a74cc6f6acea821063d75bc1957a2704d730769d095f8194a86b1fd61c0554cd10";
  "71de3b22ef33dc675a9fe71a373f4bdeb5bf88166354f70c23745ab77917ff25982ba011fcc02d7290f4ad23d9439d54aeb29fed2a012fcf9d91c826fe0b8d91";
  "5f571d609053f5e40f4bb099e64b0786a2e27edcea3b5befad3ce6fbc008a789499eeef3f2a532928e182510c35f207e07d686c6b71fdfad72a927c2364887a8";
  "349225f76ccfda69a7b3fa362dfa0a71e3b6454de0230f8b75b9ac9b11c89a6c3f8e4a0db90888adbb7019f588c4165e15c9762613104c259933209be18e0fd6";
  "40820356d62c100893a2fb3ea9bd6ab3105c2cd8953b3cfedb3df0274bc46335e47cfc5d6754675047fc382db1ee074c6df365651af1792c0bf8f71417d98529";
  "912ef8389183819405f94341c1d646f3722871ec433341468400458c73e3a2315b8b722393fecd3241093ef9c5f83859eed23bf30fcca64342fe0f69cb8dccd2";
  "5fb6de6d70c89087d4e5a26a3b44010633953f931c391c3c58b7637dc7cfe06841beb12a2ee29fa95ad790bc7225ca1d2cdda16b5bb04a7b622fef7ddfcb6af6";
  "ed38f40923fe54e3398ad0f18df6a58b420ab817c2e61aa0637dfd336de834bad36436944b58d298aa7e7edeceadf92fb56f8dbad3b4c3215c501f9d574d0a1a";
  "9bf18632781c8fe13e2a15beee4b43fbd6d2677e27ddfd66110df37639fb71a9fdb67db344cb70548a801eb7146c1ff274ed79f197544caae2a5d6071c200c5c";
  "1f1d9fb3e626d7a1821685ef68a50a798390909a1af9c6c80cd336c307b38d9d1d69e42837ab3c8369e448875c0acf7492290decb9b4d3173f56be03452f10f8";
  "33fb39f032ebb67d2bb4ab8d4dbb896f886f3b8334cea42cdb0f0ebacf781f4e0ad9ff58bac0a1f559e9aa502e0a841b0ea851e896249a5b04b3f3ff614250c9";
  "0cde5cc9628ee1ca06e11e7cc6c9824fcb3d0a3271ae24c4cf507ade4cf20e0373d5cbadfc292b0e6f0c796df359851e4d127196de5ced355ade4032c274d02d";
  "e8d937174aaad3a9bff3510244ff1c4d925e411c90c3779f959a8c7e841e9ef212dab913b4a34cd86c458411ce30665e9af1207750a608b3484244bd73657dc3";
  "5684f44dd9da276e805f74d39a5616c7c80df792805daa2825bc72aa45c6624ac79306aed58cd08774cffd29988fe7291893a8635d99e99cb3979701342d83d8";
  "feedbb3406528b8e8a4786d048ec53d828ac96492e8a3edf3e0e473c9a89ae6b46aba539fe817308abdb1cbd41311904306d8f0e0d99f5d6eaf9e6809094e9d2";
  "8dbe873c95fe42d07828f3bb7f4df83d28d8013f47b04996e8b19d38fccd444c174f8737756d495376d31731ad6996391f75030e532997bb01a45f3c739807b7";
  "d7dc9fc049cbd69a2c5ae2cbc91c21978bd4323ce75202dd56c298402bee39dbd6fc5fd6ea9ff98a5b2284720ff654dc8b5839ccc2fed368e7a74c2a67fb4ebf";
  "8888a6516e494768efbf08c54d4da7caac9b0db6ef38e7fdf546b5df252d977187dd2185c23d4f33d1312d51ead0133c41091b8f63f533945b9abc8e830237c6";
  "c90b23dee45c8cbbe9c5a4b8eadc2d6a6ac80ba6719eedee824bc17dfcac1be948b94176d153bcf0ece2bd4158ffed2d7a18c1763886bf9ada51cc5f2e7e2224";
  "fa50c9287b5e8ef565f21addbc6289e8e4d3ae9ec5ea19672dc86d4c28f9b14f6565e0dbfcb614fe9d9c4b97fe391e3decbc47f0f8b7693c821dff215d082c29";
  "8cd47e8d0cf87f53d6fa21fd5493082fa1c05b9178af206556f9e560b851ed42668dfb6a2defdcf93cceaa1ff1710163a002b3ef30e64b9ba82ae17fa0ba1a69";
  "72cea8e91ac52f6e3b6cdb7c707b65157f9eb2232f25e1647fcb2bea410bc7057fc069d4674b982e021236c5fd852e6eb1389df7e426946edfea38bcd4cd41dc";
  "3c74242fd4a5b8233ac377614c6caa4145b4103b35ddffae45616086d45fca78b41af9c80e121d26ee0b1acf5ab179d34e77b26010243896bd47b406dfa53817";
  "6cf90444a9e5c226f10e26f8a647fb267e2c91bda71673cde0493d7efbaf5498ff2410fafb45afa2d43112336a32130576bff01f3028e9421023c4a73d413cc0";
  "0d0a0e0e0f070f0b0b0d010f0c0f0a03020404030b00030e0d05050e0c0c03000f040108010c070e010502090e0003090d0c0b0a040e080a0d0a0a03050b010f";
  "0401070c070e0d03070f0303090a0f0e0002070d0609070e0f0a03060f07050106080d0206030b060c040109090201000a0601080f09000c000f01030e090505";
  "02000d00090a0408040206020b0d090008040a030d0d010b0607050f06050f0d040a0d08090706050b0b020708070104020b090f060407010e01080b0d0c0c0d";
  "020e0d040808010d060e070109070f040004020205040f0703030302050908040b0507010104040f0b010b08040c0f02000a010800030a09090d090f02060a0f"
]));;

(* ------------------------------------------------------------------------- *)
(* Computing the planes of an explicit table (after the x86 comb4 proof's    *)
(* P521_C4_PLANES_CONV): the bytes of the R-form of a numeral by splitting   *)
(* off the low 8 bits of HOL's binary numerals, cached per numeral.          *)
(* ------------------------------------------------------------------------- *)

let cbl_bit8_lemmas =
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

let cbl_lt256 =
  Array.init 256 (fun k -> EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool`
                                                 (mk_small_numeral k) `256`)));;

(* c = k + 256 * c' for a numeral c *)

let CBL_LOWBYTE_EQ =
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
           SPEC r cbl_bit8_lemmas.(k)
       | None -> SYM(NUM_REDUCE_CONV(mk_binop pl ct z)))
  | _ -> failwith "CBL_LOWBYTE_EQ";;

let P521_CBL_DIVMOD_STEP = prove
 (`!c x n k. c DIV 2 EXP n = k + 256 * x /\ k < 256
             ==> (c DIV 2 EXP n) MOD 256 = k /\ c DIV 2 EXP (n + 8) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[ARITH_RULE `k + 256 * x = x * 256 + k`] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ARITH_EQ; ADD_CLAUSES]);;

let P521_CBL_DIV_EXP0 = prove
 (`!c. c DIV 2 EXP 0 = c`,
  REWRITE_TAC[EXP; DIV_1]);;

let P521_CBL_RBYTE_DIVMOD = prove
 (`!z c n k. p521_cbl_rform z = c /\ (c DIV 2 EXP n) MOD 256 = k
             ==> (word(p521_cbl_rform z DIV 2 EXP n):byte) = word k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

(* p521_cbl_rform z for a numeral z, to a numeral *)

let CBL_RFORM_CONV =
  REWR_CONV p521_cbl_rform THENC
  REWRITE_CONV[p521_cbl_rwords; p521_cbl_rlimb] THENC
  NUM_REDUCE_CONV THENC
  REWRITE_CONV[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THENC
  NUM_REDUCE_CONV;;

(* The 72 theorems word(p521_cbl_rform z DIV 2 EXP (8 b)) = word k_b *)

let cbl_rbyte_tbl : (int, (term * thm array) list) Hashtbl.t =
  Hashtbl.create 3000;;

let CBL_COORD_BYTE_THMS =
  let cv = `c:num` and xv = `x:num` and nv = `n:num` and kv = `k:num`
  and zv = `z:num` in
  let sspec = SPEC_ALL P521_CBL_DIVMOD_STEP
  and bspec = SPEC_ALL P521_CBL_RBYTE_DIVMOD in
  fun zt ->
  let h = Hashtbl.hash_param 80 300 zt in
  let bucket = try Hashtbl.find cbl_rbyte_tbl h with Not_found -> [] in
  try assoc zt bucket with Failure _ ->
  let rth = CBL_RFORM_CONV (mk_comb(`p521_cbl_rform`, zt)) in
  let ct = rhs(concl rth) in
  let arr = Array.make 72 TRUTH in
  let rec loop b dth =
    if b > 71 then () else
    let eq = CBL_LOWBYTE_EQ (rhs(concl dth)) in
    let dth' = TRANS dth eq in
    let r = rhs(concl dth') in
    let kt = lhand r and nt = rand(rand(lhs(concl dth'))) in
    let th = MP (INST [ct,cv; rand(rand r),xv; nt,nv; kt,kv] sspec)
                (CONJ dth' cbl_lt256.(dest_small_numeral kt)) in
    let mth,nth = CONJ_PAIR th in
    arr.(b) <- MP (INST [zt,zv; ct,cv; nt,nv; kt,kv] bspec) (CONJ rth mth);
    loop (b + 1) (CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV))) nth) in
  loop 0 (SPEC ct P521_CBL_DIV_EXP0);
  Hashtbl.replace cbl_rbyte_tbl h ((zt,arr)::bucket); arr;;

(* !x y. p521_cbl_ebyte (x,y) b = word(p521_cbl_rform x DIV 2 EXP n) (or y) *)

let cbl_ebyte_thms =
  let xv = `x:num` and yv = `y:num` in
  Array.init 144 (fun b ->
    let tm = mk_comb(mk_comb(`p521_cbl_ebyte`, mk_pair(xv,yv)), mk_small_numeral b) in
    let th = (REWR_CONV p521_cbl_ebyte THENC CBL_NUMSIMP_CONV THENC
              REWRITE_CONV[FST; SND] THENC CBL_NUMSIMP_CONV) tm in
    GENL [xv; yv] th);;

let CBL_EBYTE_CONV tm =
  match tm with
    Comb(Comb(Const("p521_cbl_ebyte",_),p),bt) ->
      let b = dest_small_numeral bt in
      let x,y = dest_pair p in
      let th1 = SPECL [x; y] cbl_ebyte_thms.(b) in
      let z = if b < 72 then x else y in
      let j = if b < 72 then b else if b < 80 then b - 8 else b - 80 in
      TRANS th1 (CBL_COORD_BYTE_THMS z).(j)
  | _ -> failwith "CBL_EBYTE_CONV";;

(* Conversions on explicit lists. *)

let CBL_MAP_CONV (elconv:conv) : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 MAP]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 MAP] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let CBL_APPEND_CONV : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 APPEND]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 APPEND] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let CBL_LCONCAT_CONV : conv =
  let conv0 = GEN_REWRITE_CONV I [CONJUNCT1 p521_cbl_lconcat]
  and conv1 = GEN_REWRITE_CONV I [CONJUNCT2 p521_cbl_lconcat] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC RAND_CONV conv THENC CBL_APPEND_CONV)) tm in
  conv;;

(* p521_cbl_planes l, l an explicit list of pairs of numerals *)

let CBL_PLANES_CONV : conv =
  REWR_CONV p521_cbl_planes THENC
  RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC
            CBL_MAP_CONV(BETA_CONV THENC
                         CBL_MAP_CONV(BETA_CONV THENC CBL_EBYTE_CONV))) THENC
  CBL_LCONCAT_CONV;;

let CBL_TABSUB_CONV =
  RAND_CONV(REWR_CONV p521_cbl_comb_tab THENC REWR_CONV p521_comb_tab) THENC
  SUB_LIST_CONV;;

(* The plane bytes in the objects are the planes of the four tables of the *)
(* comb table (about 90 s: 1280 R-forms, 92160 bytes).                     *)

let P521_CBL_RODATA_PLANES = time prove
 (`p521_cbl_rodata =
   APPEND (p521_cbl_planes (SUB_LIST(0,128) p521_cbl_comb_tab))
    (APPEND (p521_cbl_planes (SUB_LIST(128,128) p521_cbl_comb_tab))
     (APPEND (p521_cbl_planes (SUB_LIST(256,128) p521_cbl_comb_tab))
             (p521_cbl_planes (SUB_LIST(384,256) p521_cbl_comb_tab))))`,
  let pconv = RAND_CONV CBL_TABSUB_CONV THENC CBL_PLANES_CONV in
  CONV_TAC(RAND_CONV
   (LAND_CONV pconv THENC
    RAND_CONV(LAND_CONV pconv THENC
              RAND_CONV(LAND_CONV pconv THENC RAND_CONV pconv THENC
                        CBL_APPEND_CONV) THENC
              CBL_APPEND_CONV) THENC
    CBL_APPEND_CONV)) THEN
  GEN_REWRITE_TAC LAND_CONV [p521_cbl_rodata] THEN REFL_TAC);;

(* The comb table: its length and reducedness (mod p_521 = 2^521 - 1), and *)
(* the lanes of the passes over the actual plane bytes.                    *)

let P521_CBL_COMB_TAB_LENGTH = prove
 (`LENGTH p521_cbl_comb_tab = 640`,
  REWRITE_TAC[p521_cbl_comb_tab; p521_comb_tab] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P521_CBL_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < 2 EXP 521 - 1 /\ SND e < 2 EXP 521 - 1) p521_cbl_comb_tab`,
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[p521_cbl_comb_tab; p521_comb_tab; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_CBL_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 640
       ==> FST(EL k p521_cbl_comb_tab) < 2 EXP 521 - 1 /\
           SND(EL k p521_cbl_comb_tab) < 2 EXP 521 - 1`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < 2 EXP 521 - 1 /\ SND e < 2 EXP 521 - 1`;
    `p521_cbl_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P521_CBL_COMB_TAB_REDUCED; P521_CBL_COMB_TAB_LENGTH]);;

let P521_CBL_RODATA_PTAB = prove
 (`num_of_bytelist p521_cbl_rodata = p521_cbl_ptab p521_cbl_comb_tab`,
  REWRITE_TAC[p521_cbl_ptab] THEN AP_TERM_TAC THEN
  ACCEPT_TAC P521_CBL_RODATA_PLANES);;

let P521_CBL_RODATA_LANES = prove
 (`!m e. m < 4 /\ e < p521_cbl_n m
         ==> p521_cbl_x (num_of_bytelist p521_cbl_rodata) m e =
             p521_cbl_rform (FST(EL (128 * m + e) p521_cbl_comb_tab)) /\
             p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 0) =
             p521_cbl_rform (SND(EL (128 * m + e) p521_cbl_comb_tab)) /\
             p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 255) =
             p521_cbl_rnform (SND(EL (128 * m + e) p521_cbl_comb_tab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[P521_CBL_RODATA_PTAB] THEN
  SUBGOAL_THEN `128 * m + e < 640` ASSUME_TAC THENL
   [UNDISCH_TAC `e < p521_cbl_n m` THEN UNDISCH_TAC `m < 4` THEN
    REWRITE_TAC[p521_cbl_n] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `128 * m + e` P521_CBL_COMB_TAB_EL_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SND(EL (128 * m + e) p521_cbl_comb_tab) < 2 EXP 521`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_CBL_X_PTAB; P521_CBL_Y_PTAB; P521_CBL_YN_PTAB;
               P521_CBL_COMB_TAB_LENGTH]);;

let P521_CBL_RODATA_HYB = prove
 (`!m e. m < 4 /\ e < p521_cbl_n m
         ==> p521_hyb_carried
               (p521_cbl_x (num_of_bytelist p521_cbl_rodata) m e) /\
             p521_hyb_val (p521_cbl_x (num_of_bytelist p521_cbl_rodata) m e) =
             FST(EL (128 * m + e) p521_cbl_comb_tab) /\
             p521_hyb_carried
               (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 0)) /\
             p521_hyb_val
               (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 0)) =
             SND(EL (128 * m + e) p521_cbl_comb_tab) /\
             p521_hyb_carried
               (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 255)) /\
             p521_hyb_val
               (p521_cbl_y (num_of_bytelist p521_cbl_rodata) m e (word 255)) =
             (2 EXP 521 - 1) - SND(EL (128 * m + e) p521_cbl_comb_tab)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P521_CBL_RODATA_LANES] THEN
  SUBGOAL_THEN `128 * m + e < 640` ASSUME_TAC THENL
   [UNDISCH_TAC `m < 4 /\ e < p521_cbl_n m` THEN
    REWRITE_TAC[p521_cbl_n] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `128 * m + e` P521_CBL_COMB_TAB_EL_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(EL (128 * m + e) p521_cbl_comb_tab) < 2 EXP 521 /\
                SND(EL (128 * m + e) p521_cbl_comb_tab) < 2 EXP 521`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_CBL_RFORM_HYB; P521_CBL_RNFORM_HYB]);;

(* For a caller whose rodata constant d (92736 bytes, the table symbol)    *)
(* has p521_cbl_rodata at offset 576: the plane read of cb_lookup.         *)

let P521_CBL_RODATA_READ = prove
 (`!s (a:int64) d.
        LENGTH d = 92736 /\ SUB_LIST(576,92160) d = p521_cbl_rodata /\
        read (memory :> bytes(a,92736)) s = num_of_bytelist d
        ==> read (memory :> bytes(word_add a (word 576),92160)) s =
            num_of_bytelist p521_cbl_rodata`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `num_of_bytelist d =
    num_of_bytelist (SUB_LIST(0,576) d) +
    2 EXP (8 * 576) * num_of_bytelist p521_cbl_rodata`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM(ISPECL [`d:byte list`; `576`] SUB_LIST_TOPSPLIT)] THEN
    ASM_REWRITE_TAC[P521_CBL_NUM_OF_BYTELIST_APPEND; LENGTH_SUB_LIST] THEN
    CONV_TAC(DEPTH_CONV(NUM_SUB_CONV ORELSEC NUM_MIN_CONV)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `92736 = 576 + 92160`; READ_BYTES_COMBINE] THEN
  MP_TAC(ISPECL [`a:int64`; `576`; `read memory s`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPEC `SUB_LIST(0,576) (d:byte list)` P521_CBL_NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
  CONV_TAC(DEPTH_CONV(NUM_SUB_CONV ORELSEC NUM_MIN_CONV)) THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\x. x DIV 2 EXP (8 * 576)`) THEN
  CONV_TAC(LAND_CONV(BINOP_CONV BETA_CONV)) THEN
  ASM_SIMP_TAC[P521_CBL_DIVMOD_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the comb leaves, cb_lform and cb_lookup.                        *)
(* ------------------------------------------------------------------------- *)

(* ======================================================================= *)
(* cb leaves and cb_lform                                                  *)
(* ======================================================================= *)

let P521_HYB_CB_LEAF_M_SAFE_CORE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC CB_LEAF_M_EXEC);;

let P521_HYB_CB_LEAF_M_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_CB_LEAF_M_SAFE_CORE);;

let P521_HYB_CB_LEAF_M0_SAFE_CORE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m0_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC CB_LEAF_M0_EXEC);;

let P521_HYB_CB_LEAF_M0_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_m0_mc) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_m0_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,80] [rn,720; pz,80]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,80)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_CB_LEAF_M0_SAFE_CORE);;

let P521_HYB_CB_LEAF_ML_SAFE_CORE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (pz,368)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_mL_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,368] [rn,720; pz,368]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,368)] ,,
             MAYCHANGE [events])`,
  P521_HYB_ROOM_SAFETY_TAC CB_LEAF_ML_EXEC);;

let P521_HYB_CB_LEAF_ML_SUBR_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz rn ro pc returnaddress.
       (aligned 2048 rn /\ ro = word_add rn (word 1024) \/
        aligned 2048 ro /\ rn = word_add ro (word 1024)) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (rn,720) /\
       nonoverlapping (word pc,LENGTH p521_hyb_cb_leaf_mL_mc) (pz,368)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_leaf_mL_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X2 s = word_add rn (word 368) /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 read X2 s = word_add ro (word 368) /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz rn ro pc returnaddress /\
                    memaccess_inbounds e2
                     [pa,368; pb,80; ro,720; rn,720; pz,368] [rn,720; pz,368]))
            (MAYCHANGE [PC; X2; X3; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                        X15; X16; X17; X19; X20; X21; X22; X23] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17] ,,
             MAYCHANGE [memory :> bytes(rn,720); memory :> bytes(pz,368)] ,,
             MAYCHANGE [events])`,
  P521_HYB_SAFE_FROM_CORE_TAC P521_HYB_CB_LEAF_ML_SAFE_CORE);;

let P521_HYB_CB_LFORM_SUBR_SAFE = time prove
 (`exists f_events.
     forall e p pc returnaddress.
       nonoverlapping (word pc,LENGTH p521_hyb_cb_lform_mc)
                      (word_add p (word 80),288)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lform_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X5 s = p /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events p pc returnaddress /\
                    memaccess_inbounds e2 [p,80; word_add p (word 80),288]
                                          [word_add p (word 80),288]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
             MAYCHANGE [memory :> bytes(word_add p (word 80),288)] ,,
             MAYCHANGE [events])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `p:int64`;
                 `pc:num`; `returnaddress:int64`]
   CB_LFORM_EXEC);;

(* ======================================================================= *)
(* cb_lookup: the core [pc + 16, pc + 12340) by plain stepping (all loop   *)
(* counters are constants) with a driver for long runs, the d8..d15        *)
(* save/restore wrapper, the public statement and the coarse-frame         *)
(* corollary                                                               *)
(* ======================================================================= *)

(* BIG_SAFETY_SPEC_TAC tracename is GEN_PROVE_SAFETY_SPEC_TAC (in          *)
(* common/consttime.ml), with the same stepping in chunks of 50 steps,     *)
(* except at the end. It is needed for cb_lookup, whose core is 11.7K      *)
(* steps of straight-line code. The original expands the abbreviated       *)
(* event trace and unifies the meta variables f_events and e2 with the     *)
(* expanded trace; the justification of every proof step then              *)
(* substitutes that long term, so the cost grows like (steps) x (trace     *)
(* length), which is prohibitive for the cb_lookup core. Here the          *)
(* expanded trace T (a function of the f_events arguments args) is made    *)
(* a new constant, with the definition tracename args = T, the trace is    *)
(* folded to tracename args, e2 is given directly and f_events is          *)
(* unified with the constant only.                                         *)

let BIG_SAFETY_SPEC_TAC =
  let mainfn (tracename:string) ?(public_vars:term list option) exec
    (extra_unpack_thms:thm list) single_step_tac : tactic =
    REWRITE_TAC[C_ARGUMENTS;ALL;ALLPAIRS;SOME_FLAGS;fst exec] THEN
    REWRITE_TAC extra_unpack_thms THEN
    W (fun (asl,w) ->
      let f_events = fst (dest_exists w) in
      let quantvars,forall_body = strip_forall(snd(dest_exists w)) in
      let stored_abbrevs = ref [] in
      if quantvars = [] || name_of (hd quantvars) <> "e" ||
         not (is_uarch_event_list_ty (type_of (hd quantvars)))
      then failwith "The goal must be `exists f_events. forall e ...`" else
      let dest_pc_addr =
        let triple = if is_imp forall_body
          then snd (dest_imp forall_body) else forall_body in
        let _,(sem::pre::post::frame::[]) = strip_comb triple in
        let read_pc_eq =
          find_term (fun t -> is_eq t && is_read_pc (lhs t)) post in
        snd (dest_eq read_pc_eq) in
      X_META_EXISTS_TAC f_events THEN
      REPEAT_GEN_AND_OFFSET_STACKPTR_TAC THEN
      TRY DISCH_TAC THEN
      REPEAT SPLIT_FIRST_CONJ_ASSUM_TAC THEN
      ENSURES_INIT_TAC "s0" THEN
      (match public_vars with
      | None -> ALL_TAC
      | Some public_vars ->
        DISCARD_ASSUMPTIONS_TAC (fun th ->
            let t = concl th in
            is_eq t && is_binary "read" (lhs t) &&
            intersect (frees t) public_vars = [])) THEN
      let chunksize = 50 in
      let i = ref 0 in
      let successful = ref true and hasnext = ref true in
      WHILE_TAC hasnext (W (fun (_,_) ->
        REPEAT_N chunksize (W (fun (asl,w) ->
          match List.find_opt (fun (_,th) ->
              is_eq (concl th) && is_read_pc (lhs (concl th)))
              asl with
          | None ->
            successful := false; hasnext := false; ALL_TAC
          | Some (_,read_pc_th) ->
            if rhs (concl read_pc_th) = dest_pc_addr
            then (hasnext := false; ALL_TAC)
            else
              let _ = i := !i + 1 in
              single_step_tac exec ("s" ^ string_of_int !i)))
        THEN
        SIMPLIFY_MAYCHANGES_TAC THEN
        ABBREV_TRACE_TAC stored_abbrevs THEN CLARIFY_TAC)) THEN
      W (fun (asl,w) ->
        if not !successful
        then FAIL_TAC ("could not reach to the destination pc (" ^
                       (string_of_term dest_pc_addr) ^ ")")
        else ALL_TAC) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN
      (* exists e2. APPEND t e = APPEND e2 e /\ e2 = f_events args /\
                    memaccess_inbounds e2 rl wl, t the abbreviated trace *)
      (fun (asl,w) ->
        let _,bod = dest_exists w in
        let c1,rest = dest_conj bod in
        let c2,_ = dest_conj rest in
        let t = lhand(lhs c1) in
        let _,args = strip_comb(rhs c2) in
        let eth = REWRITE_CONV (map GSYM !stored_abbrevs) t in
        let tt = rhs(concl eth) in
        let cty = itlist (mk_fun_ty o type_of) args (type_of tt) in
        let cdef = new_definition
          (mk_eq(list_mk_comb(mk_var(tracename,cty),args),tt)) in
        let fold = TRANS eth (SYM(SPEC_ALL cdef)) in
        let cargs = rhs(concl fold) in
        (EXISTS_TAC cargs THEN
         CONJ_TAC THENL [REWRITE_TAC[fold]; ALL_TAC] THEN
         CONJ_TAC THENL [UNIFY_REFL_TAC; ALL_TAC] THEN
         REWRITE_TAC[GSYM fold] THEN
         FIRST_ASSUM ACCEPT_TAC) (asl,w)))
  in mainfn;;

let BIG_PROVE_SAFETY_SPEC_TAC tracename public_vars exec =
  BIG_SAFETY_SPEC_TAC tracename ~public_vars:public_vars exec
    [ALIGNED_BYTES_LOADED_APPEND_CLAUSE; MODIFIABLE_SIMD_REGS;
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    ARM_SINGLE_STEP_TAC;;

(* The core: plain stepping (all loop counters are constants) with the     *)
(* driver above, then the d8..d15 save/restore around it.                 *)

let p521_cb_lookup_safe_regions =
  String.concat "; "
   (List.concat (map (fun m -> map (fun c ->
      let ofs = 640 * c + 160 * m in
      if ofs = 0 then "memory :> bytes(out,152)"
      else Printf.sprintf "memory :> bytes(word_add out (word %d),152)" ofs)
     (0--15)) (0--3)));;

let p521_cb_lookup_safe_core_goal = parse_term (Printf.sprintf
 "exists f_events.
    forall e out ctl tab pc.
      nonoverlapping (word pc,12360) (out,10240)
      ==> ensures arm
           (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\
                read PC s = word(pc + 16) /\\
                C_ARGUMENTS [out; ctl; tab] s /\\
                read events s = e)
           (\\s. read PC s = word(pc + 12340) /\\
                (exists e2.
                   read events s = APPEND e2 e /\\
                   e2 = f_events out ctl tab pc /\\
                   memaccess_inbounds e2 [ctl,128; tab,92160; out,10240]
                                         [out,10240]))
           (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7] ,,
            MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11;
                       Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21;
                       Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
            MAYCHANGE [%s])" p521_cb_lookup_safe_regions);;

let P521_HYB_CB_LOOKUP_SAFE_CORE = time prove
 (p521_cb_lookup_safe_core_goal,
  BIG_PROVE_SAFETY_SPEC_TAC "p521_cb_lookup_trace"
   [`e:(uarch_event)list`; `out:int64`; `ctl:int64`; `tab:int64`; `pc:num`]
   P521_HYB_CB_LOOKUP_EXEC);;

(* The statement of the whole routine: vars = the forall variables after   *)
(* e, fev = the f_events arguments, regions = the frame memory regions.     *)

let p521_cb_lookup_safe_goal vars fev regions =
  parse_term (Printf.sprintf
   "exists f_events.
      forall e %s.
        aligned 16 stackpointer /\\
        nonoverlapping (word pc,12360) (out,10240) /\\
        nonoverlapping (word_sub stackpointer (word 64),64) (word pc,12360) /\\
        nonoverlapping (word_sub stackpointer (word 64),64) (out,10240)
        ==> ensures arm
             (\\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lookup_mc /\\
                  read PC s = word pc /\\
                  read SP s = stackpointer /\\
                  read X30 s = returnaddress /\\
                  C_ARGUMENTS [out; ctl; tab] s /\\
                  read events s = e)
             (\\s. read PC s = returnaddress /\\
                  (exists e2.
                     read events s = APPEND e2 e /\\
                     e2 = f_events %s /\\
                     memaccess_inbounds e2
                      [ctl,128; tab,92160; out,10240;
                       word_sub stackpointer (word 64),64]
                      [out,10240; word_sub stackpointer (word 64),64]))
             (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                         Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29;
                         Q30; Q31] ,,
              MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [%s] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)])"
   vars fev regions);;

(* The d8..d15 save/restore around the core, as the correctness wrapper,   *)
(* with the usual variable order (pc stackpointer returnaddress; the       *)
(* f_events of a subroutine with a stack frame takes the lowered SP).      *)

let P521_HYB_CB_LOOKUP_SAFE_PC = time prove
 (p521_cb_lookup_safe_goal
    "out ctl tab pc stackpointer returnaddress"
    "out ctl tab pc (word_sub stackpointer (word 64)) returnaddress"
    p521_cb_lookup_safe_regions,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(4,4) P521_HYB_CB_LOOKUP_EXEC
    P521_HYB_CB_LOOKUP_SAFE_CORE `[D8; D9; D10; D11; D12; D13; D14; D15]` 64 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The public statement: stackpointer before pc and plain stackpointer in *)
(* f_events, by re-parameterizing f_events of P521_HYB_CB_LOOKUP_SAFE_PC. *)

let P521_HYB_CB_LOOKUP_SAFE = time prove
 (p521_cb_lookup_safe_goal
    "out ctl tab stackpointer pc returnaddress"
    "out ctl tab stackpointer pc returnaddress"
    p521_cb_lookup_safe_regions,
  X_CHOOSE_TAC
   `f:int64->int64->int64->num->int64->int64->(uarch_event)list`
   P521_HYB_CB_LOOKUP_SAFE_PC THEN
  EXISTS_TAC
   `\(out:int64) (ctl:int64) (tab:int64) (stackpointer:int64) (pc:num)
     (returnaddress:int64).
       (f:int64->int64->int64->num->int64->int64->(uarch_event)list)
       out ctl tab pc (word_sub stackpointer (word 64)) returnaddress` THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> ACCEPT_TAC(SPECL
   [`e:(uarch_event)list`; `out:int64`; `ctl:int64`; `tab:int64`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`] th)));;

(* The same with the whole output buffer in the frame, as                   *)
(* P521_HYB_CB_LOOKUP_CORRECT_COARSE (cheaper for callers).                 *)

let P521_HYB_CB_LOOKUP_SAFE_COARSE =
  let th = P521_HYB_CB_LOOKUP_SAFE in
  time prove
   (p521_cb_lookup_safe_goal
      "out ctl tab stackpointer pc returnaddress"
      "out ctl tab stackpointer pc returnaddress"
      "memory :> bytes(out,10240)",
    MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(fun th' ->
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC (rand(snd(dest_imp(snd(strip_forall(concl th')))))) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] THEN
        SUBSUMED_MAYCHANGE_TAC;
        ASM_SIMP_TAC[th']]));;
