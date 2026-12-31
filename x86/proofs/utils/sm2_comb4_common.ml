(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The machine-independent mathematics of the four-table signed comb of      *)
(* sm2_montjscalarmulbase (four tables of 128 entries, 8 teeth, 8 columns),  *)
(* an instance for SM2 of x86/proofs/utils/p384_comb4_common.ml (itself a    *)
(* copy of arm/proofs/utils/p384_comb4_spec.ml and p384_comb4_math.ml):      *)
(*                                                                           *)
(*  - the field operations as exact functions on integers (sm2_comb_add,     *)
(*    _sub, _mul, _sqr, _half, _nadd, _dot), the column computations as      *)
(*    let-chains (sm2_comb_begin0, _begin1, _stage0, _stage1, _last, the     *)
(*    chains of the ARM P-384 comb, generic field programs), the recoding of *)
(*    the scalar, the stored table sm2_comb_tab, the looked-up entries and   *)
(*    the states of the comb;                                                *)
(*  - the comb mathematics, with the main result SM2_COMB_RESULT: the        *)
(*    states represent the intended multiples and no addition before the     *)
(*    last is exceptional;                                                   *)
(*  - the let-chain matching engine COMB_LET_MATCH and the unfolding lemmas  *)
(*    of the composition;                                                    *)
(*  - the Montgomery glue: the code works in the Montgomery domain, and the  *)
(*    mathematics is stated on the decoded values sm2_comb_dec v =           *)
(*    v / 2^256 MOD p_sm2 of the numbers v it stores. Each operation of the  *)
(*    code (a Montgomery multiplication or squaring, an addition, ...)       *)
(*    decodes exactly to the corresponding operation sm2_comb_<op> on the    *)
(*    decoded operands (SM2_COMB_DEC_MUL etc.), so the column computations   *)
(*    of the code decode to the let-chains;                                  *)
(*  - x86 additions at the end: the byte-plane form of the table and the     *)
(*    lookups (see the x86 code).                                            *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/ccsm2.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/sm2_signed_comb.ml";;

(* ========================================================================= *)
(* The field operations of the four-table comb, as exact functions on        *)
(* integers. They act on the decoded values (sm2_comb_dec below) of the      *)
(* numbers the code stores; for inputs in range, the decoded result of each  *)
(* local routine of the code is sm2_comb_<op> of the decoded inputs. The     *)
(* column computations of the comb (sm2_comb_stage0 etc.) are built from     *)
(* these.                                                                    *)
(* ========================================================================= *)

(* The Montgomery decoding (as montgomery_decode (256,p_sm2), on numbers). *)

let sm2_comb_dec = new_definition
 `sm2_comb_dec v = (inverse_mod p_sm2 (2 EXP 256) * v) MOD p_sm2`;;

(* The constant of the code, h2 = (2^256 - 1) MOD p_sm2 (raw, not a
   Montgomery form), and its decoding sm2_comb_h2, the constant of the
   mathematics: an entry stores (x / 2, y / 2 + H) in Montgomery form with
   2 * H == 2^256 - 1 (mod p_sm2) raw, so that the bitwise complement
   2^256 - 1 - v of a stored v is the encoding of -y, and the decoded
   entry is (x / 2, y / 2 + sm2_comb_h2 / 2). *)

let sm2_comb_h2raw = new_definition
 `sm2_comb_h2raw = 26959946667150639794667015087019630673716372585036390074623444647936`;;

let sm2_comb_h2 = new_definition
 `sm2_comb_h2 = 107839786630939948772193982313366550727512959458941013724733554819068`;;

(* (a + b) mod p *)

let sm2_comb_add = new_definition
 `sm2_comb_add (a:int) (b:int) = (a + b) rem &p_sm2`;;

(* (a - b) mod p *)

let sm2_comb_sub = new_definition
 `sm2_comb_sub (a:int) (b:int) = (a - b) rem &p_sm2`;;

(* (a * b) mod p *)

let sm2_comb_mul = new_definition
 `sm2_comb_mul (a:int) (b:int) = (a * b) rem &p_sm2`;;

(* a^2 mod p *)

let sm2_comb_sqr = new_definition
 `sm2_comb_sqr (a:int) = (a pow 2) rem &p_sm2`;;

(* a / 2 mod p *)

let sm2_comb_half = new_definition
 `sm2_comb_half (a:int) = (a * &((p_sm2 + 1) DIV 2)) rem &p_sm2`;;

(* -(a + b) mod p (the code's routine nadd stores a value in [0, p_sm2],
   whose decoding is this) *)

let sm2_comb_nadd = new_definition
 `sm2_comb_nadd (a:int) (b:int) = (--(a + b)) rem &p_sm2`;;

(* (a * b + c * d) mod p *)

let sm2_comb_dot = new_definition
 `sm2_comb_dot (a:int) (b:int) (c:int) (d:int) = (a * b + c * d) rem &p_sm2`;;

(* ========================================================================= *)
(* The field computations of the four-table comb: the let-chains of ARM's    *)
(* P-384 comb (generic field programs, here on p_sm2): every let is one      *)
(* field operation, with its operands in the order the code uses them, and   *)
(* the operations are the exact integer functions sm2_comb_add, _sub,        *)
(* _mul, _sqr, _half, _nadd and _dot. The x86 code performs the same         *)
(* operations (calls of its local routines, in the Montgomery domain) in an  *)
(* order of its own; the binding of a "sub x (&0)" is a copy, which the x86  *)
(* code omits.                                                               *)
(* ========================================================================= *)

(* Stage 0 of a column: the state after the previous column (the pair of
   points -U, -V with common Jacobian z coordinate W) and the four table
   entries (x_s, v_s) of this column -> the 13 values that cross into
   stage 1. *)

let sm2_comb_stage0 = new_definition
 `sm2_comb_stage0 (xU:int) (yU:int) (xV:int) (yV:int) (W:int) (x0:int)
    (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int) (v3:int) =
  let eA = sm2_comb_sub v1 v0 in
  let eB = sm2_comb_sub v3 v2 in
  let sA0 = sm2_comb_add v0 v1 in
  let sA = sm2_comb_sub sA0 (&sm2_comb_h2) in
  let sB0 = sm2_comb_add v2 v3 in
  let sB = sm2_comb_sub sB0 (&sm2_comb_h2) in
  let d0 = sm2_comb_sub x1 x0 in
  let d1 = sm2_comb_sub x3 x2 in
  let g = sm2_comb_mul d0 d1 in
  let d = sm2_comb_sub xV xU in
  let Z = sm2_comb_mul W d in
  let lA = sm2_comb_mul d1 Z in
  let lB = sm2_comb_mul d0 Z in
  let mA = sm2_comb_mul lA eA in
  let mB = sm2_comb_mul lB eB in
  let Q = sm2_comb_mul d g in
  let ee = sm2_comb_sub yV yU in
  let mR = sm2_comb_mul ee g in
  let W' = sm2_comb_mul W Q in
  let Q2_ = sm2_comb_sqr Q in
  let W2_ = sm2_comb_sqr W' in
  let f0 = sm2_comb_half Q2_ in
  let f1 = sm2_comb_mul Q f0 in
  let sU = sm2_comb_add xU xV in
  let tR1 = sm2_comb_mul sU f0 in
  let W3_ = sm2_comb_mul W' W2_ in
  let x01 = sm2_comb_add x0 x1 in
  let tA = sm2_comb_mul x01 W2_ in
  let x23 = sm2_comb_add x2 x3 in
  let tB = sm2_comb_mul x23 W2_ in
  let mA2 = sm2_comb_sqr mA in
  let xA0 = sm2_comb_sub mA2 tA in
  let xA = sm2_comb_sub xA0 tA in
  let xAt = sm2_comb_sub xA tA in
  let sY = sm2_comb_add yU yV in
  (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)`;;

(* Stage 1 of a column: the 13 crossing values -> the new state. *)

let sm2_comb_stage1 = new_definition
 `sm2_comb_stage1 (W:int) (W3_:int) (f1:int) (mA:int) (mB:int) (mR:int)
    (sA:int) (sB:int) (sY:int) (tB:int) (tR1:int) (xA:int) (xAt:int) =
  let mB2 = sm2_comb_sqr mB in
  let xB0 = sm2_comb_sub mB2 tB in
  let xB = sm2_comb_sub xB0 tB in
  let yA = sm2_comb_dot sA W3_ mA xAt in
  let xBt = sm2_comb_sub xB tB in
  let yB = sm2_comb_dot sB W3_ mB xBt in
  let mR2 = sm2_comb_sqr mR in
  let xR0 = sm2_comb_sub mR2 tR1 in
  let xR = sm2_comb_sub xR0 tR1 in
  let xRt = sm2_comb_sub xR tR1 in
  let yR = sm2_comb_dot mR xRt f1 sY in
  let a = sm2_comb_sub xA xR in
  let b = sm2_comb_sub xB xR in
  let PP = sm2_comb_mul a b in
  let dA = sm2_comb_sub yR yA in
  let mU = sm2_comb_mul dA b in
  let dB = sm2_comb_sub yR yB in
  let mV = sm2_comb_mul dB a in
  let f1n = sm2_comb_sqr PP in
  let nAR = sm2_comb_nadd xA xR in
  let nBR = sm2_comb_nadd xB xR in
  let W' = sm2_comb_mul W PP in
  let n1 = sm2_comb_mul xR f1n in
  let P3 = sm2_comb_mul PP f1n in
  let xU = sm2_comb_dot nAR f1n mU mU in
  let xV = sm2_comb_dot nBR f1n mV mV in
  let nUn = sm2_comb_sub n1 xU in
  let yU = sm2_comb_dot yR P3 mU nUn in
  let nVn = sm2_comb_sub n1 xV in
  let yV = sm2_comb_dot yR P3 mV nVn in
  (xU,yU,xV,yV,W')`;;

(* The first column (7), part 1: lB, LA, X01, X23, then products C =
   A * (B1 - B2) (with B2 = 0 for the plain products, as in ARM's combined
   table-scan loop), giving the values that part 2 uses. *)

let sm2_comb_begin0 = new_definition
 `sm2_comb_begin0 (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let lB = sm2_comb_sub x1 x0 in
  let LA = sm2_comb_sub x3 x2 in
  let X01_ = sm2_comb_add x0 x1 in
  let X23_ = sm2_comb_add x2 x3 in
  let dd0 = sm2_comb_sub lB (&0) in
  let W = sm2_comb_mul LA dd0 in
  let dd1 = sm2_comb_sub W (&0) in
  let W2_ = sm2_comb_mul W dd1 in
  let dd2 = sm2_comb_sub W2_ (&0) in
  let W3_ = sm2_comb_mul W dd2 in
  let dd3 = sm2_comb_sub W2_ (&0) in
  let tA = sm2_comb_mul X01_ dd3 in
  let dd4 = sm2_comb_sub W2_ (&0) in
  let tB = sm2_comb_mul X23_ dd4 in
  let dd6 = sm2_comb_sub v1 v0 in
  let mA = sm2_comb_mul LA dd6 in
  let dd7 = sm2_comb_sub mA (&0) in
  let mA2 = sm2_comb_mul mA dd7 in
  (W,W3_,tA,tB,mA,mA2,lB)`;;

(* The first column, part 2: -> the first state. *)

let sm2_comb_begin1 = new_definition
 `sm2_comb_begin1 (W:int) (W3_:int) (tA:int) (tB:int) (mA:int) (mA2:int)
    (lB:int) (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int)
    (v3:int) =
  let eB = sm2_comb_sub v3 v2 in
  let sA0 = sm2_comb_add v0 v1 in
  let sA = sm2_comb_sub sA0 (&sm2_comb_h2) in
  let sB0 = sm2_comb_add v2 v3 in
  let sB = sm2_comb_sub sB0 (&sm2_comb_h2) in
  let mB = sm2_comb_mul lB eB in
  let xA0 = sm2_comb_sub mA2 tA in
  let xU = sm2_comb_sub xA0 tA in
  let mB2 = sm2_comb_sqr mB in
  let xB0 = sm2_comb_sub mB2 tB in
  let xV = sm2_comb_sub xB0 tB in
  let xAt = sm2_comb_sub xU tA in
  let yU = sm2_comb_dot sA W3_ mA xAt in
  let xBt = sm2_comb_sub xV tB in
  let yV = sm2_comb_dot sB W3_ mB xBt in
  (xU,yU,xV,yV,W)`;;

let sm2_comb_begin = new_definition
 `sm2_comb_begin (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let (W,W3_,tA,tB,mA,mA2,lB) = sm2_comb_begin0 x0 v0 x1 v1 x2 v2 x3 v3 in
  sm2_comb_begin1 W W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3`;;

(* The final addition U + V of the state after column 0: Jacobian
   (X, Y, Z), before the optional negation of Y. *)

let sm2_comb_last = new_definition
 `sm2_comb_last (xU:int) (yU:int) (xV:int) (yV:int) (W:int) =
  let d = sm2_comb_sub xV xU in
  let e = sm2_comb_sub yV yU in
  let q = sm2_comb_sqr d in
  let ZZ = sm2_comb_mul W d in
  let c = sm2_comb_half q in
  let sU = sm2_comb_add xU xV in
  let t1 = sm2_comb_mul c sU in
  let sY = sm2_comb_add yU yV in
  let u = sm2_comb_mul d sY in
  let e2 = sm2_comb_sqr e in
  let X0_ = sm2_comb_sub e2 t1 in
  let XX = sm2_comb_sub X0_ t1 in
  let oo = sm2_comb_mul u c in
  let Xt = sm2_comb_sub XX t1 in
  let Y0 = sm2_comb_mul e Xt in
  let YY = sm2_comb_add Y0 oo in
  (XX,YY,ZZ)`;;

(* ========================================================================= *)
(* The scalar recoding, the table and the lookups of the four-table comb,    *)
(* and the sequence of states it computes. It uses the operations            *)
(* sm2_comb_* and the column computations sm2_comb_stage0, _stage1,       *)
(* _begin and _last.                                                         *)
(*                                                                           *)
(* Scalar n: k = n MOD n_sm2; flip <=> k even; K = n_sm2 - k if flip, else   *)
(* k (so K is odd, 1 <= K <= n_sm2); B = K DIV 2 + 2^255, so that            *)
(* K = sum_{i<256} (2 * B_i - 1) * 2^i. Bit i = 64 * s + 8 * u + j of B is   *)
(* tooth u (0..7) of column j (0..7) in table s (0..3); the 8 tooth bits     *)
(* form win n j s, the top one (u = 7) is top n j s. Table s has 128         *)
(* entries: entry e is the point (2^(64s+56) + sum_{u<7} (2 e_u - 1)         *)
(* 2^(64s+8u)) * G stored as the Montgomery forms of x/2 and y/2 + H         *)
(* (EL (128 * s + e) sm2_comb_tab). The lookup for (j, s) takes entry        *)
(* idx n j s and complements its y part iff neg n j s; columns j < 7 are     *)
(* looked up negated.                                                        *)
(* ========================================================================= *)

let sm2_comb_flip = new_definition
 `sm2_comb_flip n <=> EVEN(n MOD n_sm2)`;;

let sm2_comb_kodd = new_definition
 `sm2_comb_kodd n =
    if EVEN(n MOD n_sm2) then n_sm2 - n MOD n_sm2 else n MOD n_sm2`;;

let sm2_comb_b = new_definition
 `sm2_comb_b n = sm2_comb_kodd n DIV 2 + 2 EXP 255`;;

let sm2_comb_win = new_definition
 `sm2_comb_win n j s =
    nsum (0..7) (\u.
                 2 EXP u * (sm2_comb_b n DIV 2 EXP (64 * s + 8 * u + j)) MOD
                   2)`;;

let sm2_comb_top = new_definition
 `sm2_comb_top n j s <=> ODD(sm2_comb_b n DIV 2 EXP (64 * s + 56 + j))`;;

let sm2_comb_idx = new_definition
 `sm2_comb_idx n j s =
    if sm2_comb_top n j s then sm2_comb_win n j s MOD 128
    else 127 - sm2_comb_win n j s MOD 128`;;

let sm2_comb_neg = new_definition
 `sm2_comb_neg n j s <=>
    if j < 7 then sm2_comb_top n j s else ~(sm2_comb_top n j s)`;;

(* The stored table: entry e of table s is EL (128 * s + e), the Montgomery
   forms (hx, v) of (x / 2, y / 2 + H) for the point (x,y) of the entry. *)

let sm2_comb_tab = new_definition
 `sm2_comb_tab:(num#num)list =
    [(0xd83d0f1e74dc9b4dac81ed6d7956e1ef2bb1784c54158de96f8712248fc978fc,0x33637dfa65baa274b103f071ee6d1031dc7c2a382b5fbbc38b7ba4009a5a4287);
     (0x27177932b846eeabb85f2ebb16116f013f2054dc8ae820c436e793f50ee4c96c,0xf9132ee1f2d4e140633a3a791d828bcadfe1fa6bfde6c545e6b9b2bc41464e8d);
     (0xb58a6fe065fce8886d72e995b2f399d10457752d7d7c804789b78ee93451e714,0x59d4b2fc729e3c7c8dca0c69231c73b3b89248b3d9a67fc91b31eb48e762bffa);
     (0xd84f12f5d898daf8de2a9d3133b0da97d2bd6e5ebfa26a8ba57cdd2e1c5ff02e,0x8b8459ac9e3706718b83fed144cda42cf7e3e4a6b8e31002f96735ab5846b1f3);
     (0xaccc7ba3f288398d4f37a69717228dfe6850c81b87ac9ce8bd7a87cd3e62f113,0xd159b5ffb00f7faa662ee7d6e3cecd5dd9d9079665b9e81c44a10a96bc3525d0);
     (0x803024f6d4d3adc15b52360c4fd94628c673a59917f09aff3af851d3b090be41,0xced240b351c78e858d8277a63465fa7ef845cb9e4149f11ec3734729263577ee);
     (0x180ec4337146a595b3f8c991077e5408059f1736503966343cc2d7cfe5cce649,0x8a1d6d6a55e873b1811d228f5aec8cb8317ba6026a8b4b89640bd3714aa4c701);
     (0x783d70f96642af29016dcc7372d75b4f4fd17dd2c9bd3ac87cbff806a2a4d587,0x34301e22a4ac76575248a729e260bcbecadf759471bcc8643e8a3bf94d2ddfc0);
     (0xa27263526e660a12f64d85ae522cf14f633b44483652407d71fe071445c4b8f8,0xa87ce4361d5ee599e54d6d4c4c87d23fac273ab42263796953faba6cc2d32bc9);
     (0x7833301b82c63627fbf5a91625191c7d6983379549dbbb3f3d3d06512bc63684,0xacfe904ab1f339b6e0bfe93f4fb428b2d7201384b21bd245063e6b4e49576a1c);
     (0x826ea1b3397d6d528b2683520a2fd45b4b4c07fe412131c8d82d9e3fa0186e6e,0x334d57a2a92846b2692db877c04ed28e7492d576054535e345c287317da157a6);
     (0xe11d7be0bdaa64c452c711e63265bca00e3705643792bc143ee27ae06f44213d,0x4770c0860c6e3201c957eebc5d95b5acc65c1459e5e6d04287aa3ba0cda5eb8b);
     (0x672ae49caceb2c233369e34c4903cce3f121a30c08d2e9a7c7c17109b9fab2e4,0x8603515125ffe5e617251b268d8a629668c29d5ae037c1fefed1e6e3f4f8fc02);
     (0x3a24376a619d67bb0602106eb8e727531b470abf19528b6b8f60dfc8e00aa89d,0x005a47d5685eb07eb290c6b6078e492e2db4b68d803f36400a9e56eac44a8a9c);
     (0x105903c7cf6b049771df200d990728156472fad3d2347f5b0e14a817eb044328,0x1d89cf43ece22365ee4f5468892487fef92f851369e1f44689daf6dd917fd0b4);
     (0x6537169f704b5e70385dd6dd0715a06a9f66cb1d4e8c793a1c34c55d8c15d910,0x25871d0864028cd346d7d5c328f4ea187a37fa12ce01505c6dae9109e687fb6c);
     (0xa71c2d63ffd202dc6e36a827b29a2f6666dc109a912a60f84d8c20295cb7bc99,0xc211f0fd7fbc875b04842f37d12e2e245f06e6f9fd9a9b98c006225f83093487);
     (0x6761b12774c7a7e1e831693046f74a61deaf8bfaae32b65bfc989ac8f66dab74,0xa5c908f926dbb84f58dbd744431d711d5129bf428ac84b0b52a406ed10d3c12d);
     (0xd3da90812189f89806fa9feff8230a3aa7f28234c8be00db5991faa54974c1c7,0xf8147e48cb79e59013cf0227f31d06c7b61fc0d136dc475289501e24265964b6);
     (0xeb166ffec3ec8049edefbb8df66b87a73b5464eff84d35efc918e1d33d4d1f91,0xc2f4415f9383ff3096b4ff668f2bdcb324332fd23c6ceca3f3f7f6723f684628);
     (0x18a204295c136619a4e2a5213e9e72ef71b2bb9eb9263f0c8ad013c5270bca75,0xaf16bf76fd7a0bf0d4d81bd537ed406ae1e1006910963eec30533b859ac6f4a8);
     (0x46c1f940b9d7734bff19c57435e88067317579ed1de027935108b77e5cd76afc,0x42732dfcc085b205a12e9a761644fc67be28e66e9084e0eae7d8211056ac5a7e);
     (0x7edfd5e1e6f8667ecec27aff60da319e040042d9d084e206fdfb9c48a7b3d43a,0x03bbec8d80342c15316fdf8decf36ec8cf9ca8d56287483fa0af4e2493e0e2d6);
     (0x35697de1cafe0b8d8d3d432b7e273ac3321c18d959c53829452a3adb584a7bd7,0x294b93449cff0aad5b787287d5a378f37d73af3d1cff9ccc5c9b652bf6bd8223);
     (0x7a71ae59156e50c17cbd54bc065e962b1b3ad19a1c4a8d5d45c906cbadb1ace6,0x3ad08922e700f8d3ab95396663ba2ae257eb9cc5d5a17fff7bdfabd6b394173b);
     (0xfee81f96c92fbb1ec021d0f484baf77e678be37b545d4b450b8f749d0c19c068,0x346b2c6ac81d127f5aa944913cf0fb9cd9d2d7c961f71bbadd129320eb18934e);
     (0xc73f8756a4ff720cc7d9ff05e24b0c527aa72b6cbec0e27661151409449988bb,0x47998b5c6585e86c8825f47d691737217e0661274a1511fc118f36353464e4fe);
     (0x2adaea206592c7dbf18a4274dc9e6c5c74cc91b700287c0179a2ee188ed2b57d,0x1e85b64929c042829ba9e28e309b45a9ac459e61dc234302d7ab97089de53345);
     (0xcb9573a8895160c01aff5e0d5df8e39f76baf99161340cc075f3c8871ceb38eb,0x5f7bc805b23b7719bd611e6bcf52e9f39a400056aade1ddc68beb2a87fcc8f30);
     (0x95812078084912db878656c4f2b1ce073ee66f33adc561475446651547a34c18,0xaa7276e1e26aadc29f601a1a1b52777a431ce15f4c9c340168656fbb04b4b9c3);
     (0xabf1224f08c3a2197b45f7d1efc7c49ba66cd36a10124c6a12104ac66c586120,0x043dd2f20493047b62171b8bbe7a9dc01e831b47cfa1589331103c81b284f2fe);
     (0x329458f39384bfa0cb5d567bdc2aa3205800689d7d2c21c7be65858fc4064321,0x3321096342f9c2bfe264776aaf58e911620c55d6be5111d4b62ba5e10db2ea74);
     (0x3e5627d4c628951c93711484c272e871876c9775fe1de7006c2548aad9b07cc2,0x7fdf332fa04b8cb626df72755201009502a7ff4da58fb356bf68e98c0cc75226);
     (0x4e1af286670e614904529138275cde74681cd54870b8d96b7b566d5382936369,0x994c86e96b94e5dd858441ed945d6b7eed8d7e4cda69955658a87f3e1d878833);
     (0xf8152655496294caa21d28b7f92ed6cbf57179b56af0f0d9a145908887a4c7e6,0xc423a6ef169f388b7cafd8b1a67b8eb2a8b524d7d5ce2060776bfe16832d9c1f);
     (0x35eba4cc5084ed3550a36a4106a494b64afe67631fd2f5f7371f882089133410,0xb7d0c25f8da2b517859ade95c178e6b8d5275433ee368739dc20629188f638fd);
     (0xd8f5f0e2465051740b52e7c9f179cd87bd58ac946085b9eec8b6e76297ba5a78,0x7869c0248f484adf8e2d1946d96637d1b55fdb1b7363188292f47ae70f34d90a);
     (0x9a3c79266ee80f3188edc06172287930cd6c5df80c5a871b5ac8ee4d3506b782,0xdeb000602ba8932da7361a57e6f66eefd314bfcf744d9aa9ac2c02024e39d069);
     (0xcc99e702ae3ec5fa25526ab47d0da1319cb2316f616cc18a9ae2b2dd50049e24,0xbff6bd30b86818693cdf264f2415e8df09cb53433a3100c08ee5c6a128a1cf17);
     (0x4dcdca213a888843e2ac26d9e5e7f0dec62fe254102a1ee45773bd367003b435,0x0d1e1714c93eaa8df30a2a12d2edf8c011aac1093c68e63d4cf8c00cd6d1f527);
     (0x20eb6631269f33bb2c347cab12e277af77621fae9a84bd64cd20bc2b2f7ce4ea,0x4d16e89cee250fb3323e4aee2fe1d8386f2b38731375d21385b242e6e61e0cca);
     (0x522cdc284cf2e1c0a3732f6c2a8a72e40526919eff58abc7226dd1cb1d1fdcb8,0xe41cf2ab9020997de0290bace25cdbcc5ad4d1203ada2d9f00f1dab47b294679);
     (0xcd9aa3c9cd6d656c8929e89d02a8b97dd25f7e5917fb7e8b1123c27ffd7c8086,0xf4486569d4914dffa05fec5c0c798f45bdddc3680fb96a99f7a56d0db3e1aa09);
     (0x8266cd33b00d02e3be4dc87689ac0a803f7bf9c54b4981969751e8cc9931784d,0x33991d7b44757c25c148b507900c5a5d3fc98bf20b6f7a3169ed8eba6bdceab2);
     (0xa71fed91ae4e171e73e5fd40918fdc7a6d1a99ec5c92e1e81ab9a5ff8be2baba,0xad83bccb417d23f091405a8b9fda7764ee3c2f8569615f912a99a48c74755987);
     (0xcead8f21d07c5e7617d3c217abfcc989c27df66440409333a7a38c2239d5c127,0x12dd1cdd51e38c8cb7126e9376c6cea8cb46a343be2d2d2d9f124e312394ff3c);
     (0xb9c7f10fc7325ab2f503c2546e21ea2819e706c3fbb3b5922172b320b5f87520,0x6900dad3af715befea2418684e40cfb20e7b6b8690cb69684ae3061ad67685ea);
     (0x0d73f16c1736b69fde0de477dacfdf810716d1bd96461c419c3b2848736ec108,0xb628852ac2785b9e34d82314dfcfd072e1827149c4f1132e7adaeec7c6c43354);
     (0x27982ab3568cfc8af087b5ab9b3fbcafea460c10ff1958800b8157dd86dc5661,0xc0a8dab00fb14b9e7a33b49c30ae94b768c4d9ba21716aeedcc243c997e17e59);
     (0xc3937349025c3fcc0ab5bea7c9522f6be6942d6f5439d94ff8433ccb77b26ba3,0x6c41e6613ab2d86aae9ee1a76e10cc5f90dc5e6fe5256b00b08821b60aacbacd);
     (0x523177096e74c64a322e9ffac16b0227fa8a7f7e9858f0310b8d0478a22c8d36,0x5e54aab7ab0bb42ca7925fa8649bb98cb60486f75a2ff6bc49f4e2aa566b79b9);
     (0xa694ea260ce3fcdfdf1d5ce6863aae32d2bd1f4d3424f3588d39d392be19d656,0x5103d5b908b310f06a07db1b201d3c4a196ad8d86059d52997cfa66a53dd4440);
     (0xe6060818c3fc0c3982cdd012710e264dee8eaff0739aefeb7caae72857d7aa1f,0x0e49c65835a4a4b40c6689fa32558c228daacdb70dbd7156657c10cf8e867da4);
     (0xb003f838aeffad807206a26df24ba989621ec0e88540b3f5b7050b99d318e1bc,0x5a4b2cbf228c5bd2e56f7c419596d5897a3118568a96db814959976873d6bedd);
     (0x67656b49ff8c838d1bc349b0203e87a9b3589356eed5655ead12d1ec3cab692f,0xfa0752119335cd4b3c1b3591436c0247c321b8010dc97ca961b4bbc4ff7ce006);
     (0x0db9a0026434cf357a79f4882519774d61d1646b9de9a6a0a4ff4906b2c37f13,0xf7ed0c3074d8ca1a1c72b3f67267a4333ac3356a7b50024a73e77954e98a8e91);
     (0xdebbcff3090928d9afccb2757d1394c07daf3f899eeb661bc90c8229c6a9dcba,0x2c12e7fa9104559b032da553d9b64a7ec8a3f279cbcb8bcb0964252fa2ec89a2);
     (0x1e4cf5ef1c00cb3f2accc6c0a041fec5bf1b19e5ec7d54963e6d1903815d1b52,0x834a7ad6e702ed836355ba084cb5437d9490175319462b33d0f5acc7df23a439);
     (0x68383ca7529e5b2f7547cad7930e0074b88ac6ff05d5f48de631fc895d3fa854,0x251dc10b986696123f99a22022d193adb39dee8715ee30cdfb3a75b3acea6903);
     (0xd0c73ae821a99b2b4be50040736515d6fd7d2093b55d52c896bb0431553fe005,0xa61e1dc6d53abea625b2f984008e8a1ea85264b127a93a1921f217a17d32c4cd);
     (0x7049652f8abaef4da638f2d282f585d019cb1eaee84b3b0f5089a159756a2fb6,0x0b3419d565cbbaff086fe1c0c787fbbb02bbdd2b40334b6f8e665d5f4ca78737);
     (0x6332227183509f05ad731cddb2169e26b3eaeecdeb3e396bb76497f19e56009d,0xf190965709ea68ee2fcbb6e9319fe382dce65de3a694d1ad8bb7abf13532fc86);
     (0x6a50150ce48585a77e0a2f38e4f08eedf4dc2774bc8c53def98df447d6c7af1b,0xd69831abfa9835d189c69a291ee0d2e4208525843b21b0c83562d3e2a67243d1);
     (0x3acca642eb1ff3819f2e9e93abe5f1a013bbd20c6ccd915b7ee19ecac816652d,0x94b991f30d5799761687a01273731eafe2a2ddccbdbae367629d6b666ae3324c);
     (0xb9f3bb6d99379c58fb3c2d8d182518b57746c22525c209a65f69c7bf728170b4,0x010ef0f82236ec51c9839e1c2d2400c61c370fe54af36bd86ca203a79980c104);
     (0xc8165bd8c5ce20e2c6ecf334ce9c531086ca5f5a0c7df5a050b5549e84d95d36,0xbba39ec07f5fadc0340bf6c0a0bb6426f2a3967534ad91dace0c26463cb4d39f);
     (0xff401f56007ef85f32900419ade4e14071d3bdd8d7aed9aad7aa14a480e1d29e,0x85b7fd87eea092823a93e896f57fa080a3ff59204c1b63583be180b11cd2c684);
     (0xaa1e3839128da167447eadfcf03812d5406a2ca1e72a4308e8a296f58698c7f9,0x7413eef16d29edd16e5f968a4b3571158f8366bd32f21e793f114d61c0bf365b);
     (0xb4397c667c55624049943179067f82fc733f1fc4c46bd26537eb854f6b7f1e2f,0xc366dd7d0e8f185b5a1f9b5c1241fce1070f490fc9fc680b414b5084b90ee727);
     (0x2aa7bc2b4436d6828a9b272a8df33269a032262d531fbba3d20b39544774b41c,0xae952b5a7c9bb6bcf9858d2c497b33afbc1231e47920a9ec78a513095b85bce4);
     (0x67449b2991d33a9a5d1c45aae5786b4804cd4342241a960b36163e118d6e570a,0x3795b45918e3324a36b7a1e2e45083d5bad8e5e3a8e4a1748e78421cd951a424);
     (0xe3091131b8cfb3f67a783698893f94f60c3ad16a0ead7477acc709969cedade4,0xaab0f36a0981dc95fa1defb02f7278a43fb83d4599df3028853e9cc59c7f31f1);
     (0x7f0ba99367de479d7320f82c5e89946491bda273fcffa7892c3025e46a50bf7e,0xe3bf98d028ba78135fdae21d375dc36bad9e30f89f0fc8cf268828decd4f7d01);
     (0xad9103999ea61aa9b67430b6bd050389f7f8b11a56903556efedf269b8fde5ee,0x940bfc81c89049cbd1bc13c12316e16cb9c406871be5fe1b0a1fb4e96225794d);
     (0x81c5691a11f485281305711df1366b7b0d6071466ffdc8a1151bb94b3f98b62d,0x5900e3e06ac7f4fa29c9c82743d36fe3517fc9782dcaf2e2d92cb9f367eb8c17);
     (0x7b2333534f1278ff52e4de1f011eaff97332e26fa3de168a14367ec9a2675149,0xcf4ca2feb23561111c6518af77bcc1a33b61394bb109d07c0003d51b936464ec);
     (0x334f58e5c2da5171a032282975f89ebc102a74a1a11048dab94d0c7f0111fc43,0x17d00321d1db0c72afd3b8e1461a3b329d34a62994d3b394102ada2abe263a94);
     (0xa05b43c9f94ff5f2345a6ac9826b2341130311cbea074a2e6982fe6d38a1ccf0,0xa43a2bdc508380c1ca9666e697f046235f111c1e8e7fadd50e7f8a12ea097ca8);
     (0xadfe82c53b76cde14a08319e5cd03c6981e644cfdbdf5408939727149d45d0e1,0x2d0226a7a7b6aa02d322cc02f4883d2a4512685d1bc02c061780392e594b1f48);
     (0x7d35917001a3fd041a55da8d856b366d42bb8ed6b313cb2a4f91ea05afbee826,0xc8d7730b535382723ca982c3516a4755eff10889c860babb0fb76c0098c18f88);
     (0x0a28427517eac6fc4ae55345c3fa435d88e7ac37ff2aa1f7267c6f03b6682026,0xa6af55f8b85f19746d0ca25fc00d07672c9649d6e2f6abb01d564c9f19185f92);
     (0x03f75588e624567280435026adb04b67c7135046a917300f9809e109d367d9fb,0xc3d5aa664eff2097fa05b7d9edf2d411a9a5e335bd283cd09444f2e4c47abbc5);
     (0x20bce07d9285d800b668d3c1768bc29b97ea236c03498307f4fa21739d3c4212,0x1c86d0477516bb627bb59881db94acb52199261d908c7534be3186dba596bdc5);
     (0xa085dc86dbaf2ed56f0f4c418627a35405d14141629b21bc5ab8b2afe44a28b0,0x12afd5162d9d043328e49c935566b41eced65d91b2c02e411f1f932a8b0aec74);
     (0xae31cf2be0f32d1251c339c09717b80dcd2c20055f5eccb4152a95dc07d9d915,0x121fd01cd2a9cc264bd148ba318a00dc442ba5d8a70d5e8a26e38b362d89c86e);
     (0x265f5c261ac089af9d3a98991cd4e5feccb599556c0c78bacd5f80182a620c57,0xea83c59be0dbf2ebd2218b73426c0a0f9d91ed825dbaeda26988b505582e9509);
     (0x61d7b69688ddcd96ea9cd9618419b3628baa0718c49653a76c02002df64538f6,0x6f018fb7f9cf84bd22d92b2a0c1af42259b11b64a77d9dcf8bf1277431fc8689);
     (0xfd5469f583ea117996bb6249485f215d040a7ed6fc2fccc3c169f78d4c8d7761,0x73ea727355bd0bdc6a57b234b5594ed6421b1d04410076c72d8d60714844bfda);
     (0xc8bdb2902de5d52bcc19f8c00aa67495936a24b544eb750c89e66bbd832f7d3d,0x341bafa5850573a33a0e460bcf88c64d16bd419c354b6d2908cb1702dcdff111);
     (0x23a192df4dc020aec3ec81ff2c3462e996ec32bf23db6fd26b584945a1ea0149,0xe01a104653eac40dc15cfc239246d28fc56c9aa369766d9c0f0d40caef3666a4);
     (0x4a72e22b9bfb7e535a416fb6fc7cd767c6c1fe807b11751603cefa20eebf2556,0x5ae3be50dbc9176c7d19b172b407bd665971953cc17e2af49072168535850458);
     (0xf3bfe06afd1d8948aef34a88ae33f29c1b0cdaf87e3f485ddfc6717e1d716b32,0x02dccc77f16426d8ae447299e921ab13e493602ca572abcc8558f75b29ad9050);
     (0x72c37de2874cef72b38981e7124e4ac1fcd9a090d504a3f40e33b49f821da868,0x8bead104154eb4ad2bcb7ea26ef9c1cb8159f700246290e2f1a4dcfbae2efed2);
     (0x37e27d305884ede3b2d4429a760ab1fabfd78abd76624bfd42daf5d83f630d1c,0x425a051c8d14b2292e84b13651f26909b515af6185949f79ef77b9c65ff3ee53);
     (0xaac60a82b602ac332c0e97c2cbe6f5ce14e21e328d4eecfaf55cc7988f7d699d,0x736edf9696292f5aa79faa5c56a2fbede7f4b043887280ca89929e549a3dc9f1);
     (0x4d726822c01f49bd10eb321a590dfac97bd8da356644614230cf99b99c297b30,0x0a7f7abde973ba025e6b5eb25d311d13295e679b5fb08244e37c4f5028c8dc49);
     (0xcfe5a2270209c85793ab68355aed4af98566e922c65bc7b64de0eee66af26e09,0x571d934d3b3cc7f9c1b811dfcde3340f763fa72f2191fa038545379bf9b01a36);
     (0x85ec917406d9f3783571ad1b89b7ac5081713f8e186cedc8d1a46ccf3ff009c7,0xa9d244d51afd358e9935f318c91921c75c67f666dfc5a3aed65a24338cc57cdd);
     (0x0b9be0fabe1a65b79f7a820e340c6d5d42b02011436656caa458392aeaa6f4dc,0x8997b731cf205e14960b8d767970ce68d4554b1e90d411b194ee70b226474f74);
     (0x21cac5a9531d4c5a77de9de27da6f6ca1988783e5d627d810c2aedea8197c597,0xf3a1dbc4e241fae6ce457dc9b1ca3b5fdb5f782a86210f76fb8493c8b23749f8);
     (0x84100e5dfd2af4d38d2708a8a8c6639726589bc8349642d40a1c3de493fd5bed,0x8e19f08c0588bfc9d462327ade3504e1c3b048ee704af7968e5634fcc4fc08e7);
     (0xdc14de01aa2ea9f36b85a9ca26f2e1b84cf121112337f413dbd242b617e431f3,0x1288986a2492d2ddc29b934931f468817badbaecbc85db8ac847b18f04940cec);
     (0x92e3b31af55b1e38b309d30bd195db1fa9a0dd7729093ff7ecd9d2d650b75e4b,0x80309dec8d14290bf46dde386e3a083637205b2e48b0bed3ccc011b0b1bfd1c2);
     (0x4fda7b0400026b68f3139dd56751f2ed9a4a898ecc3c759b4101058eb79fab6b,0x7797928950584dc7d634493bd56568f635940698cb47806e76a25e28444684c9);
     (0x2407f60234eb9d2eb18662da4fc5f76d340363b20b39af2a6d47fefbd3535441,0x38f1f08f955fede25d43f7a62fd24f2c54fbef77b5510fb1171d6022fd0ef25c);
     (0xabff39de68448158aab10a8ad1db45c7e7d54bb73756786c270cb5303d8f6bc4,0x3c47aeb23da0d6b09a2029e3d29b279ac0e05d7d12ded751e7d030858fbe8f16);
     (0xd64c3751605fa59b44d03b6972d5759087aafa6821baba43e27e2c9bd7c24910,0x931fa7c83fac59d0ce413d108c9730c496c12e0b20efa8985bac382555baff73);
     (0xf4cb06a05672154286564017e5db475fefc08c052eb2ecc0690c45a668559cfd,0x62a69b19bcd05e5cb99fb81534280cccddd2ac33160d196a6764b9057714510f);
     (0x3b3a263045956b2133d6670f36b989580015ed46dbc5ca7feda9aed8f64ded95,0x7e6a427327174b99c046e82791674a619fbf53764d04e4289b8d17157bccfd21);
     (0x7e2afc0465096db73e4d6d212b8e40d36011dacaacf66f87a882f8e178b7a193,0xf8e072a1f809777dc2f7ac850a080c645ce1b2f48d909708f29f94c0e06cdd40);
     (0x39325fb71f21dad6b9e8416ab524d020f8edafc600a78089ad5d5c8ac89aceae,0xcb8a7d8ec237b81675ae2e2752900817d5a1cd5dc2b91940540219ae16b471b8);
     (0x6a6390b4f8c787a50366cf168f932996d29eb0d776e83530d62a346d5f1e72ab,0xb89cc453483092896d9d51c8b90ff15c3e0c4cfe17004108225915964a16d001);
     (0x53497ba6af68b35b1ba3f8fba748dfe66c9ceb7894c77d4be7a1e0ade930a7e6,0x9fd91de4773a41633a07850e2e3e96f2abc2299a3bbb0956fa05a640fc93acec);
     (0xf139cf25d427e2f792e477d3c80db4254438bcddcf3a6bd45481f9abd50c6b06,0x7a2722cb6082898ee6489c51162eed8a2ac4d30d77482eaeb1764dbb4ab392f4);
     (0x0b0c7855bf505c7ca6b6d8ec6602aad94ba291635f8f423ff954e502e245bc30,0x1e25e611ecad5a9e9dbcd1c273eba26009f45d3a39cf607af204c424b5ca7507);
     (0x462710c7cc1addffe6fa89a740650c0cd3a5cbdf74897845b46155d21276f563,0xe2cc872dbbcb233c4e11d06e7918ec373a1a83a44c6306deab2ef9b76a1accdf);
     (0x8bfc884cf2604aceb35ed871ff9c23353f44079be83f15e5eeee954eb816ed03,0x1ac75287025512c29f099a1ae28ccb82a72c0aecd41641020c446a60e6acf05f);
     (0x9827f61679b8e695569b0cc4da3b7086e0e4eb264087f7622e9b688ef14a3d7d,0x4f5dfd05050001a18ca398d833b1ccfc29d793676747846b128d5ee71e291fac);
     (0x4f7992a4ad3b429536e37c9c7b7aadaaa57ae40d556e4fcccd36da8fd79bf2b1,0x62b4756f106179fa2ec93914d105764ea48e09f09d46c640162ff453e29937bb);
     (0x2a84846d38a7c0b82db8450a2472bd4e0aeec66be94d3f5b4ae85b73b6217bfc,0x48a96ca42d18b634471ae5498a6e1f9e54c4fc6e448d471e6c2aaf498b4c39f8);
     (0xf1724e197f254e6c6bb67b25f33580cd55a73d12d86edfff7dda6c80e79f10d5,0x071498549789d20919a3944918e58779f05b638a1e6b11e05e5879e3d8f946ed);
     (0x9c407b8ac39afbf21e1bdcc15ce9a80d4caee086733d10d7ef82bdf92e056354,0xfed31fea3ff4b1e96aac78d517a1f5dc71391c559a11bd9c3167d771401f3b54);
     (0xea5a278f09a7d6223bf9c0184b97701e49e9abfe22bc20371ed8714fe5168304,0xf52539dd11ca5e6df9cfef75382c26ca21e1b50215da0ba6c2c6c21c9a079f5f);
     (0x4e21bfadbbd59e1d6ba71345ea2f71ed4d8addf9000a76662a2e026baab8c86e,0xd297f16f91c3c6d957c6e87e0e3fc9e3246ac249a17bdcc3160db0cceb9dc178);
     (0x8c74294a44d627f4d12dc02cd9a9c0f45b92a047689aa68c553c573282f699d9,0x0201ae6aa8eeecc359d5ecd0fb34afc50dab7e25bd3d4325d35102a124a28382);
     (0x403fe1733e368204680a4206292de5031050f5f60814e4c34d8cd7ba577f3da6,0x954a1d257452cddac01d9bf16993ab1419cfe7086e762cb9e45b96e14d2b5aea);
     (0xfdcb17a3ade4ab88b594837f14ba51439f5886ac875f54a2586c1c2ad7865623,0x83df2543dc7a5c08ae3a2d616803f16baf73ad12006ec88c99c63b7b7afff789);
     (0xdc5775e9ee91227cafc93e48d961479187dcb78b2ebc0d68aaa489b634da3ae1,0x9a87ccc262c82af35270e43feb0dd0b2c8f52ce0d5323f91c13520f6d646fb1d);
     (0x141384ae0d6ec82f84e6c20544ab1ec4f5c13b2994ceed3a8c91161a1c4fb1d3,0x640cd73fa3b104cb9294718151de7a9e4073b06c5920234773229bbcfea1d690);
     (0x0c8c97476506a27690602f3598fd7eb63339b528a0c99d8f1b210358626365e5,0x83dd3adabc66024d20e62997269b19005065320bad76219177971931be2accfe);
     (0x62f7fa7b69815ea6587e79a669148dc3196881a70aaa2dcf50fd3436eb20f4c3,0x6867f90f3a6777702dfdb9857e5ede35348f55677b37b246b78a994dd445e47f);
     (0xee9d5a6a40574c76ba61cc2a5df8b7bab347979c891424f5debc1ec624ad8c36,0x25c3fd05016b0e1b721c7e371b6f3cba7d74f0f04209fd70145bcdd4d957478d);
     (0x09d760395d8235e99c77a9bd0b9accdabd25b8a1571d658dad83da332debdb5c,0x3f9b049bf99b239ded984271e2b727cfa0ba84c3de22df2fa3e7a396f45beadd);
     (0xcce4cd74a8b715156b250561d6fd4dba88f56bf127e44d3eb746fc1838e536d9,0x6a9e2ad694e6ecb8049d3037f0c4ea727bf21b571adb504d3eb56efc18e0ffcb);
     (0x86ef9c9b5072f0c5bae0507c288cbe7512778f84f4c32e2b1896a54a3f0566cc,0x859bb6cc5338377ea9815097c212a6db597b6f99d4a14ebdde8897d3f3f19d61);
     (0xf148c14f37c091a363752bd21aac575798e6a1091e21dbeee41cefd35170bf43,0x410a33551dba45368c8f82ad407491002b30ab9150a50fddf45a9af430b21c61);
     (0x677cd0f059b2649c206e4267f62a180776cb78fe6e04672679b825a8d401db62,0xd71a2ee719f38149f8afa78d13752b2094faa3340b4434b1698d9b9005db0cad);
     (0xdccca636bc185051cc51dcb741ff992a08aa3cc92d8cf72cee1397a23398756d,0xe321dc064700ef831379c34c99aaa6f90f6aa09fded1cd49065e2e32300c832f);
     (0x7f1a9ef035370f5b830cdb69e6fefc329d50259b81dce8e48c44f1919a039bef,0x132728d0810f8103b745f94c3985ac1ea30ae543dba193e5e14e7bafd0043482);
     (0xc5fc3d96dedb6d33a116ab6f34fd30157ea3bd2df375616ad3409ee1440c3f13,0x573244265c2eac48082e384cd1e19ba7784c540148bdba549b27eb2d084f312f);
     (0x7e00f3e8bb528b69ee0522ba8efc88dbfe0f726177b65476ce6e4679c7f05577,0x6501f6c2fdf4058c3dde5c41048b4944ab95123172119e9b0f2522fc23f932fa);
     (0xf5c123a59d95c595f8a60201dcb822f835448aa6d923dbfc73c7ec9a629c935b,0x24d3c1f562a60fde3e47773d9d5e383e88c3f7c6eed6b28e85c70b156366708b);
     (0xf237de371afb564091d712f5d545c54a0ce1f909fa8698779de80eb6f6fbf09a,0x045c16c863b613c89d503063271b6a592ebb8fd8a2a298231ab310e402bfdc64);
     (0xb2c2e0d23f8b88b3211ee171eba788e6a4ea1b8a11870aab4e4123ad98ef9c7c,0xdc28d74e88ae0626507dd5f7d58bcfecfd778a83fd6f77dcb42a3f475734af45);
     (0xc0c69fb331ba18d66b7e4463d9b8b0dc96f7a6c48395eb2e26dcb53d936cd5fb,0x10f523e616046584ef0fafcbbc1c5f16914887dc92897ad1de1fd4f0c1cae33e);
     (0x7bf39d463f405ca3652d352c50491b14cd7176c6b85b82be62bf131dd59485da,0xdab9152a13a34acf963e367443c1ca2d777c2d3f657e389ce53f5a33b8551e18);
     (0x35593ebc44eacc7d729bb95a3799fbf366cb2623d18793986c2008efd18008fe,0xacfa23d57e569023f02f02695d99b5a7993b18b1216fffedd0cfc99076242ca1);
     (0x58bb05bc358ff9c1d6420a40ed6aea56ae10f9c47647f9db062029a55d86d9c0,0x903adbcc6c948823b9963e27920ad412ad1461a97cb9a944ed70a65fb79e26c7);
     (0x0c7105a332ebe73f4cea29b4fbebd086a327292a7090097183021424a303b383,0xa68ce05f72a91d8651003238cfa495ddb4013a9640601089a6417cf90bf00247);
     (0xf9253b0b55ce8a1b63418692291fd3e5b1ecf0ed7cf11fe9e41bd1562888658a,0x1bd6dd674ed24069060acc49683b7b4f18d6a25885e74d9e84bac545e01b322c);
     (0x8d492c66ba0caf0cd09f05c9ea9c042dd6cd0263dbbf82674492cb1c8b4731f5,0x89e4e4e7a87ebc534cffb0789c725c462e5407ce46aff6dc6552ebf4b08a0f40);
     (0xa0062838581746ac48ae643330cac5fab26ab3b449fd2af290930e78b3f0d001,0xff0fbb8f78e1d407dcf45fdc22b4feec452b297d6f90374c85aba7f77964c17d);
     (0x8ddc85dce1e4fb7a0e90e3cee57557012d59a7af347f644a659bce6879dda155,0xa0b1b47792b544382a5bd65a6fa49b5e7d5cd8882e9fa67654d30c4011550f6a);
     (0x10cb6d7a57cbc96b9fdf3ac5cd80d3e8f59c4d9bf680a9599c89afc1fd1ad4fb,0x3cbcac15615ab374897c259bc1cb199ae7e7feed56554cb14d09bc44b6c83dcd);
     (0xd2e04cdbd13e00cc53e65df45a41b4cce113ae22b034bdeda043ecc89a441be7,0x42c1c98ef91b22e37b1455bad2318777e1e224b72a86ed1d118b2cc054d60c8a);
     (0xad67555051fd87cf87190dd419e8526ac542975fe1d6c04d607148f65f8f801a,0xb66709f65a190373e6d2b7e39a96c080dcd8e1195d0946337243906d5f7d5248);
     (0x07498a503e688885f5a0f3dc0b25077c3127decbd65d7ac6a903b5df06b9a65b,0x49b0f9fd8fd699fca4f192945940d35a7ed0433f52b3c8a71e35a70a9fb8fcaa);
     (0x68aea82638df3d4c57129784c0f7f3f601de38ee5d4ae3e7f440e4c68ad3a6e8,0x9c1cb20918b7ea9a03d3a398db9c73670a04d38d323a739a61b31169127344fb);
     (0x7689f21084e9787a3b26c1c499c43b41056ba8f5a0912f8f4a6dc24e1b104ddc,0x01bb06959034f7bc305462f8fbe8269dca65f5aef476b63721b805f87dda2b2d);
     (0x5b0aa4ecc00b9a471682287108ace25329a0fbc30f986d1ab10e6b9087c0568e,0xa0b6ecc71b88e3132d049c541df8bc898e61f7cceb4ef312ddadfdcd21ac566d);
     (0xb1a8750fb5ed8eb77b18908c3c2766de3aaf92dd7b52a6911d7a8e03899bda04,0xe2b5ef8bf7c26f377a7970d71c40d5aeb4f633b28d64ca39b7b6ad307f7e8d88);
     (0xad262223a73f6c1760eb6fc2fa8c0d6b4163d1879c3e4b2f1af6e5595a08451c,0x65414156751259abd31a04149857682125f4bb2f4488461e40f47d5f698058a1);
     (0xcf1ba08c67381cbee40758e7ff98a68c78604bd0af69c69475872d0361056da2,0xd33ef214826fbb089c200ba74b5b6541b91171fe8e80c0c892e33c09a4722d55);
     (0xa4ddcd060c1a3d8e3ac4aa5fcae2ce1972a26ffbff0cb749a8b1c6efda028aa2,0x5c86b738b6b6b9855e80ae3a2ae69775707f866689d2d7a42952e89d46fa3ce9);
     (0x21bdd74ef663bc7df7a56d96281639a1aade7d74ac9929521d0748143a70d7bb,0x19eeb1cf376aada370c2e982f4e01e9c969727ca60701eab0ad3c1de1face405);
     (0x42c4307c5c822fe4e5a3cf3e037d33190c1eafe5a073be6cb76e28abe3ef5f3f,0xbde447e223a3df779d10d9e834a531920f1d883871c27e2d6cc364d5865480c0);
     (0x31a024d00ea9f7e5f5c571a3586f8f7d0b7ecdb85074c515514fe4409714f01c,0x36b67bb2b831b3e4add6b4086e36ce7ccace2f8b267fd727e7983eb38209d492);
     (0x6403884103971bb390c223e2caa00ee30ebf3ba430adf0eb712ac6c24cdbe125,0xc9a057ba98af2ae3298379aa6283d59dd26ddb5b1bd84683a9227d4db3863529);
     (0x61cde6b6454624abceded19f157803003e31329566aef9b0f61063b866e81447,0x7500ed09f71c9b1d4e9c538390f7eacb793244aeb4488b4fbf0510fb9a995b1c);
     (0xc58eaeb05cd7cb092846c8acefbe27bb572b581f18f31c7eb1098050801c9a77,0x8be3b833791a5b273b6bd8c679cd568559e636d8caa39a7e5f0ceda01b99b596);
     (0xc2749eb7d08a06004d72d6656b50810e9c79dff0bcef8afa55a5f16e12d69763,0x8a6eba6830afef6031f6f9495f4a6eb11dafe2bc0f6fd138e026ded782717a1d);
     (0x52a5ff6e62dce789cf412069b1dc2f00da61eca3f974a4bc207c5fc12aa3697b,0x6521c8883ec67fde4a78783fa8188c22bfc17d0d3f77b95c179a731651695542);
     (0x2bc69f6ea1b0f709fa14b579278107a57bd1af4b28530fc81f5c05c290d5b927,0x1c7ef9a71d6745e94531da8b9f3ed163f70a33effa3c6c4c637a1e8b9c481bfd);
     (0x29ba1a71aa007d79ac4f74c75d752a803f73f67c9ac03df5344ff9eb200022a7,0xab5104e7b9c3db782ef695e0adf3f82caa2190879e5bf27a8bc6014b490c47af);
     (0x946150352b8cd4f04364adf57ca3b07f3530dc10fe21e0d3e3efddf32993aa39,0xf46e9d367d974ca09799c93a5cec3dd0e886ec5421e7fecf06306a4dc34d6cb0);
     (0x4034ce2febc6f69c165b2e57e1d66470009ea6d210ad6923fa209c00ab459342,0x08aa5af6bad6c7279cc12133e83a885a81380cb7b3104d4fe892ae26df59a3fb);
     (0xc6d172b0d148bdc139e630cf3f716efa8b12194fc24d890ac725a178379fe69b,0xfe33cf836b40ebf6ee2c2e97ef17edb2b62077441c888eb69b91a1589cf248ad);
     (0xfa58500f78a9cc3d9436c727fb5e9b6527ba6367dd6a89fb78e88ef88f781cc7,0x7231e929e5b22713a60cd076cdbcd7c3b7cb857dddfc7069f138b24aa1fbdd76);
     (0x364d56b149e73684a16a3069a0642b94206d84f0c125424ebc7455934c0c5bcb,0xc37a2bfa4218a72f5f8df5c36e2ea603f35858a48f63236228fdfd8684b35c6b);
     (0x33a531a1705aa78d09929c91f8a2806017643054e4acb0d3de163907d06199d8,0xb79843a9c8797238e57ed8bc19d430319f2d0a65265ffd494b68de8496b00757);
     (0xfa687ade295754d6077358f6b508e2565edbe3e6e8fbc48e03c4dadc22389fd9,0xab36fe568b3b19fb316c368246dc8ef6219a7047b752cb260dbd87c146419bf7);
     (0x56c3e26ce0f53ff2537c94ccda0b8eef4f50c5dadf3ebcb849e0e8a532fb9bea,0xe40632d3af8100324c699e2357602249ea114dc0491ae600bfa62beed68be571);
     (0x12b070a428244c1cadcb3c4fc7f9bd12b848fce696b666aa38b39d7a2b12ff64,0x5d208581ee5fc7b8becb048262382cb5f09aa09c15d04f0c9096d62d3b515c23);
     (0xfa39eb9fedc0d3ddcaad93c2f29493e0bcb622caa86eabb8ca1c1b44129b3ba6,0xa6d4c02715294e6237ba425ddda1cd4b0b0ed055038a18a1e03fa602acb13202);
     (0x72e2a9fdfba551e5b050ae30759cc3a0f3703366b1a04af98b9b459591245ce8,0xec2a907cf020b07d22a83d1367d05511ee3ebd2c6f934d99953a080728460578);
     (0xab011718479e694109ba05fa4a4db1c369e933f8b3a9c4b6b7310ecb378b3046,0x64eb7eb3f4fdc16b39bb000375f40ac733e4bbec6ee55966408f69518b47c108);
     (0x45c06e5fe1b57b039b9921eb90f37e74bd9d41ec3f01389bd65fa99b276b960b,0x8e122530a8d6b2d8dce0a4016ce316ebbb26eebb3761ad06ddea596c7d8174e3);
     (0x9dd1ec47c9271ce5466c12b8c50323f1f848d08b22730e34b39296124aa86af0,0xca63b6fbcea639adaf81475fa29b507618d93ad9b11b71a2709dcb676434d220);
     (0x120e191aac3d6c8ea5b0e5e405ae625dffe9af56828928d4850e2e4d33f040c7,0x8727a37a5823b94d4039cd3d21320ab3efe2f5091d189f308f600f0ee4238968);
     (0xdb70fd21165ea0ca2c0beb618d9f06eac01251c0c49dd058ad4bf810db2022f3,0xe47891cbc3f6a514637b033a92f71c8928c1409271b21e205f7c6c861f88ed3f);
     (0xe7dc4086b4fbacf7c38a4f799d7230bf482d3c0093d04da1eb02eac3e935acdc,0x623e21ab2b990e8cd54863285510720644b5f8bc9b1a3521ceceee9a992993bc);
     (0xd8e2969eee189b48b611b185e05a9dfb23e7d1231c08eaba0529fba5644c4b73,0x19aa9324142d92bad964281894e587a0f220eca4a25b5430fba5c031fcb0dba1);
     (0xa06c30e43ef31343d2f08d7515f610a8712c89b8154c2cc579ce2e9407c17cd8,0x53ff2156b04b9082b7c74896a1f800d33b5d2f1ef54ffadcd15610ee836926be);
     (0xef0d59fa00488dffdc8872c754f65992c7e7de03b047b31a2d993f5cf04b6034,0x164c593bd1b2928542be588bc1e765cf2f646905fc1917fa47c6453103eea009);
     (0xfb9c2ef367cce0af51b67d7a11c72ac48f28016f2fab9f8125b112459dcb0462,0x0d10bd2dca3ec4e158a1008fca3789460d1ca85e4f4bfe66614e80f57c2c5dfd);
     (0xfccd6e8a95894888cfa25bb6eff0db58e0ab536ef015f5fc84f125040714a818,0x4f5cadfafe676cde18236e4b08193885bf9dd115618556de835ea81a56ecc69c);
     (0x647fdeea51fa368b8b9a2b57e448a1dae842044cb9a692f1284d57c945edf0ed,0xaadc4ceed98a34484b446a51abd7a1138546bd186ae628e426fc0177c4e9d9ea);
     (0x807321092e3a0768b56cf2295986d5bdf6f1abb05efc4b4e1b4900ac17ebf2dc,0x8b8085961b76cc0547f942b6b7a0dc13cfb351775643000348d384ee41dfea53);
     (0x17513df728f659bbb22824405be572dabd5e5bfb9ffe7a0ae1b742b04b25524e,0x5e96346d4e57ec766ba1b1781b9fdb086e0fc4f57df9fba3ad722cb35c640234);
     (0x7f060ff5f4b95afadfefc08f8fa9230c71c93d43418b0dfa6a3502900d865557,0xc1d6dffd87cbcb3df5dc060efd5d101187e880ac823bcf6bbdd3bcbe2225a6a3);
     (0xc2f1f8e9ad30946aac73930598b7b219f5db899f07f18f0cf3d247e145e44b63,0xf34addc20d796e6a7a2e1e8664547a3c47c1b899c0af2259c51ffadc5cc5cb42);
     (0x8050c81953aee36e957c04b501399f7ecc541e04734eb3d736b7efebeb54cd20,0x793df12f713c67106b098e76f428e20783af53fb7fdd80c111384b188d58f8a8);
     (0x7c9af36bebdcb41346fea8e57c94b1684c2d131c3282695b7c78a22996138e99,0x6c1173485657d32774bc6c51bb1d390c7d5519e29982294e02ed74790be45e95);
     (0xb67a349c9bf1506eef04e384046d7a34882e5f431f225b9df46ee150459f9efe,0x31f97a6e0a298680083e74722b0ad7efb347798f722a2014b5a3836b7cd14a3f);
     (0xe746c4b7525cacb3ba7e89a545062c602fb3589fcb5dff87a30c41a502795101,0x27194e025f8b3d5ff2858f18256fee822566bae2dd6b1edc9c378fc1959dba86);
     (0xf918eafc19ba2f40f1ccd46b43df1c26732f8a4e0e51d95bb4bd7211adf5dd3b,0x6d39ecc06459a8697d6047538dd452002313a5623b7e163f76c3845e9278ad37);
     (0xc4c24344b2db598d2b5eb1eb57bbc06a5f9e26a0bb906adb402ad25c64707427,0x18cc817f4894621af2d742e4339f5236ae75a2c3fb85175ab5701d7c85935e14);
     (0x53c2b7817dbed3184e5ed6f750a869d301769a8ea59be3cf9d11cf95b4155aaa,0xcd1cc6811393c412e8745a364117d4b439b491ed4f8d324823986353ff7601b6);
     (0xb5ecf06c958a5c1f0ae0fe945df6871a1eda0edf6a4f59ea6bfdaad8a7579c26,0x9132b6f31f34ea9ba04dc35a5d2af2637601ab720724cb1bac830cd368e8a9c3);
     (0x0271723ee351c8e92f98ac5cf1e0115598c2c306ad5d7359084397d239134584,0x8aa8b6797984d534885f68493e7d8bc58f3a9a4f7bcd222bb86d75bcb3fffe71);
     (0x790498e2cb79cef31caee1ae06ba97ebcef27ed56f1104334e06aed8a67adddf,0x8154ef466ad17e8c6038dfa6d234bf01c6a36312a3cd39e42c4e811d30927efd);
     (0xdef20e9f53983f8377d30ab2baa4f1cb6ae17bb977a54ade4cee64c581e2d16a,0xc697e92a9f4546842da536a126e19dd6a2b3e7df9f121e94b45a4741d0387ac1);
     (0x6128dedb8481f20f90e0af7096d5d52b05375e5af020edb5ad86d0c0af8e0bce,0x336ea71c77c1370bdcfc11c69a99427220b99ac4df90a72c7d7e96ae407dc2f5);
     (0xbb93f55c6495b52b388c82dd520ed5e3eafd338ce31dc52ff80f66e58d81ca02,0x04cbf30303eb0e9f779e26c763fbd06254a1dd16c712b67a6bc9324d63c2a338);
     (0xbbaceed1afdf40d2b15e499370d8a551cd0abe2db433a7e80f4f5e743facb487,0x0cd8cfccacbf81aba6765da180fea2531572b489ddc2d72472017f8af1ddc90c);
     (0x53602b185639f1585690e1e0b97e072102ca1bb75fd9bb281b0dc3621f6b5daf,0xf04f5add8411c7c57d6c4782c79dc820fb6f48d65552871378db19cfe541ec7c);
     (0x1000609cc05f5516ffe57a5d4d10ec2d0d1d6b764834f4c1488cea1791292c60,0xd5b88c56d02cb554bfe59c2f59bf84fc9edf6bd67e8ac1223ccbbc6ae65f230e);
     (0x4f5b6215dfa6d3c4d75ef8be26e2f8ddf6da98be194ef8d3782d8755ac11fb37,0x89a38a715df905a8e5a9cc374fc6b9f685bf57a627780175ae0847de73114705);
     (0x477591c71291b7ab76b69a790229d686ca46842956f3fd5752f415bdbff7abaf,0x3232dc807c3ce76c1b659dfc5bf2a51f77b91b9481389941e9e03fb628c2a2dc);
     (0x422fa83602aeeea8640298c22d2d0e141defc06512131436aa8a778893b44adf,0x3abb13e2d3050be5af220e79d66a0f915a24b543e00b35f98dd96e17034fedfa);
     (0xc048c2fdf1ea1e850d91c48dabf70d8ba3501ee3f463d752a33daa1fbffeda05,0x5a91937916190696c668e00727fe1e78f8e843c64824c2f2ecac592e8a620174);
     (0x3f14dede598800a47723e24a7277ca6da5ed3aa2afc22967085e97f19fcf6a02,0x7c6c3f218b723f682dbb9363b4a99020ec8c8faf22ec2e9ab7643a8fbbbc28da);
     (0x64852d6b870627d5ef431d6d5fee34725bb6fab2dfca1bca9a8a2e80611263b3,0x5c9951df6ded520ba43d946a06dd45044bac6cb041ea10a476079ead68bb6b4c);
     (0x9fe6f86afe7a002e7e5e1814d405e0aad66c37edb0302bdc5eb80078b57fe67a,0x3dc4931638d739ca4dba4723bab597cb3854ecfd8ee9298e05b744550ed7f0b3);
     (0xb039c71db270bb374128e857621f79c68b2583bf202f4cd8e19f391d53ea32f4,0xa84c46c5648873a820da06b06ca444df3941322d7e2c2ddbc2ea222cbc40f9d8);
     (0x0a3934dd4d482959a621ca6557ce7ee50cb21a2e87fa47363f4deb129f8ce27e,0xf9300e868281821f65b35a8f54d7cfd1e6830db0d0fcd07c4c358624434960e4);
     (0xa89305aeb19bc50f247a723401e3d1e46f08f89c859953636919a549a25f703c,0xc1898224074715ea7f0360680da25efed1b9579d2f47f2a5b0ddfb5f24d74a94);
     (0x0d1c12c8fda00cce868c6b8d5cc4fb9865f3b193802af628c03187c8097ad67d,0xb13c5476509d5ce1fc6de87d5c00d8c6c6c2bb3e9bf94323477b3d44652c27a7);
     (0x0207b523593c419d4bc85c5d44550263a38b5382fa72a11ab458c18f0c6e1e57,0x512641328ec4ea265abb0410c56057d6fe6b6a8f2fc6ea13bf5a27b85d2c0bf9);
     (0xe9d9e1182ea987ae3fe1fe03dde488d6c3ddde31a412fa66b2d16c448e962678,0x8e6b8e210a88e44988e2a759c0ab5655e0af5426f05cccebcf927afe9460f98f);
     (0x3ce49fc3da080f9dadd2771c2a2b8a9273de5f9a7d0e1bfddf4945a41b0f4f3f,0x02a255acd83c5209ebae4dbcd14df17f36c6a6a5a37fcb286d561cbbbaa685e2);
     (0xe0260680421b683864f12a22612d2b23c6c938654d7e9b817eb95626b7c1f35a,0xd93eee9c5d52ffd29c679ba87934a7dd8c3297878d203987dc90be981df15f92);
     (0x633b0b98fd5a050288a6f87295ad2320d5b089cbf830970ef06659683d44d7e2,0x6b7c1aaac4bee8f23b8b235b136b68d42474a8197f1bba138745679697de971c);
     (0x49f99b806e0487ef88e0530419638b9a6a4d1c28a25b648e4317e58e5e8894c9,0x6fa7c499fab79f29bf76209569f229fb4c54bb6b2d4b40598fc91182b9a483d4);
     (0x22edccb36b55277a1dff5fc9ea4784ab54e36a4dba655a8d624adaeb60b2db7c,0xcf368a21406487fd8b6f3a3652b6b658a1a43a775ba6adc2da9f701bd378ecbd);
     (0x20b1c406796bacd6231c63fb5075dad174d1eb18227d80f3b96d9befb6774b3a,0x4f83fbd555c9e67db61f04f7f775f3af2f3137ce4c91f92e2cd9ce16746e3338);
     (0x7449e618cdfd5b7c44765ee2c70374b337c8abeb8e893cab02e491fdc93ec426,0x873f2eb7bbf2aa5c422434ef4ebee0e3748918d8ee7228667904af2b618c2676);
     (0x24aad8aada26178985f5f89f0c1219a7bfccfbfe9e10187cf5f2ffb20876e693,0x964b41479d7ddfdce48f9d7429d5eae749d506b77cf9b9a87a83319edd02678c);
     (0xfc58e3266eb981325fff53a8324ce07ef7085b86e25f7fc3a928b451d800e70f,0xe86d9ccf3a4cc1491e096f3516f80fea4f7580247e9a870874a810d088fd54c3);
     (0x1fda1d3d78d9ca3698e6db360962cb6ae86b549e61e0e68d838d075e57af2b9a,0x6baad6eb7aad9ca6265daef69476364a5605cf0354d297b8ada8256274f24e72);
     (0xec4e015fea0d1df92b72a8742ab0e973d1a8a91b49e21f6cd528ccb5f223af8e,0x261b75f9f8e0b7bb009626b635497e21c292464b5862a9bbeecda69643f1fe2c);
     (0x04d788dee289f1a6b729e751d89283cb2c5f08761d4e99394d31dfcfe33728fe,0x763b347a772d6e982c06e8e7901647d2436eae1995994000e75051311cb2ca8f);
     (0x66186d5cfc12541c4bd5b5d0597095b0a8d2813ff5cf58a9f1e4bd7db87ac176,0x577eb16b45f82768e8441a22ac9822a4c051cae61e13cad1c2e43194b2c9eaf3);
     (0x29cb0e611cba6fd90bb6b0a8cf1083acc1e41fe4861f7b0ef18afb916651ce9e,0xf2b7ae4d73d86e1d1eee8f5f09ec933b9bc053681d69c0ce097269e7e532b70a);
     (0xfb843c5adbe6e2b4c085cebd868ae958907acee9383d810db43c10e36c52367b,0xb0902af48c30b68c5d829f241fd29b66e7de4aeea6d2b12860ff804260142187);
     (0x1b93d82c3e44dee3c15d748b8bb2326466c7edf328bc26333b4cc4b20d60f88e,0xbb64310bbb4982614f69f049e354cf139032eb5f08e36b92c577438eeb3e60d2);
     (0xc65d1d47620d749f219dd8c6380f4fa89e291b07e7d011bac51faecda7e0b2de,0xa56887164ce4c5a7328b00b16eb10ec3330925c7680d72c0b0316846a0f31966);
     (0xd6650c438fb4b4a1b78f3b1ff27985d2b2325d6548e3265d4fe5286fdd0abe66,0x1390a97515b6781511dd45c0f461f456e624f5e0ea7c5ae9cc8f769a8e7374a5);
     (0x3633c7818bc52ee1382b8112012737feceb1445660aceab73a745cfa0077147e,0x54986466ef6c6d98dd0edfd85207955b20b209e48847102946c73eea0554c793);
     (0xe50eb0120ff22b9dbd5c7698cac7a157c19e48343479ec7c12df9e4a54bcfe59,0x5d28fb32d94317ad3df18a5afd1dcb1839827e7ae568733bc1fb7afca416e61a);
     (0x1d7bdf1c5e940fb347389f0b82bce3809bf8b216aa44c5256dd37f6afe907894,0x52c912e3e9050dec095158a118c0017b8e4671fcdd0ef44f8b21e742aa1487d9);
     (0xcfb6d70ace3b60256d72259f1e068060b3670146cd5981008fa09ef78555a5d4,0xf6452ca7b2d07098ea96d8653929c984b22c0533f86c8a11a1e6dc73ab9e693b);
     (0x1d5e5c5fd949274aa8933872298b7baf0c29b1cab29ed2c4d6ae7b3ee44ed19f,0x2054a3751f609d8687bb3e8b964c082e62533163945b0acca24a36eb98a54d8c);
     (0xd44993478c78fe092f76a22496bebc4fb8cbb3939166266fed7e33132289487b,0x567a443d0329da194ee6d04064748a89efcace9e13de84002bab10f6fb936217);
     (0x2e2d2920ab79eb9aa27b96700753c3aae961798e8e92c53f7e5a28efcb242e82,0x15977ad262f9a70d2c8b1d98ba0546a3b2d0100c3f20c2c71921732c27146797);
     (0x42dd0cc1b7f52c85da529ced3f78c51723e3324dfcd0d82c8ba99900fe4c5c43,0xef851377baa0f5dedaf51fff7ad5f50101e88f1de321ec4f31173525364c0241);
     (0x8c7eed95c726e4e97161244e99c8b184b373c45be5c929d7cb8822b3951c2533,0x374ec63746d0032c6059c4ac375ef1f33f312d90235e723aae878c07eea4aa8d);
     (0x97d5660f03a281358ed1d8d5a21f8ff3b5c4f3929ca2da61970bb98b750b448c,0xfdf76bbbf0c78bdacf5940cbf74bf4fc0f1413d125252daa443f29f6b43feb1e);
     (0x99294873f7b997fb0ee916198e93871928d63d6a42a5327ff83ca6d345efc13a,0x06cdad2df59d12acca6d9ad35bbc85c4680fbb5bb8fe81e813be9e9f5d5bde67);
     (0xabc82ac87b7c17a40bbcc12d7b8bb526e4872c8dcde09949d5698f1731273fb6,0x28bca83d243c5ae4808248207964768b954a42cc5607e9a739377becf7a4bab4);
     (0xbd6e76c295beed8cfbfce496d73bb7c3e7bc7715957fd4e644315cb206e7669c,0x3a9f837b64ad01522364ada2d20ed48163763753d0687053968c233328ebaa0a);
     (0xca2109585602411408e5e0900350c5a2b46d47a0b4c5513ab06dc674eebfe2b4,0x5d5daa097ad4c3e617f1457f0f4f78b033ac9c431ab10d307a138db1a4dbc116);
     (0x069a6e5517951f985e5b877c37de982e3c69ed41b869a3fd84473e6dc63f0525,0x37fa490601c14ae9ac7d97f1f6491c2173e9d9d8f2a8d0abf4628341400ab4ee);
     (0xf2324c68212abc85d21c6cfd78c690cc42c681870e338cea7463b0ece7e23d29,0xbebc3d94552c5553bf52c9a09669b8a81683f87c2dcb10ac404713a15eb44448);
     (0x977d3d21e18e8978e537f54113119886719e0ba750d58fd6157fa240c82983bd,0xe4ed10b4264e8bc5ae0ea7b79b4a23df5a6d6857ea9b719332fda14b4ef52cd9);
     (0xa4f2375a8a9e4c6559fe7875991e35e506ec168e4e48543ce0bcf138cfb06d4d,0xfa83b0eaee3f4c80cb523df40eff4af229d6536b7db57a0b756b626116e1e8b7);
     (0x4193acd8f0752a56e6f0b75141a59e418f29b9854b240e242d5b3f79b847afd8,0x70d13ee68a9217ae3a37d546b9525a09bc5180d2700b039d7954df4173a1ad47);
     (0x1a21569447d0d8970d2d467d7ddf1659b17511e8c975fe52b0b8faaf318a1a50,0x0cc8d25ce57c4f39fe4fb12da9dc287cd62f8fc4c68a8bccc61c4bb9270c4089);
     (0x43eea9520923a0c12f536710505b98d4dc750d0d9f7a5054a2bdcadd816acfa9,0xc38bb83c7d613185e596bbeb1daa5cf3cbafe714679ff469187881ea2e43260b);
     (0x4d6fd012df6e0d5fd6a349e996a1c7ce33f2b39afe001f169fe11601c2e5a5fe,0x6e1aa3a4f37b6a34b4d21e06b323bfc31196a442945113f57b65b5157bbd02ba);
     (0x7371beb6c2706f03304575ed025ec9300b17eb014ebe9043b8fdfa83399e8ab8,0xb9441c74473dc10175009cad1d66d7c75c4b3fe87d373b8dafd6e536ef9773d9);
     (0x7cef5affd01772b173984600fbc26af8b5767408233c908782d24a2bff0bbb26,0x67a2357bc6e3313732852794c630761250bbc9e91702af664654253f043cd08c);
     (0x784da6997995c4137db22a9b8466f6cd3b7d56fef9005bf3e29e3685b38d1860,0xce762eab0da8312ffbb4b3c9acbd9d8bb67161193971e278eb06e1ae92cbe38d);
     (0x170ffc5669e2f62d142bbb8090ecfbf24761574322c0b3ac05d1e9ff5d29277f,0xf63ebccab2d5cbdac37f0c57837613136e0c5e4de31fd3accd39799f22d92284);
     (0xb0e1f0d656738d236b8d491aa1fc77d4f277d6b5e9d9fcc3d6f7434c1cb00aae,0x6a31be931fa75f4972237653c72810785c76a15dff3ede5f9732ed2ea5282ae2);
     (0x2f7b5bcf2d423f5f759d36be21fa7b484b97ebd0625362d353d10a1fd4fa31e2,0x83cd53c7b47768131bd92484d12e720c089481216081c2b71b8ed41f1b74a7ef);
     (0x0ca27deefacd36b255501046b57ceffffd7fe062754168c471dc683d5751ef88,0x1c4db8d1f4ab67551de11bca70edee45fb0265442aefe832453323ba70a7d684);
     (0x04f1c54427b15c22b6e1e1f9bfca25a95babbfbda277437b023fdd926eef3e56,0xf2ca73b95b946acd9c66e74e57006c7f2093e6a2cdb264eac44c01069550fead);
     (0xe8713abfccc8eda8f3273fa5ab8a52e9a7a7bf2aa36676a445a7aaceb45aea30,0x4d24e03ba6b06637d48c0691d61285d2400e3b5bd0226aff7ef0f917eaf2fae1);
     (0x3783554e32af75780d3e5da994425464a21f7d4a353e4fe2aa81ced6e81edcfb,0x072e367f6ace1978c4e32189359a6d73407be4f294a7b115b6d65175aec0d28d);
     (0x3883ea51b85e2c88ecb3bb69d7c1266c22c1c2e9a9df01a02fef1b3c077e0f24,0x03e45f69d507266a115e5a3f417361509456afb17c40458b4602672c3a7d61ad);
     (0xcf754d73b486d2fcd594ec32c985ba145e4e0814f210e59c5c29fb363e0e062b,0xd7f2b595a78931498cf9d3e5dc3bea37d75220a9b972389ab75149ebfc39ffab);
     (0xf5f0aa20d2ff3fc5d47f6687c76517ae0e4ea6bfd6eb1e3a294605e814f3199d,0x5f58c71038b8ff7de2e50321ba0c39e23e6d3018593b6c72954fd2e1478b28a7);
     (0xeb1975aec4d87aeb9738e9c60f0e3f9b8a6e0492b36cae461529eb12a53205f6,0xa1462a28ecc4779412ca932f3c180b19510b8b1db6eaed9446c8e8b73447167e);
     (0x0d605b0ee982e6430d8813c1244f8a5419a7220742249d0fec8b972b76b5bf9c,0xc80ce7d6c7e1f45789289a458becab1a7a2a7d2450123391a959d5b2a22a7ed8);
     (0xca19f906a1db7f1dca27e22834ed21a16d52182194cf40950df1fc902e47af18,0xebd01835340c7d35240e64f2ee230f5bbba8bada34bcc7ea72013ee1a1038aae);
     (0x753048272f9c159ce34515f5f8463870702b3d5dcdb9fee131f9a36412aa4e3f,0x457f843c948ce3cee3492dca78e442dc7a2b68ba9a1d1899efc2857af747edbc);
     (0xdfd85bac5e4f23788f27e87ad944137eeb6efa5b38234bbcb72993f8fc055e19,0xd52e3a2bf5b66e155f2ed54be5bb4f1abda49b2c67eb527af03afe95f3142f72);
     (0xd5d60d8a4853772e11bf984ca0d512890b672e614c30e5f1aba0098f465b471e,0x1fdbd99d422d68a68832baa4c5c3ca652baa29969c353aa9883043401d35ea72);
     (0x1316bb2b1fc7686f32908c3ccb97a07f3fa554b34f97ee01ce8a42ad2c0a1f90,0xa0e796480c7f071da77936689a10d95c0fb887412800d8ddedb8f285d8a87eaa);
     (0x46fd9fe7be01bafbd8374bbc2ee485b48316c69fd81502f9c8b3193897f38431,0x3d11a346029bf21c7779d4abcd7c7110f0b27d7f6b0caf2ec40ab016d45eee03);
     (0xa602c48404e5d1a1e65e652695f2751533d25371886ecf4f1164f0263f1ba169,0xc287a6c175c024a899fe91570ecbb9a23f61cd9db3fa92d6b14d427e7dca343e);
     (0x6143ee41af157e0b76c36ee02dd6e967eaa862fc0236b9f43366a4261f999956,0x489e23650c762037a9d9b9133625af06e954321ef39d7cf8907e2bd65573fd69);
     (0xc29b803f67ff9869b8faa2e31e5b0362cceeffe541ded9ff4318e5b1976a23bf,0x7aeba91367ed48fe5702635337cd52843116fc25ac722c7274e74f993852ba60);
     (0x36c21674714c2557375bbd71310472f7ad98f6747ad37af2bca1dab42ba9d87e,0x4bebc3792f515b95e068d521980af644a7f90e731221bdacf5f9f8c3bc4ffae5);
     (0x862627119f09ca4dea10e1d51363cc7188d5f0e45c46573c3ff18fad5c10331f,0xbe09ee8cd6811fcac7c651346ba00794d8fab43ec7fd6e40eee5e9320845e9fa);
     (0xc3d286ebf4c954bdf4849c37fc759165fe557456f5abf52d887a3ece5b118fdb,0xa388d75b8229670a226465003c34b219a5ed647d94da8ad5064a77526983dd72);
     (0x8dc91dde090ba730ab4b69f01a752f226cc236f2bba23d709b6d0444f408f85d,0xcca08d7d9e8d6dfa67fb75fd4576393634301359e8497ed0232940574a8d8995);
     (0x115a09d6c03797fbcd350c54e2daafa0359509dd79054dda888ed21e747862f1,0x6e10624efc060b12b0956e649d65124df0a79a52508382bbc313949113ddfe5a);
     (0x09989d4fc951b8446ec0b0b3627b8b5d5c46499b6fae92565ac198a933739c8a,0xfa48b4b1845acb9dd1832eee6bd83a505addd96d6034ca870986e4b5be3c779e);
     (0xf6e38761280e9bb6c14fee7a210b4e8aeeadd9228fcc2b19327b48b66dae9a13,0x00d6f1334fc062efa94dcf874dcd5a81953ea687c0571cafeb4e9b6cc99d4ca7);
     (0xfb94f794c12e2f8b7b9c301a7fa10c8d39bfed3ef296f217c7e41e780b72996a,0x885087a80bd980f72f446b30ddac392d204171da0de9f50163d96ecd96dc499a);
     (0xb3269b1347b02ef384f597037fe4d5df60112e2f93919c23072533c06ab9fee5,0x3222276614934632ecad1bdf4efb8c7746d360eab623c72dc38cd81900e9f26f);
     (0xf67af6bf3166fddfec512adaad7e80ceb29c208df79c0b6587d69e33e5e7a42a,0x9ea16e9ec00a0c71d5b6198ae35835103b5a423083ca5bc6969acf07e4964586);
     (0x78b7fe64afb21ded563ff5710a6e05b551cc3526cf11eb71d7ef290b72c638c0,0xacbf6731f15e137626a048bcab1dc6ed172cf2b24768fd364066f962f5f3b82e);
     (0xcaa6196dbe440529d0c9320f5be301ef6a3f2db0f950938e1b5e0025c924cb43,0xa88e27a3f26852a7cb57e52078291d242fd20c1b749d3d8ce6a940b25d2193b8);
     (0x553991d9bc0d495f6c852ee0e6d351f6f599e6db452777c8b7b43166b645af05,0x7c87eb8066c1ed504c58c62d4dc6c05a52b96a2d211f1f10461fd7accc4a698e);
     (0x2447ccfaa52c31160da99ef75ab3b3be34b061487cb39772adaf333e7f96bc38,0xc4cd29885ea0d0816e0572e9770d24273818e1ba555fe36fcec963108b07650a);
     (0x1185a8c1955d0ceaf66b83143e9cc3cf8c0434b5f046a62008b386d8d20d470c,0x58f9821cc4683cd7b797deb807db54f8e1dab3e3fc51ab735898845d3d644cdd);
     (0x13c9079b29e701679bf1531b73a52aff35bfddf0395f9beaefba83b98b25503a,0x389c68e88f6a5bec9e8ab0381ada85c122d2a1ea18a874bf2cc8d05cf82a1868);
     (0xf6dcf4b0515f8e3835fb6a2bd341c2cc0fafa6ae94b2d5e414b8d90d6d623323,0xc397e271b612c5346debfb5df24bb51ae01fb919ffadd753d05fe34cfaaba4ad);
     (0x18e8198661212ee6c07b135e23989640b13471e73052c186b9a6757d7c2e9c44,0xc74f5ed5ba8f1026dba1953987fef66c5dbf3eacbe6980625d963697e56dbeb8);
     (0x7581ffe497b958a77e4f8f0a9bb4c5f6ef68308a8168791236179a23066002fb,0x2d5839669e065b604e7a23dd99a06ae48b12e720ca2ff25b397d4cfeced5340c);
     (0xe7f732378e28312739128805d93ce8110749eface35214c51c81bac1c6f8511b,0x589cf9f7b4ed46deb99b2f035bd4f7fa8a49b416035dac359f2ef8495a9b6f0d);
     (0x2a4491f2b8af0b30571f057634a79c76f669d941b6fc1911692495f171e22b49,0x7661a46b783259d3004a246ce6a0007c346f9cd692abbcc00ff2251b8122eab9);
     (0x5474976215e78b1585be322ee486893c7fe129d4170aa1d708a92bb6dbcf2b5e,0x0ebfd30fa97a65fad6d7e2ea59a5e49852a65a01fe65ea688bd9a4274f0c250d);
     (0x300e2603d57fc98208a6f16b2fd57c8c22422e4856497bdb319f38d88668bc6b,0x848b69eb3642e224b1f1972cee65b865a125b6d81793ec7590991d052837de37);
     (0xd3f20a4665022cb517b29560e86570bdf52ec6705440648f3a4f3b98871c86db,0xdfa5c14e7b9c4c34b031665f1d2a20430a8efe7a66b87bfb85be34c5c5910029);
     (0xa9c98a4d457d69c09cab5fe36183d899bac78142b5e26802c731761b5531932b,0xdf7bceb6ea7ce1c9672939ab0ab7a4ac295aa26c58535f644ce0b82a97f76665);
     (0x994a3b550dbf18c79c1516f303356da28995ed74ec9f01506311a745651737ea,0x70d7c9afa04edffce09f03933b7a63ad9db935de1b4a89a2517dea6949c7c328);
     (0x8e6d7730228d455351373bdcfa13c6278135b7baee69f13e5abedec15ce67908,0x6dd4020a8cde931c7c16ec539b53b59826e91a31bbd2bd7cb1543c5014970870);
     (0x080654925de6b688e5c6ac013bc550459130ffecc988a0f324abd442b65ea473,0x19ae6cfef1f16f3cf3af3a7e299662ebdf0809d9f551ef7c977987fd58c9689f);
     (0x4620be79ad0d9837ef090e5b6616a26a7f8beb205738e57041cbfcae387c56ff,0x68ef05e13d473b02ddaf7deae07f770191c5c45683d48f238bd6bb4b65de94c8);
     (0x9dd5526f844e30211cdda59f9bc6a91f352793d0c5991027eb9e4fff3ef43a5f,0x33f48ec79bc6913826cb3a667f0d91f94af4be259eb4d1159a53d6363a233417);
     (0x5fd54cd5a024ebaae2de6d0dae47246a3bdefc81ad36dd9478f27490f56942dc,0xc8038a6d1261c23ef6ebb574357fa0407873cca168b5310819e5f10625b484f7);
     (0x2725a1bb007e4002975a75b3dad7fe7ce4142ae931e0ad1a69c6e2ee25f5bc36,0x33b1f3775af0257ad2d9e88f9565f3833a8b0c23d96358288527b4212d3bdcef);
     (0xeb1bf70cf5f60483e4ebba027954a5c0afe25d77b972baa9077c4341bb9f2bd1,0x711d9f17ea0b638296d0ce0af9808b2fd8a53a1cdd175e584b4352403cdac368);
     (0x15c9db28ac038fd47940ad72f3b365010b52a467a022dba264b16ae3bcb5563a,0x29b62306275c21aa841aa4c2df93958398cf37d5e71520c77d527cbf39e96d76);
     (0xaa2ee4901c7a5277f171e7a90f148dd4af52406bf0067f4af2bdf690c7f5acba,0xd7164a9743a02d4bfd7f47ff05768aabe34af2e697080e52a1eda77c5773293d);
     (0x34078473a348e659b3d6229fbfb0cad58c096cec5893b32b6286a8169d26efd9,0xe049d37cefbf41014b87f7512def04a521521ae9452ef6a1e99b41b9962d1332);
     (0x7c3e8dbb7ca426134218449c3b07d39785c4d5bf2c74b182a9f20ef3925722a3,0xac3346d3fdec54f330c3444ff6404b5730ae2f1a490234dc709367a64080f5e4);
     (0x1c1a9fa5bb8cd114ccdcea645f3fa75a751c6f1c0540c2544995a0e13c675357,0x3d9a0108d8482ab58bfc984916af905c581eb4dfd12ff404345485a68eeb3d51);
     (0x0791048e887a34904ddf835d6818d7abe563c249a61032b51bff76f427c85ba7,0x7408a753878173d9854daba8442a0d171f72a28e84541b6bb601da57f18c8a5d);
     (0x730e165af208972713207dddbb6add530acc521209f44a9fb615f33c10a1daaf,0xbf1e8c44cdef8e4b2d62cfaab442778bd5e1c8877fc5db9bd03bf59ef1d596bc);
     (0x80133309fbd8db4b243d86e1efd9f025497cb64449e4e6905f5c189c44be14ab,0xc5fd7d2f8c4bf2ae7f0723b7250b6dae37cd865d9283507d2cf32059f4cd40cb);
     (0x1302f74b9fc0a04cd84c4731a3717e7ea769e218b2e5eb2abbe77200243d4ebb,0x4c4adaf9f838c2faf2d609a250a4ed886eb7394c6290344fce338a1890524495);
     (0x03d0216caf877505ebe2e4111800bfb53fa23287a93a8e46bd453cfff206296d,0x7f87d90ad79350f0805460011a88ee6ff7dca4d6c0bc9568ac380350296e8bd2);
     (0x461192fd594538b70e7ce655a15b58def20ed629b8256ab075879b64bd88e465,0x44f4f1c7d891dd66843ccc79a5c201a400d2ea33a0b383f20376a5a283830aba);
     (0x6da2a475be58352ecdc863859ca42641d7bfeaf584deeeb116561863df3274ef,0xad3dfa5c6bca928823cc51e985898a05a8be36b9b6a0ab2dfaefeeadc2dea77c);
     (0x398ed262b38c118118666a75e462ce53920afcef978a90faeb99633a1918c036,0x2163491d12925d8661686e334cda09e4c3e43bda157e26eac5d46273193480e7);
     (0xb7be9dadefee2cb11c6e4de1c42cb20a5b6c9cd58f3d9c7d03aae0b006199f50,0xc4636ea82e358ba0c91d578cc792a04f30f5c467daeea506873dd82c6e5b6de9);
     (0x51feba2e9f9c33c51bc3efbe257161b0c6f276142875bdd5a7d0262e602c257a,0xdfcb76be7a38467f315eb3b1c43ee53911ace87aedf8d8b9ff59637a8ed4ed46);
     (0x9a1ca3ffb2e294046ace45a58f4ac062ba299ac531d36e0f63805b5288eff91d,0x0ef3785ded183cc22d1879d667c1d348c9261e3673267fcb062aab6211e19475);
     (0x167d865dc2a790ae8cae6f3b45bde6e9b8774295c64220f56c8f2ef3f703cafc,0x1db76b1276e94b4c24edd1dcb6eb1a3e3866c650b49eed05468ef2f9fbfcf287);
     (0xeb1f75c611ab59d6a2efa8198b9ca69b38fd266759f96947f673f53366e5ff1a,0x5b2efa71d9d7b41984080df37d2990b6af00a1c94487d913ba57599fb2e6887d);
     (0x94ea49a6aa57d5d0d94dc8862adb8963e36cf8a22545c73952575327a8668938,0x9f90053484e8eceed66ee1d9292cfcb1f9a103561f8c83e64348785f00ef9b6e);
     (0xfe2ce233c84653a11803c51de503d5d4c643cccea8eab1e3a3a2e5142808057f,0x766398824ed51dfdf237d371236b683f7f7ae9652e2d255bcc05d8bab507666b);
     (0x5e5b6d81d7edbaa8f288438035383d8e109d5550038f545367f18b7bc5d26cf2,0x363e1538684cfc188c5452cf5ee59f634a9cf9f6f85576c96591bf440f62b42d);
     (0x81a8d1d1491944b8bfc997219de0085a4c4410286a75fb81b8492fb0c1465bc2,0x63414a3fd84183bdd6c57740f40dfd271aa426d014d12a89b5ff0ef9f1782e68);
     (0xfbf74caefea00ab88c373f38233de6cfefe6791c19c05cae7b46ee23b6fd7ba9,0xf4644caec27f642da5059215c1b7318699922062816f145576c5e08a05bbdf23);
     (0x99d28c359087fefdef05765e6330148e0a6e39694479501a4a7adce1f611379e,0xf38b8267bc68063198d4f36c9083b821768a4ee23883d5f224a439673ee751a4);
     (0x83d7be36bd0e0ab899f039044d5fd7ac292bb6f21e3260c3ec96b20ac8141ce7,0x1b17083d998d0f24d6a444928bb57060924b487f41ff054d4628143a57779df9);
     (0x1444376d35e0076f99f2e2f6c79ede040d245c8956caf02aed4298bea3e60c17,0xac19630b3c8a2be10c9568e713937f34c404e26764177bbe21a9fa00e3c24bd2);
     (0x8e20c881fd40a93b71dffa7bcbf0b369bc6703e8432bca71651cd2374ec42a8f,0x0ae3294dea0f0e4bc51f2ed760554112e8a4e4774ae08ba03b267ab167ac83b4);
     (0x91f51db2531d50050a3e369ee8332881f18f1b1fe2d5227f5ebc81daff67b0ff,0x07b7553388349a783e832ced7d4a0e72c7a2c9eab24950bea09987362d0b1fc0);
     (0xd731011e0855654bb3e5ff25a1ecbba443457a4a3f4c8d40801ae921a3f3f62e,0xe3ca8d1cc60af1530b4414a1e33210c4bf1b0a59ff29e28a45ba20863e33bd2a);
     (0x92cd9c7c55b2366bc066f32c8b444572e023e69c51ba733b309ecee377095da5,0xadd0a238d8101d78cdfb974eccccdfd7572f45e68a84147abf67f3e66c31a5e5);
     (0x90a9e01b6a575fbdaa1e450cc8ed2721ca13a7971770eb2bb1d4b1bcaa04c72c,0xc393f09b6a250aae6eca8a0ab263d6d4cecc1cc093e416a415d75cf2c789e057);
     (0xb619e10b1010c808b919565ce7a1898f6584a082d830d23aa6a0a47ec373e43d,0x2b370d4034ce2692e8318687163ea3a648314aab85d167a2e3971fd40eb6030a);
     (0xa8d6e1451bd1ae090c82740940a7222495572be83758661dd451c1d4373a009b,0xb4c95a0442f45d4cf7fa35988a4f027406173c515e2eb48ffd523f31b05a9475);
     (0x5830e0bee6098a727b4ea229923d2e87a07b22dc87ac73b79b11b40db32e0fce,0x1c907ee7b032b4bfb878f5089a113f7100770aeef7d2dd094cc934e07556ab19);
     (0xbc113a869a2a6c3beede017a7cba4f243093e75e9b0bac0c207f142151fab5b0,0x616c13d8fe6f756a846abf0e6d5404c90676bba99718a5adfe0008b0c5fcb21c);
     (0x9d27d7efa87ab1cdfdc93867bbcd1f3e517dc87e869ce543fc336af10fe4ff48,0xd733a0e2f3b94f35c97c6c015ffcbd412ccb0f4a2ab47fdf34fcc03661100e78);
     (0xa43f40cdfedb78bf487c9c4af17cb5def18cc9a964f09c268560cb3fe82c418b,0x3e33d3657cd67106be708bc8ac44f6b62748262413d0aa732f70fcbed3f64276);
     (0x21e73766b72eb9a62923d840cf9686f7add92d60ce847d692ee1c7a514d237be,0x65b4d0c83f110fae5809fea91a2edc0bdbae59ae68672970a32af9930ea7b082);
     (0x12d16935d62091da5f82a92f7b11cf8af82364d25ae4f8e57a327de987d425a1,0x4144305d82c9fa3bf5327f963217a2f5d0ffb28a7329979909b45889afb001f4);
     (0x81a2ed4b304b37a6de0915bf9eeb61bc5fc4b85c506bdb62db28abddf846f703,0x5d0e1759ed7dc065fc4f3f59ea3ee20eb90ced226c7cbd58f1a1adb4912db07c);
     (0xda79aea77207e8abaeebb27fae80e7c44dcf63774a42f9378ccf87fb9ce3da6c,0x737e909460527a97b61f210db49410d7af3ed4ec6db2f2fc93375e035953a653);
     (0xb4aabb53df670922fff65e0ea89bd52354bc2924f8915ac71cb6bbbf28df838d,0x895853d09a58189a6de5caaecf995b0007feb96977f4ce8d8a5d18a183b815ff);
     (0x0948d2fc8d64e250d205b865d3f675ddc8639ed88a3dc98f01c185b10e74bb7e,0x989661ebe196b88d7d7aa915074f93d546e0db685af1cd76f8cced61ddebd4d6);
     (0x2e65dcb91fad667b3db2baa5b77656e225e0a8b6bfca57b35615e80ee86e9ea6,0xf7948b448b807b8bd9318dd17ba5da74342e33c427405423ada8e279c9eaf8a3);
     (0x5674403e6caf43785a0944f0dcc36d2a6a91bd25dd28f9fbdd0b59de7e51c294,0x42cae1749466742a8e2415b4a41f5fc102d85cf27719b997a66c89529f4eae7d);
     (0x532cedbb4a8a8952a12912ade8c5ca3877fee05c580c9ba8cfbaeaa89486d298,0x2b1c9d06ea46040e5c13a146a2fa60cddf14b32e35e6994de68b1c15e7d7154e);
     (0x7a752a4c899964894f65bbeb8115554dc3a0729d8eb394a56e00eb048cac2b04,0xebc7db453447689d9769d3b4777180214c915f1b40a9967107bf418e2e56d3a4);
     (0x5382361e4521a4f71f787c21fe7625d378b687dace0df87a3e7317e2bcad7528,0x7311db8781623eb695bb8f3657360e2c4a46fbd91a8252827dc65682e15d816b);
     (0x830a340a8bfaba1ac74b366bab54b205963b7c04ec064d1cba8643feaae20013,0xc911ee2f8a1b4d1f6afb99dd1285f7061fb6c7630d4b887c2b10ca3888111b73);
     (0x43df080e1072cf1bb354f1a2e8f01eddfb8ec1f9d457b22a2b4bf7d65d9137bd,0x44626b9dd4343c3903797077f41e9a6ea37d304938c4daeae2641d9f1b1238a0);
     (0xc0336ed85f04d96d70108c040d641e90aa7a221e74f1fe946adaa976c573a611,0x4efa7644709aa9e5a9d145eda3052f21d504aa5df37412107e56687a6df1efb5);
     (0xfb073fa89c164a4b8fc646872f10cb0953a48bff985933340fe33749161b702a,0xa5c18e0a66748a053afc4139c822838cb97ff87b17f176cde4c4120a346c588f);
     (0xe2df21d21e967408976b8b3f572de3d54cc7eb9eb5ab6a84ea445ee87d89db00,0x93d39df6c42fbee5015a08881763ba59e0502cb5a2a146c2af811be0a76111f7);
     (0xcd50617f3400795295572818293f32684fc2e1f4775d7b43b2151b6c01a16221,0xbc97cedd2cb0ace7e9aa2b76ef066561bb256f6f3bc76c3c140b91645d9056da);
     (0x939396ee382183c4e7de8681ca2d6a3a9098c7e75ad7eae1702ace95f45dc8fa,0x71683efe14fc60fd63943d21308cce2ec0d82a7c3edcd8a6e91b12212873acb7);
     (0x73cc1a302a85fb0855bc47111dea9aa1e809f09135cfeb955f3809faa1d00a39,0x0e8f9299a5f52bf3075a832fb4c0767242a38c6d7c942a4dcc232dace9bc09e1);
     (0xdd8803e53da5fa51752abc0ed3e4e77ba857e8a7b512585817199b802421fa9d,0x2eb88d5031247717306409bf1b6a080a50a6e70c8c5926f851965c2b9b26a2cf);
     (0xa42a5d0101a16b13884cec658a11d348121ae417d14d655a20ee8f97a34e4089,0x9e121fa8ec083645739bfa2222eaa4767841015ccefae423ae8482eeba7d5d51);
     (0x93b6fff57eaa5687efb6d88de38334bfd4f9fd50d2f7e3a09bde7703d3243b83,0xcc95dba745e128a02e46b6ff7815b68f412f3a753258844b6543863b9867e5c4);
     (0xb0c912001cfb468bf88ff44c74b97622275163ab6ab3467fdf8319294d1fd549,0x763f1a7715053a6f41c4a034f4cf20f3a88aa995acf1cae9021d5b836cbba021);
     (0xfe665e059dc5bd112f8e30428a99dbd1e50d41c1a8dd457686f4fe44cd7d9b10,0x4a2f3a6e4f6847252aae7f6c3b89da8fa99cc8115ae851729db2f997d3d41f7a);
     (0x73b8f52536cfc5c7a5de52acd011a283c485846735ac5146a2b28f59ca96ca91,0xcbb8a68c0d150948a8d5c412eb0e982055b998f8cebe3bac3fea95fd12ce32be);
     (0x731258d73a5473345aee385cc0b38e3d7564ed836bb3773911f419704c071f14,0x495185d0f85f60f501fb53365e035f49166ddb3666c699b61cad1e65e2e0506f);
     (0x6bcb84ad7a0903228256b552de4cd34c1ade707f61ee70de7f3c0a0c8e338263,0x566490a16b15ef4f08559814b0a8c838605babb943eaba7d35a457b05355d913);
     (0x363c8f20c7c617dfca15f4362c4b5c01c5b0a3d81b968bd423d875f1fda21372,0xaa0fd167d5c13c865b39e50738ae7f5b4df5cb2d638538268fbd6c7ee146b528);
     (0x9fd9a67cbe6e342b860f7e414b0b40523c9def608b707e83af5e0fc1934b4203,0x8f3ed2e77ff3e8e38588d1ce08c3f4c3a88d4a59c8b63439971176ceed62fb39);
     (0x0297107a0f79997a444e277449bb3c99d4ab2184f5c503049ccf46e4e2779079,0xffe15a9614c98e9b2b1a4175a90ca78f3a7a14213bc0dd1615f281a02cb89558);
     (0x3259ea85a381dbd0b883d9ac5e2f0ba80cc3dabc68646083fe014252c03b73f1,0xe76cb89da2fce25dd6a5a3e6f97eaa3502f620795e9faae4b6dc7efbc6cd5499);
     (0xff83da6de4fa54235331f37a910646afa62b7886371c133ac2fa6f35b07ee046,0xab039ebf86797bd8f878ef71d2e51872fff40c76396be70a718c57b444b579cb);
     (0x2f27ef588b22c660275e3a9b2e3121bd48580dedb2d7f73999d5995b1a996184,0xce6412fbac5d1d84a55551280d49fd58fcf4a8cec7b0f467ba810ee5ec5b2689);
     (0xd1f424d664b71703254ddaa395378c2c1897f0486048a7414b36392e836b36cb,0xb173ab33e60104848e909325dacf3431c7a73e75796591f762f7bacac8a748fe);
     (0x79dfd01b51eba83762285c2db0930c50609c9909882f030b1d5c75b127fab0d3,0x90926061ffde3ca355a3ea4eeea88dd027fd2dc5401dd2f70af8b3384d934f37);
     (0x2d703d07e8d65070d876a820c83224a6782e003f21c8afd9502eef66784c979e,0x888c11c88fad86f1c7e41c737ed138df713081f28fb1de9cd9c445f641849894);
     (0x4f3a7632dc224dd7ac5102e4d6df11a3c2078449b0592c36accad155c49a6fc9,0x1c322f5ef12422a551ff31649ccdbb9bd7c42f4041f66fc156e0124f32dc182e);
     (0xde3a5d09d80856cd9ff83986555e2c6ba383d7da50bcac6f0ca2c46e54f16320,0xbaba75e64340597afdd88f31807c0aabeda0a7bb4e4726437e4037c13d5da7aa);
     (0x53df59a8adf1b16a5fe9af41b164f2c4813fdcc20f97700709c909a8eb71a5ca,0x2593cb670b25904f0410121745dd2bc1529949b1afde127c208fb58e155f214e);
     (0x818fb70f0b9475f6a74153c7de0fca3843c43ae87f79ab4dedcceefccef48dd4,0x57120c7665d3f982c9db2f3009d796de86ab6fb591bfbee0278ba6712bb89f32);
     (0x2096d254b91ac35bb30cd8d88385563cbcf3716104aed48c8804d7df84ae646b,0xbd3b62f5e5dab0d00a05290e36eeb258f4d5156ccf2042c7805ceb21431c2ad1);
     (0x8635f1116bfb994c3ea89b9e38d9a7eccda1bba3fe3ea6a9fd0bf328e5aaaf28,0x73a4d36caeff7d8947d1c06592d1a47f29af3650d6595ac65c7233f6e5b91d95);
     (0x2a41675470fca6462a931fd048ea20767e338223b00160da02963e27e9b8d532,0xa9af1173662fa7ba7ff7dac8daef16163222f6a09e140c783b6d1c4b2da0e5cc);
     (0x0a9ec65ca4e1231cbace90f2756556087ece03111d4ae04ac9846b2a95f72f15,0xf4cce8e8feb4bf96e8214c1e30117c660d298c9101c67b3360611d896aeb1296);
     (0xf6a8b7bb2acccb60f1cce3828d7c2a497a7b8a75bb53c37517bc828806ad65d4,0xc47ef4a6780d04e668a872758807232b318f00c59213df434da7f3b633c62729);
     (0xcbd64542e0f32136ef0114ac3a9244a27c3af639d2b3ec0f27317729eb91aca4,0xa44d64df219da1c619e09e404006383170c840c7a1c0b11e3ae03f0d7f647e87);
     (0x4e46065c845c753bdfaceeacb11cd11a4c306d19552add55a314154eb82d8089,0xe817e24803320cbadc016a1cdd62c939caf4ad6d5be22daa42733a5a429d31d8);
     (0x5252dbf75b02bca4a0a863223a68eefdb42bd94468db80d24f3e45e41a5b32ad,0xb4aeb2c01c49c29230ac9823e93ff2825306dde946a7d6d2e648e9bc93c30e36);
     (0x9f523701a7b5a549ad680a79d20ef723a19632d20c95bf681829a39dfb73f748,0x053314ac8f59c3a072b028e0fe0964b541cefd0c6e8547122f1371d38712d37e);
     (0xf887475a6e9db551b5ee2a1915c5ebb8e93ca4e4caf734322225039c2c0d707b,0x3a4a06cea5b7b9e8e41ba0dc54521fb634a808e4e3535b2de272c954487fe397);
     (0x9aa221bc93aadbc32b86341e693dd3f854cf960f7d99281e23742636933e3db8,0x61f14442fe0fa0d347dba668cde80c4e547c42770097674af9d292031abc5d70);
     (0x1cf022bd1902ebd1debe65a96c3917778f77d73fec7abae4675437b7a9ff8c24,0x45c4bfdf069fdb9713c1112e5a5479a385e3a7ba1b4f0e64d68b0507e1554f07);
     (0x528130f8f184dc7b653f90fff2c5f983a23a8125968a0b44a6c50b452417a41e,0xf8b837e89df0d62f87c8c61e712a78320d28b92fd9595ed4cc818dd67519a750);
     (0x21fed5efd6c066f9bb3b04ae97d17b411891b68f8b4bff0df5742ec623757bb1,0x8e71bfd60493dcec61c7922288a5ae1b9046cd496ddb6f5ba63c377539b33e99);
     (0x9426021ce9d79167166d6ae46169c1a11a2609d1c9d5573da4743a2bd63e4b1d,0x48fc596991054ae129a4103d7d107b86132f99e514509e5c7e9060884534391d);
     (0x220218c48c5e5eb975ea8c81a2ea8a1c83959f1a75ed3a18bd2f552782f20199,0x5553f8e1bd6f3266cc72733d463154b37c17f63890348daac5e744d84ed84969);
     (0x2598f37965bbf156ed0d1add358677ae0ef2b8adf24b6db3a7a7798c4d71ab85,0x9c597570067e6c5e330c677991b5ff717abca32d4182eb4cd1a41344bc38648b);
     (0x4a9b43beb864684bd37a87f4b69a1771227ad2b2cb38135588730684b2105989,0xc3f46fc46dfbb962c7f4c2e1a14c3c1338f38b0202f4aaa8baa80d454c4b83ef);
     (0xadbb8f4b5d6293531c97a3fd79332ef98e5bdf1429d6663c253f85b75b319d86,0x2fc86509d52a02b0649b4193a6a64a26bf574f35790b5f62212a087df1a27ee4);
     (0xfe67c4c740f2e2ae07b64d2467084b9d7a7f5920e84d565634000897ec3a27f4,0x6c7eab09c7b0e85f07df8df83feed86b62c298cd4c2c9c6c7c95bf407dc9c4c9);
     (0x780656451e9a0369d34a1eda8d54464d4fcebdf88d39c8f50cb47f2b751a7b9f,0x2ecb24560917e525c609af82809d07c1747206fb75cfc505dd110b42f9737e21);
     (0xd22be06b1ea8da76cf44ba3f91d52bf3faafa5aa4c13cf3c8c151af7c84301c2,0xf386c8df918c2b47fcb158d9fb8c3ff83fba89ef274c257efacab94e7dbf0b3d);
     (0x32ba6a0b5872d1112c008b3116a830dfd3f50027b66b8ed1a5f0fba71f0d5938,0x37fb3497ab1bd0ffe9195bd58b75b61aa39f9fe1b6036c26621d513592eaeba8);
     (0xc559cf880b69ca4c4eea81a03842cd902dc7b4bccfcda5d9a2f6ab4a58d87bb1,0x773cf8790641d8586429abfa116c454d1602519a2bddba775554c1c6b257d6b3);
     (0x366887769a7d05e34f6ea9d9970b428fcedbd81112bdd93a4089f8351ab9f89d,0xb936085c1d7e570a6e3e8a46e5903b1319e51787e730975d28264992e68eee14);
     (0x5359f0e8dbc02d62dd78e326b5ed22b3a88d8471939e50351493166d39a48cb6,0xbf0a56a49afd1cbd8f02f924a386187b02ce5017a019d475a5b6f5a4c8e34b28);
     (0xbd2c2e2580a19ebcb91f131bdf40d5e31626ad3ba1e13289f844782e6fe24fc7,0x7931e817815f8f4eaef008c8a188363e1bd5d89fb4c1efb7dd8a6139123d160a);
     (0xdd299db82a8fec478debe1a5565b77c8096ec7c966b6acddfad40316c6bf246e,0xc5f0f1446eeefd44d51c0230fed528a8d3c3003aa0db7541102104e5a249f1a7);
     (0x1a174a9672fa78eb1109848c0cbfa55dd921963695a56a6759cf02c2e693bdba,0x6b92cb7dc940f0464959cd67bc6b0859af40980ab48ec0ba3b3b51e236cda92f);
     (0x12a946144023bd4887a6063ee60ab7c879914d43bbfa76865e6a764c88c27be6,0xc9c68d54a2ce33ec6742a2404107dba80dc0c69b9ff918ceb57f165588838c9c);
     (0xcaecbf41fb16802aac9813f1564c7834f4d8b45c9f93b5eadbf25064ec0b782c,0x63d0e1abd85f8b4d55eaae2ac3b1a0c1f6656c65eb47d9e80b47df01b41825cb);
     (0x405e001212e1d16ba3a0e92062abc8804a5acaf0f2208ea65cffe2307e0ddd43,0xd2ccb3ff039bf9fa68bfdf27c6993e01165e31cc5acd53e30208a916837018a8);
     (0x21871f3bb2b97f8276f7b5b332faa60af38fd08d917337815598c348de02b5ce,0x35d2fef012f0f7ff87dd361aaa709f542b7b61ab1751437b8407d54944f803b6);
     (0xbd431e1798f7ceae0b680a00505f4fbea67430e188bf7db0aa6469784e1d8e02,0x9a52f1ffd812d244405c2f36013d57c1275d3f7e9daa673e7906c049003a3fb8);
     (0xb215be64d4d34a5c005f5842b47408448bba985e85d200cba0bbd28b54e5c7ab,0x51bbbe2fc46de68c12d294d1978bd4621b001a345dbfcbfef6b67ae4ce67bb1e);
     (0xa862850502f989b875e8dcf4bfd201c2f01cc5d54ebcf5a3d91c9b34017546fd,0x138de079133c2f19f2ccafa31df8474d91716cbda9141713172cc2f5c4f3b506);
     (0x33bca7db8866fad8ec95b49b0984f538ba0cce3678254c84e0160a70d88e3d9c,0xda1cd86f55b53c2870942cae23c72c6342b4f59249143e5be059c388d5633d6a);
     (0xa1bf4534c2ae870403121d0437f624b4c42374048c0e6374788638260a91f5dd,0xf00952e4a06d3f5912f1737559df7458a6631b2cc94756a389eb17f1ea635c00);
     (0x90b4b56e28a3cd81dafdea4bf676cf780310dc187e95d93a58c9b7825b578828,0x1d1811363715df273be0b60966d4bd80a3b5577a6561ce02d651c7fa912a965c);
     (0x0df4729c83802d17af04fb4513d1dea184e2adf4a9d9474a15c04f5b0b1eeeef,0x7db55fcf3fdb1e0d96a0e651d2539f868ba903c2e7a9536664c02e6e3f8f8b2c);
     (0xd03fd1a9252c941181e4d29a804aff830b62118c0a31ffcd73bf64a432a1b3fd,0x6981961019ba2f2c12d090d886f2faa5270bd1d831f46a8b618a3e0c4c7d6ee8);
     (0xc9c466d508396790332bea1e4627d69b199a3895793b95f76f57280daa5f2690,0x9e7278467e734aead863c8f45bd459558522f4a6e4be866afcbf6682398b0f97);
     (0xd926dcde3e4f139968452e647ada402144211064b85a173064216e43cde60789,0x346ced31e8462945c71c07452cf8dc3280908badfeef8a6b9710435fb74c360d);
     (0x2b35c8488d1861fc046fe92df57db07006872d485aacb924b0fead35a3420cd2,0x909f858c2c904b969430575ab12a55f30a102a1fe04bba394dfaeb15839b1e09);
     (0x1cbb2062e1963d0c7c7ebbad2e3439c98fc3669697a73fb1d23a16cc653c1376,0x207c4086a50d7862ec843571f80fe1ef4987e3e625a09cf34adfafd2d21da147);
     (0x2a6f15b8e96ab67f53972b183f3ed23f7b450942779059327dc9cf6fe08ba65b,0x4babb4dbcaa24c6c7c582ab71037b635f341c371843402f7c996566ff8d3673b);
     (0xbb807aade3716fd2b1fea6ab43005be48e4b81fac0afef058a1a785503bc10b0,0x4b2a006cf3b5a358d57745d5e04434663a8cbc4495b2f171cf05ed393c90705a);
     (0xab51b7617c2858cfbf66732f50effb4ea8db575ecf507fef03e9299f659211a5,0x27fd2a41abf227c5a2843db5df400c332f8145d9e6855e1ea95ba5dff9b9b69f);
     (0xa6ebadbad50980f86c89b43e0a9eefc25203fb8f5f1abbd804b345a2cf21ba35,0xf12808aa958cc27b835e550cdcf2a256bb3923baab5750723d11ba472abdfbed);
     (0x8536b756321a36c073e7fdc9e95bffb9b0c599d26f48a9eec49975d763ea64e4,0x63d2d524592dbc1cb560f4cb4a5a15599c2e99f5c608871568599c90befbf5b7);
     (0x20786b93a522b7e371c47910a0c8fedd9b38562799bbc894db137a01a69cf945,0xafaafca05cc5df78f98d0abdcb9c7eb000e815a9ddb7b5c86f61702d7f982386);
     (0xb1d815cbab33bcfa2dc8132b4cdaf99b67cfc2b46a1042d850d98daf8ef1731b,0x6aae37806caef337cb7e291bf79b1fb764c7109864839d6783926da35a937f65);
     (0x7bfbe6fa4b293aa634ec5ff23815f4d33080dfc91bf780af18b673da577ea5c7,0xd7890d02f1d79e226d49a598f64f6d1d864b3cd954b8845dec18e67a23803ad3);
     (0x47732b00768d0743fa7930bf5d844c5a4664ac382d3bba2b7a6d089ad8438f30,0xe0077068afb6d22060401e0cf1f17bdb9e4bcc1bf922de14075b0a476085f53a);
     (0x4783233f6593e9e0358443109549201cbefdc611e572b23951b9bc73a1758130,0x4e438fe30e6969d06b277ffdc3388f0b8451e2226a3e6104ef6b3001c7d420f9);
     (0x8a14238b3042247dfc82853bbe16ee5fa19f24ace281ebdfb244c5225a9138aa,0x5312177d74ce13f7da3df94e41c72de3940d69d56e99d6450d15aa1ee1b56e7c);
     (0xcd97628f2f35d345323b8cd9cfe011708975c4a3893b6dd3f074157f1d27e83f,0x804a8031fab4bf8db80e616579a1198e31dd4ac5e7523ffb45f98a4f7c8bab1f);
     (0xc112f03822b2dd759ba0cacb0e43d3c59106637ca73f85d264aa0cc7515c97fd,0xdd67a9108c67a5d044600c67de48d5f4e57836dba2f590c4badc2c6d487a078d);
     (0x26571bea44a7f1f16cac3dc70385dad28e5db84e700badec1625721f1db71d81,0x16ef89390c86e599d7a3c506e20e1e09dbeac0042977bfb9e144fa61b54b1db7);
     (0xc06f2b64c118df548cf5a588d7f4631f4f335c446a645d449e1e46ff27123b1e,0xd840982e8073565841d69e26a6a4d21ae643c97b46a8fdc794f220c124285ac6);
     (0x419985396114dc5bc663a6f21869c82138522ae8e43dd2178bd5c01cda73f994,0x49205b6beaf0eeaf6bdb7db40a6919fd7dbc85e74951e4bdd5856c695335c26d);
     (0xc8b251626124f251d6b5c69f4c83fd654961547b97753d16378f33de5e191e6f,0xfca9e882f4ac2abc42724ec30e5906dd606e5d06b4f562e8dabb574f7f8ef4b7);
     (0xfd63629888b0c8e3923e88473835e1890e11f61749a22706a322252a9b117bd0,0xca83c202bc1cf5d5b6c83ad1e38838a95724bfc5f8f5eece14eeb9232588d4ea);
     (0x97d76f839a9aba6a12ab1aeba3db79f815daecb3a8d0c1b11f87e65482b336f8,0xa73d5c3de91c081b9a94a4d6b40fbece8e46a017993e05eba08b1d57ab83b4db);
     (0x65f7b9dc13da0221aeb82979ed30f6288edebddad9d8c5f908fe0d97f4ea16d6,0x722b4a04cee3731ca10516b61f9c74c4038ddc6be7f9b0c7f1ccb90962f61c27);
     (0x15027af7dfa49dafdd297c9135ae477fd0db1d07775265d1b7c89cfff43d7d7a,0xad7551839bff0bfdca2577a8d77f9566fb85742aaa03990bf6f77e1a331710ef);
     (0x83d72bb8a80e6b4e2252fd5d8e4aff09d696bafb1f40353b98e66c22e188b12a,0xcf56f10b0f6555603d00b63b5cb48a9dbcf67db58a98f6e7fbc80f2c82c3fa74);
     (0x39be07717830d080e7bf3163e44d4cafea3546e5e3f13b9a6e6c837f3ce2227f,0xbefd3396953cd9b519b63f7524a542cf832a9ab83eef06d2d2d62133139750ae);
     (0x55bfb5f04b1c4d32404a26833a87125de09b12702b2d1e95ac4e05b19a90bf80,0x093dea471784889c8d3527665f98a13afcf1a5c4047093d7f9e1e3048978f0c3);
     (0xe44e4abf4050d50fdb9b3166592596059451f09034e770c9d0e2b88a844549fc,0xc4b880f860b34acf45f39d3e537bda65b266cba5ce96f5a711b8320b5552ecea);
     (0x8697e0052458d50ba43791066aa4058a109b4c277543593a6447b1f20f8198f3,0xd6c5c4d2b0f0a36933c9c27fe51473a3dc8b5c3a809502e247a776cc44ef685e);
     (0x4508a004e8264ee2059639d41e6267481cd20b6058bb37fc634d07726d7816b5,0x10f30019de6b70b46305a9de9120a0b08f540586e26b1392378d031d77b0d2fd);
     (0x6d1fff35d502d6ae6fdfafd72ba4e641bef03ddf8d13f7615843703ce4383741,0xa131575196aea8c4c28d08cc3c318df052bed329f35ffb3a12d2273d6f35cae4);
     (0x2c350db0100965de76a4ee8ebac9ce6c52787c95d1234b186a8dbf9d5455a5cf,0xfaf0a192836aa0d38069ec2dcac9c4e8c894e661cf02fabd884504a9bf193e70);
     (0x8bcaf45fba22acdded45f6241630e0a88ec139216110d5c318dd2510bbdceb2a,0xb400628160b9b410b248b0ac02b95e701b5ce4ab80e985bccdedbbbf9ddb17d4);
     (0x6d20623679f6310016acd9ed76fa7d722f43167f5029d0e5738cfb95555fe128,0xd51ed4147b5325fbf3fd4931617ad6bf58293fc95c8b9ecf2d879a33a2bd315c);
     (0xa3bde000b8e7834abfc51ee7697dcf20fccc4718f5f773f467b024a9be44db4e,0xf55517414902b40b1633b35dd879b7628f86dfe90cedf5b6863d6613540b6f02);
     (0xb4699cc7c9c13b36bd59488d2c6bfc747b6225cc8ab41c3fb50d3e65ea592ef5,0x048f8b5723ff8ec477b5bd4863858624b51bf7faad16536b263e42a7edebe61a);
     (0x0435b8a086647270dbb8ac84c9791c253626a26b1e717fd3dfa4052eed722f08,0x538777a2e2fd53ec380d7d1407bfb5fe50bf8c3cce923955f88b66abc1183e17);
     (0x03c9749c5c1ff05eefdd8cfb4bbac4b73fa6f7ad4107c10a181448461955d25b,0x30b118e94b3215f75cbd6503751f452be5608f48177d4526afc337970e0823da);
     (0x689709acdfa0024df883910fbdc6a0a46b74efa70be774d212ccef9c2441c7d2,0x47512be755c369b5e6ab86531fe3798897a63e2771d04893d006f1bcea5112c7);
     (0x61721eddaecc9c61adb352c4801e1f239972470c361c695c68463370b2ed9dca,0xb580c16dbefe6635ce436e78507f4c0999c76314b1ad69ba23a2cd75d625c8fe);
     (0xc9358651736b04eab580384bdf4cc931679586ff29a95f551d8652edfba02219,0x5f0af803ba5d816c7ac60ea719cd28d4e91a0063d66851ad753ce3afa93712e8);
     (0x231f8acb7149bb7af743349faa766727b0808db2a16c264e83161571f7e239c8,0xbbfe76181a2167e3bc89366f88835c176c8aab8a77b92a793c5cd24015d1656d);
     (0x3cccb8f5dd4556114a3144601b253f5614a963ff28ca1517e8bddeb9b08426d8,0x584f4072692af1e20ecd8ce7fcddefb2fa57a4113a535edbe19b082dcff1509b);
     (0x4648b854ac0f714d45583c59c72d7de12a6e11430800d852ff633a758bb8112c,0x3b5831f37fc6b6918f41d6b9dc7c8d94f0c7801025e251534c69834aab9295f4);
     (0x75e71b7f28293fad82454a200843b50672a0739be543314bf27a0238bf3f176d,0xdabe9405ce8159dfbe9cf28c9f2284e761f98c384fe00bd809faf6481f5a8d17);
     (0x14d33de701da2080adb116780b3933e409d139b821f93a1151017d7c4f2ec6dc,0xfd65b56aa0ac257ee4deb5656619065b80e1548cfbe1a24b28ecd8d1fae343cf);
     (0xce789f001c5cc14becfceac075c1d8538c1d43f306352eb1bdcc573e4291be09,0x9aa76fad6f9aa09e29615a62f603237af1e9fc8b96d5c57a138b2c8c869f99b8);
     (0x05c1b6f6b12e50888d86cb7b6a8b5885bfe4610fb457650d120da601e8983943,0xbeb9abe78b91061b312335f08bcb52c8d692919587ca15be16cbb32a799181d1);
     (0x5c42e1b57cfa9004792ee37dc960113c7920ffc7276e271c17b644d29125f4d5,0x56002a1c5afb862ba24726fd2ffccaeb9b9d249e3201c5648f121e039e8c113f);
     (0x41d9033598530ce2d27f909c1c7e35bcef0f077a2fd962e358b62d291603c779,0x872aee4fd2d1c3a2668b6da6019548f3117f70bce4123a5a19236ad2e62ac15a);
     (0xdd2dec612b6474797c6220a38fdfc93b0393ba0e3f2e283878c0539900ad5f27,0x43cf2691f4ea2d4302edaa1c8a42bfb38ee32246a4dc6a5b348eb2aab760cd45);
     (0xb261fc290f74ba979bd3b6defe9a9e232a22dfbeba91ce25af6b17cfd3e7078b,0x98b7f9be996e13b2cf46a8f08a882cf464d94e636640f005977807a1625eda33);
     (0x2c2bd2e0d26e3ca909d613f8addd4f1b6e7786697986ce15a7f176d973eea9e1,0xc22cbe826633eb086f7aedba65c3ec44c90676b6212f36ae7b67081f4d1ada39);
     (0x3c455c76200e406d969b78f2db426e3fa3b51f42a09d8bb27722529d295f29fa,0x3171f007b61f0ef8da9919f89333bd9657ccde0d285b9250d899a05dba790a49);
     (0xdff0a2c1dcf1d6ee78d0330d60cc750bf94f5a971b5ecef9c75c9e69f07aabb7,0xdfbd4b056caa2e7809bf6ca65d883c035ed415d45af131d8605bb7c7fde8690b);
     (0xf4480c80fd7ed727befc0910fc9d5e0373d57702f9b3de08bbaedfe7ef5a4310,0x32bdc36e33e4b22336091ae35f08033222bdfcd23d8859f3ed318cd0a55e9970);
     (0xe5f68101dfb797865018df461ad18a9eaa02ae41bf88a22f95762247491da296,0x229cd1ff3cdac9bc84654704c7e0c9a62d0302e868dd7b56979c5846ca142778);
     (0x9790aab7652e925d7adbecb4eb54ce74d3a1f2ff7e895199ab6ddafe1d3b329e,0xcc9c1cbda31f21617f675bea6383888bd78133a7b49e4e98d1b51ec7a1a2ceed);
     (0xe5e24bf733d31400ea2cf77461cdaaacf327b251857d6877f8bc9c06617a4232,0x6344dc5fbfc50d0c1916f44301f4df603400a9f313bbe49ef48d59ad7050b7be);
     (0x840e95af4d1adc64e7b8e9362080bfaa46ed761b507021669136b3011c32382f,0xcec0973937f8efa66ff216d79b9ffe8e75074bb008efeab74acd3a8ecac0de46);
     (0x86ad67b31b393732a42ef597c84494facfbc4ea13e4f2bb49f45af306cae152b,0x9efaf51fdce3ff3d85ed650214b18c366a6a945642d9dee1cebb67c8f98ad4a8);
     (0x6b21822707888f91305228213369ae681b2bfb596dc376f233caf7c715e05032,0xa4da60abf27757a6207c097807cbdcb56d35a3d04a023a97289a207f3818b680);
     (0x654f2190cc57a77a1f956c5df416dbe07f3ea07c113a2ca34f9ddd301d1bfdf1,0x8c11927ab852c02cd8eeb14b65ad7ca4ab8de17af5190af25fda59ced79575c0);
     (0x5c7415059866d40ab4fc643a3320e77c702cf719cfdc2219c51cd9c906e2e978,0x18292a19b6e0877d8122a9955bb4c919c1b0e754abc13bb69870c42e882f8917);
     (0x37f0086348f26da3153f2f1919a3d914d37e78722ccc59fa660dd018aff7a5e8,0xc75cada5bf43de91c5bb818608283c02af78e9ffa148b15386550bd9569a01cf);
     (0x029becf484fc5005aaeaec4d4070ac0cfb8467bae1b3c92a4ce073850d5d56f8,0x59684d1ff3b0fddfbc592919f04b9e487f559d863e1e697cfde4c310b7493306)]`;;

(* The looked-up entry, as stored (x part, possibly complemented y part), and
   its decoding (the entry of the mathematics), for column j and table s. *)

let sm2_comb_sent_x = new_definition
 `sm2_comb_sent_x n j s =
  FST(EL (128 * s + sm2_comb_idx n j s) sm2_comb_tab)`;;

let sm2_comb_sent_v = new_definition
 `sm2_comb_sent_v n j s =
    let v = SND(EL (128 * s + sm2_comb_idx n j s) sm2_comb_tab) in
    if sm2_comb_neg n j s then 2 EXP 256 - 1 - v else v`;;

let sm2_comb_ent_x = new_definition
 `sm2_comb_ent_x n j s = sm2_comb_dec(sm2_comb_sent_x n j s)`;;

let sm2_comb_ent_v = new_definition
 `sm2_comb_ent_v n j s = sm2_comb_dec(sm2_comb_sent_v n j s)`;;

(* The states: sm2_comb_st n i is the state (xU,yU,xV,yV,W) after column
   7 - i (i = 0..7); sm2_comb_cross n i are the 13 values that stage 0
   of column 6 - i (i = 0..6) passes to its stage 1. *)

let sm2_comb_st = define
 `sm2_comb_st n 0 =
    sm2_comb_begin
      (&(sm2_comb_ent_x n 7 0)) (&(sm2_comb_ent_v n 7 0))
      (&(sm2_comb_ent_x n 7 1)) (&(sm2_comb_ent_v n 7 1))
      (&(sm2_comb_ent_x n 7 2)) (&(sm2_comb_ent_v n 7 2))
      (&(sm2_comb_ent_x n 7 3)) (&(sm2_comb_ent_v n 7 3)) /\
  sm2_comb_st n (SUC i) =
    let (xU,yU,xV,yV,W) = sm2_comb_st n i in
    let (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) =
      sm2_comb_stage0 xU yU xV yV W
        (&(sm2_comb_ent_x n (6 - i) 0)) (&(sm2_comb_ent_v n (6 - i) 0))
        (&(sm2_comb_ent_x n (6 - i) 1)) (&(sm2_comb_ent_v n (6 - i) 1))
        (&(sm2_comb_ent_x n (6 - i) 2)) (&(sm2_comb_ent_v n (6 - i) 2))
        (&(sm2_comb_ent_x n (6 - i) 3)) (&(sm2_comb_ent_v n (6 - i) 3)) in
    sm2_comb_stage1 W' W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`;;

let sm2_comb_cross = new_definition
 `sm2_comb_cross n i =
    let (xU,yU,xV,yV,W) = sm2_comb_st n i in
    sm2_comb_stage0 xU yU xV yV W
      (&(sm2_comb_ent_x n (6 - i) 0)) (&(sm2_comb_ent_v n (6 - i) 0))
      (&(sm2_comb_ent_x n (6 - i) 1)) (&(sm2_comb_ent_v n (6 - i) 1))
      (&(sm2_comb_ent_x n (6 - i) 2)) (&(sm2_comb_ent_v n (6 - i) 2))
      (&(sm2_comb_ent_x n (6 - i) 3)) (&(sm2_comb_ent_v n (6 - i) 3))`;;

(* The result: the final addition of the state after column 0, then Y
   negated mod p_sm2 (0 stays 0) iff flip, as the code does at the end. *)

let sm2_comb_result = new_definition
 `sm2_comb_result n =
    let (xU,yU,xV,yV,W) = sm2_comb_st n 7 in
    let (X,Y,Z) = sm2_comb_last xU yU xV yV W in
    (X, (if sm2_comb_flip n /\ ~(Y = &0) then &p_sm2 - Y else Y), Z)`;;

(* ========================================================================= *)
(* The mathematics of the four-table comb: the looked-up entries are         *)
(* reduced, every table entry encodes its point (with the machinery of       *)
(* common/sm2_signed_comb.ml), the comb states represent the intended        *)
(* multiples and no addition before the last is exceptional, so that         *)
(* sm2_comb_result n represents n * g_sm2 in plain Jacobian coordinates      *)
(* (SM2_COMB_RESULT). Then the glue: COMB_LET_MATCH, which proves an         *)
(* equation sm2_comb_<f> args = (outputs) from the node facts of a routine   *)
(* proof, and the unfolding lemmas of the composition.                       *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The mathematics of the four-table comb, on the                            *)
(* exact integer functions of its field operations (no machine code is       *)
(* involved here).                                                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   SM2_COMB_SENT_BOUNDS (the looked-up entries are reduced mod p_sm2)      *)
(*   SM2_COMB_TAB_ENC     (every table entry encodes its point; also         *)
(*                          SM2_COMB_TAB_POINTS)                             *)
(*   SM2_COMB_RESULT      (sm2_comb_result n represents n * g_sm2 in         *)
(*                          plain Jacobian coordinates)                      *)
(* and the parts: SM2_COMB_LOOKUP, SM2_COMB_COLUMN, SM2_COMB_BEGIN,          *)
(* SM2_COMB_LAST, SM2_COMB_NEG_WEIER, SM2_COMB_ST_INV, the recoding          *)
(* lemmas (SM2_COMB_R_0, SM2_COMB_UV_SUM, ...) and the no-exception facts    *)
(* SM2_COMB_NONDEG_*.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The x part and the (possibly complemented) y part of every looked-up      *)
(* table entry are reduced mod p_sm2.                                        *)
(* ------------------------------------------------------------------------- *)

let SM2_COMB_TAB_LENGTH = prove
 (`LENGTH sm2_comb_tab = 512`,
  REWRITE_TAC[sm2_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let SM2_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_sm2 /\ SND e < p_sm2 /\ 2 EXP 256 - 1 - SND e < p_sm2)
       sm2_comb_tab`,
  REWRITE_TAC[sm2_comb_tab; ALL] THEN REWRITE_TAC[p_sm2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SM2_COMB_IDX_BOUND = prove
 (`!n j s. sm2_comb_idx n j s < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sm2_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let SM2_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 512
       ==> FST(EL k sm2_comb_tab) < p_sm2 /\
           SND(EL k sm2_comb_tab) < p_sm2 /\
           2 EXP 256 - 1 - SND(EL k sm2_comb_tab) < p_sm2`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_sm2 /\ SND e < p_sm2 /\
                 2 EXP 256 - 1 - SND e < p_sm2`;
    `sm2_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[SM2_COMB_TAB_REDUCED; SM2_COMB_TAB_LENGTH]);;

let SM2_COMB_SENT_BOUNDS = prove
 (`!n j s. s < 4
           ==> sm2_comb_sent_x n j s < p_sm2 /\ sm2_comb_sent_v n j s < p_sm2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * s + sm2_comb_idx n j s` SM2_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] SM2_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[sm2_comb_sent_x; sm2_comb_sent_v] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

let SM2_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_sm2)) ==> coprime(c,&p_sm2)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_sm2 /\ c rem &p_sm2 < &p_sm2` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_sm2`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_PSM2] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_sm2))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let SM2_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_sm2)) /\ (a * c == b * c) (mod &p_sm2)
           ==> (a == b) (mod &p_sm2)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP SM2_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_sm2)) /\ ~((b == &0) (mod &p_sm2))
         ==> ~((a * b == &0) (mod &p_sm2))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_sm2))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SM2_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian representation (z invertible) and the table encoding. *)

let sm2_comb_jac = new_definition
 `sm2_comb_jac P (x:int,y:int,z:int) <=>
    ~((z == &0) (mod &p_sm2)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier sm2_group /\
          (x == X * z pow 2) (mod &p_sm2) /\ (y == Y * z pow 3) (mod &p_sm2)`;;

let sm2_comb_enc = new_definition
 `sm2_comb_enc P (hx:int,v:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier sm2_group /\
          (X == &2 * hx) (mod &p_sm2) /\
          (Y == &2 * v - &sm2_comb_h2) (mod &p_sm2)`;;

(* The general chord on affine points of the curve. *)

let SM2_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier sm2_group /\
        SOME(x2,y2) IN group_carrier sm2_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_sm2)
        ==> group_mul sm2_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_sm2,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_sm2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SM2_HMB_SM2_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[SM2_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_sm2`; `ring_neg (integer_mod_ring p_sm2) (&3)`;
    `&b_sm2:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_sm2`] SM2_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_PSM2;
              IN_INTEGER_MOD_RING_CARRIER; SM2_HMB_SM2_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[SM2_HMB_SM2_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_sm2 /\ &0 <= b /\ b < &p_sm2
         ==> ((a == b) (mod &p_sm2) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_sm2:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let SM2_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x y.
        SOME(xa,ya) IN group_carrier sm2_group /\
        SOME(xb,yb) IN group_carrier sm2_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_sm2)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_sm2) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_sm2) /\
        (y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_sm2)
        ==> sm2_comb_jac
             (group_inv sm2_group
               (group_mul sm2_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv sm2_group (group_mul sm2_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier sm2_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_sm2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] SM2_HMB_SM2_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] SM2_HMB_SM2_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] SM2_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_sm2:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    SM2_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_sm2)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[sm2_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_sm2`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_sm2`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SM2_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_sm2:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_sm2:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_sm2`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_sm2`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_sm2)`;
    `coprime(xb - xa:int,&p_sm2)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_sm2)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_sm2)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_sm2)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_sm2)`;
    `(y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_sm2)`] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_sm2))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] SM2_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let SM2_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier sm2_group /\
        SOME(xb,yb) IN group_carrier sm2_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv sm2_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SM2_HMB_SM2_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[SM2_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_sm2)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_sm2) (mod &p_sm2)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_sm2) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_sm2)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_sm2)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[SM2_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SM2_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_sm2) (mod &p_sm2)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC SM2_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC]);;

let SM2_COMB_JAC_SOME = prove
 (`!P x y z. sm2_comb_jac P (x,y,z)
             ==> ~((z == &0) (mod &p_sm2)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier sm2_group /\
                         (x == xa * z pow 2) (mod &p_sm2) /\
                         (y == ya * z pow 3) (mod &p_sm2)`,
  REWRITE_TAC[sm2_comb_jac] THEN MESON_TAC[]);;

let SM2_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier sm2_group /\
        SOME(xb,yb) IN group_carrier sm2_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv sm2_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[SM2_COMB_SAME_X]);;

let SM2_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_sm2))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] SM2_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let SM2_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_sm2)) ==> ~((a pow k == &0) (mod &p_sm2))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; SM2_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[SM2_COMB_NZ_MUL]);;

let SM2_COMB_ADD_SYM = prove
 (`!xa ya xb yb m z t s x y.
        SOME(xa,ya) IN group_carrier sm2_group /\
        SOME(xb,yb) IN group_carrier sm2_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_sm2)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_sm2) /\
        (&2 * t == (xa + xb) * z pow 2) (mod &p_sm2) /\
        (&2 * s == (ya + yb) * z pow 3) (mod &p_sm2) /\
        (x == m pow 2 - &2 * t) (mod &p_sm2) /\
        (y == s + m * (x - t)) (mod &p_sm2)
        ==> sm2_comb_jac
             (group_inv sm2_group
               (group_mul sm2_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SM2_COMB_ADD_CORE THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&2 * t == (xa + xb) * z pow 2) (mod &p_sm2)`;
      `(x == m pow 2 - &2 * t) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC SM2_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[SM2_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m * (xb - xa) == z * (yb - ya)) (mod &p_sm2)`;
      `(&2 * t == (xa + xb) * z pow 2) (mod &p_sm2)`;
      `(&2 * s == (ya + yb) * z pow 3) (mod &p_sm2)`;
      `(y == s + m * (x - t)) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE]);;

let SM2_COMB_ADD_JSYM = prove
 (`!P1 P2 x1 y1 x2 y2 w m z t s x y.
        sm2_comb_jac P1 (x1,y1,w) /\ sm2_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv sm2_group P2) /\
        ~((z == &0) (mod &p_sm2)) /\
        (m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_sm2) /\
        (&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_sm2) /\
        (&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_sm2) /\
        (x == m pow 2 - &2 * t) (mod &p_sm2) /\
        (y == s + m * (x - t)) (mod &p_sm2)
        ==> sm2_comb_jac (group_inv sm2_group (group_mul sm2_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MATCH_MP_TAC SM2_COMB_ADD_SYM THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `t:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SM2_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_sm2)`; `(y1 == ya * w pow 3) (mod &p_sm2)`;
      `(x2 == xb * w pow 2) (mod &p_sm2)`; `(y2 == yb * w pow 3) (mod &p_sm2)`;
      `(m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC SM2_COMB_CANCEL THEN EXISTS_TAC `w pow 2` THEN
    ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_sm2)`;
      `(x2 == xb * w pow 2) (mod &p_sm2)`;
      `(&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC SM2_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 == ya * w pow 3) (mod &p_sm2)`;
      `(y2 == yb * w pow 3) (mod &p_sm2)`;
      `(&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE]);;

let SM2_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier sm2_group /\
        SOME(xb,yb) IN group_carrier sm2_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_sm2))`,
  REWRITE_TAC[SM2_HMB_SM2_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_sm2)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[SM2_COMB_REDUCED_CONG]);;

let SM2_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_sm2) /\ ~((b == &0) (mod &p_sm2))
         ==> ~((a == &0) (mod &p_sm2))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_sm2))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_sm2)`;
                         `(a == &0) (mod &p_sm2)`] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_ADD_ONE = prove
 (`!P1 P2 x1 y1 x2 y2 w k z m x y.
        sm2_comb_jac P1 (x1,y1,w) /\ sm2_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv sm2_group P2) /\
        ~((k == &0) (mod &p_sm2)) /\
        (z == w * k * (x1 - x2)) (mod &p_sm2) /\
        (m == k * (y2 - y1)) (mod &p_sm2) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_sm2) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_sm2)
        ==> sm2_comb_jac (group_inv sm2_group (group_mul sm2_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z == &0) (mod &p_sm2))` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_CONG_NZ THEN
    EXISTS_TAC `w * k * w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == w * k * (x1 - x2)) (mod &p_sm2)`;
        `(x1 == xa * w pow 2) (mod &p_sm2)`;
        `(x2 == xb * w pow 2) (mod &p_sm2)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT(MATCH_MP_TAC SM2_COMB_NZ_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
      MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul sm2_group (SOME(xa,ya)) (SOME(xb,yb)) =
    group_mul sm2_group (SOME(xb,yb)) (SOME(xa,ya))`
  SUBST1_TAC THENL
   [MP_TAC ABELIAN_SM2_GROUP THEN REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SM2_COMB_ADD_CORE THEN
  EXISTS_TAC `--m:int` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_sm2)`; `(y1 == ya * w pow 3) (mod &p_sm2)`;
      `(x2 == xb * w pow 2) (mod &p_sm2)`; `(y2 == yb * w pow 3) (mod &p_sm2)`;
      `(z == w * k * (x1 - x2)) (mod &p_sm2)`;
      `(m == k * (y2 - y1)) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_sm2)`;
      `(x2 == xb * w pow 2) (mod &p_sm2)`;
      `(z == w * k * (x1 - x2)) (mod &p_sm2)`;
      `(x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x2 == xb * w pow 2) (mod &p_sm2)`; `(y2 == yb * w pow 3) (mod &p_sm2)`;
      `(z == w * k * (x1 - x2)) (mod &p_sm2)`;
      `(y == y2 * (k * (x1 - x2)) pow 3 +
             m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* Congruences of the field operations.                                      *)
(* ========================================================================= *)

let SM2_COMB_HALF_CONST = prove
 (`&2 * &((p_sm2 + 1) DIV 2):int = &p_sm2 + &1`,
  REWRITE_TAC[p_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let SM2_COMB_LET_CONGS = map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[sm2_comb_add; sm2_comb_sub; sm2_comb_mul; sm2_comb_sqr;
               sm2_comb_dot; sm2_comb_nadd; INT_REM_MOD_SELF] THEN
   TRY(REWRITE_TAC[sm2_comb_half] THEN
       MP_TAC(SPECL [`a * &((p_sm2 + 1) DIV 2):int`; `&p_sm2:int`]
         INT_REM_MOD_SELF) THEN
       MP_TAC SM2_COMB_HALF_CONST THEN
       SPEC_TAC(`(a * &((p_sm2 + 1) DIV 2)) rem &p_sm2`,`h:int`) THEN
       SPEC_TAC(`&((p_sm2 + 1) DIV 2):int`,`k:int`) THEN
       CONV_TAC INTEGER_RULE)))
 [`!a b v. sm2_comb_add a b = v ==> (v == a + b) (mod &p_sm2)`;
  `!a b v. sm2_comb_sub a b = v ==> (v == a - b) (mod &p_sm2)`;
  `!a b v. sm2_comb_mul a b = v ==> (v == a * b) (mod &p_sm2)`;
  `!a v. sm2_comb_sqr a = v ==> (v == a pow 2) (mod &p_sm2)`;
  `!a v. sm2_comb_half a = v ==> (&2 * v == a) (mod &p_sm2)`;
  `!a b v. sm2_comb_nadd a b = v ==> (v == --(a + b)) (mod &p_sm2)`;
  `!a b c d v. sm2_comb_dot a b c d = v
               ==> (v == a * b + c * d) (mod &p_sm2)`];;

let SM2_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) SM2_COMB_LET_CONGS
  with Failure _ -> th;;

let SM2_COMB_LET_CONG_TAC = RULE_ASSUM_TAC SM2_COMB_LET_CONG_RULE;;

(* ========================================================================= *)
(* Tactics for the column proofs.                                            *)
(* ========================================================================= *)

(* The variable defined by a congruence assumption (v == e) or (&2 * v == e) *)
let sm2_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else
      let op,args = strip_comb l in
      if op = `( * ):int->int->int` && rand(rator l) = `&2:int` &&
         is_var(rand l) then rand l
      else fail()
  with Failure _ -> failwith "sm2_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)
let SM2_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(sm2_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable). *)
let SM2_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let SM2_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_sm2) /\ ~((b == &0) (mod &p_sm2))
           ==> ~((a == &0) (mod &p_sm2))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_sm2))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_sm2)`;
                         `(a == &0) (mod &p_sm2)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_sm2), proved from v == e (mod p_sm2)  *)
(* (by SM2_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).             *)
let SM2_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_sm2:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[SM2_COMB_NZ_MUL; SM2_COMB_NZ_POW] THEN
    SM2_COMB_CONG_TAC names;
    ALL_TAC];;

(* ========================================================================= *)
(* More group and chord lemmas for the column theorem.                       *)
(* ========================================================================= *)

let SM2_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier sm2_group /\ Y IN group_carrier sm2_group /\
         ~(X = Y) /\ ~(X = group_inv sm2_group Y)
         ==> ~(group_inv sm2_group X = group_inv sm2_group Y) /\
             ~(group_inv sm2_group X =
               group_inv sm2_group (group_inv sm2_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let SM2_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier sm2_group /\ Y IN group_carrier sm2_group
         ==> group_inv sm2_group
              (group_mul sm2_group (group_inv sm2_group X)
                                    (group_inv sm2_group Y)) =
             group_mul sm2_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC ABELIAN_SM2_GROUP THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:(int#int)option`; `X:(int#int)option`]) THEN
  ASM_REWRITE_TAC[]);;

let SM2_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2 w.
        sm2_comb_jac P1 (x1,y1,w) /\ sm2_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv sm2_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_sm2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SM2_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_sm2)`;
      `(x2 == xb * w pow 2) (mod &p_sm2)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC SM2_COMB_NZ_MUL THEN ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
    MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let SM2_COMB_JAC_XDIFF_NZ_INV = prove
 (`!X Y x1 y1 x2 y2 w.
        X IN group_carrier sm2_group /\ Y IN group_carrier sm2_group /\
        sm2_comb_jac (group_inv sm2_group X) (x1,y1,w) /\
        sm2_comb_jac (group_inv sm2_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv sm2_group Y)
        ==> ~((x1 - x2 == &0) (mod &p_sm2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SM2_COMB_JAC_XDIFF_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv sm2_group X:(int#int)option`;
    `group_inv sm2_group Y:(int#int)option`;
    `y1:int`; `y2:int`; `w:int`] THEN
  ASM_SIMP_TAC[SM2_COMB_INV_NE]);;

let SM2_COMB_ADD_ONE_INV = prove
 (`!X Y x1 y1 x2 y2 w k z m x y.
        X IN group_carrier sm2_group /\ Y IN group_carrier sm2_group /\
        sm2_comb_jac (group_inv sm2_group X) (x1,y1,w) /\
        sm2_comb_jac (group_inv sm2_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv sm2_group Y) /\
        ~((k == &0) (mod &p_sm2)) /\
        (z == w * k * (x1 - x2)) (mod &p_sm2) /\
        (m == k * (y2 - y1)) (mod &p_sm2) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_sm2) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_sm2)
        ==> sm2_comb_jac (group_mul sm2_group X Y) (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul sm2_group X Y =
    group_inv sm2_group (group_mul sm2_group (group_inv sm2_group X)
                                               (group_inv sm2_group Y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[SM2_COMB_INV_MUL_INV]; ALL_TAC] THEN
  MATCH_MP_TAC SM2_COMB_ADD_ONE THEN
  MAP_EVERY EXISTS_TAC
   [`x1:int`; `y1:int`; `x2:int`; `y2:int`; `w:int`; `k:int`; `m:int`] THEN
  ASM_SIMP_TAC[SM2_COMB_INV_NE]);;

(* ========================================================================= *)
(* The generic column theorem: stage1 (stage0 ...) adds the four looked-up   *)
(* points to the state (P,Q) -> (E0 + E1 + P + Q, E2 + E3 + P + Q).          *)
(* ========================================================================= *)

let SM2_COMB_COLUMN = prove
 (`!P Q E0 E1 E2 E3 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt oxU oyU oxV oyV oW.
     sm2_comb_jac P (ixU,iyU,iW) /\ sm2_comb_jac Q (ixV,iyV,iW) /\
     sm2_comb_enc E0 (ix0,iv0) /\ sm2_comb_enc E1 (ix1,iv1) /\
     sm2_comb_enc E2 (ix2,iv2) /\ sm2_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv sm2_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv sm2_group E3) /\
     ~(P = Q) /\ ~(P = group_inv sm2_group Q) /\
     ~(group_mul sm2_group E0 E1 = group_mul sm2_group P Q) /\
     ~(group_mul sm2_group E0 E1 =
       group_inv sm2_group (group_mul sm2_group P Q)) /\
     ~(group_mul sm2_group E2 E3 = group_mul sm2_group P Q) /\
     ~(group_mul sm2_group E2 E3 =
       group_inv sm2_group (group_mul sm2_group P Q))
     ==> sm2_comb_stage0 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
         sm2_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
           =
         (oxU,oyU,oxV,oyV,oW)
         ==> sm2_comb_jac (group_mul sm2_group (group_mul sm2_group E0 E1)
                                    (group_mul sm2_group P Q)) (oxU,oyU,oW) /\
             sm2_comb_jac (group_mul sm2_group (group_mul sm2_group E2 E3)
                                    (group_mul sm2_group P Q)) (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[sm2_comb_stage0; sm2_comb_stage1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  SM2_COMB_VAR_EQ_SUBST_TAC THEN SM2_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sm2_comb_enc]) THEN
  MAP_EVERY (fun (e,x,y) ->
    FIRST_X_ASSUM(X_CHOOSE_THEN x (X_CHOOSE_THEN y STRIP_ASSUME_TAC) o
      check (fun th -> is_exists(concl th) && free_in e (concl th))))
   [`E0:(int#int)option`,`ex0:int`,`ey0:int`;
    `E1:(int#int)option`,`ex1:int`,`ey1:int`;
    `E2:(int#int)option`,`ex2:int`,`ey2:int`;
    `E3:(int#int)option`,`ex3:int`,`ey3:int`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(ex0:int = ex1) /\ ~(ex2:int = ex3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SM2_COMB_JAC_SOME o check
    (fun th -> free_in `P:(int#int)option` (concl th) &&
               can (term_match [] `sm2_comb_jac P t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xp:int` (X_CHOOSE_THEN `yp:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SM2_COMB_JAC_SOME o check
    (fun th -> free_in `Q:(int#int)option` (concl th) &&
               can (term_match [] `sm2_comb_jac Q t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `xq:int` (X_CHOOSE_THEN `yq:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(xp:int = xq)` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d0 == &0) (mod &p_sm2)) /\ ~((d1 == &0) (mod &p_sm2)) /\
                ~((d == &0) (mod &p_sm2))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [SM2_COMB_CONG_TAC ["d0"; "ex0"; "ex1"];
        MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [SM2_COMB_CONG_TAC ["d1"; "ex2"; "ex3"];
        MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `iW pow 2 * (xq - xp):int` THEN EXISTS_TAC `&1:int` THEN
      CONJ_TAC THENL
       [SM2_COMB_CONG_TAC ["d"; "ixU"; "ixV"];
        MATCH_MP_TAC SM2_COMB_NZ_MUL THEN ASM_SIMP_TAC[SM2_COMB_NZ_POW] THEN
        MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SM2_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  SM2_COMB_NZ_BY_TAC `Q':int` `d * g:int` ["Q'"] THEN
  SM2_COMB_NZ_BY_TAC `cW:int` `iW * Q':int` ["cW"] THEN
  SUBGOAL_THEN
   `sm2_comb_jac (group_inv sm2_group
      (group_mul sm2_group (SOME(ex0,ey0)) (SOME(ex1,ey1)))) (cxA,yA,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmA:int`; `tA:int`; `csA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["cmA"; "lA"; "Z"; "cW"; "Q'"; "g"; "d0"; "eA";
                "ex0"; "ex1"; "ey0"; "ey1"];
      SM2_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      SM2_COMB_CONG_TAC ["csA"; "sA0"; "cW3"; "W2_"; "ey0"; "ey1"];
      SM2_COMB_CONG_TAC ["cxA"; "xA0"; "mA2"];
      SM2_COMB_CONG_TAC ["yA"; "cxAt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sm2_comb_jac (group_inv sm2_group
      (group_mul sm2_group (SOME(ex2,ey2)) (SOME(ex3,ey3)))) (xB,yB,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmB:int`; `ctB:int`; `csB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["cmB"; "lB"; "Z"; "cW"; "Q'"; "g"; "d1"; "eB";
                "ex2"; "ex3"; "ey2"; "ey3"];
      SM2_COMB_CONG_TAC ["ctB"; "x23"; "W2_"; "ex2"; "ex3"];
      SM2_COMB_CONG_TAC ["csB"; "sB0"; "cW3"; "W2_"; "ey2"; "ey3"];
      SM2_COMB_CONG_TAC ["xB"; "xB0"; "mB2"];
      SM2_COMB_CONG_TAC ["yB"; "xBt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sm2_comb_jac (group_inv sm2_group
      (group_mul sm2_group (SOME(xp,yp)) (SOME(xq,yq)))) (xR,yR,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_ADD_JSYM THEN
    MAP_EVERY EXISTS_TAC [`ixU:int`; `iyU:int`; `ixV:int`; `iyV:int`; `iW:int`;
                          `cmR:int`; `ctR1:int`; `cf1 * csY:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["cmR"; "ee"; "cW"; "Q'"; "d"];
      SM2_COMB_CONG_TAC ["ctR1"; "sU"; "f0"; "Q2_"; "cW"];
      SM2_COMB_CONG_TAC ["cf1"; "csY"; "f0"; "Q2_"; "cW"];
      SM2_COMB_CONG_TAC ["xR"; "xR0"; "mR2"];
      SM2_COMB_CONG_TAC ["yR"; "xRt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a == &0) (mod &p_sm2)) /\ ~((b == &0) (mod &p_sm2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_CONG_NZ THENL
     [EXISTS_TAC `cxA - xR:int` THEN CONJ_TAC THENL
      [SM2_COMB_CONG_TAC ["a"]; ALL_TAC] THEN
      MATCH_MP_TAC SM2_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul sm2_group (SOME(ex0,ey0)) (SOME(ex1,ey1))`;
        `group_mul sm2_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yA:int`; `yR:int`; `cW:int`];
      EXISTS_TAC `xB - xR:int` THEN CONJ_TAC THENL
      [SM2_COMB_CONG_TAC ["b"]; ALL_TAC] THEN
      MATCH_MP_TAC SM2_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul sm2_group (SOME(ex2,ey2)) (SOME(ex3,ey3))`;
        `group_mul sm2_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yB:int`; `yR:int`; `cW:int`]] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_ADD_ONE_INV THENL
   [MAP_EVERY EXISTS_TAC [`cxA:int`; `yA:int`; `xR:int`; `yR:int`; `cW:int`;
                          `b:int`; `mU:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["oW"; "PP"; "a"];
      SM2_COMB_CONG_TAC ["mU"; "dA"];
      SM2_COMB_CONG_TAC ["oxU"; "nAR"; "f1n"; "PP"; "a"];
      SM2_COMB_CONG_TAC ["oyU"; "P3"; "f1n"; "PP"; "a"; "nUn"; "n1"]];
    MAP_EVERY EXISTS_TAC [`xB:int`; `yB:int`; `xR:int`; `yR:int`; `cW:int`;
                          `a:int`; `mV:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["oW"; "PP"; "b"];
      SM2_COMB_CONG_TAC ["mV"; "dB"];
      SM2_COMB_CONG_TAC ["oxV"; "nBR"; "f1n"; "PP"; "b"];
      SM2_COMB_CONG_TAC ["oyV"; "P3"; "f1n"; "PP"; "b"; "nVn"; "n1"]]]);;

(* ========================================================================= *)
(* The first column (sm2_comb_begin0/1), the final addition and the final    *)
(* optional negation.                                                        *)
(* ========================================================================= *)

let SM2_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 ctA ctB cmA cmA2 clB oxU oyU oxV oyV oW.
     sm2_comb_enc E0 (ix0,iv0) /\ sm2_comb_enc E1 (ix1,iv1) /\
     sm2_comb_enc E2 (ix2,iv2) /\ sm2_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv sm2_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv sm2_group E3)
     ==> sm2_comb_begin0 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,ctA,ctB,cmA,cmA2,clB) /\
         sm2_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
           ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 = (oxU,oyU,oxV,oyV,oW)
         ==> sm2_comb_jac (group_inv sm2_group (group_mul sm2_group E0 E1))
                           (oxU,oyU,oW) /\
             sm2_comb_jac (group_inv sm2_group (group_mul sm2_group E2 E3))
                           (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[sm2_comb_begin0; sm2_comb_begin1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  SM2_COMB_VAR_EQ_SUBST_TAC THEN SM2_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sm2_comb_enc]) THEN
  MAP_EVERY (fun (e,x,y) ->
    FIRST_X_ASSUM(X_CHOOSE_THEN x (X_CHOOSE_THEN y STRIP_ASSUME_TAC) o
      check (fun th -> is_exists(concl th) && free_in e (concl th))))
   [`E0:(int#int)option`,`ex0:int`,`ey0:int`;
    `E1:(int#int)option`,`ex1:int`,`ey1:int`;
    `E2:(int#int)option`,`ex2:int`,`ey2:int`;
    `E3:(int#int)option`,`ex3:int`,`ey3:int`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(ex0:int = ex1) /\ ~(ex2:int = ex3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((clB == &0) (mod &p_sm2)) /\ ~((LA == &0) (mod &p_sm2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [SM2_COMB_CONG_TAC ["clB"; "ex0"; "ex1"];
        MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [SM2_COMB_CONG_TAC ["LA"; "ex2"; "ex3"];
        MATCH_MP_TAC SM2_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SM2_COMB_NZ_BY_TAC `dd0:int` `clB:int` ["dd0"] THEN
  SM2_COMB_NZ_BY_TAC `oW:int` `LA * dd0:int` ["oW"] THEN
  CONJ_TAC THEN MATCH_MP_TAC SM2_COMB_ADD_SYM THENL
   [MAP_EVERY EXISTS_TAC [`cmA:int`; `ctA:int`; `sA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["cmA"; "dd6"; "oW"; "dd0"; "clB"; "ex0"; "ex1";
                          "ey0"; "ey1"];
      SM2_COMB_CONG_TAC ["ctA"; "X01_"; "dd4"; "W2_"; "dd1"; "ex0"; "ex1"];
      SM2_COMB_CONG_TAC ["sA"; "sA0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey0";
                          "ey1"];
      SM2_COMB_CONG_TAC ["oxU"; "xA0"; "cmA2"; "dd7"];
      SM2_COMB_CONG_TAC ["oyU"; "xAt"]];
    MAP_EVERY EXISTS_TAC [`mB:int`; `ctB:int`; `sB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SM2_COMB_CONG_TAC ["mB"; "eB"; "oW"; "dd0"; "LA"; "ex2"; "ex3"; "ey2";
                          "ey3"];
      SM2_COMB_CONG_TAC ["ctB"; "X23_"; "dd4"; "W2_"; "dd1"; "ex2"; "ex3"];
      SM2_COMB_CONG_TAC ["sB"; "sB0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey2";
                          "ey3"];
      SM2_COMB_CONG_TAC ["oxV"; "xB0"; "mB2"];
      SM2_COMB_CONG_TAC ["oyV"; "xBt"]]]);;

(* From the Jacobian congruence form to weierstrass_of_jacobian. *)

let SM2_COMB_JAC_IN = prove
 (`!P x y z. sm2_comb_jac P (x,y,z) ==> P IN group_carrier sm2_group`,
  REWRITE_TAC[sm2_comb_jac] THEN MESON_TAC[]);;

let SM2_COMB_JAC_WEIER = prove
 (`!P x y z. sm2_comb_jac P (x,y,z) /\
             &0 <= x /\ x < &p_sm2 /\ &0 <= y /\ y < &p_sm2 /\
             &0 <= z /\ z < &p_sm2
             ==> weierstrass_of_jacobian (integer_mod_ring p_sm2) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SM2_HMB_SM2_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_sm2`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_PSM2; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_PSM2; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_sm2 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_sm2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_sm2))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_sm2)`;
    UNDISCH_TAC `(y == ya * z pow 3) (mod &p_sm2)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The final addition U + V of the last state. *)

let SM2_COMB_LAST_RANGE = prove
 (`!xU yU xV yV W X Y Z.
     sm2_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_sm2 /\ &0 <= Y /\ Y < &p_sm2 /\
         &0 <= Z /\ Z < &p_sm2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sm2_comb_last] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[sm2_comb_sub; sm2_comb_add; sm2_comb_mul] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC);;

let SM2_COMB_JAC_INV_X = prove
 (`!P Q x1 y1 x2 y2 w.
        sm2_comb_jac P (x1,y1,w) /\ sm2_comb_jac Q (x2,y2,w) /\
        P = group_inv sm2_group Q
        ==> (x2 - x1 == &0) (mod &p_sm2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SM2_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv sm2_group Q` THEN
    ASM_REWRITE_TAC[SM2_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_sm2)`;
    `(x2 == xb * w pow 2) (mod &p_sm2)`] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_LAST = prove
 (`!P Q xU yU xV yV W X Y Z.
     sm2_comb_jac P (xU,yU,W) /\ sm2_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     sm2_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_sm2 /\ &0 <= Y /\ Y < &p_sm2 /\
         &0 <= Z /\ Z < &p_sm2 /\
         weierstrass_of_jacobian (integer_mod_ring p_sm2) (X,Y,Z) =
         group_inv sm2_group (group_mul sm2_group P Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP SM2_COMB_LAST_RANGE th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sm2_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  SM2_COMB_VAR_EQ_SUBST_TAC THEN SM2_COMB_LET_CONG_TAC THEN
  SUBGOAL_THEN `P IN group_carrier sm2_group /\ Q IN group_carrier sm2_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SM2_COMB_JAC_IN]; ALL_TAC] THEN
  ASM_CASES_TAC `P = group_inv sm2_group Q` THENL
   [SUBGOAL_THEN `Z = &0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`Z:int`; `&0:int`] SM2_COMB_REDUCED_CONG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_sm2] THEN INT_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
        SM2_COMB_JAC_INV_X) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(Z == W * d) (mod &p_sm2)`; `(d == xV - xU) (mod &p_sm2)`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_ID] THEN
      REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[SM2_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC SM2_COMB_JAC_WEIER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SM2_COMB_ADD_JSYM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                        `e:int`; `t1:int`; `oo:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((W == &0) (mod &p_sm2))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SM2_COMB_JAC_SOME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d == &0) (mod &p_sm2))` ASSUME_TAC THENL
   [MATCH_MP_TAC SM2_COMB_CONG_NZ THEN EXISTS_TAC `xV - xU:int` THEN
    CONJ_TAC THENL [SM2_COMB_CONG_TAC ["d"]; ALL_TAC] THEN
    MATCH_MP_TAC SM2_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `P:(int#int)option`;
                          `yV:int`; `yU:int`; `W:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SM2_COMB_CONG_NZ THEN EXISTS_TAC `W * d:int` THEN
    ASM_SIMP_TAC[SM2_COMB_NZ_MUL] THEN SM2_COMB_CONG_TAC ["Z"];
    SM2_COMB_CONG_TAC ["e"; "Z"; "d"];
    SM2_COMB_CONG_TAC ["t1"; "c"; "q"; "sU"; "Z"];
    SM2_COMB_CONG_TAC ["oo"; "u"; "sY"; "c"; "q"; "Z"];
    SM2_COMB_CONG_TAC ["X"; "X0_"; "e2"];
    SM2_COMB_CONG_TAC ["Y"; "Y0"; "Xt"]]);;

(* The final optional negation of y (0 stays 0). *)

let SM2_COMB_NEG_REM = prove
 (`!y. &0 <= y /\ y < &p_sm2
       ==> (if y = &0 then &0 else &p_sm2 - y) = --y rem &p_sm2`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
  SUBGOAL_THEN `&0:int < &p_sm2` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; p_sm2] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_NUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_NEG_0; INT_CONG_REFL] THENL
   [ASM_INT_ARITH_TAC;
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE]]);;

let SM2_COMB_NEG_WEIER = prove
 (`!x y z. &0 <= y /\ y < &p_sm2
           ==> weierstrass_of_jacobian (integer_mod_ring p_sm2)
                 (x,(if y = &0 then &0 else &p_sm2 - y),z) =
               group_inv sm2_group
                (weierstrass_of_jacobian (integer_mod_ring p_sm2) (x,y,z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SM2_COMB_NEG_REM] THEN
  REWRITE_TAC[weierstrass_of_jacobian; SM2_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_LNEG]);;

(* ========================================================================= *)
(* The table: every entry of sm2_comb_tab encodes its point.                 *)
(* ========================================================================= *)

(* The scalar of entry e of table s:                                         *)
(*   2^(64s+56) + sum_{u<7} (2 e_u - 1) 2^(64s+8u).                         *)

let sm2_comb_tent = new_definition
 `sm2_comb_tent s e =
    &2 pow (64 * s + 56) +
    isum (0..6) (\u. sm2_hmb_sbit e u * &2 pow (64 * s + 8 * u))`;;

let SM2_COMB_TENT_CONV =
  REWRITE_CONV[sm2_comb_tent; sm2_hmb_sbit] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The affine points of the entries of table s, by chords from the tooth     *)
(* points 2^(64s+8u) G (sm2_hmb_pow2): entry 0 is the top tooth minus the 7     *)
(* others, and entry idx is entry idx - 2^t plus 2^(64s+8t+1) G for the     *)
(* lowest set bit t of idx.                                                  *)

let sm2_comb_row =
  let cache = Array.make 4 [||] in
  fun s ->
    if s < 0 || s > 3 then failwith "sm2_comb_row: out of range" else
    if Array.length cache.(s) > 0 then cache.(s) else
    let b = 64 * s in
    let e0 = itlist
     (fun u th -> SM2_HMB_CHORD_RULE th (SM2_HMB_NEG_RULE (sm2_hmb_pow2 (b + 8 * u))))
     (rev(0--6)) (sm2_hmb_pow2 (b + 56)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = sm2_hmb_lowbit idx in
      arr.(idx) <- SM2_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                  (sm2_hmb_pow2 (b + 8 * t0 + 1))
    done;
    cache.(s) <- arr; arr;;

let SM2_COMB_ENC_INTRO = prove
 (`!P x y hx v.
      P = SOME(&x,&y) /\ P IN group_carrier sm2_group /\
      (&x == &2 * &hx) (mod &p_sm2) /\
      (&y == &2 * &v - &sm2_comb_h2) (mod &p_sm2)
      ==> sm2_comb_enc P (&hx,&v)`,
  REWRITE_TAC[sm2_comb_enc] THEN MESON_TAC[]);;

(* The inverse of 2^256 mod p_sm2, and the decoding of a numeral. *)

let SM2_COMB_RI = prove
 (`inverse_mod p_sm2 (2 EXP 256) =
   115792089102516462125480396441826910452883803264411231995480180208556130172932`,
  REWRITE_TAC[p_sm2] THEN CONV_TAC(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THEN
  CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN REFL_TAC);;

let SM2_COMB_DEC_CONV =
  REWR_CONV sm2_comb_dec THENC REWRITE_CONV[SM2_COMB_RI; p_sm2] THENC
  NUM_REDUCE_CONV;;

let SM2_COMB_ZPOW_IN = prove
 (`!a. group_zpow sm2_group g_sm2 a IN group_carrier sm2_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_SM2]);;

let sm2_comb_h2_num = dest_numeral(rand(concl sm2_comb_h2));;

let sm2_comb_tab_pair_tm =
  `(&(sm2_comb_dec(FST(EL (128 * s + e) sm2_comb_tab))),
    &(sm2_comb_dec(SND(EL (128 * s + e) sm2_comb_tab)))):int#int`;;

(* |- sm2_comb_enc (group_zpow sm2_group g_sm2 (sm2_comb_tent s e))          *)
(*      (&(sm2_comb_dec(FST(EL (128 * s + e) sm2_comb_tab))),                *)
(*       &(sm2_comb_dec(SND(EL (128 * s + e) sm2_comb_tab))))                *)
(* for numerals s, e: the entries are stored in Montgomery form.             *)

let SM2_COMB_ENTRY_ENC =
  let s_tm = `s:num` and e_tm = `e:num` and two = sm2_hmb_mk_num (num 2) in
  fun s e ->
    let st = mk_small_numeral s and et = mk_small_numeral e in
    let pth0 = (sm2_comb_row s).(e) in
    let eth = SM2_COMB_TENT_CONV
      (list_mk_comb(`sm2_comb_tent`,[st; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let _,x,y = sm2_hmb_dest_pt pth in
    let ptm = vsubst [st,s_tm; et,e_tm] sm2_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV sm2_comb_tab) THENC EL_CONV)
     (rand(rand(rand(lhand ptm)))) in
    let hxv = rand(concl elth) in
    let dxth = SM2_COMB_DEC_CONV (mk_comb(`sm2_comb_dec`,lhand hxv))
    and dvth = SM2_COMB_DEC_CONV (mk_comb(`sm2_comb_dec`,rand hxv)) in
    let hx = dest_numeral(rand(concl dxth))
    and v = dest_numeral(rand(concl dvth)) in
    let cx = sm2_hmb_cong_prove (sm2_hmb_mk_num x)
               (sm2_hmb_imul two (sm2_hmb_mk_num hx)) in
    let cy0 = sm2_hmb_cong_prove (sm2_hmb_mk_num y)
      (sm2_hmb_isub (sm2_hmb_imul two (sm2_hmb_mk_num v))
                     (sm2_hmb_mk_num sm2_comb_h2_num)) in
    let cytm = vsubst [sm2_hmb_mk_num y,`yy:int`; sm2_hmb_mk_num v,`vv:int`]
      `(yy == &2 * vv - &sm2_comb_h2) (mod &p_sm2)` in
    let cy = EQ_MP (SYM(REWRITE_CONV[sm2_comb_h2] cytm)) cy0 in
    let inth = SPEC (rand(lhand(concl pth))) SM2_COMB_ZPOW_IN in
    let encth = MATCH_MP SM2_COMB_ENC_INTRO
      (end_itlist CONJ [pth; inth; cx; cy]) in
    let peq = REWRITE_CONV[elth; FST; SND; dxth; dvth] ptm in
    CONV_RULE(RAND_CONV(REWR_CONV(SYM peq))) encth;;

let SM2_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(rand(rator w)) in
    let s = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    ACCEPT_TAC(SM2_COMB_ENTRY_ENC s e));;

let SM2_COMB_TAB_ENC = prove
 (`!s e. s < 4 /\ e < 128
         ==> sm2_comb_enc (group_zpow sm2_group g_sm2 (sm2_comb_tent s e))
               (&(sm2_comb_dec(FST(EL (128 * s + e) sm2_comb_tab))),
                &(sm2_comb_dec(SND(EL (128 * s + e) sm2_comb_tab))))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  SM2_COMB_TAB_TAC);;

(* The same, with the encoding spelled out: the decoded entry (hx,v) gives   *)
(* the point (x,y) as x == 2 * hx and y == 2 * v - sm2_comb_h2.              *)

let SM2_COMB_TAB_POINTS = prove
 (`!s e. s < 4 /\ e < 128
         ==> ?x y. group_zpow sm2_group g_sm2 (sm2_comb_tent s e) =
                   SOME(x,y) /\
                   (x == &2 * &(sm2_comb_dec(FST(EL (128 * s + e) sm2_comb_tab))))
                   (mod &p_sm2) /\
                   (y == &2 * &(sm2_comb_dec(SND(EL (128 * s + e) sm2_comb_tab))) -
                         &sm2_comb_h2) (mod &p_sm2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SM2_COMB_TAB_ENC) THEN
  REWRITE_TAC[sm2_comb_enc] THEN MESON_TAC[]);;

let SM2_COMB_H2_CONG = prove
 (`(&sm2_comb_h2raw == &2 pow 256 - &1) (mod &p_sm2)`,
  REWRITE_TAC[sm2_comb_h2raw; p_sm2] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `-- &1:int` THEN CONV_TAC INT_REDUCE_CONV);;

let SM2_COMB_H2_DEC = prove
 (`sm2_comb_dec sm2_comb_h2raw = sm2_comb_h2`,
  CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV sm2_comb_h2raw) THENC
                     SM2_COMB_DEC_CONV)) THEN
  REWRITE_TAC[sm2_comb_h2]);;

(* The decoding as a congruence. *)

let SM2_COMB_DEC_CONG = prove
 (`!v. (&(sm2_comb_dec v) == &(inverse_mod p_sm2 (2 EXP 256)) * &v)
       (mod &p_sm2)`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_dec; GSYM INT_OF_NUM_REM;
                           GSYM INT_OF_NUM_MUL; INT_REM_MOD_SELF]);;

(* ========================================================================= *)
(* Block sums: sum_{q<32} 2^(8q) c_q with |c_q| <= 2^7 is 0 mod n_sm2      *)
(* only if all c_q are 0.                                                    *)
(* ========================================================================= *)

let sm2_comb_bval = new_definition
 `sm2_comb_bval (c:num->int) = isum (0..31) (\q. &2 pow (8 * q) * c q)`;;

let SM2_COMB_BLOCK_PARTIAL_BOUND = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 7)
         ==> &255 * abs(isum (0..m) (\q. &2 pow (8 * q) * c q)) <=
             &2 pow 7 * (&2 pow (8 * (m + 1)) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `q <= m ==> q <= SUC m`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `8 * (SUC m + 1) = 8 * (m + 1) + 8`;
                ARITH_RULE `8 * SUC m = 8 * (m + 1)`; INT_POW_ADD] THEN
    MP_TAC(ISPECL [`&2:int`; `8 * (m + 1)`] INT_POW_LE) THEN
    REWRITE_TAC[INT_POS] THEN
    SPEC_TAC(`(&2 pow (8 * (m + 1))):int`,`P:int`) THEN
    SPEC_TAC(`isum (0..m) (\q. &2 pow (8 * q) * c q)`,`S:int`) THEN
    SPEC_TAC(`(c:num->int) (SUC m)`,`d:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`S:int`; `P * d:int`] INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `P * abs d:int <= P * &2 pow 7` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let SM2_COMB_BLOCK_STEP0 = prove
 (`!S P d:int. abs S < P /\ S + P * d = &0 ==> d = &0 /\ S = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `d:int = &0` THENL
   [UNDISCH_TAC `S + P * d:int = &0` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `P * &1 <= P * abs(d:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(P * d:int) = abs S` MP_TAC THENL
   [SUBGOAL_THEN `P * d:int = --S` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_ABS_NEG]];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_MUL] THEN
  SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
   [REWRITE_TAC[INT_ABS_REFL] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_INT_ARITH_TAC);;

let SM2_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 7)
         ==> abs(isum (0..m) (\q. &2 pow (8 * q) * c q)) <
             &2 pow (8 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SM2_COMB_BLOCK_PARTIAL_BOUND) THEN
  MP_TAC(ISPECL [`&2:int`; `8 * (m + 1)`] INT_POW_LE) THEN
  REWRITE_TAC[INT_POS] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let SM2_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ sm2_comb_bval c = &0
       ==> !q. q < 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_bval] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= 31
        ==> isum (0..31 - k) (\q. &2 pow (8 * q) * c q) = &0 /\
            (!q. 31 - k < q /\ q <= 31 ==> c q = &0)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SUB_0] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `m = 31 - SUC k` THEN
    SUBGOAL_THEN `31 - k = SUC m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`isum (0..m) (\q. &2 pow (8 * q) * c q)`;
                  `(&2 pow (8 * SUC m)):int`; `(c:num->int) (SUC m)`]
      SM2_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC m = 8 * (m + 1)`] THEN
      MATCH_MP_TAC SM2_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let SM2_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ q0 < 32 /\
          ~(c q0 = &0)
          ==> ~((sm2_comb_bval c == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sm2_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_sm2:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] SM2_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM sm2_comb_bval]] THEN
    REWRITE_TAC[n_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` SM2_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j s (the teeth of column j in table s),      *)
(* C n j (their sum), R n j = sum_{t=j}^{7} 2^(t-j) C n t, and the two      *)
(* partial sums U n j, V n j after column j (U + V = R).                     *)
(* ========================================================================= *)

let sm2_comb_T = new_definition
 `sm2_comb_T n j s =
    isum (0..7) (\u. sm2_hmb_sbit (sm2_comb_b n) (64 * s + 8 * u + j) *
                     &2 pow (64 * s + 8 * u))`;;

let sm2_comb_C = new_definition
 `sm2_comb_C n j =
    sm2_comb_T n j 0 + sm2_comb_T n j 1 + sm2_comb_T n j 2 +
    sm2_comb_T n j 3`;;

let sm2_comb_R = new_definition
 `sm2_comb_R n j = isum (j..7) (\t. &2 pow (t - j) * sm2_comb_C n t)`;;

let sm2_comb_U = new_definition
 `sm2_comb_U n j =
  sm2_comb_R n (j + 1) + sm2_comb_T n j 0 + sm2_comb_T n j 1`;;

let sm2_comb_V = new_definition
 `sm2_comb_V n j =
  sm2_comb_R n (j + 1) + sm2_comb_T n j 2 + sm2_comb_T n j 3`;;

let sm2_comb_blk = new_definition
 `sm2_comb_blk n j q =
    isum (j..7) (\t.
                  &2 pow (t - j) * sm2_hmb_sbit (sm2_comb_b n) (8 * q + t))`;;

(* Block forms. *)

let SM2_COMB_BVAL_ADD = prove
 (`!c d. sm2_comb_bval c + sm2_comb_bval d = sm2_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[sm2_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let SM2_COMB_BVAL_SUB = prove
 (`!c d. sm2_comb_bval c - sm2_comb_bval d = sm2_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[sm2_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let SM2_COMB_BVAL_NEG = prove
 (`!c. --(sm2_comb_bval c) = sm2_comb_bval (\q. --(c q))`,
  REWRITE_TAC[sm2_comb_bval; GSYM ISUM_NEG; INT_MUL_RNEG]);;

let SM2_COMB_T_BLOCK = prove
 (`!n j s. s < 4
           ==> sm2_comb_T n j s =
               sm2_comb_bval (\q. if q DIV 8 = s
                                   then sm2_hmb_sbit (sm2_comb_b n) (8 * q + j)
                                   else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `s < 4 <=> s = 0 \/ s = 1 \/ s = 2 \/ s = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[sm2_comb_T; sm2_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  CONV_TAC INT_RING);;

let SM2_COMB_C_BLOCK = prove
 (`!n j. sm2_comb_C n j =
         sm2_comb_bval (\q. sm2_hmb_sbit (sm2_comb_b n) (8 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sm2_comb_C; sm2_comb_T; sm2_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC INT_RING);;

let SM2_COMB_R_BLOCK = prove
 (`!n j. sm2_comb_R n j = sm2_comb_bval (sm2_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sm2_comb_R; SM2_COMB_C_BLOCK; sm2_comb_bval;
              sm2_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let SM2_COMB_R_12 = prove
 (`!n. sm2_comb_R n 8 = &0`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let SM2_COMB_R_STEP = prove
 (`!n j. j <= 7
         ==> sm2_comb_R n j = sm2_comb_C n j + &2 * sm2_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sm2_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

let SM2_COMB_UV_SUM = prove
 (`!n j. j <= 7 ==> sm2_comb_U n j + sm2_comb_V n j = sm2_comb_R n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SM2_COMB_R_STEP] THEN
  REWRITE_TAC[sm2_comb_U; sm2_comb_V; sm2_comb_C] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = sm2_comb_kodd n.                      *)
(* ========================================================================= *)

let SM2_COMB_ISUM_REINDEX8 = prove
 (`!f k. isum (0..8 * k + 7) f =
         isum (0..k) (\q. isum (0..7) (\t. f (8 * q + t)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC k + 7 = (8 * k + 7) + 8`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(8 * k + 7) + 1 = 0 + 8 * SUC k`;
              ARITH_RULE `(8 * k + 7) + 8 = 7 + 8 * SUC k`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_SYM]);;

let SM2_COMB_KODD_PROPS = prove
 (`!n. ODD(sm2_comb_kodd n) /\ 1 <= sm2_comb_kodd n /\
       sm2_comb_kodd n <= n_sm2`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_sm2 < n_sm2` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_sm2] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_sm2` MP_TAC THENL
   [REWRITE_TAC[n_sm2] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_sm2`,`k:num`) THEN SPEC_TAC(`n_sm2`,`N:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `ODD(N - k)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[ODD_SUB] THEN ASM_MESON_TAC[NOT_EVEN];
      ASM_ARITH_TAC];
    SUBGOAL_THEN `ODD k` ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_EVEN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(k = 0)` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN
      REWRITE_TAC[ODD];
      ASM_ARITH_TAC]]);;

let SM2_COMB_R_0 = prove
 (`!n. sm2_comb_R n 0 = &(sm2_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[SM2_COMB_R_BLOCK; sm2_comb_bval; sm2_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..31) (\q. isum (0..7) (\t. &2 pow (8 * q) *
       &2 pow t * sm2_hmb_sbit (sm2_comb_b n) (8 * q + t))) =
    isum (0..255) (\p. sm2_hmb_sbit (sm2_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `255 = 8 * 31 + 7`; SM2_COMB_ISUM_REINDEX8] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[SM2_HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[sm2_comb_b] THEN
  MP_TAC(SPEC `n:num` SM2_COMB_KODD_PROPS) THEN
  SPEC_TAC(`sm2_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_sm2]) THEN
  SUBGOAL_THEN `(m + 2 EXP 255) MOD 2 EXP 256 = m + 2 EXP 255` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let SM2_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let SM2_COMB_BLK_BOUND = prove
 (`!n j q. j <= 7 ==> abs(sm2_comb_blk n j q) <= &2 pow (8 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sm2_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * sm2_hmb_sbit (sm2_comb_b n) (8 * q + t)`;
    `0`; `7 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 7 ==> 7 - j + j = 7`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 7 ==> 8 - j = (7 - j) + 1`] THEN
  MATCH_MP_TAC SM2_HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`sm2_comb_b n`; `8 * q + p + j`] SM2_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SM2_COMB_BLK_NZ = prove
 (`!n j q. j <= 7 ==> ~(sm2_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[sm2_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..7)
      (\t. &2 pow (t - j) * sm2_hmb_sbit (sm2_comb_b n) (8 * q + t)) =
    &2 * isum (j + 1..7)
      (\t. &2 pow (t - (j + 1)) * sm2_hmb_sbit (sm2_comb_b n) (8 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC SM2_COMB_ODD_NZ THEN REWRITE_TAC[SM2_HMB_SBIT_CASES]]);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_sm2 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let SM2_COMB_SBIT_ABS = prove
 (`!u p. abs(sm2_hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] SM2_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SM2_COMB_SBIT_NZ = prove
 (`!u p. ~(sm2_hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] SM2_HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let SM2_COMB_BLK_BOUND7 = prove
 (`!n j q. 1 <= j /\ j <= 7 ==> abs(sm2_comb_blk n j q) <= &127`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] SM2_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`8 - j`; `7`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let SM2_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("sm2_hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("sm2_comb_blk",_),_),_),_) -> true | _ -> false in
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] SM2_COMB_SBIT_ABS))
      (find_terms is_sb w)) THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] SM2_COMB_BLK_BOUND7))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

let SM2_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[SM2_COMB_T_BLOCK; SM2_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[SM2_COMB_BVAL_ADD; SM2_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC SM2_COMB_BLOCK_NZ;;

let SM2_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL [SM2_COMB_DIGIT_TAC; ALL_TAC];;

let SM2_COMB_NONDEG_T01 = prove
 (`!n j. ~((sm2_comb_T n j 0 - sm2_comb_T n j 1 == &0) (mod &n_sm2)) /\
         ~((sm2_comb_T n j 0 + sm2_comb_T n j 1 == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN SM2_COMB_NONDEG_PREP_TAC THEN
  SM2_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[SM2_COMB_SBIT_NZ]);;

let SM2_COMB_NONDEG_T23 = prove
 (`!n j. ~((sm2_comb_T n j 2 - sm2_comb_T n j 3 == &0) (mod &n_sm2)) /\
         ~((sm2_comb_T n j 2 + sm2_comb_T n j 3 == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN SM2_COMB_NONDEG_PREP_TAC THEN
  SM2_COMB_NONDEG_Q0_TAC `16` THEN REWRITE_TAC[SM2_COMB_SBIT_NZ]);;

let SM2_COMB_NONDEG_UV = prove
 (`!n j. ~((sm2_comb_T n j 0 + sm2_comb_T n j 1 - sm2_comb_T n j 2 -
            sm2_comb_T n j 3 == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN SM2_COMB_NONDEG_PREP_TAC THEN
  SM2_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[SM2_COMB_SBIT_NZ]);;

let SM2_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 7 ==> ~((sm2_comb_R n j == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SM2_COMB_NONDEG_PREP_TAC THEN
  SM2_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[SM2_COMB_BLK_NZ]);;

let SM2_COMB_NONDEG_RT = prove
 (`!n j. j <= 6
         ==> ~((sm2_comb_R n (j + 1) + (sm2_comb_T n j 0 + sm2_comb_T n j 1)
                == &0) (mod &n_sm2)) /\
             ~((sm2_comb_R n (j + 1) - (sm2_comb_T n j 0 + sm2_comb_T n j 1)
                == &0) (mod &n_sm2)) /\
             ~((sm2_comb_R n (j + 1) + (sm2_comb_T n j 2 + sm2_comb_T n j 3)
                == &0) (mod &n_sm2)) /\
             ~((sm2_comb_R n (j + 1) - (sm2_comb_T n j 2 + sm2_comb_T n j 3)
                == &0) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN SM2_COMB_NONDEG_PREP_TAC THENL
   [SM2_COMB_NONDEG_Q0_TAC `16`; SM2_COMB_NONDEG_Q0_TAC `16`;
    SM2_COMB_NONDEG_Q0_TAC `0`; SM2_COMB_NONDEG_Q0_TAC `0`] THEN
  ASM_SIMP_TAC[SM2_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The lookups: entry idx n j s of table s, complemented iff neg n j s,      *)
(* encodes T n j s G for j = 7 and -T n j s G for j < 7.                   *)
(* ========================================================================= *)

let SM2_COMB_BITS7 = prove
 (`!b:num->num u.
     (!i. b i < 2) /\ u < 7
     ==> ((nsum (0..7) (\i. 2 EXP i * b i) MOD 128) DIV 2 EXP u) MOD 2 =
         b u /\
         ((127 - nsum (0..7) (\i. 2 EXP i * b i) MOD 128) DIV 2 EXP u) MOD 2 =
         1 - b u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum (0..7) (\i. 2 EXP i * b i) MOD 128 = nsum (0..6) (\i. 2 EXP i * b i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `128 = 2 EXP 7`] THEN
    ASM_SIMP_TAC[DIGITSUM_MOD; FINITE_NUMSEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `127 - nsum (0..6) (\i. 2 EXP i * b i) =
    nsum (0..6) (\i. 2 EXP i * (1 - b i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x + y = 127 ==> 127 - x = y`) THEN
    REWRITE_TAC[GSYM NSUM_ADD_NUMSEG; GSYM LEFT_ADD_DISTRIB] THEN
    SUBGOAL_THEN
      `!i. (b:num->num) i + (1 - b i) = 1` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `i:num`) THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `u IN 0..6` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIGITSUM_DIV_MOD; FINITE_NUMSEG; ARITH_RULE `1 - x < 2`]);;

let SM2_COMB_TENT_IDX = prove
 (`!n j s. sm2_comb_tent s (sm2_comb_idx n j s) =
           if sm2_comb_top n j s then sm2_comb_T n j s
           else --(sm2_comb_T n j s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\u. (sm2_comb_b n DIV 2 EXP (64 * s + 8 * u + j)) MOD 2`
    SM2_COMB_BITS7) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; GSYM sm2_comb_win] THEN
  DISCH_TAC THEN
  REWRITE_TAC[sm2_comb_tent; sm2_comb_T; sm2_comb_idx] THEN
  REWRITE_TAC[ARITH_RULE `7 = SUC 6`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_CASES_TAC `sm2_comb_top n j s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `sm2_hmb_sbit (sm2_comb_b n) (64 * s + 56 + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `sm2_comb_top n j s` THEN
      REWRITE_TAC[sm2_comb_top; sm2_hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[sm2_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`];
    SUBGOAL_THEN `sm2_hmb_sbit (sm2_comb_b n) (64 * s + 56 + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~sm2_comb_top n j s` THEN
      REWRITE_TAC[sm2_comb_top; sm2_hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[sm2_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`] THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let SM2_COMB_ENC_COMPL = prove
 (`!P hx v. sm2_comb_enc P (&hx,&(sm2_comb_dec v)) /\ v < 2 EXP 256
            ==> sm2_comb_enc (group_inv sm2_group P)
                              (&hx,&(sm2_comb_dec(2 EXP 256 - 1 - v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sm2_comb_enc] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `--Y rem &p_sm2`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[SM2_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPEC `2 EXP 256 - 1 - v` SM2_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `v:num` SM2_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `sm2_comb_h2raw` SM2_COMB_DEC_CONG) THEN
  REWRITE_TAC[SM2_COMB_H2_DEC] THEN
  SUBGOAL_THEN `&(2 EXP 256 - 1 - v):int = &2 pow 256 - &1 - &v`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x + &v + &1 = y ==> x = y - &1 - &v:int`) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `v < 2 EXP 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN
  MP_TAC SM2_COMB_H2_CONG THEN
  UNDISCH_TAC
   `(Y == &2 * &(sm2_comb_dec v) - &sm2_comb_h2) (mod &p_sm2)` THEN
  SPEC_TAC(`&(inverse_mod p_sm2 (2 EXP 256)):int`,`ri:int`) THEN
  SPEC_TAC(`&(sm2_comb_dec (2 EXP 256 - 1 - v)):int`,`dw:int`) THEN
  SPEC_TAC(`&(sm2_comb_dec v):int`,`dv:int`) THEN
  SPEC_TAC(`&sm2_comb_h2:int`,`h:int`) THEN
  SPEC_TAC(`&sm2_comb_h2raw:int`,`hr:int`) THEN
  SPEC_TAC(`(&2 pow 256):int`,`r:int`) THEN SPEC_TAC(`&v:int`,`w:int`) THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_LOOKUP = prove
 (`!n j s.
     s < 4
     ==> sm2_comb_enc
          (group_zpow sm2_group g_sm2
            (if j < 7 then --(sm2_comb_T n j s) else sm2_comb_T n j s))
          (&(sm2_comb_ent_x n j s),&(sm2_comb_ent_v n j s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:num`; `sm2_comb_idx n j s`] SM2_COMB_TAB_ENC) THEN
  ASM_REWRITE_TAC[SM2_COMB_IDX_BOUND; SM2_COMB_TENT_IDX] THEN
  MP_TAC(SPEC `128 * s + sm2_comb_idx n j s` SM2_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] SM2_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[sm2_comb_ent_x; sm2_comb_ent_v; sm2_comb_sent_x;
              sm2_comb_sent_v; sm2_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * s + sm2_comb_idx n j s) sm2_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:num`; `v:num`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `v < p_sm2` THEN REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < 7` THEN ASM_CASES_TAC `sm2_comb_top n j s` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP SM2_COMB_ENC_COMPL
           (CONJ th (ASSUME `v < 2 EXP 256`)))) THEN
    REWRITE_TAC[GSYM SM2_HMB_ZPOW_NEG; INT_NEG_NEG] THEN NO_TAC) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The composition over the 8 columns and the final result.                 *)
(* ========================================================================= *)

let SM2_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let SM2_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let SM2_COMB_TUPLE7 = prove
 (`!t:int#int#int#int#int#int#int. ?a b c d e f g. t = (a,b,c,d,e,f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let SM2_COMB_TUPLE13 = prove
 (`!t:int#int#int#int#int#int#int#int#int#int#int#int#int.
     ?a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13.
       t = (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let SM2_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_sm2)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_sm2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_UV_FACTS = prove
 (`!n j. j <= 6
         ==> sm2_comb_U n (j + 1) + sm2_comb_V n (j + 1) =
             sm2_comb_R n (j + 1) /\
             sm2_comb_U n (j + 1) - sm2_comb_V n (j + 1) =
             sm2_comb_T n (j + 1) 0 + sm2_comb_T n (j + 1) 1 -
             sm2_comb_T n (j + 1) 2 - sm2_comb_T n (j + 1) 3 /\
             sm2_comb_U n j =
             sm2_comb_R n (j + 1) + sm2_comb_T n j 0 + sm2_comb_T n j 1 /\
             sm2_comb_V n j =
             sm2_comb_R n (j + 1) + sm2_comb_T n j 2 + sm2_comb_T n j 3`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SM2_COMB_UV_SUM THEN ASM_ARITH_TAC;
    REWRITE_TAC[sm2_comb_U; sm2_comb_V] THEN INT_ARITH_TAC;
    REWRITE_TAC[sm2_comb_U];
    REWRITE_TAC[sm2_comb_V]]);;

(* For a goal ~((x == y) (mod &n_sm2)): find an assumption ~((e == &0) ...)
   with x - y = e or y - x = e, given the facts SM2_COMB_UV_FACTS at j. *)

let SM2_COMB_NOT_CONG_TAC =
  let is_nz c =
    is_neg c &&
    (try fst(dest_const(repeat rator (dest_neg c))) = "==" &&
         rand(rator(dest_neg c)) = `&0:int`
     with Failure _ -> false) in
  MATCH_MP_TAC SM2_COMB_NOT_CONG_FROM THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_nz c then
      let e = rand(rator(rator(dest_neg c))) in
      EXISTS_TAC e THEN CONJ_TAC THENL
       [ACCEPT_TAC th;
        MP_TAC(MP (SPECL [`n:num`; `j:num`] SM2_COMB_UV_FACTS) (ASSUME
            `j <= 6`)) THEN
        INT_ARITH_TAC]
    else NO_TAC);;

let SM2_COMB_COLUMN_STEP = prove
 (`!n j xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
    oxU oyU oxV oyV oW.
     j <= 6 /\
     sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_U n (j + 1))))
                   (xU,yU,W) /\
     sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_V n (j + 1))))
                   (xV,yV,W) /\
     sm2_comb_stage0 xU yU xV yV W
        (&(sm2_comb_ent_x n j 0)) (&(sm2_comb_ent_v n j 0))
        (&(sm2_comb_ent_x n j 1)) (&(sm2_comb_ent_v n j 1))
        (&(sm2_comb_ent_x n j 2)) (&(sm2_comb_ent_v n j 2))
        (&(sm2_comb_ent_x n j 3)) (&(sm2_comb_ent_v n j 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
     sm2_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt =
     (oxU,oyU,oxV,oyV,oW)
     ==> sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_U n j)))
                       (oxU,oyU,oW) /\
         sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_V n j)))
                       (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 7 /\ 1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `j:num`; s] SM2_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] SM2_COMB_NONDEG_T01) THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] SM2_COMB_NONDEG_T23) THEN
  ASSUME_TAC(SPECL [`n:num`; `j + 1`] SM2_COMB_NONDEG_UV) THEN
  MP_TAC(SPECL [`n:num`; `j + 1`] SM2_COMB_NONDEG_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`] SM2_COMB_NONDEG_RT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow sm2_group g_sm2 (--(sm2_comb_U n (j + 1)))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_V n (j + 1)))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_T n j 0))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_T n j 1))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_T n j 2))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_T n j 3))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `&(sm2_comb_ent_x n j 0):int`; `&(sm2_comb_ent_v n j 0):int`;
    `&(sm2_comb_ent_x n j 1):int`; `&(sm2_comb_ent_v n j 1):int`;
    `&(sm2_comb_ent_x n j 2):int`; `&(sm2_comb_ent_v n j 2):int`;
    `&(sm2_comb_ent_x n j 3):int`; `&(sm2_comb_ent_v n j 3):int`;
    `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   SM2_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM SM2_HMB_ZPOW_NEG; SM2_HMB_ZPOW_ADD; SM2_HMB_ZPOW_EQ; INT_NEG_NEG] THEN
    REPEAT CONJ_TAC THEN SM2_COMB_NOT_CONG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SM2_HMB_ZPOW_ADD] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> a /\ b ==> c /\ d`) THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MP (SPECL [`n:num`; `j:num`] SM2_COMB_UV_FACTS) (ASSUME
      `j <= 6`)) THEN INT_ARITH_TAC);;

let SM2_COMB_ST_STEP = prove
 (`!n i xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt.
     sm2_comb_st n i = (xU,yU,xV,yV,W) /\
     sm2_comb_stage0 xU yU xV yV W
        (&(sm2_comb_ent_x n (6 - i) 0)) (&(sm2_comb_ent_v n (6 - i) 0))
        (&(sm2_comb_ent_x n (6 - i) 1)) (&(sm2_comb_ent_v n (6 - i) 1))
        (&(sm2_comb_ent_x n (6 - i) 2)) (&(sm2_comb_ent_v n (6 - i) 2))
        (&(sm2_comb_ent_x n (6 - i) 3)) (&(sm2_comb_ent_v n (6 - i) 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt)
     ==> sm2_comb_st n (SUC i) =
         sm2_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA
           cxAt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sm2_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let SM2_COMB_ST_0 = prove
 (`!n. ?xU yU xV yV W.
        sm2_comb_st n 0 = (xU,yU,xV,yV,W) /\
        sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_U n 7)))
                      (xU,yU,W) /\
        sm2_comb_jac (group_zpow sm2_group g_sm2 (--(sm2_comb_V n 7)))
                      (xV,yV,W)`,
  GEN_TAC THEN
  MP_TAC(ISPEC
   `sm2_comb_begin0
      (&(sm2_comb_ent_x n 7 0)) (&(sm2_comb_ent_v n 7 0))
      (&(sm2_comb_ent_x n 7 1)) (&(sm2_comb_ent_v n 7 1))
      (&(sm2_comb_ent_x n 7 2)) (&(sm2_comb_ent_v n 7 2))
      (&(sm2_comb_ent_x n 7 3)) (&(sm2_comb_ent_v n 7 3))`
   SM2_COMB_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `sm2_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
      (&(sm2_comb_ent_x n 7 0)) (&(sm2_comb_ent_v n 7 0))
      (&(sm2_comb_ent_x n 7 1)) (&(sm2_comb_ent_v n 7 1))
      (&(sm2_comb_ent_x n 7 2)) (&(sm2_comb_ent_v n 7 2))
      (&(sm2_comb_ent_x n 7 3)) (&(sm2_comb_ent_v n 7 3))`
   SM2_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sm2_comb_st; sm2_comb_begin] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `7`; s] SM2_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow sm2_group g_sm2 (sm2_comb_T n 7 0)`;
    `group_zpow sm2_group g_sm2 (sm2_comb_T n 7 1)`;
    `group_zpow sm2_group g_sm2 (sm2_comb_T n 7 2)`;
    `group_zpow sm2_group g_sm2 (sm2_comb_T n 7 3)`;
    `&(sm2_comb_ent_x n 7 0):int`; `&(sm2_comb_ent_v n 7 0):int`;
    `&(sm2_comb_ent_x n 7 1):int`; `&(sm2_comb_ent_v n 7 1):int`;
    `&(sm2_comb_ent_x n 7 2):int`; `&(sm2_comb_ent_v n 7 2):int`;
    `&(sm2_comb_ent_x n 7 3):int`; `&(sm2_comb_ent_v n 7 3):int`;
    `cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   SM2_COMB_BEGIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM SM2_HMB_ZPOW_NEG; SM2_HMB_ZPOW_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SM2_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `sm2_comb_T n 7 0 - sm2_comb_T n 7 1`;
      EXISTS_TAC `sm2_comb_T n 7 0 + sm2_comb_T n 7 1`;
      EXISTS_TAC `sm2_comb_T n 7 2 - sm2_comb_T n 7 3`;
      EXISTS_TAC `sm2_comb_T n 7 2 + sm2_comb_T n 7 3`] THEN
    REWRITE_TAC[SM2_COMB_NONDEG_T01; SM2_COMB_NONDEG_T23] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SM2_HMB_ZPOW_NEG; SM2_HMB_ZPOW_ADD] THEN
  REWRITE_TAC[sm2_comb_U; sm2_comb_V; ARITH; SM2_COMB_R_12; INT_ADD_LID]);;

let SM2_COMB_ST_INV = prove
 (`!n i. i <= 7
         ==> ?xU yU xV yV W.
               sm2_comb_st n i = (xU,yU,xV,yV,W) /\
               sm2_comb_jac
                (group_zpow sm2_group g_sm2 (--(sm2_comb_U n (7 - i))))
                (xU,yU,W) /\
               sm2_comb_jac
                (group_zpow sm2_group g_sm2 (--(sm2_comb_V n (7 - i))))
                (xV,yV,W)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; SM2_COMB_ST_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `7 - i = (6 - i) + 1 /\ 7 - SUC i = 6 - i`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `sm2_comb_stage0 xU yU xV yV W
      (&(sm2_comb_ent_x n (6 - i) 0)) (&(sm2_comb_ent_v n (6 - i) 0))
      (&(sm2_comb_ent_x n (6 - i) 1)) (&(sm2_comb_ent_v n (6 - i) 1))
      (&(sm2_comb_ent_x n (6 - i) 2)) (&(sm2_comb_ent_v n (6 - i) 2))
      (&(sm2_comb_ent_x n (6 - i) 3)) (&(sm2_comb_ent_v n (6 - i) 3))`
   SM2_COMB_TUPLE13) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `sm2_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt`
   SM2_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `i:num`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`] SM2_COMB_ST_STEP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`n:num`; `6 - i`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
     SM2_COMB_COLUMN_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `6 - i <= 6`]]);;

(* The scalar of the result. *)

let SM2_COMB_KODD_CONG = prove
 (`!n. (&n == (if sm2_comb_flip n then --(&(sm2_comb_kodd n))
              else &(sm2_comb_kodd n))) (mod &n_sm2)`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_flip; sm2_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_sm2 <= n_sm2` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_sm2] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_sm2:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let represents_plain_sm2 = new_definition
 `represents_plain_sm2 P (x,y,z) <=>
        x < p_sm2 /\ y < p_sm2 /\ z < p_sm2 /\
        weierstrass_of_jacobian (integer_mod_ring p_sm2)
         (tripled (modular_decode (256,p_sm2)) (x,y,z)) = P`;;

let SM2_COMB_RESULT = prove
 (`!n. ?x y z. sm2_comb_result n = (&x,&y,&z) /\
               represents_plain_sm2 (group_pow sm2_group g_sm2 n) (x,y,z)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `7`] SM2_COMB_ST_INV) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `sm2_comb_last xU yU xV yV W` SM2_COMB_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`; `Z:int`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow sm2_group g_sm2 (--(sm2_comb_U n 0))`;
    `group_zpow sm2_group g_sm2 (--(sm2_comb_V n 0))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `X:int`; `Y:int`; `Z:int`] SM2_COMB_LAST) THEN
  ASM_REWRITE_TAC[SM2_HMB_ZPOW_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SM2_COMB_NOT_CONG_FROM THEN
    EXISTS_TAC `sm2_comb_T n 0 0 + sm2_comb_T n 0 1 -
                sm2_comb_T n 0 2 - sm2_comb_T n 0 3` THEN
    REWRITE_TAC[SM2_COMB_NONDEG_UV] THEN
    REWRITE_TAC[sm2_comb_U; sm2_comb_V] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SM2_HMB_ZPOW_ADD; GSYM SM2_HMB_ZPOW_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(--a + --b):int = a + b`] THEN
  SIMP_TAC[SM2_COMB_UV_SUM; LE_0; SM2_COMB_R_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow sm2_group g_sm2 n =
    if sm2_comb_flip n
    then group_inv sm2_group
          (group_zpow sm2_group g_sm2 (&(sm2_comb_kodd n)))
    else group_zpow sm2_group g_sm2 (&(sm2_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM SM2_HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` SM2_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[SM2_HMB_ZPOW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Y'. (if sm2_comb_flip n /\ ~(Y = &0) then &p_sm2 - Y else Y) = Y' /\
         &0 <= Y' /\ Y' < &p_sm2 /\
         weierstrass_of_jacobian (integer_mod_ring p_sm2) (X,Y',Z) =
         (if sm2_comb_flip n
          then group_inv sm2_group
                (group_zpow sm2_group g_sm2 (&(sm2_comb_kodd n)))
          else group_zpow sm2_group g_sm2 (&(sm2_comb_kodd n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `sm2_comb_flip n` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `if Y = &0 then &0 else &p_sm2 - Y` THEN
      ASM_SIMP_TAC[SM2_COMB_NEG_WEIER] THEN
      CONJ_TAC THENL
      [ASM_CASES_TAC `Y = &0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `Y:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[sm2_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`num_of_int X`; `num_of_int Y'`; `num_of_int Z`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[represents_plain_sm2; tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT; INT_REM_LT]);;

(* The same, as a represents_plain_sm2 statement. *)

let SM2_COMB_RESULT_REPRESENTS = prove
 (`!n x y z. sm2_comb_result n = (&x,&y,&z)
             ==> represents_plain_sm2 (group_pow sm2_group g_sm2 n) (x,y,z)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` SM2_COMB_RESULT) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* The same with the final state and the final addition of the code, and
   the optional negation of Y in num form (as the code's last segment). *)

let SM2_COMB_RESULT_NUM = prove
 (`!n xU yU xV yV W x y z.
     sm2_comb_st n 7 = (xU,yU,xV,yV,W) /\
     sm2_comb_last xU yU xV yV W = (&x,&y,&z)
     ==> represents_plain_sm2 (group_pow sm2_group g_sm2 n)
          (x,(if sm2_comb_flip n /\ ~(y = 0) then p_sm2 - y else y),z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` SM2_COMB_RESULT) THEN
  REWRITE_TAC[sm2_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':num`; `y':num`; `z':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if sm2_comb_flip n /\ ~(y = 0) then p_sm2 - y else y) = y'`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_cond(lhand(concl th)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_ARITH `&p - &y:int = &z <=> &z + &y = &p`;
                INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the num priority.                                                 *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

(* ========================================================================= *)
(* Glue between the node facts of the code proofs and the definitions of     *)
(* the comb (the column computations and the states sm2_comb_st,             *)
(* sm2_comb_cross):                                                          *)
(*                                                                           *)
(*   COMB_LET_MATCH def args facts   (the let-chain matching engine)         *)
(*                                                                           *)
(* Unfolding lemmas for the composition:                                     *)
(*   SM2_COMB_ST_0_BEGIN   st n 0 = begin1 of begin0's outputs (column 7)  *)
(*   SM2_COMB_CROSS_ST     cross n i = stage0 of st n i (column 6 - i)     *)
(*   SM2_COMB_CROSS_0      the same for i = 0 (column 6)                   *)
(*   SM2_COMB_ST_SUC       st n (SUC i) = stage1 of cross n i                *)
(*   SM2_COMB_ST_7        st n 7 = stage1 of cross n 6                   *)
(*   SM2_COMB_CROSS_SUC    cross n (SUC i) = stage0 (column 5 - i) of        *)
(*                          stage1 of cross n i                              *)
(*   SM2_COMB_RESULT_CROSS the result from cross n 6, stage1 and last      *)
(*                                                                           *)
(* Num forms with bounds (every value < p_sm2, so it fits a bignum slot):    *)
(*   SM2_COMB_CROSS_NUM, SM2_COMB_ST_NUM, SM2_COMB_BEGIN0_NUM, and for       *)
(*   arbitrary arguments SM2_COMB_STAGE0_NUM, SM2_COMB_STAGE1_NUM,           *)
(*   SM2_COMB_BEGIN1_NUM, SM2_COMB_LAST_NUM.                                 *)
(* ========================================================================= *)

prioritize_int();;

(* ========================================================================= *)
(* The let-chain matching engine COMB_LET_MATCH. It needs only core HOL      *)
(* (LET_DEF, LET_END_DEF) and the generated definitions it is applied to,    *)
(* not the elliptic-curve theories; it defines no constants and no           *)
(* theorems and sets no parser priorities (loading it twice is harmless).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* COMB_LET_MATCH def args facts, for def one of the generated definitions   *)
(* sm2_comb_stage0, _stage1, _begin0, _begin1, _last (|- !... . f x1 .. xn   *)
(* = let ... in (...)), args the n actual int arguments in the order of      *)
(* x1 .. xn (the argument order, not the quantifier order) and facts a       *)
(* list of theorems among which the node facts |- t = sm2_comb_<op> a1 ..    *)
(* (any order; other theorems are ignored, conjunctions are split, a fact    *)
(* sm2_comb_<op> a1 .. = t is also accepted), proves                         *)
(*                                                                           *)
(*   facts' |- f args = (t_1, ..., t_m)                                      *)
(*                                                                           *)
(* where facts' are the node facts used and t_i the value terms of the       *)
(* outputs (fact left-hand sides, or arguments passed through). One pass     *)
(* over the let-chain: for each binding x = e, with the operands of e        *)
(* already replaced by value terms, a fact with right-hand side e is found   *)
(* by a keyed lookup (operator and operand names), e is replaced by its      *)
(* left-hand side and the let is reduced. No arithmetic, no rewriting.       *)
(*                                                                           *)
(* Several facts may have the same right-hand side (begin0's dd2, dd3, dd4   *)
(* are three computations of W2_ - 0): then a later lookup may miss          *)
(* because the fact uses another one of the equal values; such a miss is     *)
(* retried modulo the equalities the facts imply (a congruence closure over  *)
(* the facts, computed only then). A binding with no fact fails with         *)
(*                                                                           *)
(*   COMB_LET_MATCH: no node fact for binding x = e                          *)
(*                                                                           *)
(* (e with the value terms of its operands).                                 *)
(* ------------------------------------------------------------------------- *)

let sm2_comb_glue_ops =
  ["sm2_comb_add"; "sm2_comb_sub"; "sm2_comb_mul"; "sm2_comb_sqr";
   "sm2_comb_half"; "sm2_comb_nadd"; "sm2_comb_dot"];;

let sm2_comb_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) sm2_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let sm2_comb_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let sm2_comb_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map sm2_comb_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let sm2_comb_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if sm2_comb_is_opapp r && not (sm2_comb_is_opapp l) then th :: acc
    else if sm2_comb_is_opapp l && not (sm2_comb_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let sm2_comb_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "sm2_comb_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "sm2_comb_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let sm2_comb_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let sm2_comb_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = sm2_comb_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = sm2_comb_op_congr find e e0 in
              let rr = TRANS (SYM pl)
                        (TRANS th (TRANS eq (TRANS (SYM th0) pl0))) in
              let ms = Hashtbl.fold (fun u (r, pu) acc ->
                  if r = rl then (u, pu) :: acc else acc) uf [] in
              List.iter (fun (u, pu) ->
                  Hashtbl.replace uf u (rl0, TRANS pu rr)) ms;
              Hashtbl.replace uf rl (rl0, rr);
              changed := true
            end
        with Not_found -> Hashtbl.add t k fe)
      facts;
    tbl := t
  done;
  find, !tbl;;

(* number of lookups that needed the congruence closure (for diagnostics) *)

let sm2_comb_glue_fallbacks = ref 0;;

let COMB_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    (* the quantifier order of a definition is not its argument order *)
    let dth = SPEC_ALL def in
    let vs = snd(strip_comb(lhs(concl dth))) in
    if length vs <> length args then
      failwith ("COMB_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "COMB_LET_MATCH: arguments do not fit the definition" in
    let facts = sm2_comb_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (sm2_comb_op_key e) (e, th)) (rev facts);
    let cl = lazy (sm2_comb_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (sm2_comb_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (sm2_comb_canon find e) in
          let th = TRANS th0 (sm2_comb_op_congr find e0 e) in
          (incr sm2_comb_glue_fallbacks; th)
      with Failure _ | Not_found ->
        failwith ("COMB_LET_MATCH: no node fact for binding " ^
                  fst(dest_var x) ^ " = " ^ string_of_term e) in
    let rec walk th =
      match rand(concl th) with
        Comb(Comb(Const("LET",_),(Abs(x,Comb(Const("LET_END",_),_)) as g)),e)
        as tm ->
          let fth = lookup x e in
          let l = lhs(concl fth) in
          let th1 = AP_TERM (rator tm) (SYM fth) in
          let th2 = ISPECL [g; l] pth in
          let th3 = BETA_CONV (rand(concl th2)) in
          let th4 = ISPEC (rand(rand(concl th3))) qth in
          walk (TRANS th (TRANS th1 (TRANS th2 (TRANS th3 th4))))
      | _ -> th in
    walk th0;;

(* ------------------------------------------------------------------------- *)
(* Unfolding lemmas for the composition.                                     *)
(*                                                                           *)
(* With the engine's theorems (f args = value terms) these give the states:  *)
(* st n 0 from the begin0 theorem by ST_0_BEGIN, cross n 0 by CROSS_0, the   *)
(* following states by ST_SUC, CROSS_SUC and ST_11, and the result by        *)
(* SM2_COMB_RESULT_NUM or RESULT_CROSS. For begin1, whose x0 .. x3           *)
(* parameters are unused, pass the column-7 terms &(sm2_comb_ent_x n 7 s) *)
(* to the engine for them, as ST_0_BEGIN has.                                *)
(* ------------------------------------------------------------------------- *)

let SM2_COMB_ST_0_BEGIN = prove
 (`!n W W3_ tA tB mA mA2 lB.
     sm2_comb_begin0
       (&(sm2_comb_ent_x n 7 0)) (&(sm2_comb_ent_v n 7 0))
       (&(sm2_comb_ent_x n 7 1)) (&(sm2_comb_ent_v n 7 1))
       (&(sm2_comb_ent_x n 7 2)) (&(sm2_comb_ent_v n 7 2))
       (&(sm2_comb_ent_x n 7 3)) (&(sm2_comb_ent_v n 7 3)) =
     (W,W3_,tA,tB,mA,mA2,lB)
     ==> sm2_comb_st n 0 =
         sm2_comb_begin1 W W3_ tA tB mA mA2 lB
           (&(sm2_comb_ent_x n 7 0)) (&(sm2_comb_ent_v n 7 0))
           (&(sm2_comb_ent_x n 7 1)) (&(sm2_comb_ent_v n 7 1))
           (&(sm2_comb_ent_x n 7 2)) (&(sm2_comb_ent_v n 7 2))
           (&(sm2_comb_ent_x n 7 3)) (&(sm2_comb_ent_v n 7 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[sm2_comb_st; sm2_comb_begin] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let SM2_COMB_CROSS_ST = prove
 (`!n i xU yU xV yV W.
     sm2_comb_st n i = (xU,yU,xV,yV,W)
     ==> sm2_comb_cross n i =
         sm2_comb_stage0 xU yU xV yV W
           (&(sm2_comb_ent_x n (6 - i) 0)) (&(sm2_comb_ent_v n (6 - i) 0))
           (&(sm2_comb_ent_x n (6 - i) 1)) (&(sm2_comb_ent_v n (6 - i) 1))
           (&(sm2_comb_ent_x n (6 - i) 2)) (&(sm2_comb_ent_v n (6 - i) 2))
           (&(sm2_comb_ent_x n (6 - i) 3))
             (&(sm2_comb_ent_v n (6 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[sm2_comb_cross] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let SM2_COMB_CROSS_0 = prove
 (`!n xU yU xV yV W.
     sm2_comb_st n 0 = (xU,yU,xV,yV,W)
     ==> sm2_comb_cross n 0 =
         sm2_comb_stage0 xU yU xV yV W
           (&(sm2_comb_ent_x n 6 0)) (&(sm2_comb_ent_v n 6 0))
           (&(sm2_comb_ent_x n 6 1)) (&(sm2_comb_ent_v n 6 1))
           (&(sm2_comb_ent_x n 6 2)) (&(sm2_comb_ent_v n 6 2))
           (&(sm2_comb_ent_x n 6 3)) (&(sm2_comb_ent_v n 6 3))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SM2_COMB_CROSS_ST) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let SM2_COMB_ST_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     sm2_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> sm2_comb_st n (SUC i) =
         sm2_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `sm2_comb_st n i` SM2_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP SM2_COMB_CROSS_ST th) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[sm2_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let SM2_COMB_ST_7 = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     sm2_comb_cross n 6 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> sm2_comb_st n 7 =
         sm2_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SM2_COMB_ST_SUC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN DISCH_THEN ACCEPT_TAC);;

(* (5 - i = 6 - SUC i for all i, so no bound on i is needed) *)

let SM2_COMB_CROSS_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W'.
     sm2_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     sm2_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W')
     ==> sm2_comb_cross n (SUC i) =
         sm2_comb_stage0 xU yU xV yV W'
           (&(sm2_comb_ent_x n (5 - i) 0)) (&(sm2_comb_ent_v n (5 - i) 0))
           (&(sm2_comb_ent_x n (5 - i) 1)) (&(sm2_comb_ent_v n (5 - i) 1))
           (&(sm2_comb_ent_x n (5 - i) 2)) (&(sm2_comb_ent_v n (5 - i) 2))
           (&(sm2_comb_ent_x n (5 - i) 3)) (&(sm2_comb_ent_v n (5 - i) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP SM2_COMB_ST_SUC)
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `sm2_comb_st n (SUC i) = (xU,yU,xV,yV,W')`
   (SUBST1_TAC o MATCH_MP SM2_COMB_CROSS_ST) THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[ARITH_RULE `6 - SUC i = 5 - i`]]);;

let SM2_COMB_RESULT_CROSS = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W' x y z.
     sm2_comb_cross n 6 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     sm2_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W') /\
     sm2_comb_last xU yU xV yV W' = (&x,&y,&z)
     ==> represents_plain_sm2 (group_pow sm2_group g_sm2 n)
          (x,(if sm2_comb_flip n /\ ~(y = 0) then p_sm2 - y else y),z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP SM2_COMB_ST_7)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC SM2_COMB_RESULT_NUM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W':int`] THEN
  ASM_REWRITE_TAC[]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Montgomery glue. The code stores numbers v < p_sm2 (Montgomery forms) *)
(* and its local routines compute, for operands in range, the results       *)
(* below (the library theorems of the copies of bignum_montmul_sm2 etc.      *)
(* and the code's nadd and dot). Each decodes exactly to the operation of    *)
(* the mathematics on the decoded operands: these are the node facts that    *)
(* COMB_LET_MATCH matches against the let-chains. The constant h2 of the     *)
(* code decodes to sm2_comb_h2 (SM2_COMB_H2_DEC), and a binding              *)
(* x = sub y (&0) holds for any decoded y.                                   *)
(* ------------------------------------------------------------------------- *)

let SM2_COMB_DEC_LT = prove
 (`!v. sm2_comb_dec v < p_sm2`,
  REWRITE_TAC[sm2_comb_dec; MOD_LT_EQ; p_sm2] THEN CONV_TAC NUM_REDUCE_CONV);;

let SM2_COMB_DEC_REM = prove
 (`!v. &(sm2_comb_dec v):int = (&(inverse_mod p_sm2 (2 EXP 256)) * &v) rem &p_sm2`,
  REWRITE_TAC[sm2_comb_dec; INT_OF_NUM_REM; INT_OF_NUM_MUL]);;

(* The inverse property used by the multiplicative operations. *)

let SM2_COMB_RI_MUL = prove
 (`(&(inverse_mod p_sm2 (2 EXP 256)) * &2 pow 256 == &1:int) (mod &p_sm2)`,
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_sm2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SM2_COMB_TRANSFER_TAC =
  REPEAT GEN_TAC THEN
  TRY(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SM2_COMB_DEC_REM; sm2_comb_add; sm2_comb_sub; sm2_comb_mul;
              sm2_comb_sqr; sm2_comb_half; sm2_comb_nadd; sm2_comb_dot] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ];;

let SM2_COMB_DEC_MUL = prove
 (`!a b v. v = (inverse_mod p_sm2 (2 EXP 256) * a * b) MOD p_sm2
           ==> &(sm2_comb_dec v) =
               sm2_comb_mul (&(sm2_comb_dec a)) (&(sm2_comb_dec b))`,
  SM2_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_SQR = prove
 (`!a v. v = (inverse_mod p_sm2 (2 EXP 256) * a EXP 2) MOD p_sm2
         ==> &(sm2_comb_dec v) = sm2_comb_sqr (&(sm2_comb_dec a))`,
  SM2_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_DOT = prove
 (`!a b c d v.
        v = (inverse_mod p_sm2 (2 EXP 256) * (a * b + c * d)) MOD p_sm2
        ==> &(sm2_comb_dec v) =
            sm2_comb_dot (&(sm2_comb_dec a)) (&(sm2_comb_dec b))
                          (&(sm2_comb_dec c)) (&(sm2_comb_dec d))`,
  SM2_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_ADD = prove
 (`!a b v. v = (a + b) MOD p_sm2
           ==> &(sm2_comb_dec v) =
               sm2_comb_add (&(sm2_comb_dec a)) (&(sm2_comb_dec b))`,
  SM2_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_SUB = prove
 (`!a b v. &v = (&a - &b) rem &p_sm2
           ==> &(sm2_comb_dec v) =
               sm2_comb_sub (&(sm2_comb_dec a)) (&(sm2_comb_dec b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&v:int == &a - &b) (mod &p_sm2)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_REM_MOD_SELF]; ALL_TAC] THEN
  REWRITE_TAC[SM2_COMB_DEC_REM; sm2_comb_sub] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_HALF = prove
 (`!a v. v = (inverse_mod p_sm2 2 * a) MOD p_sm2
         ==> &(sm2_comb_dec v) = sm2_comb_half (&(sm2_comb_dec a))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SM2_COMB_DEC_REM; sm2_comb_half] THEN
  SUBGOAL_THEN `inverse_mod p_sm2 2 = (p_sm2 + 1) DIV 2` SUBST1_TAC THENL
   [REWRITE_TAC[p_sm2] THEN CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_NADD = prove
 (`!a b v. v = (if a + b <= p_sm2 then p_sm2 - (a + b)
                else 2 * p_sm2 - (a + b)) /\
           a < p_sm2 /\ b < p_sm2
           ==> &(sm2_comb_dec v) =
               sm2_comb_nadd (&(sm2_comb_dec a)) (&(sm2_comb_dec b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&v:int == --(&a + &b)) (mod &p_sm2)` MP_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE
     `a < p /\ b < p ==> a + b <= 2 * p`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[SM2_COMB_DEC_REM; sm2_comb_nadd] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_DEC_SUB0 = prove
 (`!v. &(sm2_comb_dec v) = sm2_comb_sub (&(sm2_comb_dec v)) (&0)`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_sub; INT_SUB_RZERO] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; SM2_COMB_DEC_LT]);;

(* The operand bounds of the library multiplications. *)

let SM2_COMB_MUL_BOUND = prove
 (`!a b. a < p_sm2 /\ b < p_sm2 ==> a * b <= 2 EXP 256 * p_sm2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `p_sm2 * p_sm2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[LT_IMP_LE];
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL; p_sm2] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let SM2_COMB_SQR_BOUND = prove
 (`!a. a < p_sm2 ==> a EXP 2 <= 2 EXP 256 * p_sm2`,
  REWRITE_TAC[EXP_2] THEN MESON_TAC[SM2_COMB_MUL_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The result in the Montgomery domain: from the state after column 0 and    *)
(* the decoded outputs of the final addition, with the code's final          *)
(* negation of y (p_sm2 - y if flip and y <> 0) on the stored values.        *)
(* ------------------------------------------------------------------------- *)

let SM2_COMB_DEC_EQ_0 = prove
 (`!y. y < p_sm2 ==> (sm2_comb_dec y = 0 <=> y = 0)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[sm2_comb_dec; MULT_CLAUSES; MOD_0]] THEN
  REWRITE_TAC[sm2_comb_dec; GSYM DIVIDES_MOD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p_sm2 divides y` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!r t. p divides r * y /\ (r * t == 1) (mod p) ==> p divides y`) THEN
    EXISTS_TAC `inverse_mod p_sm2 (2 EXP 256)` THEN
    EXISTS_TAC `2 EXP 256` THEN ASM_REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
    REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_sm2] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

let SM2_COMB_DEC_NEG = prove
 (`!y. y < p_sm2 /\ ~(y = 0)
       ==> sm2_comb_dec (p_sm2 - y) = p_sm2 - sm2_comb_dec y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `y:num` SM2_COMB_DEC_EQ_0) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `y:num` SM2_COMB_DEC_LT) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  W(MP_TAC o PART_MATCH (rand o rand) SM2_COMB_REDUCED_CONG o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; SM2_COMB_DEC_LT] THEN
    UNDISCH_TAC `~(sm2_comb_dec y = 0)` THEN
    UNDISCH_TAC `sm2_comb_dec y < p_sm2` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC `p_sm2 - y` SM2_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `y:num` SM2_COMB_DEC_CONG) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC INTEGER_RULE);;

let SM2_COMB_RESULT_MONT = prove
 (`!n xU yU xV yV W x y z.
     sm2_comb_st n 7 = (xU,yU,xV,yV,W) /\
     sm2_comb_last xU yU xV yV W =
     (&(sm2_comb_dec x),&(sm2_comb_dec y),&(sm2_comb_dec z)) /\
     x < p_sm2 /\ y < p_sm2 /\ z < p_sm2
     ==> (if sm2_comb_flip n /\ ~(y = 0) then p_sm2 - y else y) < p_sm2 /\
         weierstrass_of_jacobian (integer_mod_ring p_sm2)
          (tripled (montgomery_decode (256,p_sm2))
            (x,(if sm2_comb_flip n /\ ~(y = 0) then p_sm2 - y else y),z)) =
         group_pow sm2_group g_sm2 n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                `sm2_comb_dec x`; `sm2_comb_dec y`; `sm2_comb_dec z`]
               SM2_COMB_RESULT_NUM) THEN
  ASM_REWRITE_TAC[represents_plain_sm2; tripled; modular_decode] THEN
  ASM_SIMP_TAC[SM2_COMB_DEC_EQ_0] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[montgomery_decode; GSYM INT_OF_NUM_MUL;
              GSYM SM2_COMB_DEC_REM] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[SM2_COMB_DEC_NEG] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; SM2_COMB_DEC_LT] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* x86 additions.                                                            *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The byte-plane layout of the table (copied from the ARM proof of          *)
(* p384_jscalarmulbase_alt, machine-independent): sm2_comb_bplanes l is the  *)
(* concatenation of the 32 byte planes of the numbers in l (plane b the      *)
(* bytes b of the elements, in order), with linear-time conversions on       *)
(* explicit lists and the element lemmas.                                    *)
(* ========================================================================= *)

let sm2_comb_lconcat = define
 `sm2_comb_lconcat ([]:(A list)list) = [] /\
  sm2_comb_lconcat (CONS (h:A list) t) = APPEND h (sm2_comb_lconcat t)`;;

let sm2_comb_bplanes = new_definition
 `sm2_comb_bplanes (l:num list) =
    sm2_comb_lconcat (MAP (\b.
                            MAP (\c. word((c DIV 2 EXP (8 * b)) MOD 256):byte)
                              l)
                (list_of_seq (\b. b) 32))`;;

let SM2_COMB4_ENTRY_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let SM2_COMB4_ENTRY_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let SM2_COMB4_ENTRY_CONCAT_CONV : conv =
  let pth0 = CONJUNCT1 sm2_comb_lconcat and pth1 = CONJUNCT2 sm2_comb_lconcat
    in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC SM2_COMB4_ENTRY_APPEND_CONV)) tm in
  conv;;

(* sm2_comb_bplanes (MAP f (SUB_LIST(k,128) sm2_comb_tab)), f = FST/SND,
   k a numeral: to an explicit list of 4096 bytes word n *)

let SM2_COMB4_ENTRY_BPLANES_CONV : conv =
  let lconv =
    RAND_CONV (REWRITE_CONV[sm2_comb_tab] THENC SUB_LIST_CONV) THENC
    SM2_COMB4_ENTRY_MAP_CONV (REWRITE_CONV[FST; SND]) in
  RAND_CONV lconv THENC
  REWRITE_CONV[sm2_comb_bplanes] THENC
  RAND_CONV (RAND_CONV LIST_OF_SEQ_CONV) THENC
  RAND_CONV (SM2_COMB4_ENTRY_MAP_CONV (BETA_CONV THENC
     SM2_COMB4_ENTRY_MAP_CONV (BETA_CONV THENC NUM_REDUCE_CONV))) THENC
  SM2_COMB4_ENTRY_CONCAT_CONV;;

let SM2_COMB4_ENTRY_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (sm2_comb_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[sm2_comb_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let SM2_COMB4_ENTRY_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (sm2_comb_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; sm2_comb_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let SM2_COMB4_ENTRY_EL_SUB_LIST = prove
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

let SM2_COMB4_ENTRY_LENGTH_BPLANES = prove
 (`!l. LENGTH (sm2_comb_bplanes l) = 32 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[sm2_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w))]
                          SM2_COMB4_ENTRY_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ARITH_TAC]);;

let SM2_COMB4_ENTRY_EL_BPLANES = prove
 (`!l b e. b < 32 /\ e < LENGTH l
           ==> EL (LENGTH l * b + e) (sm2_comb_bplanes l) =
               word((EL e l DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sm2_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w));
                                `b:num`; `e:num`] SM2_COMB4_ENTRY_EL_LCONCAT)) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let SM2_COMB4_ENTRY_LENGTH_TAB = prove
 (`LENGTH sm2_comb_tab = 512`,
  REWRITE_TAC[sm2_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let SM2_COMB4_ENTRY_LIST_ELS_CONV (conv:conv) : conv =
  let rec lconv tm =
    if is_cons tm then COMB2_CONV (RAND_CONV conv) lconv tm else REFL tm in
  lconv;;

let SM2_COMB4_ENTRY_EL_BPLANES_TAB = prove
 (`!f k b e.
        k + 128 <= 512 /\ b < 32 /\ e < 128
        ==> EL (128 * b + e)
               (sm2_comb_bplanes (MAP f (SUB_LIST(k,128) sm2_comb_tab))) =
            word((f (EL (k + e) sm2_comb_tab) DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`MAP (f:num#num->num) (SUB_LIST(k,128) sm2_comb_tab)`;
                 `b:num`; `e:num`] SM2_COMB4_ENTRY_EL_BPLANES) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; SM2_COMB4_ENTRY_LENGTH_TAB] THEN
  SUBGOAL_THEN `MIN 128 (512 - k) = 128` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP o lhand o snd) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; SM2_COMB4_ENTRY_LENGTH_TAB] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SM2_COMB4_ENTRY_EL_SUB_LIST THEN
  REWRITE_TAC[SM2_COMB4_ENTRY_LENGTH_TAB] THEN ASM_ARITH_TAC);;

(* The standard type priorities for the proofs that load this file. *)

prioritize_int();;
prioritize_real();;
prioritize_num();;
