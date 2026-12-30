(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The machine-independent mathematics of the four-table signed comb of      *)
(* p384_jscalarmulbase, shared with the ARM proof of p384_jscalarmulbase_alt  *)
(* (a copy of arm/proofs/utils/p384_comb4_spec.ml and p384_comb4_math.ml,    *)
(* with comments adapted to the x86 code):                                   *)
(*                                                                           *)
(*  - the field operations as exact functions (p384_comb_add, _sub, _mul,    *)
(*    _sqr, _half, _nadd, _dot), the column computations as let-chains       *)
(*    (p384_comb_begin0, _begin1, _stage0, _stage1, _last), the recoding of  *)
(*    the scalar, the logical table p384_comb_tab, the looked-up entries and *)
(*    the states of the comb;                                                *)
(*  - the comb mathematics, with the main result P384_COMB_RESULT: the       *)
(*    states represent the intended multiples and no addition before the     *)
(*    last is exceptional;                                                   *)
(*  - the let-chain matching engine COMB_LET_MATCH and the unfolding lemmas  *)
(*    of the composition;                                                    *)
(*  - x86 additions at the end: the byte-plane form of the table and the     *)
(*    lookups (see the x86 code).                                            *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p384_signed_comb.ml";;

(* ========================================================================= *)
(* The field operations of the four-table comb, as exact functions on        *)
(* integers: each p384_comb_<op> is the result that the corresponding local  *)
(* routine of the code stores, for inputs in its range. The column           *)
(* computations of the comb (p384_comb_stage0 etc.) are built from these.    *)
(* ========================================================================= *)

let p_384 =
  new_definition `p_384 =
                  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

(* 2 * H, where H is the y-coordinate offset of the table encoding: an entry
   stores (x / 2, y / 2 + H) mod p_384 with 2 * H == 2^384 - 1 (mod p_384),
   so that the bitwise complement 2^384 - 1 - v of a stored v is the
   encoding of -y. p384_comb_h2 = (2^384 - 1) MOD p_384. *)

let p384_comb_h2 = new_definition
 `p384_comb_h2 = 340282367000166625977638945021017194496`;;

(* (a + b) mod p, for a, b < p_384 (bignum_add_p384) *)

let p384_comb_add = new_definition
 `p384_comb_add (a:int) (b:int) = (a + b) rem &p_384`;;

(* (a - b) mod p, for a, b < p_384 (bignum_sub_p384) *)

let p384_comb_sub = new_definition
 `p384_comb_sub (a:int) (b:int) = (a - b) rem &p_384`;;

(* (a * b) mod p, for a, b < 2^384 (bignum_mul_p384) *)

let p384_comb_mul = new_definition
 `p384_comb_mul (a:int) (b:int) = (a * b) rem &p_384`;;

(* a^2 mod p, for a < 2^384 (bignum_sqr_p384) *)

let p384_comb_sqr = new_definition
 `p384_comb_sqr (a:int) = (a pow 2) rem &p_384`;;

(* a / 2 mod p, for a < p_384 (bignum_half_p384) *)

let p384_comb_half = new_definition
 `p384_comb_half (a:int) = (a * &((p_384 + 1) DIV 2)) rem &p_384`;;

(* -(a + b) mod p, NOT fully reduced: in [0, p_384], for a, b < p_384
   (the local routine nadd): p - (a + b) if a + b <= p, else 2 * p - (a + b) *)

let p384_comb_nadd = new_definition
 `p384_comb_nadd (a:int) (b:int) =
    if a + b <= &p_384 then &p_384 - (a + b) else &2 * &p_384 - (a + b)`;;

(* (a * b + c * d) mod p, for a, b, c, d < 2^384 (the local routine dot,
   with one reduction) *)

let p384_comb_dot = new_definition
 `p384_comb_dot (a:int) (b:int) (c:int) (d:int) = (a * b + c * d) rem &p_384`;;

(* ========================================================================= *)
(* The field computations of the four-table comb, as generated from ARM's    *)
(* scheduled code: every let is one field operation, with its operands in    *)
(* the order the code uses them, and the operations are the exact integer    *)
(* functions p384_comb_add, _sub, _mul, _sqr, _half, _nadd and _dot. The x86 *)
(* code performs the same operations (calls of its local routines) in an     *)
(* order of its own; the binding of a "sub x (&0)" is a copy, which the x86  *)
(* code omits.                                                               *)
(* ========================================================================= *)

(* Stage 0 of a column: the state after the previous column (the pair of
   points -U, -V with common Jacobian z coordinate W) and the four table
   entries (x_s, v_s) of this column -> the 13 values that cross into
   stage 1 (the next loop iteration). *)

let p384_comb_stage0 = new_definition
 `p384_comb_stage0 (xU:int) (yU:int) (xV:int) (yV:int) (W:int) (x0:int)
    (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int) (v3:int) =
  let eA = p384_comb_sub v1 v0 in
  let eB = p384_comb_sub v3 v2 in
  let sA0 = p384_comb_add v0 v1 in
  let sA = p384_comb_sub sA0 (&p384_comb_h2) in
  let sB0 = p384_comb_add v2 v3 in
  let sB = p384_comb_sub sB0 (&p384_comb_h2) in
  let d0 = p384_comb_sub x1 x0 in
  let d1 = p384_comb_sub x3 x2 in
  let g = p384_comb_mul d0 d1 in
  let d = p384_comb_sub xV xU in
  let Z = p384_comb_mul W d in
  let lA = p384_comb_mul d1 Z in
  let lB = p384_comb_mul d0 Z in
  let mA = p384_comb_mul lA eA in
  let mB = p384_comb_mul lB eB in
  let Q = p384_comb_mul d g in
  let ee = p384_comb_sub yV yU in
  let mR = p384_comb_mul ee g in
  let W' = p384_comb_mul W Q in
  let Q2_ = p384_comb_sqr Q in
  let W2_ = p384_comb_sqr W' in
  let f0 = p384_comb_half Q2_ in
  let f1 = p384_comb_mul Q f0 in
  let sU = p384_comb_add xU xV in
  let tR1 = p384_comb_mul sU f0 in
  let W3_ = p384_comb_mul W' W2_ in
  let x01 = p384_comb_add x0 x1 in
  let tA = p384_comb_mul x01 W2_ in
  let x23 = p384_comb_add x2 x3 in
  let tB = p384_comb_mul x23 W2_ in
  let mA2 = p384_comb_sqr mA in
  let xA0 = p384_comb_sub mA2 tA in
  let xA = p384_comb_sub xA0 tA in
  let xAt = p384_comb_sub xA tA in
  let sY = p384_comb_add yU yV in
  (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)`;;

(* Stage 1 of a column: the 13 crossing values -> the new state. *)

let p384_comb_stage1 = new_definition
 `p384_comb_stage1 (W:int) (W3_:int) (f1:int) (mA:int) (mB:int) (mR:int)
    (sA:int) (sB:int) (sY:int) (tB:int) (tR1:int) (xA:int) (xAt:int) =
  let mB2 = p384_comb_sqr mB in
  let xB0 = p384_comb_sub mB2 tB in
  let xB = p384_comb_sub xB0 tB in
  let yA = p384_comb_dot sA W3_ mA xAt in
  let xBt = p384_comb_sub xB tB in
  let yB = p384_comb_dot sB W3_ mB xBt in
  let mR2 = p384_comb_sqr mR in
  let xR0 = p384_comb_sub mR2 tR1 in
  let xR = p384_comb_sub xR0 tR1 in
  let xRt = p384_comb_sub xR tR1 in
  let yR = p384_comb_dot mR xRt f1 sY in
  let a = p384_comb_sub xA xR in
  let b = p384_comb_sub xB xR in
  let PP = p384_comb_mul a b in
  let dA = p384_comb_sub yR yA in
  let mU = p384_comb_mul dA b in
  let dB = p384_comb_sub yR yB in
  let mV = p384_comb_mul dB a in
  let f1n = p384_comb_sqr PP in
  let nAR = p384_comb_nadd xA xR in
  let nBR = p384_comb_nadd xB xR in
  let W' = p384_comb_mul W PP in
  let n1 = p384_comb_mul xR f1n in
  let P3 = p384_comb_mul PP f1n in
  let xU = p384_comb_dot nAR f1n mU mU in
  let xV = p384_comb_dot nBR f1n mV mV in
  let nUn = p384_comb_sub n1 xU in
  let yU = p384_comb_dot yR P3 mU nUn in
  let nVn = p384_comb_sub n1 xV in
  let yV = p384_comb_dot yR P3 mV nVn in
  (xU,yU,xV,yV,W')`;;

(* The first column (11), part 1: lB, LA, X01, X23, then products C =
   A * (B1 - B2) (with B2 = 0 for the plain products, as in ARM's combined
   table-scan loop), giving the values that part 2 uses. *)

let p384_comb_begin0 = new_definition
 `p384_comb_begin0 (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let lB = p384_comb_sub x1 x0 in
  let LA = p384_comb_sub x3 x2 in
  let X01_ = p384_comb_add x0 x1 in
  let X23_ = p384_comb_add x2 x3 in
  let dd0 = p384_comb_sub lB (&0) in
  let W = p384_comb_mul LA dd0 in
  let dd1 = p384_comb_sub W (&0) in
  let W2_ = p384_comb_mul W dd1 in
  let dd2 = p384_comb_sub W2_ (&0) in
  let W3_ = p384_comb_mul W dd2 in
  let dd3 = p384_comb_sub W2_ (&0) in
  let tA = p384_comb_mul X01_ dd3 in
  let dd4 = p384_comb_sub W2_ (&0) in
  let tB = p384_comb_mul X23_ dd4 in
  let dd6 = p384_comb_sub v1 v0 in
  let mA = p384_comb_mul LA dd6 in
  let dd7 = p384_comb_sub mA (&0) in
  let mA2 = p384_comb_mul mA dd7 in
  (W,W3_,tA,tB,mA,mA2,lB)`;;

(* The first column, part 2: -> the first state. *)

let p384_comb_begin1 = new_definition
 `p384_comb_begin1 (W:int) (W3_:int) (tA:int) (tB:int) (mA:int) (mA2:int)
    (lB:int) (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int)
    (v3:int) =
  let eB = p384_comb_sub v3 v2 in
  let sA0 = p384_comb_add v0 v1 in
  let sA = p384_comb_sub sA0 (&p384_comb_h2) in
  let sB0 = p384_comb_add v2 v3 in
  let sB = p384_comb_sub sB0 (&p384_comb_h2) in
  let mB = p384_comb_mul lB eB in
  let xA0 = p384_comb_sub mA2 tA in
  let xU = p384_comb_sub xA0 tA in
  let mB2 = p384_comb_sqr mB in
  let xB0 = p384_comb_sub mB2 tB in
  let xV = p384_comb_sub xB0 tB in
  let xAt = p384_comb_sub xU tA in
  let yU = p384_comb_dot sA W3_ mA xAt in
  let xBt = p384_comb_sub xV tB in
  let yV = p384_comb_dot sB W3_ mB xBt in
  (xU,yU,xV,yV,W)`;;

let p384_comb_begin = new_definition
 `p384_comb_begin (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let (W,W3_,tA,tB,mA,mA2,lB) = p384_comb_begin0 x0 v0 x1 v1 x2 v2 x3 v3 in
  p384_comb_begin1 W W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3`;;

(* The final addition U + V of the state after column 0: Jacobian
   (X, Y, Z), before the optional negation of Y. *)

let p384_comb_last = new_definition
 `p384_comb_last (xU:int) (yU:int) (xV:int) (yV:int) (W:int) =
  let d = p384_comb_sub xV xU in
  let e = p384_comb_sub yV yU in
  let q = p384_comb_sqr d in
  let ZZ = p384_comb_mul W d in
  let c = p384_comb_half q in
  let sU = p384_comb_add xU xV in
  let t1 = p384_comb_mul c sU in
  let sY = p384_comb_add yU yV in
  let u = p384_comb_mul d sY in
  let e2 = p384_comb_sqr e in
  let X0_ = p384_comb_sub e2 t1 in
  let XX = p384_comb_sub X0_ t1 in
  let oo = p384_comb_mul u c in
  let Xt = p384_comb_sub XX t1 in
  let Y0 = p384_comb_mul e Xt in
  let YY = p384_comb_add Y0 oo in
  (XX,YY,ZZ)`;;

(* ========================================================================= *)
(* The scalar recoding, the table and the lookups of the four-table comb,    *)
(* and the sequence of states it computes. It uses the operations            *)
(* p384_comb_* and the column computations p384_comb_stage0, _stage1,       *)
(* _begin and _last.                                                         *)
(*                                                                           *)
(* Scalar n: k = n MOD n_384; flip <=> k even; K = n_384 - k if flip, else   *)
(* k (so K is odd, 1 <= K <= n_384); B = K DIV 2 + 2^383, so that            *)
(* K = sum_{i<384} (2 * B_i - 1) * 2^i. Bit i = 96 * s + 12 * u + j of B is  *)
(* tooth u (0..7) of column j (0..11) in table s (0..3); the 8 tooth bits    *)
(* form win n j s, the top one (u = 7) is top n j s. Table s has 128         *)
(* entries: entry e is the point (2^(96s+84) + sum_{u<7} (2 e_u - 1)         *)
(* 2^(96s+12u)) * G stored as (x/2, y/2 + H) mod p_384 (EL (128 * s + e)     *)
(* p384_comb_tab). The lookup for (j, s) takes entry idx n j s and           *)
(* complements its y part iff neg n j s; columns j < 11 are looked up        *)
(* negated.                                                                  *)
(* ========================================================================= *)

let n_384 =
  new_definition `n_384 =
                  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643`;;

let p384_comb_flip = new_definition
 `p384_comb_flip n <=> EVEN(n MOD n_384)`;;

let p384_comb_kodd = new_definition
 `p384_comb_kodd n =
    if EVEN(n MOD n_384) then n_384 - n MOD n_384 else n MOD n_384`;;

let p384_comb_b = new_definition
 `p384_comb_b n = p384_comb_kodd n DIV 2 + 2 EXP 383`;;

let p384_comb_win = new_definition
 `p384_comb_win n j s =
    nsum (0..7) (\u.
                 2 EXP u * (p384_comb_b n DIV 2 EXP (96 * s + 12 * u + j)) MOD
                   2)`;;

let p384_comb_top = new_definition
 `p384_comb_top n j s <=> ODD(p384_comb_b n DIV 2 EXP (96 * s + 84 + j))`;;

let p384_comb_idx = new_definition
 `p384_comb_idx n j s =
    if p384_comb_top n j s then p384_comb_win n j s MOD 128
    else 127 - p384_comb_win n j s MOD 128`;;

let p384_comb_neg = new_definition
 `p384_comb_neg n j s <=>
    if j < 11 then p384_comb_top n j s else ~(p384_comb_top n j s)`;;

(* The logical table: entry e of table s is EL (128 * s + e). *)

let p384_comb_tab = new_definition
 `p384_comb_tab:(num#num)list =
    [(0xee4c525ba625beb7e97b2c81ace96a03ccd33fecdedb48d3604133e1a70c3faa0db43c93e30eea4d4a022e151e4769b5,0xcb46fbef78e682de9a5ff9518462cec508f0689436468774427619314d6d9f60218a5f48ba264b3ad33fc9fd5d6e8ad5);
     (0x4115f6ea9e3cbc2d9d4989a734326eb45c48d2e0a81da7e9a0ec4ebb3596180dfcd241ebe7f80e08bc8c8c63f01de543,0x8aed819c66a1e2f9e60e4cd375df52721dc5691107cddc4216d8f04172bb9760e577d33b7366b0e5150ba3f516281328);
     (0x27199eaf22dc10e5a9f23db5208e0a71ccdf5d3e6273dfe2489ba921b3cadd15f7f6c4709b7ae77be3d99f3b5257ba54,0x95e368a4c0d25e82f58ff4cecd863e5f7b5084ec2e815d2e689ebc2933730ae346bf83cb9b1fd252789c0132fc76dac3);
     (0x7e71fc0a8217451773f926c6b4edfb8f72c8f7a4418ebca11187b80905ade71306165588102c602904e0a194812275c8,0x6c3cc55c060f6aa656954753cb1004e90c4efb8c1f89d3666c928b148889fdfc2137a13c52c5acb95b56fd97ae202e5d);
     (0x6113e06cda7fd00787bc27b76232666bdc16bef75a0395ff39344a44587d1d3d73d4fb2e387c960f866137056eae5aca,0xbfbbbaf5527bb169328a5def15e7d428cb14efad7ecd3dc8e4858527cabf3cc44df0cca534b570f9730dc11828e71184);
     (0x3d356ecfa78cf3d40b8ff04a6f41ea37047d764c4d47a93765c9bf94d7a97551a24f31943b4de45536c21b1f2632730a,0xfece0d7682367b56a518060de572b3d090a1203f475bf5d691bee6f99b5bb958dac6920fb44182c2eaa9e5f90f325375);
     (0x3a9bf44552fa3459af4af0fe94f1f8341ba25afb40a63d4efc2a50fd86efb646dc4f33dc59305b80afc902e7290afe3d,0xb178b0e0c78a8d2f74e7c033a29245e38f137477e631401ef24e0cb0183f1dafd2e7f94451ba95a92ec605570044647d);
     (0x03519ccd94ac6912e58adf50d35e0a97074f33a54a59d4ff966fd40f322b02ccecd3e50342321b1148ad9ec332632f21,0x0dbf6b3108450dc31f472a2bc666ec03ad706e03efd80f59b926b0d1d9821449bfdd97420d3674755214094c7d1fd6be);
     (0x84e40560a71154fd29a757b841f0e5fbdac6e14d8b5b7453d4e2288a63942b83a63d637f60d4ada378c5522340fd26b9,0x2079ab6dc4f59ffb6ef15b22b8c1d67c565aa12db760dff34d3e50ddd9db8ecb731c570b7f37b7efef00837e6364405e);
     (0x0525cb283013ed38dccab3317da1d5dc184a470e3a41eeceaa4945650355659a05acb0ca920b5ee5260823790a5c99ac,0xbac67370853c51caff74a5e47343278883ad17b32710a610df04e6169157e3287bd917c18f6b1d54ec93cbdb60c31b72);
     (0x95ec1b0300a21ac02d7af6202e05b5efa174c830c9731de16eff9185956f5e3ecdbf2dbe8064d60a95daeace22b6e44b,0xec212fdee4fea18fe0efe6fef74dd0532713d52c20d9e5dc82c011580c9fe04185d42eead714c2405b3464a6ab7107c1);
     (0x100e17c5bc16e8c793c11d4351943f829021c2d452e9ae01c1346294529059591592fb403b16893e1d54e2ddd47a446e,0xdd249fae0266ad30c64dbc345724965d210d913c83b096e90faf9f9dcc6266b18ab06b5a56c95f6f5c1ee8cf30380a42);
     (0xe3e124aa8fa9b6be19292b8c90021e6f6488c3d0e643d6918213e7c31729cd77fb90447e30eca68b4a8816932fa7d42b,0xe09a014728ba37faf33afd6709b1b26aab666e9bc4ccaa806743fbc2a8b1ac77667743b7fbb125ea72d61c4cee7bd9f6);
     (0x46c07466da8076964cd896590876f605ae6bbcb5957c20cc46aef8c2cf287b6c1f102e034b79d758cbf3544c58874caf,0x25a16f96bc06b1b624a3748933029dc15570faf023b331b66fa33034da282f63ff7b534b0ddeaa01b40cee9a98a4a05f);
     (0xaae832708cc1216736cb54dff8e60eddc2d6468605d4ee9c3b3dd40ae61210204ab1ce31970346d66343f0a01dad38e1,0xa2978c0cdadae4f584aa94035a16ab37b5e69f7efc06a31bb0bf4f5313ecda622b979d65fb76d4f82801cad5716c744b);
     (0x75bd8516300cc5a35714f9398ec37b07c5617987ac1dd98351c4f2f49c83721f92553f095b39a992979a2a8e617b436c,0xe4b1afc242e9ee1fdfc53f6a129bbc0c1ad9889d3962f71d525059339785b4c442db24567d6affbfeca864572f27a8e3);
     (0xb472036661a4feab46dd94215d4b3edebb0cc7b70e1b6f64eb7fbfbcb41f609987c52488eb920b33a0da1f4b31fba283,0x3d9b7077ba05bc33ba5a18b0ee961fb969aae89d4950a74ed4f0b7064003fc9038667a0ef4cd6cae85d0c1661602ff12);
     (0x922ad944af299c0ebb91de1c24a6c90c8553fddbddc9ce19e38959a6e96d70ec1036f00a57c186538676c6aa4a1fac5f,0xe2c8f54e74f0c98782fb29839e95c6020312a6fed06940da0149bd42fd1e8259b8d4e5a1cf34052e54c660fd0fa8b11c);
     (0xf23137a269424dfbd0e7812a6d9db278aad4b91e942e77794076ad60de42130cdaf646a02ff99b7c3f3f89b4631aca32,0xb27f2da3d3d1d55bc19fbb305b9245ddaa11d37dda983d0f159ecfb2c967babf15d55e1502cdfbf7d742b13bd0e245b8);
     (0xf808ecc6612f1440fadbda1b173cd793f6857fe3602f51b4bf978a4f26fd4b911175e399a7eb980a3b96d9e04863677d,0x448411d5381e27e85fbb1fb0d80addbdc6d0f1796c8473956f20fd6089fe393f857c854d1a30d1fec649b218428ccc94);
     (0xdbbe6c8210a3fb210cd30fd7d7833a7a2e4330d24e8fcdb8cf09a3a0fea38a528bcdf5f4c74de4c05f2c2ef1905e01a6,0x9438f11b449cde8504bca0e648b71acd7fa43e8f8b3a9e49219ce5cae8717d456fc05349a82624f95ff16aea28490551);
     (0x143d2c9b1f998b2a216330a424b3ee0f8f88c731234b79c503b09aa4d46702a0a21e23abfb1d90bdd8d9292e42f5648c,0x426698e80d9c5987ebf630d2d986aeb9d48368f01a1952b41b6d9ce1f46ec141ce54807a4a71ec871c2d3aa1482026e1);
     (0x3a9c907a85738e260cffe0560ffc824299e42cf001fdc2416910e173bcc58ddd457834ddd8b0a43deadd66b3bcedd2ef,0x428b5a6aed0b65c1b3f91d1b8c90735855f63e57436cbd8801b2409f3da4f233c94b0c319d5eaf4efbdc4c7de2e80f2b);
     (0x74a5381ab4cac9e9157ce00dda1946b072ef417c19176625480841ff9caec8473569bcb5efda5208561b7087595b2311,0xb0296bb05c4dd32e4bb22b91c04e1fe1fcdaf6af522df4d378402668598f7c6406587d1463e0aad62c62f564534f09e2);
     (0x0e269686783fbe02696f7c486f27eef014f5e5145fc6ed78ffd8747d7bd67d4d9af5232ce39b94d050b0c5c9d71766f5,0xa907f8c0e93422e0a8cf287956f997dbb987be8f78560c36a1de6b2b290708bb9d1368e67b2cf50465a0051fe4956338);
     (0xfc5379aa547ffbeb6e276d62e9549c4eaa19fc8d95d8928bae6fb04b8d46286821a6a5e685dd4f3fd71faa4e00f5ff0b,0x9ca7c61ad110f1fff678dd9917174e0507457ae25a599c407dee4a6f032cea51dbea7b7b8375fd6e77a2bec2e454af4e);
     (0xf40c3ea72ede197ee6d43fe2888b5ef8dfd969ca7e2f0de573e08960e03272ea9bf910ab8d9818c21861c0747933a324,0xeb468fbbd388b9856aff42da6f2ebac21356569010385c941445b098969b10502a331bfe5c32565ac77938be9a12d258);
     (0x1b85f6bcb33298dc09c6fc0becca506ae60a97f361ff54251e0d0beb3df62627aca936d07f716b30b9d50faa5cbc9430,0x5796434153246ae21df9c456f96ebe077ee550928d91be06df1da3e662669e3c89d83f02eb3ef735d874277d62692243);
     (0x9367d0ce6162f8cf45d27cbb4c3f3accbbbd2413962733aff3629b94ad357ab7c34ee0274031498648466824a6ad2edb,0xbd1961b3261e7cea8e0a0fbc4564a67531045462480f882035c6a4261ecadf5f044b34c61e6b3b5c585bea6f260bc59d);
     (0xc168e30b044e998b2366572c85719198fca3e4172977309b237460873395d5d774c59fe13fe729f3c2f59c2b38223eb0,0xb61780405ab18b87876576e7b65f7b4d0db81c8611b688dfcb6e923d2a698b89f15435b731eab7f60854a7fbf71b2dbd);
     (0x5334024b15e4c668903990faf47692902b5e9ba74867f575b489cd1a366b16bb12498bc387b079066db7efd2fc6b4da6,0xb9bfc63c345986c4a8c0c047fdc4b3c3d32df84e5d832e44e256e8769bb0d3e40130bf44938de64e5be096bd774e8c02);
     (0x80565772a4b89e901384d3b77ba3ef1cdf9228ab112063f418f6325a897cc4ca6b5ef4e9c5b578257fd27de90b5f2ebd,0x9d302e4bc934364648b36ad1936b5ce0cd9e7c3e03c86c97a407a713cf2fb2c88b8f778da07abe02ba3bdf6e0cef9a3c);
     (0x2e459640954b42c8fb31cd91f9afe47721ab0aa0ff02b616d912dabcb78375321845a6d2535d7ed985e6d37712982358,0xe398cab5cc826fcea8baf17bbf475d451219c8b59e96adc39b825bebb05355ccb7f9d4f1f124ef3d8da2efe18cbf0852);
     (0x116051fdb68268f97ac9dc541c3e698ddfa8cecb803045545c9667e5866c4296375777c2c30bce5f96b38ce94c9879a7,0xe5059fde494ab30752fb0d68a2201bba5040515f4d7454a977443d0cb6bc9321b5b7b0de416e46cbf52c5ab0b3c687ad);
     (0xdd7f4697a43aea7c5214b4d82bcd4cc72d3150ba4f7a08525f004aae7b5194a29f27fa86819150c3e9c204fba9807abe,0xde96874a7ba928b57f65dad4c7ca1d69f953cded2a95a171c42456a25f5e498dc782043e0eccbc1196c0f85e2804b7b8);
     (0xf0f5ab61bd2e95232a6ba59c857a6fe7b51e0f5ccbbacbff4584b26189d3e3a49a369aa64ca44ffbfa2e358d4355567e,0x56b314634d086265031930e7dfbb6be72823a0e43199ee90ee30994e27ce36e2a4a3bdd0c8f569b9a9ef04eda714c5fc);
     (0xd9a95a323c6d6872dc677a750cfb655d01020fbaa1ebdbe5747797ea26f1837b06a7b2c12ee22d7f07d6acf435a3e3a1,0xd730e6f3fa89915840a41dc6eff0d9f359876114f2a3a7c85451de023374312b336e2aa4bf05b10b5cb18a51aee76f65);
     (0xaa171d6a3002d655ff32e5acf81868b702e97fe57cb409d2e3f4dfc52778ed65f2342e5aed4ac2614456748ede98ec5f,0x06ae2bea6685e7e50ff121fb2fca4cbc646684e3ccacb53e00584ca8b8fcf7b28bc10253a5b6239d80dc25ecac09a8f0);
     (0x2dcf90ac54e2b667eae96639397982dfa2deace92b00ecb481f8f37f601c42270be63f1bb5d0678f34951508d25e7aa7,0x9050fb0ebcd9f0e0701e73702cf80fcb5b92c02dd840c92079ca7e8795e7fe64721d7cc700125f97e87c651524fffc38);
     (0x05e1d6a994eefb75f9b078d252d3fb24d3e88b649b709027771d480e1ee2748fbf899fc01e34dbf1190370e2dbb2974b,0x9513c80e01dbb177030d0e77e49d817632e6e2a04fa786206edbba9039a2a874c753f21fc801030570c6c0ff9e2dbeab);
     (0xdc56b6de3333de47978e22dbcdf3030ab0e96c7533953f42aa39fcf0def72a2885b09406389561a67b777feebe170dfe,0x5008134a6f4a2b221348b19318ffd87836eca2a6991fc4473910e003395e3518e3cf6ceb692d5e0f4e81308fad73b10e);
     (0x6cd480939c5ea77934ed2ba72c00841beb6f7ff292f0390c2e87883fee43a85d3fb89fad61293aacccc15617381bd404,0x1cd4ba8d4d7e47034271bcc7871b682b75974240997e5eb1a989fb1648fc3dcb314c67d783c1f47ef6b73a3e229494bc);
     (0xa0b4601e92bb820cadce73d4de79418d1e3c7b118c930f3f1ccbf6054a70119eda4e758492a136c160186e2d62a3bdd9,0xa2202b14f4e092b3e554d2465378c60b6f2b05df2ee2f8bce2566d4ed73794e266528f42661cf3c1c735f34070169e4a);
     (0xa6b8f26b1dc7660a3e32726a34feca4616536522964d9e6a06a9f5d3e7d6351a6a0aae66a49084507c74239e1f2b9d8e,0x3c23b3cc05cc05653079f98c88d904542e7cf07f7ff792d655a489f076012c90e63d9e8306e964c4970eed6a531d1683);
     (0x0beea6a3e071c5ad48fc3fe56a18fa09998bb7d6f152da035b3ea2aab23ae53443e6672bf8599bf6791e44d7535496ad,0x6f0b706e30e7dbdae7ce0ed51e283c001895cfcb0e454a1caa1060e658a48b777297c5a3f1a64b2c9ac550def3e4d2cf);
     (0xbc9c062d31bc343da1d673bbbea8d5436c2a0942ed50169a635295c778fef7f3e931ef5eaec61228ffcd698b346169b1,0x8421eb622a22c5c6aa04f269b5cd1e47e5026d5b3f9fe4665c7327d239cbcb62f4bfdae80c0da94b19c0c990883f22e6);
     (0xfa721c208ed058513e0d5d015b8b2d6176cf861efca0390f39aebcdc977a052bcc606bb1f7fec6ed2a9f7906a41efe4e,0x8b2adb2ef9405c645e572a1aa9a9e52beef3dbda13ee15a595194e273500e723c1df5caf04f172fb19ae57cef04a2b54);
     (0xa8d6b4d19be486261a0cc7f5d7c322e2107463c03441c771225d896877a56396d32450a99fa3b287c0ba3be9f72f2e9f,0x5814c1978dc9f52bd6644814ad577dd97dfeefe32f75a3f81a6852d270d5de28a6f1ffc8417e9517bc92c557bbb66bbb);
     (0x1aecc7f1ddd51fbe43a5d582c22c67514f76061bbe4fe3716f2464f9e2ee2f1a16348922e8ea48e0895693a714eceee8,0x2927de5891e65ddeb4c1a0bb66f342216c37efc0da0dbc8a214c4e98c7206f971f2b6dfc8b06d4151751061747549ee2);
     (0x94ba59d389fbad7ee743abbc7bd758fb0683efc840567462cc608e12a42d6b6338794415752879433f28f9ab332b16ac,0x894bb37ffaaf1cb91eb68f3cd5405aaed9d57c6f372a4ce65260c53efc8cb526b6f9c4b73b50ce8ee8500bd12a7e0dd8);
     (0xf4bd654327e7c809df9f66dd4b8ea31e68320c1fe0d523ec0208a00a9405bbbc71398ff3a4cb8b6fee53c83aeaeb20c6,0x45edfd912ea59668e379306e102cdf74393c5096369b79d57ade4dda4c906f915e215d183add22b18193819f818d3152);
     (0x7b13947a8ebbeb29a37deea53be9ad4132aa3209bbda4c5c4543404ecab1d26d54219e5c1516ef05203a06aa25074306,0x3c7f89c7326e80549f51ea74677bb6893f1d4d9d6816ba0d88705156fd74dd5e9839870957c6dc65681d8f5d75941e86);
     (0xaf1c4a4df90daf5a814578a6d7324d9fdb07316fc867bd39cc4893662c502b1f3f3f7d58b1e98d8ecfc263fc3a8f5b3e,0x9d059d66259055c0a49f143c4f3f738513f7f9e95c0264dfc935bf86329cbeeed89caea32d826b0ebe210dd330be824d);
     (0x56bae58811bb9fcc90cab7ffd91d2aac0fe30bd2c02e5d52df4e264863d6ab6b88382da463985b4c3d866579b4f1c371,0x968670f35492dccadfca3d87a2b599b47f406c16f71526bb275f978a0c509192100ae9fd688f327beae36b5926674366);
     (0x8857a07f681cfb285662c244f6fad2acc1303180cb98596889a7d74e9f695f09f1b169bbb473f6f0c1bb8be611615aa4,0xcf255c356819d2e5c92d5e1a886093905ab94db49a3abba0bd1fdf375d61d2fe411ac9cf9ffd6984efb7f7c964506bb4);
     (0x525e8e2324cdc41922659f902ce6610c3499320e44ceef5dc25b2bda9040151026b48246e648cf5806bc4cbd99b4b529,0x0cafa4e01bf734af4d2478daae2b1edc4c6aa473336015e7c5a3ac43434305258bfd46eba4ca5ea15f36d929de1b4744);
     (0x80f1eb0946d93edd160bc241aed694d7e825d550814326a351460fe5ad5d542b639e0a4f9f8a4de2373ff8284e11dba7,0x1dbf846ec77c535f08b9d56dc89e60efbb49aea904230e25feab2f4ceaff86e21f605b347c7e5910a00d2f209b06c458);
     (0x30e47246e65326bf34af8fab19853eaf8148116a61969261e9a0690228487a4f0ab7c42b21dd8204fd2e1eba29dc5c63,0xf7baf36aae68b377749ff71452bfe812a041c29f732af096e5922647e385021300c91332e68bbf416a513ebd9f7e6c40);
     (0x2a4f30e362f655a9a468c5c7667fb4975529b96d594946670f08476da134ee4ca3274e867ac88bc089f52526026eb9bb,0x8cf6a7eaec727a6be910681ef96eb9e18bac050e589c1263129e1283016ed329b944f98d9087c8a4b8b3d9cd67c6e579);
     (0x5c0aaf00d3de6f6a4435d0ef4b045491c0c5bdae5f45c18ca676e4162705d96f3edc2d3b81a9d1cfbbd99fef565fe842,0x61743af12df412e2ab1bdba3376a9d9910dc4825216e53122a177f89b28b4a78e8d8db618b3f19264fd9aeb07ac55b53);
     (0x9ae5d52d775081250a9538208ed8992c66dc37c0cff0529273ed7b72c2d52ea72daa4fcc227f8225041311fe00b727a6,0xe64696522c470ca726f2432a0b08d56c4c9454dad5ca8e66e45fec4fe393b294d3460e32cfef831277caace0a54d8ac0);
     (0xe59500c9ef80eef13e5644c08af0611a94b80ed351838a0bba90fd367c0b4d5566824d9d7856b64897e7e4a45ed70284,0xb8be2288e62d7c19a0996b24785fe26789c2640db4e38dda34fe49d62cf70029b462bac8d4a6857c624a3ded2e93ae68);
     (0xa13dc80106c703c886d3e7915f6a02bea9e2b17e812ccb8e014c065da2a13d7634f3a54ad7dd2a75acb8344fe8e5206a,0x8adc7a2499d5d0768d5fcfa5e36088b7ed15305e1537d22ffaacb22291c7b337aecdb754930726c7002a0b155e8892f8);
     (0x5a09a88b56c7fb38d6026957926d8161e68176d37928f17ed76b3738e2a2f64dd20724ce14044cc270b0778e5fda7d7f,0x24991b18cf2191cd473fdf5ac081224b5ad031ffb2e35ae428449fb4c2923bb67777ccd84813bd58fcc2c2a40fdcb208);
     (0x86e3625d52ed51c1b8527f6d0f543db3bea8a7e8e4c765b13ae2b730337d403414e74d41c0cf5e719445825bbe24fd0e,0xb31f54ef357327d3e43a45a98895753f744a2dee4d2ae641f8e7affb272b05d534e0489e0c83129c29ddb146f3a3460f);
     (0xec351e98b570319e8207646d74cac9178b786a4d4d783bdacbbb5017589c98f176bc5ffa4130ff91c4a296236fd05069,0x43ffea32cce8226940686211d38f8547813e234b7edda6cc3ed98d631ec11f195e723d9f279d3d1d730d79939879cb1f);
     (0x03b342f8974631fd0b4a1fd0d0e602eb708df638dc310e0acb55145bb91bc60c91991956c68cc9dda72dbcc42f7ce991,0xaa72d5c309247b774d500fd36a9f26b2ec43cfebd600ede0f93e324074910b0867688fd93e24bc5873f1d7c95d01d2f5);
     (0x915b17a853b208bc51b5ea970d7bf4c9d88c3a61b6321301d04d672048eb372d40e2d517ea985822cb3e54852b851c71,0x73bc6bafb01bf345348b15424d5119b76278e2919242d72294b66bf9f2abf4cd6996c5b15220a8066442115b303b71d5);
     (0x8b2f797a920cca03cbca95a1bdd76c97f4fe17898ab0217f705b0a43b5ae41f8afd71084c20ec1a67e311aeb914e3737,0x4377fc6944d573e51a4417de04309254472a8058f4e4f71cdb8baf24a1a853c950317519fff953bb4163f0e80394502c);
     (0xc1551ca046b2c5415c713fe072c1cff78343b2f8eab4c251baad6cc5ace1c2566190dda889aecf9d25f2d40e0f00c684,0x1a14801bf16e45d24bab38aab144c148921740352408a22438fe7c09c0dd2794e1519214174f3f2f05f7053913a7a5c0);
     (0x993563f474272e35eb65ba5ec0b1054ef8f1afac67c2aebce8b35d163c5637cba68315b8048cc468cb805c761cb44d2d,0x10b4eb1d1dbe7b34bbc40460f82811d903a122cf1148b9877cf309a3add3be91bdf75a47ad9ab41089f195881f978ba3);
     (0x7324dbb3ede64c48b8d19a25e4105b9cb49f36ace5abea50843d0cc01da816068b03035418f8b1b3e1bbfc09a674dcd2,0x007b272c91fe36a9e60664813e86f51583052c6beca716a3ab03c4db815a6e3dfeb232461f6187ab0a0c1b65dd4678d9);
     (0x09c4dc21908acaa07cd19cdb362f26b734755b241bc10e8fd735f900da4c93184c032c562dd93cf1d19e9a9f2aee78e4,0xa9e13fe307f3a145829f2339aa34e35e34205572a313d03a8a930a1d09a153d509000ea8e9c2f04fbc93b9cc972d9bc9);
     (0x1ca8f00fe502c353ffbfc5f48ed938e3a2e5a5ed67fab1e5c1f415eee9529b4f1a2d3b33ccb06f2b5ac5c037d9de196f,0xa09f771b691d48357ba3cf18f6fc377a8956202a3c4b8cc3041b4ed696a167bca5dd552340852683e26b13dc8cf7449b);
     (0x9d0dd368d5e0462deb3be59ef97dd80050d8116c49556707d1a452b89cb55c6c4fbde1d45476e36d02ad4f01fe2622b2,0xe5de49fce04bd946f78b2da2e5d13d96268e266594dc2410cda69fe99b020cdb1b5f86cc3bd301088e6d77723e16db76);
     (0xf97c321f1748d7ab2b73e4f3baec198b5216fdf0ef4c4d936077c56444ee2ca0f7509b60a5bb8eec8e8b5b44a47cd0e4,0x67a07c13b162b5a5e788b63a614f766e80b18475ee39504317b9a92d39b4a5ec8506565ca38f122074988f57b6765c9b);
     (0x9b3d02fc59aea16a57511680493c6d9140b1861fcf72b76866d6ef1f27af8dfd25fda5da28bb2a45234382913e07ff1c,0x756b3bf463c5132df30c6ef9f80f6bca3a96728f32fbadd5c23f4a49fa242ec0ad8828a0c614032b3a5dc57e3aad598a);
     (0xe2dd4fa40daae452f6c0f2e75809855adc6b7330cb8050f36bca7b0641dc71cfee11b747c31acc28d1a4dfa144aad8b0,0x75d9bac3ff1961ab142eb74b1be2aa0bbdd028cc35cff7a5bf90a522402233fde1e357d0abdb7cc637153f34aeaaf524);
     (0xfb415293da1780dafd1c175eb25bece76c7c8d562bc50ed78f280e2508c0529259a226fc97de83e1038c9c49749c8344,0x103449d34e7f58a2079fb6998b71d2abf25272e26f0dd31a1e203755d78270eb9ec882e86b00a483184e49f82ffb46f4);
     (0x0aca8a9dfe832f57bd05c28b43125afe05af0b7ca518408811157c5dab36ca7484d418328a494f7a26dc3ef408a752be,0x7b5a8db50a35ebacb6cf422666a78bfe1781eaec42e2e53ca77fb4c8b094361628196d401e8aa329ad68baaf9f353738);
     (0x9e17f402a13f3808b688e2638338c87395bef03a3b73510d701af48f94cec420fd05cb1b5577ca7ccc5ad10137924878,0x350a84c8f17d82d4e112ca62d2d12526c7ab29da018fde61f10ee435206971ef9506d0ac6cddabd5b6de6dfb81d1e73f);
     (0xfe06c14c356ef8c5ca20d4ff7a65b5eec3f6be75782ce41a63058276d4f76f50901418301194d4f0859923b7fc73c41e,0xedf0cb089f6f1a92d388c58e70277eea3d8a9b9a769fe838042e1173d4da1c1b2a0bf3819e4ed30cd17df4a4eb8d4a94);
     (0x5d9032e3375474bcb47c0bb098fe6a7827fcb47f096e2d85085e52a3adeb7179c962718a111497c8504a604eb61bccf6,0x53fe3a80cde5501a17ac0ff47e700a3a966da83165341a69428e003b3d8eea55ba3b50af1fecb848a88ff49eb4c3001a);
     (0x9044be22c2d6c4cf2a7e46e75d4952886ae1cfb3246fd481a0021f83926c4d25e9ff7b1024be413e8a4329774af3e8ec,0xd84414267215ebc6f500aa3975200675f1fbadc750796d00424b0513208fee69fa0889aecb9c5c44f369a3882c83bafe);
     (0x0f07528e62e3f79f13b0c6cd50eec8e6372a0e578004cfbda75ef71ad7c8f3e1493d0ca4e5c74d15224bde374ea0b105,0xc1b51715a9bf7a022b039c4b8dd369e81dbd2a78b4336d6e92dd406e4ca1fc08d25c9189f437c32f9fdbc33e481ddfd2);
     (0xf1cce6dcf6e2f407d03dac7f5dc99d506658dedfa263cd3ae8246d04fcad45211ea0a16e80403cecd571048e243da28b,0x0b990517e0c47dbc22e824fc511ad97460851af6c1f9c9c3ff800c488894a900eee0e3610310163e51cde4264d601e30);
     (0xca8036594dbec0d819504a5bbefbdbb2344054138aca34e5257ebbc3679ab00ee095fe7a124e7a1d0eb6176b0d826dca,0x1b8d3cb9b059b5000f907149c7d5cba9c24aa47a6d72350c8a4fe21cbf9ea65b159e690678e2a26fc317bb5ea1a4e99e);
     (0x8156720b751c9e1d519d6e30a54d8dec120a76fb30fb80d4a2d57a05b7709c14f4097c9810ed7c3d682678c24fc8c209,0x2695712f2a68632778539d20b9128eca975e6b88fb46ad9a92904fcb0f54d78f325b4cb2918b5d2d19fb4299fca8e636);
     (0xffdafd50b2f3a827086c3a20114ee5ca7f44dc9c8339ce521d06d1396fc97b6833b49642973cd48727f6356f6e30e4af,0x83420c66d2845128406b9a43bd3640339cf39760f71f0f64c14719005ec555d69f2d8abcdc4627dd73534989c155576c);
     (0x86f3780d002d97dc33f6338d5377f6afb8614b83a359ac30f8d4d3270330097d0374f2ec86997bb7349bc9026fc25881,0xe839015824066543d716617a1a46dd11888687fc7964a66076f98547f15c422ef8e63ccff73e005b97121aa859336657);
     (0xbe3f1f1b6f6f08ebf1f9c63cc834288f0280b921ed2885d2a08f1d082b269eb7665b22561a1f2201442c1aaac43948a8,0xe5e1118d476ccccb0654e7c35a157686a11eac562c5392bf59269f1984cec37e75872d993390b072ad6eff0149ed7c16);
     (0x48504390d5124c0bf630e79f5a4fe4a9fa4aaca54202cd9689659469fc7353719acd2ed8e6e2bed519639c1018ec9923,0xe7dff3c2f68e77f7a0fe0fe85b6ff779e53229fb1daf68ee5dadad408c0b9683fd49d457593304db0e4e412064596b90);
     (0xce47d348e70076fe96da878a516edd46c2bf1529b12bd928f71258d155b97138bb865d2a78219bf9d2148f6fd4cd6407,0x2cdb63bae3c39d131485fd1baca73f3323fb758939b30f3dbaee26ab494478f769daca1ed77825929ea6af41fa6358c0);
     (0x15118cbbcfd70538f16f2eb46a94d26fb2eda11509cbcc7a08a01b6ecfa9d1ab044f9f1658331e1b14d3d403e5c6ab5a,0x278ec4f646c7a8d8d81e37a94073e6d15922d4d032a9589b479d19b67551160bb0e95223a2e83ff7aca9062930b48f3f);
     (0x9b3c1e61b3f0fed304e7e8ce5f10aa91f80c530708c5c9e67c9e6c2d12e93c7fb2a3d928d0d295edd495140a0fdd65aa,0x1da2ac785fd5354be93423409ad2aec0b9be7d0d12cafd068e4ecc4a58adff557fdb60c6293bd462bb521ee38e996251);
     (0xc4a4762c0a4fc76e42311e9e0479caa65822d56c67ac7d003491f5f2d894626a986d87acef0741083d898963f91a79c0,0xfaf6c291f2146d2cd8f2f4265608ada55c352ca91572ee0a133ea1ace9b151cbd37cd9e96d69d360c06fdad1fac69621);
     (0x2d1a4e8ff4ec57663c5908076996b7908f6253fe41a30a39a4722635170da279dcfcd5dd08dd615bcb719efab649f4dd,0xba9ca5a7dd16abfe9a5afb063e70ecfa5c8bfec315bf0d66da8e3f57e65ba9a8ab6520c68799feaedb4b10b870765c2b);
     (0xe62767b1bb69b708fe99152c9394a7df23619c1a922bb479fe71eb1c27feea79ca97df507d21584272b647f6859de2cf,0x9ad7e869307dd241e2f9cfd5210229b6305fa317b9497dbfa915bd2d3349a0197c684e051d5cf55bcb2110eb9527ad20);
     (0x9e51fb786c31e2e019217152cf31f883708d28f9128c37a8ef04c2d52e136f1b39942f579b505c77772e76b2be99947b,0xc440e6d768053290c0f9bb95c5beeb24f6eb0977a9a5e9a79891a79d2bc9a6575e3a06740d11cff0a28b2fbc0e6ca932);
     (0x726e97fea082e9950b5bb689f2ce830d89815a51dab1e083d82c13ae903be14da83fd9ee1af5d6806fd4645cea7712e6,0x6189bd7cf0bb9aae9f6110b90d38ffbe2113b7fead33ccf1ef5032d9d565ac828b18fa2911849b85c9d478f1a5cb4d7d);
     (0x60c057c2cbd9fe070ba8a7403d2ef4198ca1bad39d4605703b219b6dce473702957a33ddb9b403e68664791ca91f9563,0xd8272cec5ad148b78a6ab1a4075b112a81975f604fb18c73bc34b6111a3334c295b541e1c5484928787ff3327461fa0b);
     (0xb869ca822f43399802ff578a2744b607f3624d331ef0bd95ee93c227de7358d05a2925b41aa6517032a973373d44b369,0xb3081f7b4835025b05bee0801df901b4d512fc09a36edc9ef853fb9d79750fc7a4cd8eb17a067dc381ad37e1cbd66894);
     (0x53d214116c75e0db4bfecdc36490ad1570124e35670219e096c2d3b1beb76622293e29ee80094ba4265fdec5139ac92c,0xeb0d74ce11f85b37e55080e1954baf97cef708b527e1756d81160602fd253ea4e2665734995932bf06d191881cb4e631);
     (0xb23a67833ec62e962a55098976bd2772b41f2a7862c90926a0ff9af5c38d5953b803c17c403ebef661aa9fe42ee60935,0xc6d4b5520776f491aeabcf1abc9ae1a3d7353394f4132b7205dc9908319b0a24f2f76587d5835a5dda770ac9631dee26);
     (0xe437105f5bc72df3d6a6accbff306148d2cd09e11deade243df6e91be6dd7dbb72de3850513459b68a6fc6dcaaf43c3d,0x3c82bd56c292444983bb1180589749759958fcd6e572580a341fefa95bcff14eb2362b7b99d7c0933ef9df44bc978dcc);
     (0xefaee541698ed842da550814d6e023bde6a5245526746c1dea8922f70837bda03be788b916ddd27eed921463f7630638,0x59593b0e8ba844e6e14038b6f762cc193ce878cc9c9cf1f96388aaa2b722e73eaa4b9533142e50c782b349fad93e6692);
     (0xbfdaaf806cc148d627147cff28c165177b468881b45fdd6b738584d3f21a6ceda57b745104d1acbc9b4138270223f441,0x0eae832115f6bed7058e4c19b7879e06660bad5dd0b17fd6fc4c79b31f4185dc9579b83fb9d4abfa5bf2ed22c5f795e3);
     (0x7a7ea04a480f421bfbfca683ba59e2428d24fb00372f2cb5662bb746122ed8d876646c22c97a8145638b3133abac8c0b,0x29ec3c9601bc6bc20304fe29aef2f6e3a820041e24139edd25a5b66f4d98de427ed9ccebdd2c40e97169e3f3d52a8c30);
     (0x88240fffe751dfba1e4fb7544fe367ab1374a90732dc9f9b3d8c17b7fbb4e29ba28f1eebb3f1fa9769c0ffeeca27fbad,0xd8e513448ae7b357f583faac979874ff39e0dd828dabcbd62cdbe8ba8803c84d04318578682f4d9199a4a030a7ad45da);
     (0x63a863345d032c904ee350f3e4ad8371101c52d1aa4bdcf5483fbc7ff8ba2caae105b034f5b48a8f569698701dcb7a1d,0xd575d09bacddf68924901ef3c5bff668eaa29b76b2be0a893648dda2e69668c7db859f4772f8b1be18e67ba20d84a07c);
     (0x9c7a6c008edbc0de2502fb76b883b3eb9e29232b4e5681d09760014ee25463ad0f98d312fb1835457c91c74ca325682d,0x3116ba348801ffcc16303234fa8c63c416cef5f27e1f0714b6fca764f84e0ec836fd2ec3807e951f62ee4db5114dd807);
     (0x4fa2e07d56e28258f609399f8927c3413a67f865e797ac7d5d60986ba7b19160079e66fc6bbcd8a3dd67069c27b03c0d,0x77467f499c08c74b720d938e0dbd08c2d0d35edbfbc6600c039fc2b343178ecb794b559d8cdbe912da1226bf7dcbd13e);
     (0x56555f62d8dc274cbfdc0013dae22864618204c3e2d9134ad322a66dee2dec2ab612fcb7b97f9eeb375404a6cc15fce0,0x6a96c6a142c970fe7d6b692d97d4ceef1e8d8c1b53e8d2f51bbd7957695e4e2a4bd1b4d66d0f99e25814ec82df98065b);
     (0x0ee0aed7eacdc3fa74362837dcb06681b54e56410f1cfed4a1861abbf6c646167f71e177bb3ddb034e84055cc149efad,0xb2a2f1d8e5d8b3b4c38d2311360ad4690c4be526acf13cb1dd912183c1828903496f4ba45caea1f082390aa931ce9cff);
     (0x1dcce413dfad2bed89f1cdf31c150e0065b8c1bb988ffa2f9e4db9500199416d739f20d701a40112e8e8b8ce102c1608,0x6512490007b6e194e26ab888b2f21b0a630f9606d919d176678f11470fcd65da67e68acbe842c6e9610ef07ba41d7676);
     (0x9fdb8033eea1e1ab265a6b03dc5f640ba4c22858ed930f80b0f4e79e9286b3e415e06bc07102283c6b889d3acf7024e8,0x9667eee501dfc842aa9b10fafb8b8ad53fd493967ae0d376b72cb17d230479f21192eb491f8f970580210e4454f3021a);
     (0xd1720bce0ea7150f16105f3214a36946308268067cca18b121b14fca01155baf7a8f16accaf0073073f72cfd9f38e8d9,0x7630c11e32e4f4560ddeac4438c03e10ad274eff72cbb4c7164d853ec2be7edda1e810acc49e33a5bf4e0b7a62ac9171);
     (0xe39479e03740553f984e1190a926737cf9c0e30163d2b388a00872c141fca368b5a26f727df64bf41702ed72811497f7,0x475a0cbb151769f2753f24ca875b6518b2e7fbde7051186817fafde1388403cb4a46a87e9634b10b697e64b4449ef74e);
     (0x54f790fa8f1674d04586d37041aa83d0b14b4c7e82f2c36d7a9e15a7b46ca50c1fe2a88e0b360c347a98637852368bb7,0x6014e755fee6191c1d5e553ef953c0603e6568611b383f62945a01993989366a3182e4a6990afb7a335716c0a93556c3);
     (0x38b07c14264467fc6972527a6cacf0f536c603bb3892b97e6a57974fcf9aa110c0042cc773e7cd9f20e290b23c294b22,0x7b44be06d162283a4a7d02b9edf27e9535fba0884fb8d64883e9ab73b834a4eeb70d04029088d64a24f1ad9834c56b7b);
     (0xb553f7398429515548d443aeaf50ba9d2da0de3f7e477410700df5a57fd35f9611c2cab81a3dcc75e9146730fa04fc2f,0xa063fbc47975126aa1b9d7c30f58bd7df6a06088a73edd706c38d68fb785d97f76eb1fc8eb904b72b3d749f9307c0048);
     (0x18fd64d8fc87219f309a8006ff0bb740c1853d37b18c2564d738d35dcadc0207621486bd836679f32d87e7b593955a88,0x49ab7d34d134e54e8c3c6c7b5ec5d2731b4bb981a368629d7eecea85e4506163e4aa3eecd88608818bdd3b01f4096b72);
     (0xa10b7fa494e67edf4854d0aaa7be007227f099910371f8a2901c5100d3a00ab4b7e5636d83bac30b08fa5253414c8f76,0x37377617ac8bc3febdcce68efc2fd8417b9df6868dbd22f4f669d1e5505b00b6f290301e5c4dfad2e6c8c2a57174efe4);
     (0xd2c4704d0f3d1578c4994b008b97ee81f6894d5bda0d197d299a68347970460b86db85c803804ff340333d036438eaf1,0x16a06708f81986510724548df2a400ce5bf3548a56f826b0ab6234b9ce8548d68129d0a1f47278ca2033a66050a63356);
     (0x485cf31a4066be57c82a02ead1dbef7d6040a4bafecdf1f8ac2adfa0d2f6ad7772cc690efcf09162ed9868e9ceafb2f2,0x9f4f2336e8896d6af721b6a5e2694526458e09d1ffebff1cdd60e1c34465d9a6908035c3f86f043db08e5bec296f95ec);
     (0x62fd8acc1dc879a9c15f73d0edba211cdb6a09f4ba5a66e3ac7ccff0290fdf6c9b18106f998b6333c0abd9edc8544c25,0x52aed4bda81fed8d718695f6e6d2547cb7899382b06d29bb907dee74e857def044a455537f78189e0bd1c034c8cb6c50);
     (0x79fe6b3ebd5c7e5282e54666862be17d808cb685a49389d009a583181ff8056337186eaec92ae2e4c75d48c23e603055,0xcd58bc18a06f7c0eabc30d4702f833f9d0eaf4aba46ad71457eb0f79a5fc5896d96fa610cd0f776605bb508e6784b9ff);
     (0x83481ec0163371011f43965343874ce1d6269759ef638055c9bef030c3cfe2196ffa755fdd948f11014837f942ecf357,0x91a289c93b23ea5ce907481423fe42c6d998c66a51386c2bf9db80aff18cfa8cb1ab1cc6d522bc69c9b4c5cb301d3cac);
     (0xef35b4feb6d54e4137df80e393f344de3c6543b9a0058f1925dc9b1577c8047ae1d36e4dbe9a113e1df15cdc19f1bd6e,0xdcc7754e2dc885952d2a797117e108822230a4e57d86633ac060539a08acb9ae0d55a03f6e615bdddb3db1223cac51dd);
     (0xd064d451039076b44ae5de2070de11c19fbebbaf64475c52252a54185c0692a3bf97bdfe8d5dee3d33da80ed336341e6,0x7b16de29f54747c23b1bd008c995b98f4234c91304349c99508455eb4a8edc04e103379cbc2f3d131e1af62709791415);
     (0xb04db9cd67727df9c7300a6623866b09b533586daeaa901b1a013e965c089e28f7e2ccca1e9a13db884f419569b77097,0xc7d41b3b5ff009de01d721bcaa5f7d68eb419afb0c945efb7ee9c1e14bec9aabd2d54dd6fbf1b8f08ce97403edec6f22);
     (0x8856f6d775956b184d22fdc53cec69620e90a0adeab27d617b96f7a25fe9b21b22ff0925dcbcad763e01c58b6160ace8,0x47eae5bc770e93c61b16c642f99b7a231959c9ba2208d3824d0e5fafe4f852389497860a2787b3baed70a0db82264a06);
     (0x18001674b77a4164f60718a2caac278eb6e075aa6610af2c600919716c589e762bf016bbbde490051a456c0d8a0a540d,0xb5814b02f218909c9e2da9170908810c4c391e8785f65832b49c0baf2f1b88810c3a068704f8b2d06c5f7f3274a75217);
     (0x02a079d88ebfb733b2ac1a4406f8d9d2bec337019c94dbb977df32906e6390a5e99a285c087ad8fc54e97282bdcc91cf,0xd6d5044f2b0729b454b5328f5cc0530c8bb0b3a484b8bf99f8a5e39f5a9ffc28c74acb732a18d936a010d0fb43b3bbe1);
     (0x926f66244ae496e1ade0436cf906443dd8530bb0100038c636b90c19630a6dac94444dfa8b3bd0e7567c97676672bfb9,0xcddf3899028b9ef572ad374df01c39891d7b0b7b5057f59687ebc381e9288782e36912695ed4b438c71be62336c42045);
     (0x6a52c4ea5b29f05aadbf514db656e4773422383dd9b8ca04ee8a60e0cb018e86db578463f10f413180bffcf1b6ff6844,0xc5ed40dea173ef02089468f37625b386f31e99c2b12cde44719802923d9907fd2b56d8e50bd2c3c68665b45cb69fd08d);
     (0xbec2c2500529f047da329c4e297c44f123365babc17cc465d503d6c10ccdcd87fb63e1f5701d7b29eabf0d6b2ed4c31f,0xf0fdcfb857238655b9634df7da21f9e417b6baf858278b75b4dd777142e56901ab039120ef6c6fb2dfec37c3ca3ccd10);
     (0xd7ff8c9b2c4b26d8161e79a472c918581cd66c767b425480c370f87aa94768e8766c0b2dfdb1964b52058245846180d6,0x1411eb3b49df8272f0b77e6bc5d33cae3e6c1361870d6c74e91a64a4f1bafdf5882a06002ce07c209b6717ab10570ef2);
     (0x8b4c4d690d29e5d879227cd7c0dbf43357b7f3defb124c63d6117ee896b7d7ee9f873a107adf6383cf54152a811b2679,0xd81a3494a5dcd5e62da53eafe8ea70d76ebc9e44a7fb46475a713be2fb273cc3ae5a798b8ff81b3c10709e9e572db6f5);
     (0x479dde74763dfa596df46b1a2d78cf075cecc37220fb6adca699ff64a0b3ff83291d4f6f84a72fa68ee0d841ce9c57e7,0x97d6c0907af476c392ee20ee9a961190e474f78c21c059aaf627bea0b7127312ce45295ddefbe2d7f6aacf5039cad97e);
     (0xdce43e43f2c88008c7fbd046817db66e094239b6e85af7b8f8f4839c5572fb4f5e5b40838fff83b86066740a222ee9a3,0xda361c7888a3a84f8fab8363ad20875754b24bc3876792fe6d432d869063865f133ef55cd732610d482894b672f6e8e3);
     (0x86bfdb9c011356110878755aa48ec73b042946fe61a80e5be432b3acee3aa7bba2d75a104293d6b079b807a8a997e3f5,0x0e53255e4d2e2e38c0e737c1ad331fda314fce0dcac8079afdc896d7f9c4cba82b6f2bdb34d12cc2ff211628ed62116b);
     (0x484bdffb1e1aee11c58ed482a7d5b6c537da9f3f58f72afaba95af667d8d37b90ff475f233391e3cf99b0c18f5c2f68c,0xec1f723ab8801294c6e8ab8d0411eb43aa3d8ca6ab6c6a602c877f7b87a2c24c36f1f8a54686e402e27d93814bf2b059);
     (0x7bd264d71c9f02a21885a5777a3e540fdf8296e3d9a0c7ed034de3da77925f51be69a7648462d249b4bbb5b9e1a86f1c,0x64dba93cf939353504b3f3280e7e4d68614d288509df943819c72b767da95b494e657d6ab68f4ff3769de7da0d60b10b);
     (0xdfd6689b001e94b1fe92eff96ae42c35172f02cc6843cc9d5b92a915327a11124d21322c3905c3606e22c445e94e0e8c,0x3246eae6e08c31a8f63cff0c3ded988b6b46b82a10ab1e988175337e5e77dca0779144bc18c8294881b0435f336c9c53);
     (0x485d7396f4f4cabfc8756e40f63b0ac1fc317e4677ce400028e212630907932b5413dc62f2b32309deaa18b849054b5a,0xa43be88de099ac0f7d9f3df3c8ce68c9a88695aad5c2b30a6599af5dc8df85e6ac6fbb1b306fc2d36d022be0f61699f3);
     (0xcbfafb302b886d77c37187892b585be9a2b54776b31dda3a7254c71fdc73bd7bec2748f47f0a531b313daaab417387fd,0x8d147bb0571b0e1bd590ff95797d67af77c5c01c4c2b15de089f151a052309c2ab156fc49f391bcd25ecead288d4b701);
     (0x2cb2f4adf01699b36f359b683fe738658322144f6501f01b1d73535ef99c3623eac32a39d433d7a0c29e372d5dc6eb03,0x4e34a0213605b3992a48507b3df0632af62d0ac93e935cc9f85a47362652350811da597541840beb77834f732cdcd108);
     (0xdc9bcf87c168e42275df8b38dcce49d5fb861c349ceefb089f61687bf327c2db61b08c2e0e76a11f7f0beb7bb54be4ba,0xb48bbc8e1506ec300f3b30ab34301e57ad4927cea79094cb0ddcb90125b2cc45dcf603fd4d2ca4d8d5015ec533f2534b);
     (0xe787028e53fa47ab1576b923a614a8b0cf8c9f9608988549e46141893643e86f2a59274cc8be0ca11a9fb1f6aa054de8,0xe754615f8c1ad4e372278e82356107a65d852c7e65ecfed98f9d03ae44d795cc768e9d13677eb4082d059eff75a39976);
     (0x46ed7bdd2fb5a89185b8c8a306bec53b965f1063211f7f79d31acdf2a07aacfeb3f4c6195fdb7e88c6d125125be4b08a,0x8505bf235db161c4e47fede541fdeb89673719c6d096b1bf6370720d75f5332e04eaf7fa4678b5b7ee8b445f117522c0);
     (0xec7611af673736e3bb167ee07d4198e3fe1d36a6bc54546ab880946fb0501c8b59067297d4b6cb7219a7417a19610c01,0x4876b8dd96266b9dbcacff824e3a5c0e08413ae8c972ead921889dcf8277d3bb36405efb8191c7bb344bea0c80e04511);
     (0x9c9fb5cd5c943a78b1dd2f4d0c1136821d99fccb2d602f90cbeefa22fbbb048ffe330019bf43cddc250951cd07a8f498,0x77ffaa6ab55cc4bd4b62259e3ddbf80ae01412904d9b943b8275047885c74a3e9b5f667f26676392187be5e2529e3bbd);
     (0x86547ea8c32fed008a95419fa01ba10108b9fc840fc04fe3ac87b6613287c8c8c17057fac2b3ce144c57da52980d1b49,0xae10dcd9e6a9c9abb2efe740038c1f2d0310444412ce2af7dfb6092d5c4c979ba8effc245cfa940305a79f638151189f);
     (0x6f44370fc2c290042e8d416b6f71f214c38e572fced5a9166d68e291b39ea6fb879ab2e201d8dc0e92370aab2f129080,0xbc1d3ae3b13d1ece9a250a75d1cc1baed1d53b6131a4226083724fc232fe5b1d87c94340d4db96a21c0b833ab2f30106);
     (0x975aa47d276c91f2b8505c49f96a2ce3476c218ee7500c6a3fb642bd8afd2b3c77b4ea5859ff32f114d8bcdc8ab93402,0xb4257bc3c097894c74b99aaf3a05577b8fa4188814eb14cf78031ad25293725d09da562f5ae52d0faffaa78dfd209938);
     (0xd3f6e6f54a66a690eb6434fedf0c9d88443d0a1a7551c58fd878de28907fe1bd9b80f739a5200775896750e82ebe6e7e,0x2c56dd3dfa8e2278dd16ad97e3cd6b0e043e4ccc658338332346ff519eee8704a66972de5b120cc4491c08b8d85d870d);
     (0xc9ea934755444f3365fb2d1d06a91754f2cac12d5d9d3c1e4e88851c39080d5c2a17eda1603801d17766d05e2a2acd12,0x27166aadc2163ad0e319816448fcd2e0b2223b9752f204e242df521e42a364e24812d85597ad389dabc6538f46f7c180);
     (0x76df05c92fd2120aba1ed0eb3d33ff11d2a472af5b3bf120c9ce6cd1be9956657b0616f241624887da876d395fbc4b5b,0x0746a79cb15ac9c76227aea94a104ad8025996a0921142aa2929feebbbfaa5aabc299abd2880c61e23ca9ed63b985f3a);
     (0xe12f19830975e7ff4af62501d64566913929c44bbd0ee84b6c4a7c6b5c1bf8cbd71fbbdc089236bb9770a2354c3b87d9,0x6c0cebd50aace422b4b595fb44c86aee2ed7fa861e9bcb677d667dc8ebe6631512d197c5adbf98bbeaf4e76a3d4b7aed);
     (0x4a3fbfc1317fb89120f930045bb98a89d85608ad7a16b03fabf582fb6befecae83f6d58b2ae57648ffcad56a90dc2726,0x333b568712dbc0fcdb83c9871985851cfca4c9b71f12b75dbf43115ac13a930a8a0f58106aef857f1aacd1c43590c18a);
     (0xb6b90f53cf9294f7bf40027c85368ef8350a92007ad74e7d3dbe63ddd8a3509e11f01cd114ee929407536fb31078f8af,0x100e1e302b63125ac7b79e54f1274a0a1c8630467f19d3603cdc80a0e3a99dc93415784fad1070b19177acda678fe681);
     (0xbbd892b0f80f06128e3e19ea1b12b0f06e2364eaf153cce112dc7dba92a963e328962eaa4ce9900ee5dc0c65a8e97d4d,0xb591a57c3cf5f4eb096e9259edf45ef29f3ba087663c9b87c0fe15db6dfe48a11acb876fe429a2133414ac83f0029458);
     (0x4fc09e03e36b7539779aa41bf48b9b79bd0d380f7704e8d6e7da5e233b9ab69ee0c5833b28329dc2dd6b4985aae6ab36,0x8f6f43c7ec2a491ad522097d5e507e456684a5cdea9f789dd6e20015b21b139b72b1d708ddde81ff02a26b66ef5b22dd);
     (0x76fb9d793e27da270afc4cb64a99417b5653865c5481ad7eaa1d61a4c3ab740dba63e7b4b7c783856a14c66e29a49fe1,0xa218c442074e21cd99c44377cd5b6c65db024b17741081b6febca190f9c7efbfde1961622843188150401b741c1b0e74);
     (0xb5889fac205e675a36f72f74898baf872b7cbc9069e8866e0b1ab4743758f3ced466c32aa9d9c04d791bc9917f7acd01,0xbdd148370a53fded1580dcf5bcd7514eb9effd192832a606bcef9c37b67082b773710989fcb47dc4e9b42250963cf2a5);
     (0xad3945d6d3895828868f25186e24a8d911cf6b506d93c72a142cc7f00431001fccba2b04b2b2379b971113b0eb36255d,0xd33dcec3b179e11c17d5526133e0dfe3354109c74a75042cf5a35adc8afa28287bd443fc498cdd3b3dfea5a644697e38);
     (0xf915ff4f88495112e3bd1b7ed1515974295219829bbd0c1e17327f93891e276e41c1faaab8f8a0e68bde0d730d5a6254,0x35c44b592ff1874ad2693e491767018f23821d1bb6648fc91ae671a58e6fe8cceff4fcb5e529dff378ea0f988af65a81);
     (0xcafcbe93699f998200efce96d2c053acb7ce30906bc09f045abf92e85edf50277f55ca7cd611f09eed9e5c4cf9fa7103,0x18d560b4d04a0af24189ab31b6e2892df64165322ce159956c7ac0a2ea14a189374a7d9d6c07fdeae2b9c877091bf338);
     (0xd0746ed852946154eae6a0ab86226fec88c11839f38c50e45bcf45157d859199687b2c06922c213216cb5dedc614f899,0x161c8534592aa274ba6279bea7064107eda9afaacb2f68a6048804aa26ffa640b6c22fd6b8f0c4be70746fcf10a0f3f6);
     (0xee08757c6a2b0133d101b9af95ea0281417762cfcf95983e1fd1e0790aef1666d1306b6bc43ec887724e5544b8b5ea7b,0x5bfbf2a60bddcd89b64e05af7b229b9b1e38d2d669607aaf9b722ea8f75534646f1a00bdc5ab7a75bd02f6642ec8f25f);
     (0x0bd1b852a247e6faf3b4aa64b3b973b29a1f2fe4e714e44fc8005dcd525e8b94a2bc4603e6171b0412d63b2f9cbd2bfb,0x0218a6a8d52c00f9419a6d260ae8e2e58c6caa0f727949bb8ec9a6140aacd67d54bffa05a12f6c5025b391933084d118);
     (0x7e3b479e11a5e1211fb9c115f6348b6223d5bc5c3b185984e611ee6ad25975701e48dba8abbe6c173e940d02a6153717,0x826bd6a55d93a4782faa2c1dfe2cbec6bdcad10c579394fbc63b476e206d3754cf8f2a3c365fa207f2008504ee0fa709);
     (0xc00f97327306d97addbf7f1929da44d2eef82bb9d447271b26ddcbeff01b63e7811d7bd1d0434a7d97738de582722e3c,0x1bbf2229d76c496330458df210a8d3332d62c8a801afd8edc3d70d83cc6e78e18350708dc78089c761c0a99da8516205);
     (0x034b6492be8901172b87e245d11100729986a773bb50652fc36c943699a0da757c41889739903cf7081766c4cd7a4d99,0x04b2cd294b34e3144ed9da9b78c6451e88d0cf2344054d313e4c72884ea2ab265b116f7b23a172f6e57d558c1ac998ba);
     (0xf046a9de4b58edf29d0406e44384248eb60893025e2d33a13e52e0a1854cfc79a954d3bd50c61d1c72eb5e0cb39318d4,0xa6e004de25bf82ad30f8a3376175b0d04581b8af94bd898761331d7b08e41ee0f99e4566d6009794d751f8f2656aae1e);
     (0xd2e9915e44bf68c3fc226f88b952cdc71ed775f9f703531f54c661400e0add74233d217a82d41698056311ca7ac3bf3b,0x21493fde03cb303fab12b92778c83d1a4b3e7304cbc3ee33d14af28e900d5786944ffcea14c1f1ba0646e07782cb12db);
     (0xb36476bf981522f8866eddf272ba338d41ce2ff880ca2776f258fd69a407b01162173f6b5668c86daac698a2c3750236,0x11778d0530767623bdc9dda582e9d0ba7b5a987b3e42cfd120c1c7af5e07087cc80a5d8d4fa1a13a74dd6c1ded7e46f8);
     (0x43499124d828f30db64c97367cc3872d87ed6410a5309b429af93f8b4af55f906eaa7bea167ef54d84c2eadf63a4186f,0xded7b03298efedf003d015ff68852664795920b9b4b4908e9a4f154cd5c651073d00ea25fffa06077587d7cfc963b50e);
     (0xe60c53f41cd5b25a782e98a623433040962a6ab7d54173569365675bcbd7fb54cebeb456f989622e7ef53c5cd4106911,0xc010ca19eb4d6c0923eeffbc7a732203a925edc6466631fe74c8260f1818ffc923636bb3d32e227caf30d863866427ff);
     (0x01b36a6f1d955a6a3bd9ebd937f41958b5280f8890dbbbf31480810d54ea1b37756bfdec34bcdbc5f65ea3b3a32ec0d9,0x3710617ca8bb0a2fa10032bc7f1dcd74b463413c1a46aa53cb74da7c46cd93a9c7a3e7e1939f4e16d485f3b99aea52d9);
     (0x257b5d429fab7de42c54644fc1281cbb6bb2c327f4f9cb4df51c1e3e89e3761c841d2f1ae5b63f453fe261b47b8efa56,0xf32807b17b3a3809dd26480488f8e78ff42e53799f648897a2a4e7bce4bd5c3a062101dffaddb810be64324ff8ee1390);
     (0x343d9161870215570cc30a9c5768159cc49e1d9c54bffb3689bfcb1ee17e419c944b1d2815d59d9a00fe03cdae4a44e5,0x793f4eb7e0f9facb0aadf7945e6bff936226c7f6371a2f003367865ad1dc124b3b5678dc9a392d593c8838b9d82f6601);
     (0x18796e080cc551cc406d63d93a621ce1e7f2e8b938a260bd65a78e9326e284f8ca9440804e30dbb7f61185c6f45214d4,0xf0f6e6d1596f30f6c4efff2c75310b050c1456cc1af1669af67c869a6395d733d9755dc272b986f7b4d60185ede880e9);
     (0xb08d0ddcd45f8b7cce19da534baefac2009e38aef7a5348ba472074bfc8417c37d330fc2f3907d1b385849fbe0ec5ca5,0x9b51d9a862b2960934b74dd7b69aa0a2ec121995978b3b4c97c7b09bccbd03df5bc695e04a98489c977e0c03de25a241);
     (0xbb2f1833ea581d8bde7afb3a76f426f0cdca717653848a3b498d1439afb9ba725e0f3c124a98bfabae9ce20e1707458c,0x0116734e0227e119477738db1ed66e404438250f184307944e173903d69172a72a2eb20a3c9e227226464d8a560013ba);
     (0x7cf44f6f16633ca3ff7636d29a254a90a81e8334c40c86e9e6c3a0d3295153a6ce586e82be4372e7beea663b798c4250,0x8b350d06c02a53be0a096f57e7a863472e03911b18b46a99f56ab221b622680b60f7b338cdd6726bf5edd7faef34fccf);
     (0x2cc55033a489067c60123b00628539ff7ee4374ae39e5d2e1c89383a291f0a9137da8c1fc1ceb2110422c9b6d2917c74,0x3950cc4d94c16c3cb6ad6fc0cc0d4997566e4f5d923da53fbf4519d70c09ede5b2d6ccec886c602a43518470bc9a62e0);
     (0x4a91bf4eb80d97f219e067b1bb6672734cff9132245b656de28b9fa719adbf99c1c88486346c3bb7f6cb04995daabb93,0x9bd22c4f67e569953787293ddd5d5eadf29c85165e8025a4fac7cf2f5fa6e2f66a2c51fd024a19ad13612f1faf00ead9);
     (0xbc64b969dcb9f56b40a6eb8375c308ac4a407cd6a7867078d4110c017e037833ee8a157cbe969fca9fefbbf10b8f8cf6,0xc832c54439a2dd0d632d551f3966eca01de9861aeef436ac9fd5725ac709ce362f54f36a7e5ff37bf9c17e61b867f1d1);
     (0xdfe296966f93f7a19caddc5b59a5857d8d95328d09376a6517db1002d35838ec9a084475cbc2a129cc328ad76d10589f,0xb7f9af3439faed9c2a7ecfe1f4d5e8c477ba1c7a585044207301a009b6be1a657a9a956b96a8f51f0b8b611721553565);
     (0x74f385985b4885efeeb40bee648b5affbbb77702bd3e2e2a5583b804add427ab07e0da6ca3d917525d766a2abe31d86a,0x9627b531ce5f613f6283440391b65b3d474246756ab2f3073c85abc073de4cb01a1bad5520ee44d7cad4a5546d45ecd5);
     (0x8c724d0904a7ad93f564ccc2e25e77189a163e9201640b2c266ac4311833531c33535d8298dbb350751e652dac8f3fd3,0x4db580f4fe5692d86e09881fbc56b905e04006cbaa2b9f093dab225408e3339b13826fb7af44638c8ff2304cc2c5d4b2);
     (0xfaa9ded4a9e87e2dae3966afe82ab828ba635138686e19836a25f080407fe1ef1c0cf31f6687782e164c222dfcd59c8a,0x483c268bfc4ea0a61888fcbe694e8b6b225f3d7e445925d647bd2f86006c46d7db6f725b7615d09d12f6eb9df61012cb);
     (0x86b1579b96790bdf843e4934b5cb6bee2998e3631f1c25dde2ceee147f871e6719e2a5ae83902708c9b339b600d6f00a,0xfc4c92bc00520370d4048fd1f276959ab3f9010cd23520aa9c30e6b21df218e3bd622c5518bf14a8279e61e59e3d8b71);
     (0xa308fad1963101374e371dc0d07b5f7840614cdb312e568b8806a34284a0490e466c19916adb42f05ae79923d7d49b59,0x2667fed6c04b82b3d047d4f643c4dd1b9970f5a1c8dbaa115fc193a79f455dbd5bdd184160ca583315b10f96cf955e6c);
     (0x6689d8e228f65a1a3d0147db6cc2ffc5012368f3d30d97064dea19d5ce9a164a4c374f563c1481c392ce589878c4b1af,0xea3ddcb0471cacd29541f8063d78581b2c93b9b4b6c8d4801861775da4e0171400e55590334c66bf7a830c9f09e1cc53);
     (0xe8e1006849a7d87cc095819dca5e04d9a0627cc0ff9edc64332b1708db47245f774148ed567e4dc73cbc6eebffd98476,0xd5567c8312c2d852e9280abf35e42dbaa420d3f47e1fc0a3fb7f064ec3b5eda7cdbd39455f9f41612b1e7956919b3055);
     (0x9a87296dbc76e54a4f34459b8bd595cd17f56878d8c010c93988a56fc18bba57fd145c32595d6f94027d9a3b3136d7b4,0xee849058b3c8a709dd987127a6390ef14a4ec0dfcd9deeb901b0122e1c77e19d266b02047622ea6f0ac4683fe92b0fce);
     (0x64cfda11c23108f466307381009780def5b82d5d69c0ac9e2d3a1bfcb315431f439679072fb00c3360c8196e164e6ef6,0x7258375eb9857bc561b920cfa2fb11ca08f83f3d994d239b9c892b54a5640b6967c7a31bbfa50a3d62fb80b83ae517c2);
     (0x4a85bb2c7358709cc32af1d5e7963a6418adaa573b6eb4fdf25ab61f2f2a1c4b400038b852dc56630544499b9b3d0cdd,0x45f9eae7f23b68b3d488e051d28fe2c25e7698f4c3089e818af75a4f4ea4b77033002c65e7fd2170a1252eb9be6b283d);
     (0x46be48af242c34114adbb9123c02d68adc754338dae28a414a39b97bd00cded170085950e720166f30faaccad25b91eb,0xc8572fa929a912791fea52ff2ef743b0213cc890a334398d0b61ee5e0b3966178a4fef6c62e4536ba7fe3001760c2015);
     (0x6eeb5f3fe3b2d5d56d85db42d7d5927519ec890cf0169826ca36c61becee5691049ef5f4f44bc4d8b99f381a5b443bcd,0x45ecaf55fbb728a134757f6e6fa6bd9bb7aaaf58cfd12d6944ef7803d38f471437dcaa40dd9fbe2f86fc551f14da9f37);
     (0x5413e882a11ae7f95726a3294d3478b3038362c53fc3e31561574064d8d91de8299df63d8ec14cd4895079682cb7ef73,0xd2d8d45f38eff8b614918ec0f883bc400b77fc4297a0b05cc82e3244eee03ac80bf1f231a3fed5733a793051f2e87fcf);
     (0xb30378127a136ba4d021fad7329bdab88364cb2ddd1a01fa196c44b208824219f7639a6152bdabb5ec508f67428972d6,0xbe46d2931df0f7f6572b5bc31fdcd0459941c9982e8c704f3ca7ca553bb0b7f6849c59a1d753ae43ada1b23b10a05f43);
     (0x3348040da8e729afd0949f2cf5f4e158ad0b7746860c4a6cb1c16e9315e34affd48a431fb5b351df101e39b8107d700a,0xa43a46021e879c6506ed09cb7a56a5f15be0f6ad7861370cd6fdbbaa753e9156dec37eb9d414b76fae428b8856c8ba2a);
     (0xfa1e5eb85236a6a881a24373ed2f2de60a20e639a204032a23a93d87eed7ee11c2fbcf9fd670b9e3ab0c3af2f3a95ba1,0x28bd7e6e08418add0d336f41b131eee1dd78cd8796e6e60125619e0d0a0d31dd8c7d2ee3f0ead23fc7644381ec473912);
     (0xb28b2df963398cd13f7e068f2f01cdb03e4f702099643be81c66c3aaf7d05eff09363ff9fa5d9b403b2b3aa195dafa93,0x065026d8028e2fc80016515d331ec55bb1fb1c58ca46c73a8d15f778210a8c7aa22e23904441bcaf3dc55a4e7e3c8f6c);
     (0x4029f65b9544622515a68b0ac514daf4b96f8edf68c27aba3cb760e03fc584200775bb0d8928026e6ee57391100414a8,0x2f42d65d48528c12b8710ccc9a339d60678b80df018d060046c4992e6dc8b0f55933566ac195d0ffe422fdc463dbbccb);
     (0x1a88e3223c4c423ae302528eb264eafda0e6187384986b721fec06cc22775975c84d90f6e1713ca5c200cef144abbf78,0xace6aba81af01e60ac2288871740796724468c973bf420368fb1db56d8e90a9f36056489f3a0ee32bb2b4e9fd6b05e7e);
     (0x0df1b38c0974944c0a5bfd0060a5f36793e3248e82f434d09c7cf029bf98e13c0e8e32525a91a4df45fda54923c21cc8,0xa3a6392fae5c385b453f375bb8c87bd6b89c7051c67bd73153b9b4895632fa26272304d0a1981f0f5ae46585783d0fe5);
     (0x72453ad521cba292cc5bd80120156c70685e7d30087e9ca61cab72b14107f2720dcd79cac54a5bc335feedcf20d2f648,0xc522a58a917cb5af4964404205ec83b7602abd8442c2c6e798af5cab354ea4857b986f2e12fc6a6cd64a006197d87151);
     (0x15844ecaa44242f18d68b5a625ebf5fa2d2e4f91c6ae271cbcfa2529ecd745b52de1e3c4a6fdeec6dff1d74983f3d4bd,0x2974e28a2306604c1570b9a532d7edbdd34deb8947ff1454699a12c0cff1aa914dce5b0da107a14e855aee228ba1c43a);
     (0xd2080635247e95035b8b2063cda6eed963b60fbe93b270abb2e6a600058b93ea3a5161688aae7bd070c782b8331d8530,0x40673e93a8102c3f267a16308e6c7ed5b8fde35bf96535f4811a011e90e6c0f2c00d837892cb19ae8776ebe474ed7ef8);
     (0x9ed90c111aa710831dfd874d23c380594ddb7b122c134db62fac404b38aeec59e3163ff6da0002e4aa7182a11e3bd5f3,0x42b717e5e05ac19da995ba6a493a40a78cf55964e405766dff5c8ce0628e872790696490e68942970951afe429badcd2);
     (0xe58f34bb83980d300b1d38a617cc1454746867eec413b8f37954c679d4b51ee74b38971c67099e081e1c527cd81d2615,0x863904464660fb8cf1020f132a3872a39b1e1c21ade8424ad80d31e74a029c7adb7df353fd983794c13d7af9071f7bb0);
     (0xcf375cda7e0fb9357f56b9144909645c3f25140355d7c6dcdbdf3be62267c5a5c6eaf3eb2351429f5da9f287598234ac,0xe4e3c1162b8206e385831148feda2fdb0bbdc31b21d7a83c75d61bba722e6b10024aa36a6f34ce2648bc04f8fa06caa3);
     (0xfc64a5949ba234b4e4d7645b9ab03e7a0520bd3cc6f89f11d22038a0d16177c030a17e72c3f489258e076a5879d3ce98,0x02eae31ef5d78d6ad38b047617b21abf86ab528fd0091572e71d5cacb0cada0d9c2f5724cc1ace6c288d574375f68eb5);
     (0xc1872f7f256c362ac1a20fa234ea4371813814e42d03e40becc4e2105234bf94666d9c302aff7ee4a843229678217787,0xf20fc50fc803c98515c2419f748a4e74537a319ff7e4593bdbed3517ac6d23531bcabdb57b91913054e41cc368e10658);
     (0x619221a6b145f7fb16b7e39d51639dfe923f314e5cc9794501c86bbf15e90ed79b38ffc5a4b611e572c1144ddd6eed03,0xc00c2f86e902b157b27246e962b34eee872aefedcbde7b67032072386f8a26c5da0412a9c10bd3003a0f8e43d238c6d2);
     (0x8012abf2917d1ca2c349562338adf4d57add7347a41349ccca9d8752cb26af8786a66e860491d6bdf026b70df5f01080,0x81dcccc9724a22914b59d296f7c06b21ffca949c9c69618016917e3fc602704953b26bc7d616081cb9ea63027b611ad4);
     (0x43a36c9bc29e958942da0cf558acc3b3b5b2b5f89f5e6d82c3e6c311d4436b387b51d4a22ea6fe400265c06ed11f6611,0x33209e4694a7a629f327288b218cfcdf6280404e47f296760bf634e2daa51aa24e8d7504dbc026aed88888d04f9ca760);
     (0x7aba033c90ea01f7bf013be23554067bb90831edc97b7879096d7b913a9fc98ffb65e3e0f6b0f4eeb05740468a9e9ad9,0x477ba5b9f908cb64a7ab6eb5fcc4f59d8c6d9d735760d6297689233392b63c1e9dfc32f26d38187674c79422a095fd4e);
     (0x651cda23e3567d446d93a442e421230fe445fc56ec9d215a58d2bf67a537118ba142ac87f0af8abf9f0a95fec0f46bc1,0x44c0a4a10fd124f86d12bab73a368858a9a1c3d3a27c59df53a9bfc58714985b33e69871274e376f2fdc8ed81dd5d8ba);
     (0xe508af2d60ed7b3832300511c703d3b84da439546ec0937eedb83f3c1d78380f3d6c6fa2b6350446a214f8a3c22f182b,0x135f727accf2daede07060c382c07a9d126e5b2ba97d2e2e5ea5b1fe7fab1970363e2f9c0c39e5cf2377e8ef38b3644e);
     (0xc6c51ec75aec457129576d8569c0e5d4d0a62662860b4e90184c9027d838eb80caca7b00afaa8b7b298d395f7d3370a1,0x349f0bb71f65140883e473b2335bde3cea8340e295df45beaffbbcc14dd90cf032f42f4ceba6a363b5b0c432ecd806fa);
     (0x00a33e910742422438d1a4b8b2f0acedb7511ff4eefd437b9e3d34259f5e4542dae25e0d47a930ef3f717fbefbecfe8f,0x6926bec5eb5cd161675725779b920744fdba6b5868847d23e4a3f77ef4ee6f0ffe5bbc527d94ef4f15179b9b8b9dca17);
     (0xf045442cf0cd936695cf193605a9ccdc14c6248249961a3d504b04c632b2dba84ea842e8d9d1ead94e5643bde9655ddb,0x7bbbc653497d3d223225ffb0b1024598363d1fe3d21d89babc1399015b4a7a33fe72bf5cc1faec167009e66ad99a6906);
     (0x8a11b3ed8bf5527f31acf2f47a4c1e54341d9b9edf7b25efe6c3f40929adda7a765c402cb37a7d34c04564b226a6d817,0x7d331021ab4e3073a499f6833d9d0f728d59b7bd99395cd25810797ff81610691f8e197f8be9ceea1d016b46743ec92c);
     (0xb50c176d803ffbeb1bd2a32643e5ad53df3bcd959e673836933c55c99378f29fa429b576b5d6d32f604b63062b80f61b,0x5d6122517332868342f765c7006bb3fe62770afd8237d7833fc76b801335569e3df8435ad3a6e0a8561067cc847c7dd2);
     (0xcb53f0ad650685174c25632c51519db7f8e26320f7ba69bc9a157737b86fb0d47f354d3a0cbc36f4cadf75f170c27a17,0xd2d3b3fd06f80b0891516bb710905774b3b4d9183f577fd66dbfda3bb0187fbfbd7e63b07d260f7ae56efc3dfda1829b);
     (0xe8d68ad70b8ca01751f59166f340bf65c86ffd160e2e8e18bde9215cd77f6a5fa3b554c26ce60fb5d7925000f0c32cd4,0xa337b842f59f61ff89c10952c01468624423bfe90460dadc19d14876a2670b7288f630899a8004e6250b4c92d9760c42);
     (0x0650a2ffb88b11f5236f7396a1bd809ac232194b5d5be09b21908953d2952fdc06af57e6b0aa78f2a63f6a60bc707354,0xd99ba5d70fda54375b3f34e272dfaa3c1e42adb84a3a1e65ee21e1deebd715787c369c5af5069d699dc3387d63f9b9f5);
     (0x4b7f0dc721fe730ba0c2f2804436af67f38e22ad762a693f839498f99537052f2a80cea646881f45e1f34ba135a9ad66,0xe4ccf4330836ba74ec2d7f93ba7dfc5ecbef2f4da3150ed3b878418cfaa8c55a8c42d8368d4ceb1715852eb11ad56881);
     (0xc4396b600c2eca1f50fc5e1aed9a0278f6a2c5c48e0ec1761f7770925465aec4092c239fe4eee6c79841edb993ccf1fe,0x144fb6e333ce34bbad3b638d4fa712d443cc7844d1f15cc64ed53f211a10c0a8936dfe071a1b3bc0b2626ea1d94f30ab);
     (0xfaeaf92f2d3ba2c5bd37b918dcd7461dcdfc36235f57fcc9860ed4a73bc15b4b8efe9eba4efb1f7b133396d313085d3c,0xbfb47bff1e1103918966ad6cc3e7a7d2db034ce3dfc8489a11f2f470bb1bd1a97fb2eebe3e954b083fd959425e01554e);
     (0x3f9ccb867d7818c89548e9a34fc8f3079764f46c254ae1cfc80e6b0befe70fcb8347cbec4a4cf81641a641b88069eab9,0x4218b6f20f8024a4617cbeb5390585638646fc9091be59214cb389f2a1449f01eb40ce205931adbebe2d5e66239cc848);
     (0xf6eb4470baf972505cff7391fc1009d23aee17d59916f42aae793691d874caf90c73aa7655ed36285d8948684fd5bf0b,0xcde51d78a480c11f9e2b36ad6b47c8321cac7be51e9f5f478e27ae0d3e326c2818eb3635f07d32a4a9190245a8542c29);
     (0xa9de3a1d55a5b364e3d160da719d2918eebea5dec8b3fb1171c61c293f7163e935527b4adf212aba99b58c32877f3d87,0x1f6874d78d1670a27f1ecbdbc9744a287a1e2c83cc1fc726980986d1dd35056987da93caad12dcf7cdb453b3d98ff977);
     (0x85d56ffe5dcaa66100db546c9945ed612b0b908527dbd95e2c2d75962403cda8614822f3eec6ace46892640fda01f1ff,0xe4fd6386579077549a860230c7e445ce77dc1e3987ce21725c51b7885cf7919bfd39a47af2379d7487d89b197374da81);
     (0x735dfaae5273d1af1c561ce3300ae88ed6bfd5fd1fe3fa371140e8570a08bc7f9a400d0aa04a2aaecef263cdf5ed8fed,0x6b30f4ef3d568930d22930fec848b25836ab056a99f8931e7da489693a7da149e90e04ee5c6fecf8c240804cbe3586b7);
     (0x6f1da8b65413b4abd8a2b908fa0cf1a9d79b9e33d34965c872d017e76a379a98799112a8bd90b2e27eb5a57e75356f6e,0x1477e04598f585c37084bb4360722041ad2140cf779047008780ef26f1729b1b75f836282e90450916c3903ef976cb41);
     (0x603c59e8bdcc9520b6a38eaf90435168b7e18be15d206aba4d5859668d4354614487d3dcca5f32fe7be243996da366fe,0x8197df536f2b27b5356a9c648801de8d56e6c3f24e13c1050b2629607269ba11956ca722e94d6b5d736d27210f8baca6);
     (0xfcc8bf29a58ab341e80f572eacb369970019597a45af60084eedbc47e975319fc46efa2541862eed1133c682e469f302,0x50b75ac4cbe6e438dc5278eb09b225332408fc2091b6e6504b94313886fbd9406a1d572841b746776c5aea7158a46062);
     (0x16d616bd7d3115dc7c4376a6a7d58dcf30f8b250e33228d0405118cd02ceddd3e6d3c381530615cbfa29138d57a326d5,0x06237586d82c5b028c24dc3ea5464d8f12441e6e4a9840f9e9b505a828083265dc94b28dbf0e388703e9b44a7419949d);
     (0x82cbd1372ea8d4d58369556143c6209dd7e235a1ceab913c783c43acdca3d26a924af54bfe66d67347910336dfaf5d38,0xe5398e0c89bcd1a57744391e3a699cce343c02fb9e725024b109898943264bdb63736252a0e36dc823680284ae2954d6);
     (0x3cd15a43b2efceaf253e98df3f1613a8cb822364130067aeaedf19243f77fec52135a4bf6bd7fc6f83bae5caecbc1799,0x774bd10a19a2a4e4ea32f7c8a4294e90211a87be1b95de061ff9bb8685d4742283df9c40420f79e531346dcd3562d819);
     (0x57395c37229a5c1587bab11f92bdfa2326925ded4f7e1d1abc9ae672cfcfb155eda44ddaf5f82e340198e326e3018901,0xfb4e7221b2b0bb11d15cf4bf3339e1807004f34540f60d50015ccd1602eeedb71a3d59b8364fdf65dd468e6d355ed5bf);
     (0x1cfe356913a6e1ede99b99411e60c1744e8614e1f1ef48a72e40747ea0ae3e53de19dbf825e2e67064b1c2e89377ccc2,0x60498ede3d5f658e3ffe1a9448e89c0c0159d5149991565193f79df6fc49ff9d6cdeb40a1d60166e1f0d34703c5a19be);
     (0x8efc2ab639956867325d929102c2e1f597c79b08f4cf0b67e6dc0ab2af1e501398e5b4ae42e88107a01e69127c7c46b6,0x9f60f1a3544f5e0c019105bf1af53a030017493a5d9854c33f61f80ec5b718ae08e826ddbd6052443a04add812808040);
     (0xacf909f1d688c0324ab63e98e11d1601de06e5e5971431ab516e3d60c66bf6317e5116cddcf7cfd251372a354d3b6870,0x7f85caae5f62eada2271cb132d28399601e92ffe8d1ca628f9aed1e2767aa90966154131c6bb2a5751037e29219dc280);
     (0x908a0f176b48d057a728da0b7867a57d7bbfcdb55347cd27e20477d2b9d01a0d65c1e9b4370b6f75b77397ba860854b5,0x41fde48f3bd21456ca951a59a8c4555db1c5af8010df43615b3f7afb537f178002d38293ce874626cdd4ec108ee27e03);
     (0xc516338415f61ab128516b224da2ce613dbdff387fd61ba1fd45e808fbfc2260d3b543be852193ce96a0f46eaee3fa60,0xf0c4b2d0c989f9ed0572748540d3784d15e7ec806734de3f23bf7789b87973bbb64f4e63c763a2eae41e9a2cd25cc617);
     (0xfe319148cb005753deb40b679acb5ac0188ad45100ff0a5b86987a54f3292752680e4a686f81c35a5c6f9055083c2536,0x2365acc2e909794c71d00173dd4a7f1da315ba5ffc8dfc231e8714df911db86ff6bfdf6235bad189dd65f3b05c7b78b2);
     (0x7a38209b8d792bb071490e4cac829eb42ca3a48fef367349b49b291e1b07b091f6f8449b9cc3e36e4316a8671bb4aa08,0xcbbca80855ea1eaa81d90e8ae461f254e18061fe9faab23768ae41b243f234a0ec841ae76823b83b34ac35e4ca9b40e0);
     (0xbf58a96981046232c62cdea63aa3bbaaa600ea23143474826e60270af3d34d092d2e48b4785052ea1de435f282b78b02,0xf4537dab50608120cdc867f7e296d436c83162c1ade258c21df09c2343dd2aa08efff9181905cccd2f3985dee9f59ad5);
     (0xf385af14b9efb3054129e33dfce44f50bad99f3275ffe64e53a2b3c83500609ae2a2bd7b0980ff7d9107fe24f51b3c4f,0xa6daf934165511fce7bd7d7b2088864467e1d944f1b0e78626e88a32cd46162f53fca7ed4618964d76df165e0e707e90);
     (0xd06280c4eccec2b01a63a183cd0b1f58242213a75d727efdf3785238d5cbe32e2731f4fd9870ff4b61dde71bd25d31e6,0xcdc70dd08a32d953a9f7367ba8a43b548752a487ac74848b7e7303ef7b7e2e47824b2fac483d51b42df7476bd96e83f0);
     (0xc34e5c3799fd5d65b89fe7b56702325ba084f4763017babb01213757aa5320778b4828324bb28a279b8e479929e3a4c5,0xfe4a500942187b80512aa15d20ae0369ccf19753886aa421a74f5fcb16d3ff03e199dba7d66cd086a7f1a64b7bed5a4c);
     (0x8a7e9f23bf253dbef9b0a9ea5b920c9798880977d9337f21347a14c315a81105a50657fd1b440ecb69aa308434362bfb,0xc1a11fed8f43c094e13dd0e6cac0e5ca14697c29b26351911cef0c46c8e3f6a5a62c92e134a79ea3f69febe567259b1d);
     (0x25ccc068f595af84329c3ae20dc8883e463b8c41f919862ca7cef2b5a5f992bd5b1cadd3b66a651fe5df483cc4948887,0xc2baf48420f88dfebe6af5ded12d43ab664136889cf2dba16852e4808e434d6e8db7d1e88348cd72c11bd7e0f7685beb);
     (0xca72cd7f95b6ecd709f8de61e66f68fa9b16f9e88335b05d7832a697615678a2edbcd183c25ea5ac5005cb10a5f56df2,0xe98d9872cdd62621f6da339c9055a9eb485fc46cd24dd957654379e435a70b6e6a754f6aed2bc7f618e8c6848368903c);
     (0x60be2ebf3934865d569b61f39a96b50915316712fdc7772fa0c29a49f62ea32c553d10407a5bd676a0e81b70dcbd0b3a,0x021edf54454adcb2e027e35d6c19da4ec01c178d6ea9225925cafed17474c90a9dec1180b02bcc76e852397aff8ba572);
     (0xb805977926e4110eacc23005677deb65f855fe2d976d3634e24bde6a86f1009b37ca316f3c9623b0bfe9aa08b659d6f8,0x4441e682d7a9dd51aabe1056f9cb6a7ddecdc33976521f0b43681a11437a179a87a74fc7faac64a4bb820a4a6dea8156);
     (0x09d54ea3cacf777f363cb79c7c0841c4e0e812c029a5981705c943d60f818a34921b268808bd66b66a7d88e0102aaa43,0x22f6048dab62ac2a61dc8cc585515251bca4eac7fd3d2430ed568b92780227f8d38602e5cb0e2c92a61efdfc6f6fbdbe);
     (0xad45e5dffa31c53e85a1f8187a955fce0e3036fce25d175b8c729c2e9bfda3cdea0465dc2c92d10b6044eed1b3dd26fa,0x14c419522e9a0b3be0b8ab808aba74a6c8c1950c6103891fbdd372fd76ef098ee6067145a1a95f3b734eb47560a8fd49);
     (0xcaa73ca9f50ca785e64b897a17fa5501ac59ab590a2ae6d843726e9f4a106b39e811c32e1c575915e4214a846d60dc7f,0xf34228a49b597e2210766b60b9d0c02e6b47ae921b455aa53521e4d044983edc65ab433e6e6da5d743bb1615b8caf835);
     (0x6e5c725ac8c3a3ea7a0c345c22aaf9769808ee06a9953a54ac980ecb0fccccf50183da1e255f1581ff14f689954d7824,0x54e509447a45daf17eee15d8b8f22494f79072e6ab0db712940d6d500948af2d629762c49df8e1f840aafbf0e3747e53);
     (0xcf9541dbbf17178f192d5d8ea66e33a011ef9b36134bf9c0c5b64675aef47259da6819d62c3863a221f2f16f634de322,0xaaac99672dbc6ae28dcbc93ec11370c22a489bba938d55f841d1f36c63e8502d9b87839ec7895b027ceb700ddfb20d63);
     (0xd3cc8fd6463cdf2a56a6ddd9fa3575c1652a4413fae61948ee8ef51693aa4bc4d2685c993580d16205aaf43a5fc04c83,0xddb52def3cd835dc594f69dba2d2e2453aa166d5c9d3c515ae69923dbc6b49be0961c0a5aeff082de9dfefce2fc86dd6);
     (0x820785e1146e69da877725b2186d59facaef38bc08cf6ee8595c4e9ac5163e80d5c42d39bafbc1088c68da48a39d47bd,0xb9be68a0841e1517dce208db4689abe3bc4419535e08cce8483acfc1b4cee1b988a302c19764685c754b69a8e1f26d46);
     (0x2fe9509a5fe5e66bf7a9bfc62086eee96ba656aa4fdfa63997082c782a146d70f907a5737e0ad7c1dbda9e48c2dcac27,0xb96698ac2c1c31df79e33bce855748e69e63218cf22e2879fc9fd672c0eb25b8c56b0bf0e1db32fa0f1ae94a5c90745d);
     (0x948642d3f17c238f406344015a6c49b38db016fbf5f0f4ebf6329e2f9b49f8644a20d68fe3c85bb643e28cb1581df714,0x7c094a7198b38bbecdf1d1c159553191ec7908d3ccb3d5c35cad4f4525c3e8054d6d917c2f0009c5daceca09a79c6547);
     (0x7e27a64690c40b4ffcfd68975934963c3cc799f0cd7031b7b365733203ba93cf9ef7b510bace7a8a3e344e72188fc6c6,0xa990ed2ec9098136de7ad25d13cf67a79ebe27ec62eb8246c3fe280ae0043c203df07bc36b15629ac4adb3e52a4bf71d);
     (0x4760f7fbaecacb97d270d2721682f9dd293075d3016addebb93a9bc403f5719e80e4c6d3f053ffaedd569a08552b9e1d,0x2cc127c4d7476f130b2e6db3630c59550d0fa29438b11688482f3b08617339f05ef747f4fd26d002f946791d7defecfd);
     (0x1d652cded1bf8c856ee61ecd85d0a7c15c3fb08412138c6cfb89e9c60c22824ca8331f7ead3ef325b0e92fa4410f6eaa,0xec4dd4cc7a68120599a00b36e48223dd81bdf7ba0e9b3fb5d0962ad627ad71d7ca09fbb1e86ab6910b41430f66fbd71b);
     (0x95e9f3ecf33f097a091325f564a5b05ca01403b243eab10f0d13721334ac20298030f87af3d6188a4c450c426cbdabf5,0x53356ab177b124b16de803017d4602c5eb82f16c13b869e018f2087561321415422dd63d1b1d462967d0978c80c0d996);
     (0x7ea58659e1f13b2a682b98865cb82f01d8f67360de10e960fb77d5bb795205c7d445f1275780841e436b2d99dc44a78e,0x6e75e31f4dbdeb3de28aab22a4dfaa9359ed9b0644a5a64536e4f21ba045e46cec1c266c72985d7c4684cde766d57c5a);
     (0x63e5f36679db686ec8648df955acd5294ee0a5530305db6d3c6bc952c524bdf78dbafd2b73551f5ac994b79dcc1f57e3,0x5d2d327cbd06a112d29ec6962dcd4776a18ee61f499bac358a008242e5caa9a632f6cb17ba266ed1e1fc8145d4b7324c);
     (0xc3fd7306d5dc459fe2ac8196a51377da83ba57c465b88722e133926e419bf1d2f968337424cc86a7df49fb9e9bed736b,0x61d8bc323ae83705c0bb6f911b748940aaf9ff433f12da987d311934b2493dfaaaf6d95c8422e7bf9db877a00f81605f);
     (0xf2e3f5e6a0b619b037427ed8f5583708d674f0d781b8750e10a0bc7507b6d168cd3adb5fb1d9e9ac98fa50d4b4c35903,0xf105232247a252698b6160f9c86c9e7d92f77a8a876ac06492c6eae19a8f73c3f73efb8fff0c90f692fee00760d28ff4);
     (0x7cc0b687c25c9083b5c27f23404a96d9f26552bd1ab4861db85664767e0bd1c172fe777ed40cb394ba355626b23f1cf9,0xc75d34bcba0aa3fe684e8e59a695cce9d01e44249fd009f0a2429188ce45a75aa05999e0ef86805c90b026e17e87cc28);
     (0xf05bd88e09171587a61772dc952f8b68dea1b206abdb0043b74fbc7f50a977b1c48f7b65c0f3aee9777d95f5ec8abe56,0x80ea5f6dbaa20d0e4f8f6f4b94d74dfb8cfa1878609497bed17d7a6616850225644a0f3fa86cbc37bbe50ade9f6e7b49);
     (0x9eb925108343eead001708e9d6ecabb37282fceabf82b4f976843d77c87a44f64d11410f360eb260f97308e5fc4ecb8f,0x2c3f70f83a2408b60cc323624312ed55e38b4b41af09d7c4747529ba647631a41fcf86e7f6e5ae59bf1ccda31b55eee7);
     (0x4a7fddd8bb98fe5044fb0f622d66c7ae6976d446ba3b190e14ae5c065177de5cc1bbe46d317663adc8776048987a6b73,0x1ee45a778142908be07d2e8469c8fe6c89d99db8e6bd15fc2455078e2f0134a33061b784d89aa7b7e1badcd647c180ba);
     (0x7f1d49a8b742c68a3a261e6229c282f83d3b949c0f8c2c184912bf2aca37559da81c983c517d3c715cc05dea30a0efc8,0xb31cb190c1d5303cf684dd72a5286a8c671886113d43753d823549c59d0632a7db7641b6ec582bc9ef8c2eb3deab3725);
     (0x38e4c6d1662b26614feecf4bdd5ff0154b790ebf415f29fa5c203e3ffd452967ada2f8df7f3ef0895f720c70d53d8a22,0x556bc59a76e1698c26894613c94a86257fb165fbafc14335db303baacc1b7975ae7831c383ad95da0fd113e724b645df);
     (0x5e8c2b4be554097468f7e8e143fd1c103584e6640b00684113eee5148e8bcf002474aaf00da74a2033326f2001aa3d5e,0x147062522b88fe61afa40b1e787084c9d2933d9fa5543fde1a02e5a87d2f31a175d0c3a7421602bb3818eb3bd1447543);
     (0x2342b5ae6fe52f306a0371b3f413d89214e7d714ee97210a9d0c4e071aa2122fb7e54c90617cead248e2452526e5e32c,0xf2cacde419040e922678a132b43f85a25fe840a224eef6048a2bf280544bdd11f8307278637d29561a6eeb9e95587226);
     (0xdfaef1e2e64d212345288f4b2013afda6a58ae5e7bdea21c377b2d0ccb6789c1f9df6b1600b6d46444749edb29634952,0x00a63bff3216f85a5329003b234a7903b872ef57dce1fe3bb9f66288feefe8583097f5a1655234e28dea4ac32ec035a6);
     (0xcd3c9a56beeff81cbe42d3fc373dc08ac70438fb7f943de9344f6f3cff640eaf497ad476928b3947aadd0367040364d3,0x87ab5143d8d5bf552ea06b9fa095f798bc97755951d0fdc9b8c85921fa0f45552ba18957aa7817ebb0e9e3008207b208);
     (0xda88535dfdd7a363695b3737111cb5fc3de6e2a879bbf201f198f7e61b5190e03b3f2215d9143699c723cd6b444e9a1c,0xe86b14cbf0809ce7521a740bb8dff51383992932db729fc6f7f0d5c36da371f9fa3ed81ab1cf9d77cf05e1b8dcd682c3);
     (0xb95ad2bb9d49017eae0dc1eff5b50e4cce0ee4c4931a0f16b1c46ec79ca0861a3b4d2879029e74722e73de3a51108795,0xfd41ebc34d1511bea667da701f117aaefbcaa04b9a90c29f390143b37182e57f0b8136784e00d15dee2921c4d95b6386);
     (0xa91961a9a48d662684ccce69945299a1cac6ffe1dcfd8204d7ed255ded936171945fdc6d81a148353db4394397c5486c,0x119e109e516f279b9b508c87c3ce70bc3bbecb72b6d7c6b64a456ef314cdd28393c7fde0287db60475434ac509b3ede1);
     (0x9f277b729bb6d9738cbcc9081db1f9de62de375f478583b4726974e0f6f22b878395030959ed09144cfa07f520485b5a,0xf6827c2602d7534863f7a5e1852d58459242a6bcce0ed8ef449827fa344b954a49b11b2c62f22f773c68e82a5c09d44e);
     (0x13dc5390f41c9f6992b001f91966baf137e5d5cd6fac256bbe1843c459be500b9ab002d590ea46353907beab2606e1c7,0x3f3b12a7f8c612eaa87b907174691772144e0f916ceafb68eb354a9f20617de8994ae07eed36510ad53d2f01802bdaf4);
     (0x70152fa16288e0026ca2289c4137257d49e50978db7fcecc07431870d7725532476c7c4ec4c4bd6d22f9afef774bb7d8,0x496763bc410cd9c8bc14420fd6477e343a9765d38acbf22b683169f34ec45b7b09585311278fdfee55720ffee9a18269);
     (0x1b8fc82168cb6011db3a415af61620b4e896dfba335ed1f3df8723cd7a050e5d0664f58d04417bf59a47131a117f9c09,0x575742fd4528451c5dcb8afd0576d2fe3afcef472f1e911b494ee96618e1611719e29d13fe01da332db6b56deed641df);
     (0x4ffb0e2899960f26e19a232dc90c7cca1efd0b0e27324aa792ffedc6bc4b18b1f0d8791e210077c05a40db0fb20d5b58,0x86c46e9a63b3613c5e0c9d2ea126701ef556d514304c816bda2a61bdb06397f1567974aefa038f994901f99fd597f339);
     (0x28d933cd78562d06453a5d6cb37028b84ebbb673537708ef8073434ccff6185e0fd0a66435b3ab0caecb4ccc85a9fa82,0xddb9ef139f95921bc9b0903f7ef8d566f1755a13972a37acd85c0e754249d5f73839e76057cdca03fb69bf0bf647fe14);
     (0x63080bed2498e8dd2cf8c399927a6ef618f449e2b145a6f7fa9d32582bfb86cf7c39eea69a2fbff619608646ff6c8a86,0xac5f12f0ceb3e8477c60a2e8908361d6cca97cbcc3ea3ab12e01e7749664635da719f1c6403ae60d63d64dc1ad1a8caa);
     (0x5ac3ff7ca573ff47daf3ef0e704045f409ab0ba93c082b039651439f2ad9e633ad6149647a5b0be6cad9587d357b78d8,0x4c2d48b0d05475c4a2eebbcbc11b856041c1472fe78842135e30c76a00afec0f2857b8217af136a5a24a0e42d4a365a2);
     (0x3dd5849f7466be0763e5e18f879579cb9ccbb722ff033f6259677a5f699b43741f754ff76e4ace9bf33c68b07f3341ce,0xd96a0d5b85bc5c9bceb296f20e94dbd9171b8163365b26c11032efa61113d0139a867ad79b7633ed9a4693804f4062e1);
     (0x23dcf56e4b63ec06dcbaea52ca18e9865e15421503bc80982eebb65fe1254413eed2cc9154f610fcf15e537630a5bea8,0x1c9548aab55cd80c4dbdb7fbe4da7e7b77054558a8b69379855300a19b2f86649e10283c1c20b7962a9963f2abb36b20);
     (0x182f7a578b94224c5e147e9f18b743cd8744088536a02b7491bf6e49fb378dedd5bac70022d01d6a4cecbc2ee6b6479b,0x1d0e45d6a176f12580cbac46fe21eccbda7ed8b7118f1ae20af6d65b3dab5d5bd0064204b50bcf28846d7a4e731cd681);
     (0x54b06cef2ad6b2fb3f81793042cda068e5a343e7edeb38a7c45b2d556ac59ac6cbd279dbdf63e5349509ae4b730b8e51,0xe87b26592172851f7e9616dc9181003435b440af707bb6acdfda25bd8e2012636eae44ae92314b8f55fedac680901fc9);
     (0xcb72e5743ea255bcbfbd8b2f1a24f7d3ac395585882ef331b51983c012c9fb30f007cdc5ba0bd22719c9258a9704ada5,0xc02dd8e9817dd3204f97f5df36a91b695043b53ac002512aaf1c93a4c0380b46525031edd94141bc1639f6878426a933);
     (0x32f161f33a60d3776ec0a9a4ef55c664ed03794eecbb0c274e69376a73b10ee08647899c19e2db7401b8928d6dbfc82d,0x115af9a7eecd4f08052aacfa6c47a17fcf9927d1269be3014c28a120e70fa7b190f6c7ad6354900b07049ca3d983186c);
     (0x490ff2c4ca48503502ec9d84e6c154844135f055590f8a9ca81b509ece32948da173a10594ac5f6d7e0724a2b2c9280e,0x5802ba4c88b4a7eec606ed7444d22ccf3a7e30134482dca6e262d9231c0305148959ed6f1619f27173093b0efca05486);
     (0x34ab02aecb0b91a6289b4d4316b5aea1f36345ddff4e06e063dfa33caee843b3c84b8349b402a04eead68629ab80426a,0x804901bc3a488739eeb2c2d69a893bb68c1504a3e16a80aa9366e7f0b0c5ac8d2dea144e7ed7869dcc30645c88cc1b10);
     (0xb22d3303ca8326abe0ae9373b47248d4962102e2547c7c3211ae7c54ecdfb148be0319a6c6a9b7e32394c57d3239a702,0xc126e11ec9cb86d828834975c3ee5e2a9bb16e1a0ef8d7029331767e698cb6516875fecdf5f92ec84c7a6c83c14446cb);
     (0xc8a9f63d35da555a202306538cd17e1b712cb47631b7b8f0f382837cd79dd5aaa001061cccaf3eecb0cc1f6704ddb6cb,0x5927ba646553c792a45248c7a035f3a9e8a01a33a7ad7968ee0a5a8bc2e3f06bddfdcbebbe9474e63631bfd81db0a57c);
     (0xf30b479e810a14ef8ccde5d67aafa27ec62dd5e19feeafa3aca99d64888ea35ad570e51ba83f8a75c9cf0684581e1455,0x0c7cb25b1f6d884bb397e3a9976fced2d970c37fd24f0396804058cb6ef9b0aa4ab4f9dbf27a8795579b5e15d0048812);
     (0xebef5f6743ddc5a52c4c33da1d7752fb185f98f3b1c5fecfb7a17e5d29e06a1ba33f5f114757c9361164f9819138abe0,0x5ff30cc9a42ba5140917d839dec7c23c51492653204f7c8565f41cbc2acf0ca739183e122f56fed945d2751eeca46a14);
     (0x9811e48f5acf31315d33c231a075b34b3aa1a8632d021a68d65637c8700bb5510e2d1d221eacc4eba0bb3e6aa0abea24,0x09b738a34b6e6cfb70bcdc4a96ff37d799071d0e048ceecd55a0bf692129526c97c772cdb04255679ea9818b1856ef62);
     (0x5d5a5e683b78724e3f6722691231e3e5f33a4061d9398b149848137b033e2c45ab456984934e134218c17b7736c55a9c,0x401c20f901d06ea861926c93fbe8bfd57a2f7bf0ace90806e87927c86757dd41096f2b9867355e2317d1ba3ab809f236);
     (0x459e1e7af50ff119287ad2b3a20cb8da54b560ae8677484fa0cdea5cca11d33e1cc7900017562a087a353dc8b296086b,0xba811d38c4186936bd6e9d56d11633ba86343efd043b412ca1d6bf965232a7f56c63f0b16232aa98e45bb63279d281c0);
     (0xc636380cb75caaf7faeba1a29982c7118a8aa234469776023b617f515c6d96189986626fa1118f9f2b38529943b4aa45,0x5d7fbda6d7332d91792a8b1dc69580e44e6e60a0ee911d222f9c55613bcf9e20fcdcd0d597b731767f8b7355cd31bbf7);
     (0x0235e060070573437abd893c2f547a41e1881ae371ab1a101c9666a8cca37d4edd6115f41aad574650e38369329bd1e8,0xaeded6a5ded099878a719f1e6a9e9de02166a870f3f9c2215211888baa20fbaa0ea44ce19bc01d0aab84dab09789a6c8);
     (0xd6e131bc9ad97d4432ec4ba9cb5d3e14926b1ba5df92a411449bfea15a7f9a8c92946afc34a102ff496678cad7687daf,0x0842306c13b68ffd547b6cc7a3d1b341db3a8f819130aaf451f567448cd64f0300d4f5566b80ddc1a5c9e5bd8307a1ff);
     (0xb5d6dc61d532f86e492b80e3aea2e3d10a4138448f3ec63f6b0744fc516929fa118a07a39e31f8da0bfbeff54a2d488c,0x40fa32b806e528a552d96669188bd3459032a8cc860db0db57ba3566e523c5fda03d5a3f7aeb1d84967b10598e41cc87);
     (0x2e8978c80e4339246bfdc7ade5de3219a015dd4b79bd05221c02580b22656065cb4aaaf02d12e0885848a0a00d25023e,0xe90de875e907b5cecc30d217d0c2bb529b67ce34cd3dbb35c3fe9426fb94b803daeb7de73da0a9aba12e5740c0555a6e);
     (0x2c0c6b7ee8f5d7bee86a91b16cbfcfcf45dc2768736a38329f16bf43cea28024f6bbd55a55d126b6a0a048db28fef208,0x4e68dfb6a696244f2d3f422287d0233cbf923bf5463200f6cf94038d4957513d5357e9d29ff8d0c8f177a70c20afa145);
     (0xdd071e8aed0b8dacc39902f8429c0ce016ffb0022859eb9c80b7d82203d20f6164d4d0de2e8198b1b49d05f35992994b,0xe36676fcf05b0d2ed4d08370ce5519d6941089c86f163d4c4c430b235e55156c388b189bf413cdd162bce06a66c74966);
     (0x8113f83ff742708609a99ad801322c262a4c6ed17bf5815137e683ab85865901465d48808fa68f5bcb773fe4fef54f2b,0x1c03676e00698b5a96534f548e3c038bc29ba45edb77e548adcc5b4be04a0420a89a338e8526f8e1270632a620bee3ae);
     (0xc027ad87e94ee2d2fe8f54c95efbe12103a18e186731770c57162c2c4b7bb45717917c3b2dd9beac72f574078948d49f,0x2cb1c1f53ba04adc335637b4f057bfc63d68a5558eea749d3cec015fae8168011de31d71292738ee00a7651ffaafd6cf);
     (0xcc4fe96a2acb0810ba33480a69c96fc384bc11403a230f5923158c64432774d159311af394340f540a5e7d4caae93649,0xb16582148fb6098aefab030321d074ee987999376b6f164ed86462a7d655a127706691566c6d45450c1fc6b7c4a08b84);
     (0x34d124fddc5796ed07e8c58cdd8c30fb68d31d0103d6c3c574682ed8679a7657324d1ceb80d554971211d75b33c9a360,0x04e48301e2a0c04bc403998efdcc61daf87f2814b9065e37c17d959fa11ad71a8516b64c658a8482ea21a04e8429e518);
     (0x78a08a635f967973394ff127f55cb293dab8ee429e45cba549c0e9e4d24a9f2c706fb3f668315604b595f2f3f659f6de,0xb73dedfe794084004164bb154e846d3309be45ff015c27b5c646785166698fdf46efc3996a4a5411d70721aa77feda78);
     (0xe2353388b75bc820676be9f271f0601f6134a43fb66dc5fe7c357c2de10df9068bf34430e56b29430855d78115e55565,0xcd7819c95840158c36c376c436d1595d68b7971a38a91fafca7fa50251b26a30fe70a503ba2f845feec534a0ea52784f);
     (0xd3f574ece985076eba22b30f894e538ce8f4f633b4e1b77ed2a5790e0839c0b2fc07428b81f6eb1df0328f341497ebd3,0x4520d717f1b8f7607c19d16aff4a4349ce21f4ed78b9371464e06d0f0faa61d8b139b3a54b6cbefae708af0b68e0851d);
     (0x421944889706aba360a64eedd18c884744a95cd445338b2b1d5cf13102e726fc3f17674ed415bd4a1c59116ae510e18e,0xabef2c040793b9444291c0e7a78de95e71c0be4e76b3d8b7c5498cd3e209c174f59bc5adca7d613e627dbea9ab9a7dce);
     (0xe57b832e741aaaa6e208efb217bb994724cc6973effda793c5986440d18ccbf1262e5ae3871f574673d143cc7f94d067,0xb0085e8bddb7bec6b3f1c2e74139f0a228f17a087eb3b019d293e88456ef7f2c8e0ce212c93169dcc7cdeb18870d3bd9);
     (0x9479d73300f3de0f7674235ce54c2b7e45ef6ab335d4cbb59dee511ab55cca899e6bf9b66d2334da51c4674f53bd12bc,0x62321f1ef2f329753566793ad63cacf094e8ee5c310ad9290c7f2ae9a553ea12af5bbe9aa816fdbdb91efc41b9e56d22);
     (0x9673e827bd21bfd4751ce2182f27c24555b02cd2d6b4f1c8d3f4a3fdf38ecaf7ba6653ce74d58075cd522edd37cb19be,0x7901bb9cc8c3eb72d3bd6a60df53df17697ea1a5a6157b08e5fa468505bcb1096135be98e9208fad4a6d28cd3c2c67f1);
     (0x9a52d0f52b7dfa0688396125f47409c198fc4a4610dead9b6f6ee09de65ab031331acdbaae357ad0405958d369eeb2d0,0x24d1e51ff2befd4225e7376d29a7e24afb2999760807014a8ec90af902f01eb4200a3cab958dc80edb33b746591f65eb);
     (0x34f2396e95eb005fc5514c5a3e3cac5bf0fd7732787e81ceca7a6105582d84b3dc0100bb4b1ff9fa75482cfc9b9da444,0x1ec1e0230483a1dba10fcf8c0da5da6c12b9653a96cb20c60aa377ce2825ee3d1b6055306061210abb8d3682d3083376);
     (0xf1011d7c7cb90cb85ec348e3f60cebda928f3a8ed5613c21f5cd2304406050c31d8b74fe704462ce6d6de694df3e09f3,0xa950f147af6afa3f7ee276c0f1dee45d3f6af7786007eb48761d849509c538230092311953c9c23c1b5a96b82f96cd63);
     (0x3115af39cb7514146bea42deb760a6217777efba84f6df3a9c23d02381f21a28062813d073bfab3915906804d1dc483c,0xdb84e84be5baccfa5663797bcb47bd19542e32ea58db07962166346df7c7e7e9938ba0ee0d326856c33d5d761aecc254);
     (0x317e85ba42517faacc16fa478ab5e0dd4c14ffceb39cd88c7d23be569182f2c1acd5ce34a948b71eda9974dec2beff1b,0xec240457eda8d3ac6d62e7875133a3579b9c00366d0d227bf124b0d81325ed9e67b41b0e51e881eab6fc8316b52aa223);
     (0x02bfabcdc9004503d43184d7852dd0c6eefc951294ea09a923298695c755101a3762eff7db7a66b45738ec74de0b1ebf,0x50e739994b28b89b7fb41b155bea032a0d42241a3ee15e906681a7cbd0469843aa21e9d11e7a5b2240f743a62a76f801);
     (0xde2f3fabd3bd62d1cf66416e395706421563448acd3dfbb5317561c2c5ec0c6a8cb0a9f5891858001a5eeb34c2cd0fb8,0x3796fd0919c462c955eba42fb9a871e59981bf6d38369598037db7fb6a342b223aee919b3efc341369c13a673abc52ee);
     (0x0641241302876601b9ce0dcd1c2e1b090ecb18a39d9d26eb87772ef6a4d0792cd1e2e139271c62df85a21ae0d86c793d,0xd55dc5ece30f2fecd837d2d7e40db3ab674bd6645d43f764d8357b57c3da1b3fe32ce86c19b2bd712fe98a226aa67490);
     (0xe531b38ba6ebe891a1d423fdee65345c15f7107bbc8f8e3af42e1b8529bc2bc53974e8dac12cdadf366bfe32f232e856,0x8466ebb097487394549210c9629516929b437524b1839294ea066adfb68ac697691fe41408db05078ec13161c012ae13);
     (0xb54302326ebdbb89efb6677abbc54bff1fdf85c53f5551eb9e20976c29d8b8a52f1d7ec339b35288f82b852604f4ac28,0xd5d116d3b2cba8d2ccbf2273e8cdb9172a466e9e910b7033dfe54f35fbabb6b417289c4f1ef4efb628f55c131c0c5de2);
     (0xbcc3c29c8e619fc20959de2c132aaf78e4bda2255e90cb7601536064020fe1efa2632cbe76d0b1b46ddee129e938d06c,0xc7078d43472e52adbe795671b0b62fbb85334da2fe7e4629b058598ebb7e8ec8a362a74fa76a586850e0db905115070b);
     (0x817b88480ca92da69c6377055838eae34a6a39a29c2d562073d6c622f62057e50dfb582a65d4ad5c749e182c5c038931,0xd825d22dde0963d9cb3eaec008630c76ef52fa6f3f07cccedb767d540a9b963a3058a9f08578ff3d9f498cc7c4e51667);
     (0xe7811b1c498818fdaa25e7cf914fd61fe9d76cca4edf2167db2de1042404f034c472da4e24c1934a35dec62ec8993be3,0x5845102807032a6adfdf0c152a152e1b123d6bcccebeb231dcebd6bac2e8d57239b54fb4dacb20fc82543c02ed8d9896);
     (0x074b588cbcfacb0eaf0ed16bdaa52d8aa1422477f9e4cc13a7045656413f535c7208de4015ce6685caed90fd657e195e,0xeaf1d77cc2ad2de8035c9f8727614a395cdd7498cd34823183bc914caa44a168bbdc5f1586ca34ab74e468badecf9f4c);
     (0x1208504fce6495c82c79d82d82414f40cd07a89cbdca8ec69af934ca0c7206019b3ccd78f5281d49dce624fc42da884d,0xcfed352934d5bbf1e8c3ecfe7875dab7af49df7d7920f9620717546c090b9be4f4f92b628587f56ca86ec6457549917e);
     (0x324fa5fd038f2ddfa79f65ea9e1c0ab7385837577cd10bb45b9a4c131e47e362a936d13984681577dc5f326e0e995a6c,0xf30967087755c5352e574d19b207e2fd3c8c55cd3c8e80dbad940f6ce9bfe5ee8046aa671ce97579a4062138f4e00c74);
     (0x0bde6dcf5fd91bbd740420794d2a033a18145fc30981cbfa803b3ae3135439e4651f6a6d029eaa00b8c8df6625ee0ced,0x02e062e8946b4524a292a917836ed602ce1fd248d7494897bd8fe17c3ef205c4df8f1fab2f1ddd849f0d6a2969a6b76e);
     (0x02982532acac105f3581ebdcc48df103d3f9f0b3ddee01ed0413eb994e5677a7ac93ec37550f7254b86487429599d289,0xa32335615eed90cfe7e30de07c9d2586a2b4774de7dffc18b6100dbb1f4f12f97ab87fcccd0721f416dd3395eb36a480);
     (0xb8a41261c99ff1150bb22af7ea2f142ef564e918b676720b3e8f6fcdeb7c5834376c6a7174bd9d9e4e13a58dd9bf1833,0xdfdc1b247fe099418a75ff2260e2c1da1d2617428dd8531335425f31dd7120985d6f49a19d3a03a950a0369d565a2fc2);
     (0xe02036d412420da21cf1597d7541e2b70ec310d92dc25d8af495d2450ecf6eb01e6adaadb171d014fa026ce04bfce07e,0xc7f8737e9c8014f662128dc81d31dbf6a544df8c5bf96edaeda9c2a2999ac0b436784d0c8c74f75497e952d8eed750dc);
     (0xba078c77cc440ce8633d219c77dd8967d37fdb2756fa880326bafc771f9d00f7964f938cb2de465871ad432fe494b22f,0x79cce227b5ded73f44687b8965cebf0f3a992a8729ea738d1611606ff23469a49ac1bdd65aa2fe24f6f72445b2234a9a);
     (0x0ba70ceda65955431f9806433272064b018e0bb3efb5e5e2c9f16a568e7d73e2573c128e0146efb06859d58e64843b17,0xd4be8dcb44f23b76a3aba83f8d9e500e00765b16e68cb1e50f7fe1211939601820eb08abb680b7de8c2aeee8c86f4203);
     (0xb06b4b6641c7c504f851649519822fb11ca651408fdb07d828804266958658ac54117fc684252d15fd053d7e29615f9d,0xbc5ff9d27b12b716d91a945487c3df50bb4b17717504e18556e838a1e4a019dda0f9739836a5e0b14faa8be3d4a8c465);
     (0xfa6a954134105eff9dd080de681e45eb60d9a947b04654ac83a1ab63aa38c9b10a89123b3a7e2e9237ef3413f9604335,0xec7efabf19d432d104e34629b8b5550fd3edb5d4841adf06a39539bdf7bdf5a60067fd636034a860199dc1888741cf58);
     (0xd0859c682c97f4e9fe9d5e0e86eb851b2a19a59865e24ab1aad071f6ad9dd59a8dbba0111e3757954db02c5f8be8ac79,0xf19711af512fbc51f874f6d05f14b02f2df61225d070ec9632e6f24d98416eaf83f8d99443a61a5b90ddf951fc22c28e);
     (0x1e6b434276bb310924175785762258212b375238a46c2ffe063fe2887ca6bfddb4c4bb830e79e68f1c945e214d549928,0xad8f1af46839c369014159084e21023181ebe299935f976701cc261e275faf3366c3b3186b2f6858d0d8965b687229f0);
     (0x3b42dce5bd807cad3e8bb90ac3fd933b20d46cd6a2d6bf003cd965faf75758a6ac1bfe3acc955355c3e79228a7a9e2f1,0x026c78fb6bdc1b22c187bc8ef6c0e920f5a6896c12076b73a67420f396cf93ebc14fd9394e3607ff0f6719b6627edbbd);
     (0xef9e3be1a8df8c8be1ba991def0f73be0a1068c4c139b36a5a697e3e145d371ae88f12726b8356a535e3703c01716f8e,0x377a14f425d84d0205141101fbc4298860b2dac4a2252a82b221b7027c5fb4e7af40876213ab08943d2d07714f7afac5);
     (0xa3521f7e530a8582af969a54ba63dba6160f4dc56ebfd2185fdac9b04d5fd0a702feac72c54f806d2d230f419f87775a,0x4b50756b51d936209c9f996b02f03f6a5cb990571a1d3d868810d235ff4f49a305e24b23c4e2d42e6e975af9e5cbb8cf);
     (0x4fe40f1b9f40a84421e6e622711c9e7f332f15f693b7f583d4046bb48967a25368b7a93408fb22c0e66c7d76e2d8fdd8,0x822ffc2efc90bbc871584f04d435fd3dadad035f98cbb7d54b4ee1f4cfb68abfcde5ccc8039b5227f3aaecf1e0aa4ab3);
     (0x611266b62cd1bb6c2ba2008396e0017132007c6c016f655ef3acb77eec1d1d2067fbbbe506a03d88916321ed2068276a,0x85e2fae382dea8a22e77dce9e03957df853d8dca750a73c435db4ad70b577f529a3a6ce0e436a141bd5d14c50cff465d);
     (0x914d3929b0a88915ba77afd52a524767f99b6754cdc7a329103f55228fd2cd957d73e4bffeffbcf62c188a4cbe2ce2e5,0x6128671fec3e49e529e683166cbef967d4f01d61e38f489ba54dc3550b259b0493ac9790e046ed93c13c9a9663e7ae97);
     (0xb1211fac95fe6ff8ec7ebae9266760d4a244df3205de53109f5acd8975e7d65e49d4493da26dc6f7515a7df0a7d5dc2e,0xb5b0bd07c2af7aa16ca6086e0b5c1e5e7b545d4cce5d362acd59bfd473949a4ec2c289b4de67a417a9d24dacbb0be80b);
     (0x5f57da010d707031fb9c580293f2b7def01f3fc149dfa4f7528bc619c8678b010c9bd61be33a7b408424399e4d9da881,0xfd639407432508c3d08b208967daead07cdde858880291d95d43963b03f5c8ff5ebbc1304152e99d3abf6dde8d320dee);
     (0x2dabf259cf716c8539de4669315502193b2ba14f1921063c7479c4ed8094a464ca068d790464b2ef1699f74fac66912c,0xfeed977ae0a7d948f8b114ed33565dbf2f30342b4d3dc39a9b82260cd9564c6e8a92d743e625b9a26b98c1d402daf2a0);
     (0x5d7cc7781f177401aa013aa5b3a5df68a6d0217b146060d090edeb197307723f2987cb2d06b11b9d5e1daf98de65cc19,0x153e9b13d083ba08ddf9e0b8e92f3d4371bf4b77e8b2f94526374d2f00344dd5343d2b17dea616e61eee292095f483f3);
     (0x80846b98403f6d57cde4014f49035ce5c0d8fe5e8ea3f8b046ea73a5d6691a86c7e123000daf6d695a0333937b59fa6e,0x1293ba7babe20ad787d35a6228430b972e95dbc55fbb4c448bf9091cb37c1f6d240d51d6d0e83dbb680fe296cc4af1ef);
     (0x8d1977134850cbcbdc16972a9ac2c4e685b5a3d557ddb998034e477ad0c67c921ff99342f2b9448b85e7f00efe958d21,0xb843a89202ff840352be56222620b46de8bd0964c515c294d5be6f0f593e2f29f9db725e87aae4a4eb44d8d90cd763e6);
     (0xd2c517de5574928a4ee78123d38b55d76f59ba6b2ec2910e5dd73f1c94746860fb5de3c1d16d51445ba19a71a780e4e4,0x619c508e99abce61a7368102aa28ec272adc74caa94ea5d40bbff7b44751285ce19635f9acf9529bd893618460727b56);
     (0x9e504cd9afe91b5c72686c53e653e08f8c15730f95d17a9729602f54484a7e4f45dec997df69576e44ea358709e93e67,0x7443d0cee2ddfe790e23e6d1cf5644fad517c0071bdceb82d12452f7be196b386eb9d8d3e1ba6557da3fb2801da8d8db);
     (0x5f059eec8ec7d1ddaac2270261c68a9d93e5480479b2ed3c000347632245b1248a9a4f2bdc54a531606e429b5b0596b5,0x11efdf2cb69495a7bd5ed2c3a227cfc0cc4bd5941089e4c3708529a7c238f0c352457bcf538b0c2ac6027f1f22a2b181);
     (0xaf174620bfde740c35424b3fa7acab8c8a8793e3d478fde40ae3eb8cc8fb416238ee1296885fb119e2128e5f616175e7,0xd4654d1066b81829ff0dd7fe76e842aea3a8bdf0cb100e6030d87956394824632e5363e452c7fbd838ca6a3ce3ccf314);
     (0x9242d69a059b6a65437d2dcf8241deac689e3e1e589ef579104fdc54d8e8f255688a4cfd89d9ac37302f6d6b771bb634,0xf2e64c46913a73ef1373b27f1f598ff87a45e315da458c3fb21848141e19bfae143aef3de513857bccbc5eeb01cb0983);
     (0x02ce1b5f6c71b7cb1cb2772f43400a452da806f3e8c199b4bbd4cc5a1fa00c5de15a201712f9fdd374f9cf06771e2c99,0x32ba13bba26ac4d7371684bb8a7e36c399bd63a41427aef753a44fbcbfe136e27483fac3b1271d4e839e301a55cb2a23);
     (0x920a1b04232b61346e0174fa9d613af17bdb2114f7ab8e9899d9aa9af16ccf605dc71b60e5ceccfb0ee1a7ee1c8fd5fa,0x0dac4a87d4afd670bcaa45105e0b19b2c72f985329aac4565f99972a1b67f05b85388d44b5dfa2a6837a93f519eb4f12);
     (0x820da6696ed3a6846d20178e2efb7484e81ca7320605c782a2bc4923a7386e40c7c864661ce040f21ddfef1427c81d7f,0xae4e4294a1a444cb173b77f03d1aea76eceeeec6fd130dc948e40e1c8671da3de36eadc5db0bacbd2b0750ef1742e642);
     (0x99dfdfa1c9c6873397282caadb4be6a6388a992d12a826f84181bb59ad4475d42b524e591495bd1d0fd35d58383814f8,0x747798c01b37b5af2e3e785a7c78c5f063a007e30f9c5e8ba32700030cc404e36fd2a1c1735adc725d8bdb0ffb773f34);
     (0x7b3df75c9c992962ccd7849c24aea05edde131ec7ddb2fd152e04c12fabd9df93ecb7881d4cefad7ce3416babaf7bc18,0xd80d8f47610f0fc3eec99f02b0f9b5a7dbabd8f389dc1571f99a05c8845b4d619e10df5543ba41b15e14cf9ee21cd5d9);
     (0xb60a208f85e6862a0085b3c0a01d158ea75e8b1a4d25f349739beb470f7266c1053a1af045238139a676cac76a900139,0xb9b53207b500a132f3c691917f23362c54fc6d4502a2518c13b0662e16081ac72ae259a1c514fa2be89cee56c1ae4ef5);
     (0x69dabbdf1270f80cc740d12d35960ccb1856cf56f54c5549f9ee647616a6943544e40a6dc5fbd52e6e252683796a23a1,0xeead184e899d8b92654d5614d3caebea74c53b6a366d6d2c53c12fd80d4ddcf4fc3b00d084e8e1509e110464447bf2a5);
     (0xa204e8bdbf3eb4cd65f3d0e2e12c5a5bea776a444db76497449883322a92ef768e476a31bcb4e906541b3553190ed465,0x53ed8497ddd8cac0e3dbbaf1f7db33ea5778aa1eef46f14fcda66650a1dd7f0b242625c55ee72f18daa2338bded3a232);
     (0x2a9ad7d5e7206b1b6d38856de66068010619ac205e1f1776790301d525fa711dbff22bc95103ad89fbf4c7ac93b34db9,0x1ed25528852788e8c22f3a5f2b5853e5ef3cd5e72313b82806b47e6c3d6704575814054a0c1046b501e1536c9f77d0ac);
     (0x6ef26c7ef9e7e1b74b64d5a3e84a19ccc6d83ede3d94940604630dea19f75bec4cfb3b69b1300d0604dff57da1cd799d,0xa2e1a0ea54265ed0164a008b10e49faf115638b48041a7e88d983dad5104fa1c8f01a326c0a1faf3a347fdf00f79b2b7);
     (0x97b9830bfe262c1c427f6757700f23b430eebad0499fc7446cfa12a00009a6d8f647c7ba2adc3916c6852d8d9fa4744c,0x7d43ccab3fa45a37546bf3c168dbde8193319a207b964dcf6a6f53d52c8aae748ad098064f5effd5709ef91bd5ac1e97);
     (0xd9264c8a5eddd428a16d016ed048f035730a070125a48e797c34741289f70dc7c7a5b13926969690d34f673a0979bbea,0xee7e292574f8e68aa980d1ef507c9bd7ce929aee44ca7d0ae12b46ee93ee069c671d40439909571fe10bc5baeb63fdc8);
     (0x99ced8e196527ab4e830aba4ca74a04135a3f952be0a5ddb26851403a07223b0fd54e2e59c1d959ce0df91eb1be427c9,0x9b7b580a9160fb03547ced7b163ec1e01ded87f3d4d796311f03ddff0024650d4959f3bd34875ae80231289d0530548c);
     (0x0bd7bf3a268e759e972980b00a214c1040f12caba43b86d7fe71eea1529121dac30c41cec6b282538e35170b3f5d4ab5,0x392fdd32300ae60f9519b5a1db71091457c23f3e452327d3541d8bc7092086aefb8d08f65f5955811f6003ae78b9fbb8);
     (0x0bf237991934bd9f7ce1758b69189ed1ec3cfc7ef34f69dfc9ba2b118072991758a88cc40dc33063b7b83ae6570c301d,0x94738c6b011f056f4f0c07b7820958121837924980e129ae72152e13a352f9c03979200a72ea4b6ba73361a16b5d4e80);
     (0x80bc5429045d6f370e68f18d817c4e7bf9fd7d650db908bf9e8f33ec315cce344ae84d127219806903d980d0119edb73,0x4ae97396e7a61575cf5cadb16571ebecb694282aad5f7612069ca2550ffb198827019a3ebd3d695ab4b512e8b8fa78c1);
     (0xaf16bf5e18c0022266887cdd17c713e93391b08c857fdaa46d8910c8f14057651b5c9a872d88d3a8e2b7704afbccf05d,0x63b753235da53efe5875f1dcf92cbc48c583e43ae3e0b6051d2150013f378acafe3f81f474c9d89c30defcdcc7b81225);
     (0xdb8393a355f7b210f5eb514a89736312de17f4ad9aa6f4f492096659ad8532ee90862cf4e62aa54bc5e50ccb223a33f4,0x34cdf649fd1175edc9e5c027cbb14f3b1acc4a848b6a841afa9f8712798373cd92b7baf5a0656291d6e64651565c50e2);
     (0x01fb88c713fdb9ed237411241e7f4904ad4375dd071b0feef6d59aacae5c6bb4e922a4358976b98e6610219eb094a0b0,0x0e1f42ac4034b4d121865eac35d58123064687809933fa0fb568b9c96ed7677ab553c06cc46a36fb01939ec64d97003e);
     (0x8b660b937d7d04ff2fc3b2e3232de49376835f16bd6b79ce7daebb470855f82d701b9c65bea0404e9871331808447d6e,0x46f748d7d337bd0d08a972f60a828fa18a4e1c4b0dca2485ce681fbfacbbe924e94720c1f0fbc866c74155da15582cb6);
     (0x6db6b6a03f97de9fd180d896636e6903fc02a51419d58342e30dd2033da655155b3595501db1f8d03db3436d592b6231,0x3838ef0c073c478e30b163996343dee98bf2d89da1601f55cc39d6ec037e43bc32c71b9722ded109fa18a24f3b0b5973);
     (0x6fe561aa9a0464a7f8d782e9b0b85d1c270084d6fb52cf1ee370f5521cd324328f087a8afc444728933e766437bda949,0x2a91fc1880c116a62fdcf47ce89ddc678e68c37f2fde36f66230d589bdcaa290fc6cbd02bc89553b8dafa06c214cd48d);
     (0xe4234687c4a4f45bed5097f0489d47914735314b888c494cb6de732b759628d6eb0fad9fcde27d8f407e3ddfda72c8ca,0x6d643af45c3d4d687e923b7fdf2888895d5c990c63a27fa2ac93ea0f78b7bf0b2900a1b69710613385b8f8a47866d9b1);
     (0xbf2e1c21d61c56df2b0c539f3e7abf73902fd1a544fe475ffd346d9d1977d4815d15d5292dc3ce0a64f6d01aad244bcc,0xd4e4340d6a6def37cb4f9bfe93695addfd2112c7f837a4adc5f6c8204ff61b667fdf83302a8249b1d466ec855227c136);
     (0x690e0a0feb15aa433784983812ef6939dc0c93b895d7318b7cfe89664041c62f2a43f8d59072f4e018d4db9edd153876,0x5a09cd9c42c99c509b191e17057c4dc072ad6c3f5db5959d35343044a28272ae10dfd9cd75e445b2cca8bde70d88d07b);
     (0xfb176554ed5ac75251df4af575e3524eec0c4cbf4b9c8ff954b74e85d3a06d4501f8eeabb8aefe9a8e46f5c56dce7b51,0xbdd9c53be19fef4c6ddd9a9742c04eb0d7779b926a146f7f5a1df3f2fa3e06e315a12a2ca62494c10350c82afa706503);
     (0xf80298620d331ca2fe96ceb0bcda50ed77d34412322308e22ef406f7481e84f2c49664aeaf68b3e112dce2ed6a86a9b3,0x25a5d326ff6a8ee56fedbaf3ad02c200214d7839f973977950638889c9b8d7a7966501e43f0b2e6c0bd070b563dc1aa7);
     (0x5298a61d6bab29aaf2fc0fcf813bb40e8b2ba6251b6205b21ed961e526ed48370afd0148ce6c1d5a31faf2b50e3a33a8,0xd7eb5b2d96964a943dbecd20da03594a286695cda1bbc43ddf35e13d2f90132fb4bcc2380a529b91ead1d4395d8d1df8);
     (0xedb2e1e56a01ce63307e7b5fd4bcc9cdcd61688a89aa30a4c047e38a5e846c02f4c5078a747d319e9a24ca299a5f5833,0x6a5fd7e942bb62839561f63ab29f090a21d3c6a230bca5e863c0b353263e8eac735ea285cdbaa784b722f7c38f92063f);
     (0xa30a6e8dae1ce0c0ac662423cf2f1a5d70090ba886c43a39d4aaf68e8e57ceda44133745ac0642489e258730d63f86e1,0xe9ae7272566163085b94b0f523295b80f1dc7bfe3898bb8fbbc5c4cbf1ee4311ff03b755751e9d77eafc40bf40d841b9);
     (0xea6ab3c62adda92448fd126494b09e06c97dda66960ae5bf1d15cd5457ea726871f721aacde235c5838a127ffdd4ad64,0xff2f7eb72e00328b6156870768f2d5203edcb99b9c10ba0cd840280e0a2cf9267574f52062246b14eebe17cdefdba52b);
     (0xeeeec0ea4701a019798eedc179aa13b8a39c5b7686bcd73d9cb98da5da43c693254be5c314b6e9422ae460dd64fdcecd,0x49d85277c4b2c00c9017abf1b688f2e4a420c2a512efffac4991c9bac83e9c84df860855d2e983041e35671c7a13262d);
     (0x3c6fc12496962248139d6aaae9723023e7ae9af8a40ef0fb526317bdaf7f3a9fa52539b9e12523578e9a7fbbee85d0d7,0xa1d22a8ec1334eb4070f0a04c74d0f1d593105a4883154685c4f301a0307b1e10befda9e52e718810b7cc8d2a7ef60a3);
     (0x6b0416be9d04ad392902e38668a68e46a8644036b5a82b4ad87136019dac7c016d5e81798002da97a1a543c91a8253bc,0xa6144843b4b7ee957d60205e665204b982be72a1c7084555617bc1ada48b8e53304ff20b599fa64b7dfcf4e393d9423c);
     (0x37fe32f0bca83327507bf5887d352615c37d16ad1ef61d80b186ab3b1d82520a2d0022415f1c220fb893345d6e8267e0,0x51d5b00f6f4e2ad8ed952becd9ad5070502e10ddaf526ab52b7e6711d489fc8a93fd4ac68da0b984b58bdf9afb7c2bdb);
     (0xa52bb548f600fec7a22342196c1ddd44e5c20db15c5ca7306abf1b44a061687500d62bde1777e557d9155bf54cee071e,0xcceaf7489b24577ea04b8973043c0cc0f0a5a2bffcc3085cec2e29c79263ce38388e59f9fe4adf3146226f7fdf7714df);
     (0xa297d4f82b9d3fd9e88be44c4978c9f976fc54ab599f5ea19f3b5ad066d8e646c3093e9312abfa9dfd76c3b064367a43,0xa260ce2c24a024045bfb15c93183558414c0f1c3333f7c89a7a93b6ce386d5979030e33bdf7cd55a40c56e75f032bd07);
     (0x7ca493c7fc5d27ef8232ac46568e6a02952172aa61c3f27146762ee9c4fd4e7cfd475f651b7da65ef3270e75398569e2,0xf105aa1ff6fd60aa4b047f753cb5d7dfc85bf66e1428fe165a3b046c90792a9fb254b2ed981e17bbed3026cfbed67c7b);
     (0x51d6553eb70297722cc21d53cd43d769512996174b7d3624b4df35d23cb960a7f749ab32adecee487aa8aad55d9faf19,0x244a95946889ad79f9e0eb5bf9edbd42a88138548f545d23882192641b77975ef81acd1bd14be92d5b7d211fe395da27);
     (0xf4d8974a46dc024e415a880672832dd8e55cbd4bfe97b29eaface12e459a6ae719dc19e6ac21c49f3bb9bef0f2e7c858,0xefefbb0e6f8ff136439a1679c79c709f6a7161095073544556ea638728a9740d374d0505038d6f97eb36dda16fefb9c3);
     (0xc63b1bd29d75728ba252e462607f97bc09bda904cd895d3fccdf276b1f86e75f6e6c8908bfcaa1f1bd17d5163955a61f,0x15dddbd7fa89a7e1fef58255efbc003b9c7b3b82abc204efed656c7def682dd0e34c597b32806739302f8a291ccce31d);
     (0x4813e39de29d42529859bb5be30214dc96ae5dc88b3c5395d5dd38b67ad7f8c9f1c97275e03f2e48813210ac418c22a3,0xa37e3ac4f80cb208b2b0933795bfa3a5c1e801934191440aa1aa0de762b521366f863413cd08660646510e44d31ab41f);
     (0x5385f014349398a560022e83082f63d62aea138763f658747d3e32a1be1b9e39c9db6524f954f5eca661fddd546d953d,0x9373d9f05a05d1d4c85e3f778cb13a14a4740b0ce5c4c8219d74bc729a2edccac00c890c53659243ee8f7710d0a932e1);
     (0x4a0e2eab21c17ed442bb3013da413e7108844e35ea016b533c0289824876985b71f8d49ca6a5f19130c40ae543959ac5,0xbfb51465e37dbc1f51504b135d85c098eeba7764baadb1dec81e16cdd5dcdc4228f0f3a949747beae62af10037de6593);
     (0x6ebbdd67de0125592590b0c7534ceff158acfedddb52adcd81da7857cea5169d154458d1dc3410b4660762b5e8779525,0xad1ead81a8b9ca8eaf141c53fc7f430cc2a9514f0a42e5d4fc904ba85863417ac4253784a143e77d09ed09e6df35e45d);
     (0xdef4b48217f419bc144682efe76b95d00faa905d49694bd26ed19cd9a7ee3f1270dc8470e7bbea79ebbfb42c37a29285,0xd02c0f05cd03bda1ec9f18045af13992448b62c5feb536219b2bfc0f7eff5bde6dd6828110bd7b11908224641b39bf2c);
     (0x63419acf2212e86d46492d37dfc59c9e4ae830fc888e7ea0690b2fd10ef6beec42dcf08ce23d37a626ff1e6f69d57109,0x4d0326d4092a242f2b065defd0d0f13173b7da7df5a53bf4eb530e5d5f001801887386408f1fe65fefd549049e6735c4);
     (0x088d92d0969256ee88cfb3bbe2bfa17bbf54e6b01cfa1b8c8ed6acdb9c0e2e0ea0a58d540d0a58c626f466f68c3e9737,0x1848d18bdd886112aa9ceb7fcc3f6e642f233fedbfe2cd838bbec9022dceb520597330c4faa7ab52cc594178d9c38f19);
     (0x092310fdd81a09cfdef73566ae8d1d606412ee24b8c7d41ebe7dea49825b5d3d08e6c263cd6ee38813a2aa952339ae40,0x57f71728b2c8f2a24b8b5297a0312b03c67fb84004e7f047151962d7ef6619ef3fa50cb158479a8a9d2f75c5485482d5);
     (0x9560392526409c44aa7c789d4bcb200b547c7cde573acc2bafed515897e92147d6f4ce33c0be41b574e89784b8008c1b,0x469d77ab401a14edfc813bcbd1b705d79cdc8eceb828802509b32aface7ee5af0e56f199c4581fbb957e37e1a6c60d5b);
     (0x071b641d98e4a35780a47964f81084971d1e8c324e3e8ac994660aaa08d9b8c310f53885dba6326ff23435b1b251c03a,0x20bad6a2466240eb30859aad61a006111a6f3341b17f638c7724b68a99b1526210250adb995b752800660e2c52df11c9);
     (0xade7d9139d2a86d5c41bf396b0291035cc3ab806c329c0b0131745ba09bbcb6a0660d1dfeffc1e9966d1ecffa9f6101e,0x8acd0d0b9b86dbea0ad91bf62d7081d0817cd559755a893d9d987ff134845f45799f63d4e34a6819300268ca9bbfa55d);
     (0x865e524cb4cdcb6a2e2c900bdfef04ec61ed2177c92fb530f552c871c934b909732274ead32039453b9cc7c756d9ff66,0xa3f6a50ce1e7f3d6f984dc1c30cbbc2d9c0664a8d11bcc2350b214ad7350c7574db5da39f391e650fff8067aceb8a242);
     (0x6e72df7a7c7a9122eb519bb0a299039bd9de2d23ffce433aa4960a551ea9da3bd84f03fb5ce8a2fba4f83a2b900b3dc8,0x71379f5154bf4db633d1a098897462be5d90503d0a07664e03536d57d25ca0956dbc2b2984515de033c4b51cd3c16232);
     (0x291e642d895f0805233558d22e0b5b504ce238e1d7b793686ce74b7dab43730f11d02c65bfb06ccd679b11148d02cb54,0x7d4ca2d57df2316e7d516c218658893667dc7bef6f7deb1a16b2fad56608344fec5c8df666a9d308a31643163720dcc1);
     (0xd6aea27e3b5e0ea14a9655335716b98b0a8ac720923f0433d15e9eaac348162e367a84129a13d6eefee9930f59517864,0x420674610929ab00e13f1e873b802c8119cc68953d590b6bf08fed1893e5510d2703b8cb58400fed9c12570ffa6cac80);
     (0xdee85f7f450dbc23911c64470b6d2a63bc89907d57761577a30776d3a54e67d77f4a0be5b4100ebdf2d08ff16b2e6419,0x3e608402aba052ed2668f69debb54085195e64b2435742b41c0f1519da679d1c8a64a737c919be0a5fe0a14073022603);
     (0xca7367a155495b1690b2413cc8a57f418a7eb7b542c5d61e32454beb2b599bd842a8e19ff4acad3af2fd4675550ab5df,0xf61e3c4515782cafb1f2eb513268a247457cdfa3e217ad503e2347e52d54160a6ffb37c8d0602c76f4289d7fc26caea8);
     (0x0d9107d3114cb332636b8199a6ec147d11b8eb7bfb6c572b3736115a710ba3932c38214e293442047667e9514371eaff,0x291441f5de1a9f4c486d702f285ea382bcaf6fed2ec388a6f8d33af067a370d20d511059247c23acea26df73d987887b);
     (0x71c5777407d3e73559799405fc4c602d564470c9ef0809775c54d4d87acc52609af248607dd9f7b6d6bb5d6b3df9930f,0xc09903c1c40595a14812f012aa4407d1b651480bb11d72b1f1067cff8aab499766af614dbe3ae555cc5d3e26954634e0);
     (0x6b52978de3256f591d80bb8b0c2da22ad5d266e33578924eca5cbdbb211a2ed8aa0794d6f4c8327367ab5b430a984072,0x5f065cc0c86cbb4d5c50dc010a5d0aac40cd1054f8e68436ac299d03e7896b3dd3414f5d1aab1237b262b597c97cf0d2);
     (0x4ec05f5a07a7d81222c15cb3f1c5df050692dc9aa3696d1b075484c72d927ebc3ec839290733f6ff5585a040d800343e,0x2434421df8f6fbff12e201a3ac65d9f7dbf99ba8786d086d48205f6355bc3f5dd922d32b070bb7aca03f191292c3e302);
     (0x3bc12feff70d7511843ead9758a56444d7331fda645dd13b2ec2e06d68d3ec1de91cb7cbe07418bb5df6601791c7cf39,0x8f02eef494d9aeb12785e3ef96e5f3113daebc863cc200e03e55dc502dd5dfb2413e34274a744919ddc1a287ffb01114);
     (0x220fc5aaaff3d9765413597b9757c91696c78c1464c8fbac7a59be354bd9c8fd6163a540759486e2fd08046189cf3dd7,0xe4676ca145080a8e56c73cf9141e6788325ae4397cf890f12478e85d5dcc63882b7c760d1c6bf2e5eac812c02308f318);
     (0xb5e5872a41178a487281f98e5e33d769066d5c27564deb0e7f6261f2d6aab2671152e7c4f2a2bed510bcde4769ac4f2f,0xdb10e23d5e3de892b6eae5abfbe124e1e9b9709e06a643f93d44e5fe1aff06a6ba121c70f349954564a6a3d3279feaf2);
     (0x4154a0b1a4a055c311f7ad4e92f49e3c13d2869b7856a910eaa2cfa84efa8888bf345a05fb62840bcf90290052ca93a5,0x3689932d66a135085e6a85908efa3408b8c9143e812769ef274dea566d4bc2fb201062bdf80302c73873d1ca690cf739);
     (0x0c63c6a82278348cf4db251abca5e905d1a3ff041d50849611703c26a4ef57f0565bade39ced0618c15bdc42afe7c06e,0x5823367da05fa96561d88fa7d34479e014a52bd8f9de8036729b73d53be49303d3eab06c55a96e75f12a83fbd554135e);
     (0x5b59aceb97307b0af2e8de398cab0f68a6afa8e23b5eac283dda5e5ce9818b1be0c1b702c4d1097e7f83edd870c0efc1,0x376f52212dff521e09bd5626563ac4d72a8f6125f601ea495ba4b1b196cfc2f95b65dd8a2d6868ef90826d054d24d039);
     (0x625d923cf336c8fceab88ae050f7c09680c5c4ddf8d10d5277e757987b40f420ba4e90cb9ab4cb37f190a4335c0dfa10,0x358190d26e06d06296938262bacfa6c7f4797f2923e1692ed6b472d897def689c20117c789030498ca0bf116883c9907);
     (0xd379f40f0dd59bf3975e296c03c82fff959a88014d45007b30c1bb368e123eb3618bfec4eebce8cf380d1db3bdd8228a,0xedfea010d9113c3947643e37b92903100f101df42eb372cc52d8a433d7cd36d9ffa618053f18b6f704fb784835c257b6);
     (0x5263ec8d7adfab222d874524a3b329e5cf144c4d34bcb0b2402ba2eff6de311ad83682b99b251f10a95348c52c5d5ff5,0x7652ec74fdb14c73fe92e7cd55c2ffe51329a30e0b3a45c92bef96176a166a336d4d10a6bfab13bff067b442ba66ff6f);
     (0x365247d8128edd6158f71dd61941be7b3c166dd3d1f1821a09f65662010ffafef54fe9f83a00dfa599308737b3927e4e,0x8c3022edd06c91766e9977f67a583d15bb62c0b3cc3ad5673ce123643e883fdc6f89b9c8404c3ddaab01f2e0bdfc15c4);
     (0xf1ebff49f2b41b93ab380e5de6618585e4cc74dd32c29b94baab9cbf8f9d9c4d85db6b6e19842dfba06926112b298a99,0xbf40d7ff9d511fdb334559de96f2cad089685e5e5652db6faa24410616cfe1cfa847867c4df3e2815c78fc94d7fd0ace);
     (0xbe4442691db672e1020f55515423d82570e5f7a1a8545665f0309961165d412778553e9f30c372194359244ad0476341,0xa0f7992348cd8cf6ac54eae56d036524cdc8761baf528913ffd56f6a1b65a1efa139e4d0a4b846c01c18d7bfac803fbb);
     (0xa4a8ea2bde5cb1dbee71626727135d8cc6085892e1160db037327b27a35f6bd8c3bb3c22396d16707f4d2da47ed2baf6,0xfa65811dd110dfdaae975620062e0e9cc0d70819e2c5a1acde6ecfcf156c17dd95e48de27e9438bff454aed357d484dd);
     (0x400d2daa99b86b95b57444f5d6946bf05264536fed1e4b0908c1fa3cbc9651084fd1c7205b404bbf2361e851146a5c41,0xb3798f72c2c705c178eddf2175253ada903787815a0befe7ae5107a3347a4c4bffd52401a6c795f0efd1005b8118aa72);
     (0x8c6252dac7541213def364ade127eaf2e9dd72a085335bc101d0019d3f3174b95964593e6e31a9ceb4b6ce62db5c5b69,0xd743e14ef87d4b4a463017dd821e9d1d3abcff0f2999c44cd9d30ae5b3e9d916195ca3f1724f5dd5abab0f695c95351c);
     (0x8c6a23262d670501ec19d00e27334aa53839bdae53e4bbc14714d50b065418fe89a519d267f1f4c6691c748c15286aac,0xc6217e1bfc8ab520e119120b25b063434f07793e19f2c50af462c4c464bb552f7d6f567a4d54500d080b762ea2750914);
     (0xd5de665910410752ba5f7166af424da824c9ea2f50112cec4cbb82a20a5e5a8919ab78f1a1eba25c5befe8bfabd26a00,0x8700f82f53c2d678f81a1c74df8d8c0288d12c77597ebbe405f11c83b7a14f1459083e82c4d80d2f315d430b2e58eb36);
     (0xdfc58a57a2e86e40128679da55aaa6eaaa04d90b794342d21583de4b1e9ba700e7e4f65a20d15ae8d403b596a7fd3a54,0x1a42010b1111ab28910c8137842b41061a974fef506716de36cc6ca6ea504bb3ea93e44a3351b0857c4a3c33516bf6ad);
     (0xce4a582d2d785d2301a7405b1b8630c397d188301ed63bc305595d20d7c2394a51cdaf4af746d3a312ca32de8409c657,0x6a6e722b9f9538d7359bc9f2061d41291f6e4418224052a3b6ba7dc65897e6e49b4eda88b38bf7ed7abc0dbe786c742c);
     (0xf348333553b776597fed721e0e4e28cf0fcfd43196c79c1356898bed0adf6e31d3fbdcfddba3da03714ee9a7a4a7c609,0x647c9f3a0df4217e0d3bfd8e823ca7ca7613d7f60e667a95e2281180277d9c379584500962272a9ad5b63cf0603646fb);
     (0xe3cf98c032f5bb108c3d739484900ba39fc734c89060c407d33b920ca289fd645152af563f5e51eaa5a8fa629437b6c8,0xfeab79a514e9db029b752db81f1124cbb103ced696748405f4332a49f35594d7fd81fc83e05364cf22c847d6f72fc46b);
     (0xed1bce886a246567284217965138da6cfea52fdec6472a7728a1c2573c063c01cfd11ad44d3eb0d1d497a9ccd504f2cd,0x9994969cae35cb881ba38a4dd1c6d1135ff33407162c708e35a12ab49738e0766c3c1134946db9958ee92a6f21d6cb60);
     (0x96af5d2ed847e01cc42e1d5b88803cf81845d6d8f6af41ac29c9b416568709f9c28dc3ae6d19842536220d27564b833b,0xb5209d045a8113c7a5af6eac0f3f044ba66abef39e172c18ecfdb970267a0076e09df1b6bde03def0d0e72d270496e69);
     (0xacfe88479484cd98a8f6910a6707a951786485058685e41451f5d6c44d4d94da2ca6a10be1436d8124283eee0bb59479,0x318c8ae04ad3a50667284bac1adaf3db794fecc14035ce2515be9f4c14e326322fd4c7fd893dc2022ec7dfccab0565d4);
     (0xcdae4831953f97002879c12323c6df645a2bcabebb9a415dab3dbca2cb4b692965c9ac7d9b5d57005ee67aea51c0043e,0x3f3d9c4c66288beaedaf6ae3ab50e8c060aa296245ce708639acbf5ad1136bbdc0d0cfec459b3b30b611f56fe7945cea);
     (0x03db0e24bcead47a4a221487c10d77c9ceb0f867e574f1e425b38d8c26a02de399f24cb0d46a9aadf13a875ba8adcd55,0x1fce0791faccaa3d76772c12b7cd65691e20443b91fa341c65a7a2e964bf43af539ded45010b03f8dac8418d22af6d33);
     (0x7348d72a2de9c25f15b6c219f3cef4501f5b76fdc2523290c1e28a85d88c2305a43a0a55d2ce301830885336b9669416,0x61bf3a4c37bb077a3d8d1ebf734f90612e91b634736071194bf74e8db7395fef28e2d2f351b8d2cd491b3ab54377ed95);
     (0x06c3ae5a4aedf27dd86ded7db75e6483ce53d319b422cfccbd967e8c1fca05f535d051b559772cb918028c1e45a7ff87,0x33b62bef99d751c927b99326fc2bc837d2863d712391f4dbc9bad4233463e227ffa4c4919dd36689c4fb2c5e799031f2);
     (0xe8b7082da548001265be43285eef543e2ae1a991bba74311f91f3890285abff75c9c72b707596642325da8206bf6efa9,0xebba6c4262bb63ff18cd49e6e3649b9d5988408988b16b62cbd2533ef3f1781892ccbeadbfc8c2446642799940518682);
     (0x222645f9bf4f6661e5c32e83300376a074b4f266683a2e95f8169b1e7b735c3622ab7b477a5466d5f9f2ab6522bd8557,0xa67651ad06c314e60ef88eddd2628918f7a9eb5484633675ad199ee9f707a8f5ce93fff505de2c9020d62ff7b94f9ebf);
     (0x97962dacd1cada3263f57a79dd098792a2341b10824c4e95b76262c8db576da0419d62e1193bd7596e0df627f29344b3,0xa0ddae9844aa20ecd4034f47dc9267998d72ffed1b4bd0d858936ff7167dcccbddd7728a0dbfb28425522192712a6650);
     (0xfd7a23aeef502b5cd094a47c95e8a0112d3409a75c9119fdf578efe6bb77d979096e68882c76a166cbd77e6b8201a406,0xfccf86169ff65ac02c9c227d12abd5cf5b809966d8fe11fc079fb9f2c1ecb022038e708ab7a90daf6ba87c13a64f2d8e);
     (0xaa526f5f1a90ac0641c2b896cf7c9a71c4cf54f2e954fbe6d8a40127be67358fda7d4c14f5c8608478247fe02a2d207a,0x789ba161175d98ae1d55eb114498789a887a7446e4dd4857f82ee70dbb36a9bb4304f812234817e6f64c9e243b095108);
     (0x17f57ecbfa4ebc199cf538f50969977ddc0bacc877dbfc45c013b7c99628260ddf12e583250c7d6bf3d9512502f020c3,0x1989b2f8a80fcdc88c39f179aaeb9b3ea68df2057d0b1b56c1d22563f5a48abf3a6e08d72fd782a0d63daef332194f59);
     (0xf265f37c8ddb2d98930df85d837e5f0a9e68b04af7b78c41556354049edc422850348396c6e186861f4275c405e7b963,0xba09f2413f18c9e551e74d03f189bcb05168bcc6246434891535cb54d88a8dfc248f1063235b6ac759cbbd413c9b41cd);
     (0x4124014b35bee20ecdf01be7b67fa54209117def8e0fc16b4348b9e04f42a6bb9111035e54e5df656b9b46f78e4716fe,0x44a1d93fff0a74f0522c1f17bf89abdf5ca0a18f74617e0ac0e1f57d55d3709a43c2bd0cf3d391918d0650255012c4e3);
     (0xb6337fca3c2db8763da6ada7505016362f56d8e252232a46d87ee9d7133a92b0069fcf9ccf572a810a7a3adf1af2dfb8,0x89dea3f15bb0ecc77e1cf32dd17a19d392aa1f4724bfe5a2833b044cddf04adec9e72a6f58b5e053e5276293f293bff5);
     (0x638038b0e6810cac017c73f1549edd68e1ba0346b63ee72d8f2d7fc9d2c4b5233560725f44e0d3b83e53e4bf04014daf,0x1c13fbc117bca824ec031bb8e784d367a41d62c7b484068732de2f9f3cfdd0aea1433d5bc7eaeb857ea398bbe52b06cb);
     (0x1a3779cab05ee64d7494a5777bd9ae7424fdc4c2c3bc39ffc87ced59eeb500c2beb0475fc3e5bf1ef59ef4ae870e479d,0x2fdfa65e3bea62d6ff5711e198e805db0c7b58e7e789b91f4ed25e592c3573718ca2107aa1e83923af2c8a9175352b37);
     (0xd79bf7c2ab0a4ea99c4d1fa94636798313d8048b14da9cdf5510a3c3c34105b32cf9b56891432c65b62e04ea5f12d707,0x5bc66b5cfea1bf2881fc4ec6cd7b913716e78e4e4de3ab7d50df031a579d4a9171109faefb385d8ab00e3c259a20b92f);
     (0xd3195eb54ec8846675c04522150f47170ca6df03daf50e230f37a4d3ec2801d5cf0afbe4b8f7a9c24cca345972a71c86,0x971fb4619eb30ca98c9153e87b2924880cab407a7f53dd4f785fe090f30a969615ebbadeb5362219841ec49e12e167f1);
     (0x3f4c0ab8041c6b071a6c45f4e6e259bc8f8c8b975e8984a5afa171138aff047cf7afd59cbb56255d0d0df0319e620c0c,0x74af78dd207d44221b71a388f19b24b7423fd9202004a610c6a57bd1ce028e63b4ca7ecc1d2a393652171eb567a7880e);
     (0x0449aeef42fa247706495abe9b71d6707501dbb39dc4de0366dd488271ef8567f71f70d18231e2a1838079c28b740c14,0xbb4668c67bd7feb2a3011d29b42d4b4e4017fbf226006eab58bfa8e0d41943c0413b47c6ab6989e3826494123a969b78);
     (0x574164e8537003a766890fad32b104ed008720dc86b49d44ffa0e16272f0e5449e1cf116c82dbc43e4d5cf0ffb11797e,0x2845089b32e2b615aa168999ff6ac46ff2578ac689a2e93f7f1c768a18e384b5496a24dfcce7a856680d20e0697c20dd);
     (0xef11e04b12da89fb4db0124499a6f438bfacd6065a7fc767f539ddfeefe7a2c2ab0cedce52618cad134c44543617cf2e,0x0f7a7cc9662a35adfc9c9fd7fc045c6aef43b36d95c574c848638e04cc83d98cc0c5e44a55939d891df5c4dd4356c4a4);
     (0xa421f5c2268a980cab0590f90cfe92727067cacbd126bb9ea42e45d6a3dc9ab0744a7f9881fc05afc6366deac224712c,0xb9f5337ce320a2dd4d8d640ea242bde2b4332de4f0b18f6d4d0e0f9a9bc0e16df1e9af7e367e0e83dc620b2da83a58ec);
     (0x13ba974f3385627dd55d6d7c05d82a59a7148cb5e7b7057b176e091733f00d4dc91211839787ca3d22c4bb02a3f26910,0xe5d9c6e50c04220d97c3bb3f18ca19736bd6511e20c4253535a091bd0b911f8f35a149b9e6317e5075ca4a76f25deae6);
     (0x7e1d6f1a1f19b46bab7eb4111ced7d0bd2c781b3a7f733f5d3cad944b0e8e647b3b1ed730caccdd1dde33834d5f91180,0x858735025a6e7674a0b74d4b90ff62b548d072c97f2bc08b0223589c9c72ff122fafef74cbffcc19e81c7edb863c9fc2);
     (0x16db327e26a4218f3ae676c310eb4cfccc33b7c19da3b7b75ccad320df9a44a71bde04debbbd326df787ff42dec2887e,0xdb6fcfaeff7cab08fd4c06dd58e7cf3d557b4c7dbdcca71e7d117b7c47e7ca749dbeec1b8f90a03332fa34c459880fb8);
     (0x519e881fa6d9ebdf04ac74fec9e5094c99f46a7142bf9a44275922beab7cd9c6554b7c9059a4608448826729f68584e7,0xa9d9b53a82e6ea6a4324e705082985c801a6b9ac8ea69c048dfdd94e3933db87b9ba30e39b151f2df991c1d7d03ae57a);
     (0x21af0f2119847ca153e62e4ca700e40debcf066d51df6e7ef074e5fe8987bf8876ee77c6b51a7acaea58b3c9e6edda3a,0x982a2e8225e54bec071fed363e54517687ee6213df6cb635eb0634cdf44f339dc00c8b42e96739e5b4f48f46618eb43a);
     (0x3884cb954488d7f8b08d57d93359bdb55a2c6eae95cae8844831b484365840431b46ef1a4f90dee2cbd990774b160719,0xacea7f71caeaa33867a1a019764ed93c17065c26d4de6a608158e274b6788478b270c2f7377c9abbd6731bef57980b56);
     (0x91f881df7a7e182a9e1002258299d691c9fd73baf743472d3caa8154576e4389d5922c5ed2dce45f7b428ad066b87cb3,0x2f08d7b4719ed1a46308967a693ddf70651abf7503d34e9fbe22990c0334b36b6c9d1beac8c47274e9a78931f6a86d5c);
     (0x1c50513c691f76a6043fac8f31cdd7da767fd42a9d7a8a41e438e3340b557c546ba6e6d5b139a24f7bd36e4f5f23037c,0x7640519c43827f346de19ec200a3fda8fd51a739fe42a0137788d5aa45a182c0c1d18588c5dc826b37becf5008d05150);
     (0x79f8f36ef007b5169373441fd36152c90fa0e3884562888ab8d026e026512fee1745d5a1309fd479b3120340a5e978d6,0xa1e6fe2886a227f7add3580acb90066fc4301f4dd3ac289c68670bdadbb16c212fa20fc1aa090355276fb64b8846cc84);
     (0xedf6f738d734cd5e0ea7122cd974226cb922c28063fe37b72e0749c22eada68024793aae0e65614ecac596dfa3c1796c,0x32e1bc1b2bf9a66d783594b33295e9dbe66a405cf03d860f685099de82f780c4747bd50210f2746f9410407fa898f807);
     (0xa47c01f6fa9769ebe420ac7517d0362350be9bc30efabd9ca3bbad80791603ded05101f66b28847d0fd13ded0db6c552,0xd2cbfd9997a71143c035953c9fc24868bfe55795018602f1dbb6a9a25ce26ef30484e1f2f668d1c81c1692ed6a91cb12);
     (0x2bbd2ffb49d12a82663f851b3bd20711ff0371b002d098445dd7b149a52fe424ad30b7efc2ded45bcd5badb7f0c4b704,0x437e37be84982710cd6cfa05c8df4c98c1effd7850bf636491876414a7ab36673e29109c302dbf168f0137e7bef826bc);
     (0x5a32c92a8ac56f766a42178898f5e6b695c58786ec9b9ef6b661969caee90aea92cedac7cb2b3e76a5b07e1fff67d35d,0x3b5207f9522f1e57b11d94305d7e8cb1be5fdb38c1b7ff8573a8748ebff41aa8deb5ddad58e5c2822f471226fb5eca4e);
     (0xb22706bfdf01c242553d03166a6dbe2f9b66a946a8b0efe9e9b03e03ee66d230389d72c2ec9e9c29818def9bf92242ba,0x11cc6625ede1dc1c2041f25adc1cf94d8ef0569889b67fd9b5c73677495ea4a49113f654538eac78b88b1e33b07abe3f);
     (0x47053548e1d4f967bec98be962d973d29cc34d28d8b6a095ec152a640cdaadc4868e24bc64ba0760d3838da1437c8f1e,0xdf9c6bdca166da8af509c70a478989071526419137d6c0da7cd9a73054d0a235fe136435d716f4fc07e9e513bc0e8c30);
     (0xe6e611e7c84bedfaeba039aa31f57928b4da78dc56ac60cb128484c6a2df4f82bc49f20d393008c2979df5726034cbd0,0xc3ad61146616557e1dc85d8eb99c46d51000775bff6d054834fcb6ef540ba7d8e46861248f0a171a9c6c8a0cd7a8a1c1);
     (0xf74e4e4a527ef1f7ea89a61c5dc77ee999337589ced6d3e05c2dd09079390769b21b6046e10c7620111b9efc59707951,0xd3f35dd106009ed920859e23561825863387134de3d62cb56e08d0544df9bfa18de4555ef59a9b2237a162e5d2313fd0);
     (0x8632aff617a9be0cb31f80d8b44965acc3549ba1b2dedc6d921e21ab76ee56bc3bc7d4b2d70aff49a974ff01aad3f141,0xcab34aa4b7e041bf4a0c0ab23453cc7077e90f5d17942d94a32bb83a3f2b4b0d1a08aeebce52a2ffc982ffbbcaa67993);
     (0xc0a7c8e737984777e380b3493ff311b7af5f5e7dcc34ab30ae4009f1baece67ca0a2e4cc4fee51f1ef59ce2239b7dfee,0xbdc1f75bd370d56668460eaabf4023f865b744d29b8c04eb4e6225716d4b9d32981d604b1c81bb917657205abc44aae7);
     (0xc2ef075fde7eb94fae7112eff5bf539717478a7c6200790811d13c31b05cb1f7004bbb85fb3dd78285b083ff24407c72,0x2d9ba0574cde98c1ef3eadcb5470c08555232467dea800c73b8ab22ff933dd60621e0bd6b9cf544e32b19dcfe902c5bc);
     (0xf7da3df6b31ec04e9fd4678759308ffe95f2dd2751dfeafa2824357ad44cfc3b7331afb1f1c81492fd1a14b3f5191743,0x7eb8ee5aaaf1baef434d026065014ac3bd9ed9bc0283c0786d82f0497498e3442f6c505aecebd4fef1f32b42127415db);
     (0xe931d61c7aa40b2b723d755647a3ed96ad3ba5a03deac663ecc13f2f3c74a3c24471d46c9795d80dd490eab1e6f5d650,0xc4af7608de8707bf102d9a749056f6416de6ce3ad03803488b754c6a5aef13f22b0b031e71135a30f64729e4cc921967);
     (0x9c1faba3e79d1317e31f0c4a6a826395ee7217b34b33301543a6185b58cddf2f735f5c3d7f0f2761fa89aadab619c508,0x8132a8b817a09115f4bd75d2ceeb13d2b1e8345bd5e0e91bc9a8fd4a4c17f4645b44d71b967bde84b26d5412d7e979ed);
     (0x11d4144d850b3ad1e0971c977af54fe6499c6b068ed6c7fa04f54c70249499c523afe711124eacd893a7bfd29f727c99,0x1fc3f7926c35273d45b385fc90403b3bf68ecc5983507f0f9c896af0bf2d31b76e34d592a5ecfa007d34697dd748f92d);
     (0x220f116f72f15f9efb4b8b5d80c6e126b3b94925e0cafc1adb1b517f54541b23af30fc6df6f6173e1b25bc3faaada6c2,0xfba0b80c5d61a6daa92e1234e4fa31210aef4a5a9e57810930168a5046f8e9ca1a1873d21084f5c151ff77c02eb463d5);
     (0x7b3281e5b775c7dad2e7cd71941a7685087ed6cb0e247933ce9d994f5317cad91290ca6a7edefed3481e9136c2a1e75d,0x4582905170acf28fa09ca9c0f60bd4f4da4cc7090a7126541c1e6fc6f576e571fe8be92941ee8a0dd374839e32712e5c)]`;;

(* The looked-up entry (x part, y part) for column j and table s. *)

let p384_comb_ent_x = new_definition
 `p384_comb_ent_x n j s =
  FST(EL (128 * s + p384_comb_idx n j s) p384_comb_tab)`;;

let p384_comb_ent_v = new_definition
 `p384_comb_ent_v n j s =
    let v = SND(EL (128 * s + p384_comb_idx n j s) p384_comb_tab) in
    if p384_comb_neg n j s then 2 EXP 384 - 1 - v else v`;;

(* The states: p384_comb_st n i is the state (xU,yU,xV,yV,W) after column
   11 - i (i = 0..11); p384_comb_cross n i are the 13 values that stage 0
   of column 10 - i (i = 0..10) passes to its stage 1. *)

let p384_comb_st = define
 `p384_comb_st n 0 =
    p384_comb_begin
      (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
      (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
      (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
      (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3)) /\
  p384_comb_st n (SUC i) =
    let (xU,yU,xV,yV,W) = p384_comb_st n i in
    let (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) =
      p384_comb_stage0 xU yU xV yV W
        (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
        (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
        (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
        (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3)) in
    p384_comb_stage1 W' W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`;;

let p384_comb_cross = new_definition
 `p384_comb_cross n i =
    let (xU,yU,xV,yV,W) = p384_comb_st n i in
    p384_comb_stage0 xU yU xV yV W
      (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
      (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
      (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
      (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3))`;;

(* The result: the final addition of the state after column 0, then Y
   negated mod p_384 (0 stays 0) iff flip, as the code does at the end. *)

let p384_comb_result = new_definition
 `p384_comb_result n =
    let (xU,yU,xV,yV,W) = p384_comb_st n 11 in
    let (X,Y,Z) = p384_comb_last xU yU xV yV W in
    (X, (if p384_comb_flip n /\ ~(Y = &0) then &p_384 - Y else Y), Z)`;;

(* ========================================================================= *)
(* The mathematics of the four-table comb: the looked-up entries are         *)
(* reduced, every table entry encodes its point (with the machinery of       *)
(* common/p384_signed_comb.ml), the comb states represent the intended       *)
(* multiples and no addition before the last is exceptional, so that         *)
(* p384_comb_result n represents n * G_384 in plain Jacobian coordinates     *)
(* (P384_COMB_RESULT). Then the glue: COMB_LET_MATCH, which proves an        *)
(* equation p384_comb_<f> args = (outputs) from the node facts of a routine  *)
(* proof, and the unfolding lemmas of the composition.                       *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The mathematics of the four-table comb, on the                            *)
(* exact integer functions of its field operations (no machine code is       *)
(* involved here).                                                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   P384_COMB_ENT_BOUNDS  (the looked-up entries are reduced mod p_384)     *)
(*   P384_COMB_TAB_ENC     (every table entry encodes its point; also        *)
(*                          P384_COMB_TAB_POINTS)                            *)
(*   P384_COMB_RESULT      (p384_comb_result n represents n * G_384 in       *)
(*                          plain Jacobian coordinates)                      *)
(* and the parts: P384_COMB_LOOKUP, P384_COMB_COLUMN, P384_COMB_BEGIN,       *)
(* P384_COMB_LAST, P384_COMB_NEG_WEIER, P384_COMB_ST_INV, the recoding       *)
(* lemmas (P384_COMB_R_0, P384_COMB_UV_SUM, ...) and the no-exception facts  *)
(* P384_COMB_NONDEG_*.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The x part and the (possibly complemented) y part of every looked-up      *)
(* table entry are reduced mod p_384.                                        *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_TAB_LENGTH = prove
 (`LENGTH p384_comb_tab = 512`,
  REWRITE_TAC[p384_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P384_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_384 /\ SND e < p_384 /\ 2 EXP 384 - 1 - SND e < p_384)
       p384_comb_tab`,
  REWRITE_TAC[p384_comb_tab; ALL] THEN REWRITE_TAC[p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P384_COMB_IDX_BOUND = prove
 (`!n j s. p384_comb_idx n j s < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let P384_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 512
       ==> FST(EL k p384_comb_tab) < p_384 /\
           SND(EL k p384_comb_tab) < p_384 /\
           2 EXP 384 - 1 - SND(EL k p384_comb_tab) < p_384`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_384 /\ SND e < p_384 /\
                 2 EXP 384 - 1 - SND e < p_384`;
    `p384_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P384_COMB_TAB_REDUCED; P384_COMB_TAB_LENGTH]);;

let P384_COMB_ENT_BOUNDS = prove
 (`!n j s. s < 4
           ==> p384_comb_ent_x n j s < p_384 /\ p384_comb_ent_v n j s < p_384`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * s + p384_comb_idx n j s` P384_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P384_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_ent_x; p384_comb_ent_v] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

let P384_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_384)) ==> coprime(c,&p_384)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_384 /\ c rem &p_384 < &p_384` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_384`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P384] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_384))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P384_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_384)) /\ (a * c == b * c) (mod &p_384)
           ==> (a == b) (mod &p_384)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P384_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P384_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_384)) /\ ~((b == &0) (mod &p_384))
         ==> ~((a * b == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P384_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian representation (z invertible) and the table encoding. *)

let p384_comb_jac = new_definition
 `p384_comb_jac P (x:int,y:int,z:int) <=>
    ~((z == &0) (mod &p_384)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p384_group /\
          (x == X * z pow 2) (mod &p_384) /\ (y == Y * z pow 3) (mod &p_384)`;;

let p384_comb_enc = new_definition
 `p384_comb_enc P (hx:int,v:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p384_group /\
          (X == &2 * hx) (mod &p_384) /\
          (Y == &2 * v - &p384_comb_h2) (mod &p_384)`;;

(* The general chord on affine points of the curve. *)

let P384_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p384_group /\
        SOME(x2,y2) IN group_carrier p384_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_384)
        ==> group_mul p384_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_384,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_P384_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_384`] HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_384 /\ &0 <= b /\ b < &p_384
         ==> ((a == b) (mod &p_384) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_384:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P384_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x y.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_384)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_384) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_384) /\
        (y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_384)
        ==> p384_comb_jac
             (group_inv p384_group
               (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv p384_group (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier p384_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] HMB_P384_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] HMB_P384_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] P384_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_384:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    P384_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[p384_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_384`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_384`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_384:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_384:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_384`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_384`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_384)`;
    `coprime(xb - xa:int,&p_384)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_384)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_384)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_384)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_384)`;
    `(y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_384))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P384_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv p384_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_384)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_384) (mod &p_384)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_384) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_384)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_384)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[P384_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP P384_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_384) (mod &p_384)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P384_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC]);;

let P384_COMB_JAC_SOME = prove
 (`!P x y z. p384_comb_jac P (x,y,z)
             ==> ~((z == &0) (mod &p_384)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier p384_group /\
                         (x == xa * z pow 2) (mod &p_384) /\
                         (y == ya * z pow 3) (mod &p_384)`,
  REWRITE_TAC[p384_comb_jac] THEN MESON_TAC[]);;

let P384_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv p384_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[P384_COMB_SAME_X]);;

let P384_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_384))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P384_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_384)) ==> ~((a pow k == &0) (mod &p_384))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P384_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[P384_COMB_NZ_MUL]);;

let P384_COMB_ADD_SYM = prove
 (`!xa ya xb yb m z t s x y.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_384)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_384) /\
        (&2 * t == (xa + xb) * z pow 2) (mod &p_384) /\
        (&2 * s == (ya + yb) * z pow 3) (mod &p_384) /\
        (x == m pow 2 - &2 * t) (mod &p_384) /\
        (y == s + m * (x - t)) (mod &p_384)
        ==> p384_comb_jac
             (group_inv p384_group
               (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P384_COMB_ADD_CORE THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&2 * t == (xa + xb) * z pow 2) (mod &p_384)`;
      `(x == m pow 2 - &2 * t) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[P384_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m * (xb - xa) == z * (yb - ya)) (mod &p_384)`;
      `(&2 * t == (xa + xb) * z pow 2) (mod &p_384)`;
      `(&2 * s == (ya + yb) * z pow 3) (mod &p_384)`;
      `(y == s + m * (x - t)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P384_COMB_ADD_JSYM = prove
 (`!P1 P2 x1 y1 x2 y2 w m z t s x y.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2) /\
        ~((z == &0) (mod &p_384)) /\
        (m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_384) /\
        (&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_384) /\
        (&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_384) /\
        (x == m pow 2 - &2 * t) (mod &p_384) /\
        (y == s + m * (x - t)) (mod &p_384)
        ==> p384_comb_jac (group_inv p384_group (group_mul p384_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MATCH_MP_TAC P384_COMB_ADD_SYM THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `t:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`; `(y1 == ya * w pow 3) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 2` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`;
      `(&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 == ya * w pow 3) (mod &p_384)`;
      `(y2 == yb * w pow 3) (mod &p_384)`;
      `(&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P384_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_384))`,
  REWRITE_TAC[HMB_P384_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_384)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[P384_COMB_REDUCED_CONG]);;

let P384_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_384) /\ ~((b == &0) (mod &p_384))
         ==> ~((a == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_384)`;
                         `(a == &0) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_ADD_ONE = prove
 (`!P1 P2 x1 y1 x2 y2 w k z m x y.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2) /\
        ~((k == &0) (mod &p_384)) /\
        (z == w * k * (x1 - x2)) (mod &p_384) /\
        (m == k * (y2 - y1)) (mod &p_384) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)
        ==> p384_comb_jac (group_inv p384_group (group_mul p384_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z == &0) (mod &p_384))` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN
    EXISTS_TAC `w * k * w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == w * k * (x1 - x2)) (mod &p_384)`;
        `(x1 == xa * w pow 2) (mod &p_384)`;
        `(x2 == xb * w pow 2) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT(MATCH_MP_TAC P384_COMB_NZ_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
      MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb)) =
    group_mul p384_group (SOME(xb,yb)) (SOME(xa,ya))`
  SUBST1_TAC THENL
   [MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_ADD_CORE THEN
  EXISTS_TAC `--m:int` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`; `(y1 == ya * w pow 3) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(m == k * (y2 - y1)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(y == y2 * (k * (x1 - x2)) pow 3 +
             m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* Congruences of the field operations.                                      *)
(* ========================================================================= *)

let P384_COMB_HALF_CONST = prove
 (`&2 * &((p_384 + 1) DIV 2):int = &p_384 + &1`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let P384_COMB_LET_CONGS = map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[p384_comb_add; p384_comb_sub; p384_comb_mul; p384_comb_sqr;
               p384_comb_dot; INT_REM_MOD_SELF] THEN
   TRY(REWRITE_TAC[p384_comb_nadd] THEN COND_CASES_TAC THEN
       CONV_TAC INTEGER_RULE) THEN
   TRY(REWRITE_TAC[p384_comb_half] THEN
       MP_TAC(SPECL [`a * &((p_384 + 1) DIV 2):int`; `&p_384:int`]
         INT_REM_MOD_SELF) THEN
       MP_TAC P384_COMB_HALF_CONST THEN
       SPEC_TAC(`(a * &((p_384 + 1) DIV 2)) rem &p_384`,`h:int`) THEN
       SPEC_TAC(`&((p_384 + 1) DIV 2):int`,`k:int`) THEN
       CONV_TAC INTEGER_RULE)))
 [`!a b v. p384_comb_add a b = v ==> (v == a + b) (mod &p_384)`;
  `!a b v. p384_comb_sub a b = v ==> (v == a - b) (mod &p_384)`;
  `!a b v. p384_comb_mul a b = v ==> (v == a * b) (mod &p_384)`;
  `!a v. p384_comb_sqr a = v ==> (v == a pow 2) (mod &p_384)`;
  `!a v. p384_comb_half a = v ==> (&2 * v == a) (mod &p_384)`;
  `!a b v. p384_comb_nadd a b = v ==> (v == --(a + b)) (mod &p_384)`;
  `!a b c d v. p384_comb_dot a b c d = v
               ==> (v == a * b + c * d) (mod &p_384)`];;

let P384_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) P384_COMB_LET_CONGS
  with Failure _ -> th;;

let P384_COMB_LET_CONG_TAC = RULE_ASSUM_TAC P384_COMB_LET_CONG_RULE;;

(* ========================================================================= *)
(* Tactics for the column proofs.                                            *)
(* ========================================================================= *)

(* The variable defined by a congruence assumption (v == e) or (&2 * v == e) *)
let p384_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else
      let op,args = strip_comb l in
      if op = `( * ):int->int->int` && rand(rator l) = `&2:int` &&
         is_var(rand l) then rand l
      else fail()
  with Failure _ -> failwith "p384_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)
let P384_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(p384_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable). *)
let P384_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let P384_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_384) /\ ~((b == &0) (mod &p_384))
           ==> ~((a == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_384)`;
                         `(a == &0) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_384), proved from v == e (mod p_384)  *)
(* (by P384_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).            *)
let P384_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_384:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_MUL; P384_COMB_NZ_POW] THEN
    P384_COMB_CONG_TAC names;
    ALL_TAC];;

(* ========================================================================= *)
(* More group and chord lemmas for the column theorem.                       *)
(* ========================================================================= *)

let P384_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
         ~(X = Y) /\ ~(X = group_inv p384_group Y)
         ==> ~(group_inv p384_group X = group_inv p384_group Y) /\
             ~(group_inv p384_group X =
               group_inv p384_group (group_inv p384_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let P384_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier p384_group /\ Y IN group_carrier p384_group
         ==> group_inv p384_group
              (group_mul p384_group (group_inv p384_group X)
                                    (group_inv p384_group Y)) =
             group_mul p384_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:(int#int)option`; `X:(int#int)option`]) THEN
  ASM_REWRITE_TAC[]);;

let P384_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2 w.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_NZ_MUL THEN ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P384_COMB_JAC_XDIFF_NZ_INV = prove
 (`!X Y x1 y1 x2 y2 w.
        X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
        p384_comb_jac (group_inv p384_group X) (x1,y1,w) /\
        p384_comb_jac (group_inv p384_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p384_group Y)
        ==> ~((x1 - x2 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv p384_group X:(int#int)option`;
    `group_inv p384_group Y:(int#int)option`;
    `y1:int`; `y2:int`; `w:int`] THEN
  ASM_SIMP_TAC[P384_COMB_INV_NE]);;

let P384_COMB_ADD_ONE_INV = prove
 (`!X Y x1 y1 x2 y2 w k z m x y.
        X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
        p384_comb_jac (group_inv p384_group X) (x1,y1,w) /\
        p384_comb_jac (group_inv p384_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p384_group Y) /\
        ~((k == &0) (mod &p_384)) /\
        (z == w * k * (x1 - x2)) (mod &p_384) /\
        (m == k * (y2 - y1)) (mod &p_384) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)
        ==> p384_comb_jac (group_mul p384_group X Y) (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul p384_group X Y =
    group_inv p384_group (group_mul p384_group (group_inv p384_group X)
                                               (group_inv p384_group Y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[P384_COMB_INV_MUL_INV]; ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_ADD_ONE THEN
  MAP_EVERY EXISTS_TAC
   [`x1:int`; `y1:int`; `x2:int`; `y2:int`; `w:int`; `k:int`; `m:int`] THEN
  ASM_SIMP_TAC[P384_COMB_INV_NE]);;

(* ========================================================================= *)
(* The generic column theorem: stage1 (stage0 ...) adds the four looked-up   *)
(* points to the state (P,Q) -> (E0 + E1 + P + Q, E2 + E3 + P + Q).          *)
(* ========================================================================= *)

let P384_COMB_COLUMN = prove
 (`!P Q E0 E1 E2 E3 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt oxU oyU oxV oyV oW.
     p384_comb_jac P (ixU,iyU,iW) /\ p384_comb_jac Q (ixV,iyV,iW) /\
     p384_comb_enc E0 (ix0,iv0) /\ p384_comb_enc E1 (ix1,iv1) /\
     p384_comb_enc E2 (ix2,iv2) /\ p384_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p384_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p384_group E3) /\
     ~(P = Q) /\ ~(P = group_inv p384_group Q) /\
     ~(group_mul p384_group E0 E1 = group_mul p384_group P Q) /\
     ~(group_mul p384_group E0 E1 =
       group_inv p384_group (group_mul p384_group P Q)) /\
     ~(group_mul p384_group E2 E3 = group_mul p384_group P Q) /\
     ~(group_mul p384_group E2 E3 =
       group_inv p384_group (group_mul p384_group P Q))
     ==> p384_comb_stage0 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
         p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
           =
         (oxU,oyU,oxV,oyV,oW)
         ==> p384_comb_jac (group_mul p384_group (group_mul p384_group E0 E1)
                                    (group_mul p384_group P Q)) (oxU,oyU,oW) /\
             p384_comb_jac (group_mul p384_group (group_mul p384_group E2 E3)
                                    (group_mul p384_group P Q)) (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p384_comb_stage0; p384_comb_stage1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p384_comb_enc]) THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_COMB_JAC_SOME o check
    (fun th -> free_in `P:(int#int)option` (concl th) &&
               can (term_match [] `p384_comb_jac P t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xp:int` (X_CHOOSE_THEN `yp:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_COMB_JAC_SOME o check
    (fun th -> free_in `Q:(int#int)option` (concl th) &&
               can (term_match [] `p384_comb_jac Q t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `xq:int` (X_CHOOSE_THEN `yq:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(xp:int = xq)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d0 == &0) (mod &p_384)) /\ ~((d1 == &0) (mod &p_384)) /\
                ~((d == &0) (mod &p_384))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC P384_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d0"; "ex0"; "ex1"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d1"; "ex2"; "ex3"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `iW pow 2 * (xq - xp):int` THEN EXISTS_TAC `&1:int` THEN
      CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d"; "ixU"; "ixV"];
        MATCH_MP_TAC P384_COMB_NZ_MUL THEN ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P384_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  P384_COMB_NZ_BY_TAC `Q':int` `d * g:int` ["Q'"] THEN
  P384_COMB_NZ_BY_TAC `cW:int` `iW * Q':int` ["cW"] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(ex0,ey0)) (SOME(ex1,ey1)))) (cxA,yA,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmA:int`; `tA:int`; `csA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmA"; "lA"; "Z"; "cW"; "Q'"; "g"; "d0"; "eA";
                "ex0"; "ex1"; "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      P384_COMB_CONG_TAC ["csA"; "sA0"; "cW3"; "W2_"; "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["cxA"; "xA0"; "mA2"];
      P384_COMB_CONG_TAC ["yA"; "cxAt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(ex2,ey2)) (SOME(ex3,ey3)))) (xB,yB,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmB:int`; `ctB:int`; `csB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmB"; "lB"; "Z"; "cW"; "Q'"; "g"; "d1"; "eB";
                "ex2"; "ex3"; "ey2"; "ey3"];
      P384_COMB_CONG_TAC ["ctB"; "x23"; "W2_"; "ex2"; "ex3"];
      P384_COMB_CONG_TAC ["csB"; "sB0"; "cW3"; "W2_"; "ey2"; "ey3"];
      P384_COMB_CONG_TAC ["xB"; "xB0"; "mB2"];
      P384_COMB_CONG_TAC ["yB"; "xBt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq)))) (xR,yR,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_JSYM THEN
    MAP_EVERY EXISTS_TAC [`ixU:int`; `iyU:int`; `ixV:int`; `iyV:int`; `iW:int`;
                          `cmR:int`; `ctR1:int`; `cf1 * csY:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmR"; "ee"; "cW"; "Q'"; "d"];
      P384_COMB_CONG_TAC ["ctR1"; "sU"; "f0"; "Q2_"; "cW"];
      P384_COMB_CONG_TAC ["cf1"; "csY"; "f0"; "Q2_"; "cW"];
      P384_COMB_CONG_TAC ["xR"; "xR0"; "mR2"];
      P384_COMB_CONG_TAC ["yR"; "xRt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a == &0) (mod &p_384)) /\ ~((b == &0) (mod &p_384))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_CONG_NZ THENL
     [EXISTS_TAC `cxA - xR:int` THEN CONJ_TAC THENL
      [P384_COMB_CONG_TAC ["a"]; ALL_TAC] THEN
      MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p384_group (SOME(ex0,ey0)) (SOME(ex1,ey1))`;
        `group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yA:int`; `yR:int`; `cW:int`];
      EXISTS_TAC `xB - xR:int` THEN CONJ_TAC THENL
      [P384_COMB_CONG_TAC ["b"]; ALL_TAC] THEN
      MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p384_group (SOME(ex2,ey2)) (SOME(ex3,ey3))`;
        `group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yB:int`; `yR:int`; `cW:int`]] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC P384_COMB_ADD_ONE_INV THENL
   [MAP_EVERY EXISTS_TAC [`cxA:int`; `yA:int`; `xR:int`; `yR:int`; `cW:int`;
                          `b:int`; `mU:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["oW"; "PP"; "a"];
      P384_COMB_CONG_TAC ["mU"; "dA"];
      P384_COMB_CONG_TAC ["oxU"; "nAR"; "f1n"; "PP"; "a"];
      P384_COMB_CONG_TAC ["oyU"; "P3"; "f1n"; "PP"; "a"; "nUn"; "n1"]];
    MAP_EVERY EXISTS_TAC [`xB:int`; `yB:int`; `xR:int`; `yR:int`; `cW:int`;
                          `a:int`; `mV:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["oW"; "PP"; "b"];
      P384_COMB_CONG_TAC ["mV"; "dB"];
      P384_COMB_CONG_TAC ["oxV"; "nBR"; "f1n"; "PP"; "b"];
      P384_COMB_CONG_TAC ["oyV"; "P3"; "f1n"; "PP"; "b"; "nVn"; "n1"]]]);;

(* ========================================================================= *)
(* The first column (p384_comb_begin0/1), the final addition and the final   *)
(* optional negation.                                                        *)
(* ========================================================================= *)

let P384_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 ctA ctB cmA cmA2 clB oxU oyU oxV oyV oW.
     p384_comb_enc E0 (ix0,iv0) /\ p384_comb_enc E1 (ix1,iv1) /\
     p384_comb_enc E2 (ix2,iv2) /\ p384_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p384_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p384_group E3)
     ==> p384_comb_begin0 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,ctA,ctB,cmA,cmA2,clB) /\
         p384_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
           ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 = (oxU,oyU,oxV,oyV,oW)
         ==> p384_comb_jac (group_inv p384_group (group_mul p384_group E0 E1))
                           (oxU,oyU,oW) /\
             p384_comb_jac (group_inv p384_group (group_mul p384_group E2 E3))
                           (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p384_comb_begin0; p384_comb_begin1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p384_comb_enc]) THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((clB == &0) (mod &p_384)) /\ ~((LA == &0) (mod &p_384))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["clB"; "ex0"; "ex1"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["LA"; "ex2"; "ex3"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P384_COMB_NZ_BY_TAC `dd0:int` `clB:int` ["dd0"] THEN
  P384_COMB_NZ_BY_TAC `oW:int` `LA * dd0:int` ["oW"] THEN
  CONJ_TAC THEN MATCH_MP_TAC P384_COMB_ADD_SYM THENL
   [MAP_EVERY EXISTS_TAC [`cmA:int`; `ctA:int`; `sA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmA"; "dd6"; "oW"; "dd0"; "clB"; "ex0"; "ex1";
                          "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["ctA"; "X01_"; "dd4"; "W2_"; "dd1"; "ex0"; "ex1"];
      P384_COMB_CONG_TAC ["sA"; "sA0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey0";
                          "ey1"];
      P384_COMB_CONG_TAC ["oxU"; "xA0"; "cmA2"; "dd7"];
      P384_COMB_CONG_TAC ["oyU"; "xAt"]];
    MAP_EVERY EXISTS_TAC [`mB:int`; `ctB:int`; `sB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["mB"; "eB"; "oW"; "dd0"; "LA"; "ex2"; "ex3"; "ey2";
                          "ey3"];
      P384_COMB_CONG_TAC ["ctB"; "X23_"; "dd4"; "W2_"; "dd1"; "ex2"; "ex3"];
      P384_COMB_CONG_TAC ["sB"; "sB0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey2";
                          "ey3"];
      P384_COMB_CONG_TAC ["oxV"; "xB0"; "mB2"];
      P384_COMB_CONG_TAC ["oyV"; "xBt"]]]);;

(* From the Jacobian congruence form to weierstrass_of_jacobian. *)

let P384_COMB_JAC_IN = prove
 (`!P x y z. p384_comb_jac P (x,y,z) ==> P IN group_carrier p384_group`,
  REWRITE_TAC[p384_comb_jac] THEN MESON_TAC[]);;

let P384_COMB_JAC_WEIER = prove
 (`!P x y z. p384_comb_jac P (x,y,z) /\
             &0 <= x /\ x < &p_384 /\ &0 <= y /\ y < &p_384 /\
             &0 <= z /\ z < &p_384
             ==> weierstrass_of_jacobian (integer_mod_ring p_384) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HMB_P384_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_384 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_384] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_384))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_384)`;
    UNDISCH_TAC `(y == ya * z pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The final addition U + V of the last state. *)

let P384_COMB_LAST_RANGE = prove
 (`!xU yU xV yV W X Y Z.
     p384_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_384 /\ &0 <= Y /\ Y < &p_384 /\
         &0 <= Z /\ Z < &p_384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_last] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[p384_comb_sub; p384_comb_add; p384_comb_mul] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC);;

let P384_COMB_JAC_INV_X = prove
 (`!P Q x1 y1 x2 y2 w.
        p384_comb_jac P (x1,y1,w) /\ p384_comb_jac Q (x2,y2,w) /\
        P = group_inv p384_group Q
        ==> (x2 - x1 == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv p384_group Q` THEN
    ASM_REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_384)`;
    `(x2 == xb * w pow 2) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_LAST = prove
 (`!P Q xU yU xV yV W X Y Z.
     p384_comb_jac P (xU,yU,W) /\ p384_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     p384_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_384 /\ &0 <= Y /\ Y < &p_384 /\
         &0 <= Z /\ Z < &p_384 /\
         weierstrass_of_jacobian (integer_mod_ring p_384) (X,Y,Z) =
         group_inv p384_group (group_mul p384_group P Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP P384_COMB_LAST_RANGE th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p384_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  SUBGOAL_THEN `P IN group_carrier p384_group /\ Q IN group_carrier p384_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[P384_COMB_JAC_IN]; ALL_TAC] THEN
  ASM_CASES_TAC `P = group_inv p384_group Q` THENL
   [SUBGOAL_THEN `Z = &0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`Z:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_384] THEN INT_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
        P384_COMB_JAC_INV_X) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(Z == W * d) (mod &p_384)`; `(d == xV - xU) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_ID] THEN
      REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[P384_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_JAC_WEIER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC P384_COMB_ADD_JSYM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                        `e:int`; `t1:int`; `oo:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((W == &0) (mod &p_384))` ASSUME_TAC THENL
   [ASM_MESON_TAC[P384_COMB_JAC_SOME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d == &0) (mod &p_384))` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN EXISTS_TAC `xV - xU:int` THEN
    CONJ_TAC THENL [P384_COMB_CONG_TAC ["d"]; ALL_TAC] THEN
    MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `P:(int#int)option`;
                          `yV:int`; `yU:int`; `W:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN EXISTS_TAC `W * d:int` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_MUL] THEN P384_COMB_CONG_TAC ["Z"];
    P384_COMB_CONG_TAC ["e"; "Z"; "d"];
    P384_COMB_CONG_TAC ["t1"; "c"; "q"; "sU"; "Z"];
    P384_COMB_CONG_TAC ["oo"; "u"; "sY"; "c"; "q"; "Z"];
    P384_COMB_CONG_TAC ["X"; "X0_"; "e2"];
    P384_COMB_CONG_TAC ["Y"; "Y0"; "Xt"]]);;

(* The final optional negation of y (0 stays 0). *)

let P384_COMB_NEG_REM = prove
 (`!y. &0 <= y /\ y < &p_384
       ==> (if y = &0 then &0 else &p_384 - y) = --y rem &p_384`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
  SUBGOAL_THEN `&0:int < &p_384` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; p_384] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_NUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_NEG_0; INT_CONG_REFL] THENL
   [ASM_INT_ARITH_TAC;
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE]]);;

let P384_COMB_NEG_WEIER = prove
 (`!x y z. &0 <= y /\ y < &p_384
           ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                 (x,(if y = &0 then &0 else &p_384 - y),z) =
               group_inv p384_group
                (weierstrass_of_jacobian (integer_mod_ring p_384) (x,y,z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P384_COMB_NEG_REM] THEN
  REWRITE_TAC[weierstrass_of_jacobian; P384_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_LNEG]);;

(* ========================================================================= *)
(* The table: every entry of p384_comb_tab encodes its point.                *)
(* ========================================================================= *)

(* The scalar of entry e of table s:                                         *)
(*   2^(96s+84) + sum_{u<7} (2 e_u - 1) 2^(96s+12u).                         *)

let p384_comb_tent = new_definition
 `p384_comb_tent s e =
    &2 pow (96 * s + 84) +
    isum (0..6) (\u. hmb_sbit e u * &2 pow (96 * s + 12 * u))`;;

let P384_COMB_TENT_CONV =
  REWRITE_CONV[p384_comb_tent; hmb_sbit] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The affine points of the entries of table s, by chords from the tooth     *)
(* points 2^(96s+12u) G (hmb_pow2): entry 0 is the top tooth minus the 7     *)
(* others, and entry idx is entry idx - 2^t plus 2^(96s+12t+1) G for the     *)
(* lowest set bit t of idx.                                                  *)

let p384_comb_row =
  let cache = Array.make 4 [||] in
  fun s ->
    if s < 0 || s > 3 then failwith "p384_comb_row: out of range" else
    if Array.length cache.(s) > 0 then cache.(s) else
    let b = 96 * s in
    let e0 = itlist
     (fun u th -> HMB_CHORD_RULE th (HMB_NEG_RULE (hmb_pow2 (b + 12 * u))))
     (rev(0--6)) (hmb_pow2 (b + 84)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = hmb_lowbit idx in
      arr.(idx) <- HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                  (hmb_pow2 (b + 12 * t0 + 1))
    done;
    cache.(s) <- arr; arr;;

let P384_COMB_ENC_INTRO = prove
 (`!P x y hx v.
      P = SOME(&x,&y) /\ P IN group_carrier p384_group /\
      (&x == &2 * &hx) (mod &p_384) /\
      (&y == &2 * &v - &p384_comb_h2) (mod &p_384)
      ==> p384_comb_enc P (&hx,&v)`,
  REWRITE_TAC[p384_comb_enc] THEN MESON_TAC[]);;

let P384_COMB_ZPOW_IN = prove
 (`!a. group_zpow p384_group G_384 a IN group_carrier p384_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

let p384_comb_h2_num = dest_numeral(rand(concl p384_comb_h2));;

let p384_comb_tab_pair_tm =
  `(&(FST(EL (128 * s + e) p384_comb_tab)),
    &(SND(EL (128 * s + e) p384_comb_tab))):int#int`;;

(* |- p384_comb_enc (group_zpow p384_group G_384 (p384_comb_tent s e))       *)
(*      (&(FST(EL (128 * s + e) p384_comb_tab)),                             *)
(*       &(SND(EL (128 * s + e) p384_comb_tab)))      for numerals s, e      *)

let P384_COMB_ENTRY_ENC =
  let s_tm = `s:num` and e_tm = `e:num` and two = hmb_mk_num (num 2) in
  fun s e ->
    let st = mk_small_numeral s and et = mk_small_numeral e in
    let pth0 = (p384_comb_row s).(e) in
    let eth = P384_COMB_TENT_CONV
      (list_mk_comb(`p384_comb_tent`,[st; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let _,x,y = hmb_dest_pt pth in
    let ptm = vsubst [st,s_tm; et,e_tm] p384_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV p384_comb_tab) THENC EL_CONV)
     (rand(rand(lhand ptm))) in
    let hxv = rand(concl elth) in
    let hx = dest_numeral(lhand hxv) and v = dest_numeral(rand hxv) in
    let cx = hmb_cong_prove (hmb_mk_num x) (hmb_imul two (hmb_mk_num hx)) in
    let cy0 = hmb_cong_prove (hmb_mk_num y)
      (hmb_isub (hmb_imul two (hmb_mk_num v)) (hmb_mk_num p384_comb_h2_num)) in
    let cytm = vsubst [hmb_mk_num y,`yy:int`; hmb_mk_num v,`vv:int`]
      `(yy == &2 * vv - &p384_comb_h2) (mod &p_384)` in
    let cy = EQ_MP (SYM(REWRITE_CONV[p384_comb_h2] cytm)) cy0 in
    let inth = SPEC (rand(lhand(concl pth))) P384_COMB_ZPOW_IN in
    let encth = MATCH_MP P384_COMB_ENC_INTRO
      (end_itlist CONJ [pth; inth; cx; cy]) in
    let peq = REWRITE_CONV[elth] ptm in
    CONV_RULE(RAND_CONV(REWR_CONV(SYM peq))) encth;;

let P384_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(rand(rator w)) in
    let s = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    ACCEPT_TAC(P384_COMB_ENTRY_ENC s e));;

let P384_COMB_TAB_ENC = prove
 (`!s e. s < 4 /\ e < 128
         ==> p384_comb_enc (group_zpow p384_group G_384 (p384_comb_tent s e))
               (&(FST(EL (128 * s + e) p384_comb_tab)),
                &(SND(EL (128 * s + e) p384_comb_tab)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  P384_COMB_TAB_TAC);;

(* The same, with the encoding spelled out: entry (hx,v) stores the point    *)
(* (x,y) as x == 2 * hx and y == 2 * v - 2H where 2H == 2^384 - 1.           *)

let P384_COMB_TAB_POINTS = prove
 (`!s e. s < 4 /\ e < 128
         ==> ?x y. group_zpow p384_group G_384 (p384_comb_tent s e) =
                   SOME(x,y) /\
                   (x == &2 * &(FST(EL (128 * s + e) p384_comb_tab)))
                   (mod &p_384) /\
                   (y == &2 * &(SND(EL (128 * s + e) p384_comb_tab)) -
                         &p384_comb_h2) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_TAB_ENC) THEN
  REWRITE_TAC[p384_comb_enc] THEN MESON_TAC[]);;

let P384_COMB_H2_CONG = prove
 (`(&p384_comb_h2 == &2 pow 384 - &1) (mod &p_384)`,
  REWRITE_TAC[p384_comb_h2; p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `-- &1:int` THEN CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* Block sums: sum_{q<32} 2^(12q) c_q with |c_q| <= 2^11 is 0 mod n_384      *)
(* only if all c_q are 0.                                                    *)
(* ========================================================================= *)

let p384_comb_bval = new_definition
 `p384_comb_bval (c:num->int) = isum (0..31) (\q. &2 pow (12 * q) * c q)`;;

let P384_COMB_BLOCK_PARTIAL_BOUND = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 11)
         ==> &4095 * abs(isum (0..m) (\q. &2 pow (12 * q) * c q)) <=
             &2 pow 11 * (&2 pow (12 * (m + 1)) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `q <= m ==> q <= SUC m`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `12 * (SUC m + 1) = 12 * (m + 1) + 12`;
                ARITH_RULE `12 * SUC m = 12 * (m + 1)`; INT_POW_ADD] THEN
    MP_TAC(ISPECL [`&2:int`; `12 * (m + 1)`] INT_POW_LE) THEN
    REWRITE_TAC[INT_POS] THEN
    SPEC_TAC(`(&2 pow (12 * (m + 1))):int`,`P:int`) THEN
    SPEC_TAC(`isum (0..m) (\q. &2 pow (12 * q) * c q)`,`S:int`) THEN
    SPEC_TAC(`(c:num->int) (SUC m)`,`d:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`S:int`; `P * d:int`] INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `P * abs d:int <= P * &2 pow 11` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let P384_COMB_BLOCK_STEP0 = prove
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

let P384_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 11)
         ==> abs(isum (0..m) (\q. &2 pow (12 * q) * c q)) <
             &2 pow (12 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_BLOCK_PARTIAL_BOUND) THEN
  MP_TAC(ISPECL [`&2:int`; `12 * (m + 1)`] INT_POW_LE) THEN
  REWRITE_TAC[INT_POS] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let P384_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q < 32 ==> abs(c q) <= &2 pow 11) /\ p384_comb_bval c = &0
       ==> !q. q < 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_bval] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= 31
        ==> isum (0..31 - k) (\q. &2 pow (12 * q) * c q) = &0 /\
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
    MP_TAC(SPECL [`isum (0..m) (\q. &2 pow (12 * q) * c q)`;
                  `(&2 pow (12 * SUC m)):int`; `(c:num->int) (SUC m)`]
      P384_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `12 * SUC m = 12 * (m + 1)`] THEN
      MATCH_MP_TAC P384_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P384_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 11) /\ q0 < 32 /\
          ~(c q0 = &0)
          ==> ~((p384_comb_bval c == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p384_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_384:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] P384_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM p384_comb_bval]] THEN
    REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` P384_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j s (the teeth of column j in table s),      *)
(* C n j (their sum), R n j = sum_{t=j}^{11} 2^(t-j) C n t, and the two      *)
(* partial sums U n j, V n j after column j (U + V = R).                     *)
(* ========================================================================= *)

let p384_comb_T = new_definition
 `p384_comb_T n j s =
    isum (0..7) (\u. hmb_sbit (p384_comb_b n) (96 * s + 12 * u + j) *
                     &2 pow (96 * s + 12 * u))`;;

let p384_comb_C = new_definition
 `p384_comb_C n j =
    p384_comb_T n j 0 + p384_comb_T n j 1 + p384_comb_T n j 2 +
    p384_comb_T n j 3`;;

let p384_comb_R = new_definition
 `p384_comb_R n j = isum (j..11) (\t. &2 pow (t - j) * p384_comb_C n t)`;;

let p384_comb_U = new_definition
 `p384_comb_U n j =
  p384_comb_R n (j + 1) + p384_comb_T n j 0 + p384_comb_T n j 1`;;

let p384_comb_V = new_definition
 `p384_comb_V n j =
  p384_comb_R n (j + 1) + p384_comb_T n j 2 + p384_comb_T n j 3`;;

let p384_comb_blk = new_definition
 `p384_comb_blk n j q =
    isum (j..11) (\t.
                  &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t))`;;

(* Block forms. *)

let P384_COMB_BVAL_ADD = prove
 (`!c d. p384_comb_bval c + p384_comb_bval d = p384_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let P384_COMB_BVAL_SUB = prove
 (`!c d. p384_comb_bval c - p384_comb_bval d = p384_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let P384_COMB_BVAL_NEG = prove
 (`!c. --(p384_comb_bval c) = p384_comb_bval (\q. --(c q))`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_NEG; INT_MUL_RNEG]);;

let P384_COMB_T_BLOCK = prove
 (`!n j s. s < 4
           ==> p384_comb_T n j s =
               p384_comb_bval (\q. if q DIV 8 = s
                                   then hmb_sbit (p384_comb_b n) (12 * q + j)
                                   else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `s < 4 <=> s = 0 \/ s = 1 \/ s = 2 \/ s = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p384_comb_T; p384_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  CONV_TAC INT_RING);;

let P384_COMB_C_BLOCK = prove
 (`!n j. p384_comb_C n j =
         p384_comb_bval (\q. hmb_sbit (p384_comb_b n) (12 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_comb_C; p384_comb_T; p384_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC INT_RING);;

let P384_COMB_R_BLOCK = prove
 (`!n j. p384_comb_R n j = p384_comb_bval (p384_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_comb_R; P384_COMB_C_BLOCK; p384_comb_bval;
              p384_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let P384_COMB_R_12 = prove
 (`!n. p384_comb_R n 12 = &0`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let P384_COMB_R_STEP = prove
 (`!n j. j <= 11
         ==> p384_comb_R n j = p384_comb_C n j + &2 * p384_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

let P384_COMB_UV_SUM = prove
 (`!n j. j <= 11 ==> p384_comb_U n j + p384_comb_V n j = p384_comb_R n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P384_COMB_R_STEP] THEN
  REWRITE_TAC[p384_comb_U; p384_comb_V; p384_comb_C] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = p384_comb_kodd n.                     *)
(* ========================================================================= *)

let P384_COMB_ISUM_REINDEX12 = prove
 (`!f k. isum (0..12 * k + 11) f =
         isum (0..k) (\q. isum (0..11) (\t. f (12 * q + t)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `12 * SUC k + 11 = (12 * k + 11) + 12`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(12 * k + 11) + 1 = 0 + 12 * SUC k`;
              ARITH_RULE `(12 * k + 11) + 12 = 11 + 12 * SUC k`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_SYM]);;

let P384_COMB_KODD_PROPS = prove
 (`!n. ODD(p384_comb_kodd n) /\ 1 <= p384_comb_kodd n /\
       p384_comb_kodd n <= n_384`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_384 < n_384` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_384` MP_TAC THENL
   [REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_384`,`k:num`) THEN SPEC_TAC(`n_384`,`N:num`) THEN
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

let P384_COMB_R_0 = prove
 (`!n. p384_comb_R n 0 = &(p384_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[P384_COMB_R_BLOCK; p384_comb_bval; p384_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..31) (\q. isum (0..11) (\t. &2 pow (12 * q) *
       &2 pow t * hmb_sbit (p384_comb_b n) (12 * q + t))) =
    isum (0..383) (\p. hmb_sbit (p384_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `383 = 12 * 31 + 11`; P384_COMB_ISUM_REINDEX12] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[p384_comb_b] THEN
  MP_TAC(SPEC `n:num` P384_COMB_KODD_PROPS) THEN
  SPEC_TAC(`p384_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_384]) THEN
  SUBGOAL_THEN `(m + 2 EXP 383) MOD 2 EXP 384 = m + 2 EXP 383` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let P384_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let P384_COMB_BLK_BOUND = prove
 (`!n j q. j <= 11 ==> abs(p384_comb_blk n j q) <= &2 pow (12 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t)`;
    `0`; `11 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 11 ==> 11 - j + j = 11`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 11 ==> 12 - j = (11 - j) + 1`] THEN
  MATCH_MP_TAC HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`p384_comb_b n`; `12 * q + p + j`] HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P384_COMB_BLK_NZ = prove
 (`!n j q. j <= 11 ==> ~(p384_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[p384_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..11)
      (\t. &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t)) =
    &2 * isum (j + 1..11)
      (\t. &2 pow (t - (j + 1)) * hmb_sbit (p384_comb_b n) (12 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC P384_COMB_ODD_NZ THEN REWRITE_TAC[HMB_SBIT_CASES]]);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_384 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let P384_COMB_SBIT_ABS = prove
 (`!u p. abs(hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P384_COMB_SBIT_NZ = prove
 (`!u p. ~(hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let P384_COMB_BLK_BOUND11 = prove
 (`!n j q. 1 <= j /\ j <= 11 ==> abs(p384_comb_blk n j q) <= &2047`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] P384_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`12 - j`; `11`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let P384_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("p384_comb_blk",_),_),_),_) -> true | _ -> false in
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] P384_COMB_SBIT_ABS))
      (find_terms is_sb w)) THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] P384_COMB_BLK_BOUND11))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

let P384_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[P384_COMB_T_BLOCK; P384_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[P384_COMB_BVAL_ADD; P384_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC P384_COMB_BLOCK_NZ;;

let P384_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL [P384_COMB_DIGIT_TAC; ALL_TAC];;

let P384_COMB_NONDEG_T01 = prove
 (`!n j. ~((p384_comb_T n j 0 - p384_comb_T n j 1 == &0) (mod &n_384)) /\
         ~((p384_comb_T n j 0 + p384_comb_T n j 1 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_T23 = prove
 (`!n j. ~((p384_comb_T n j 2 - p384_comb_T n j 3 == &0) (mod &n_384)) /\
         ~((p384_comb_T n j 2 + p384_comb_T n j 3 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `16` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_UV = prove
 (`!n j. ~((p384_comb_T n j 0 + p384_comb_T n j 1 - p384_comb_T n j 2 -
            p384_comb_T n j 3 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 11 ==> ~((p384_comb_R n j == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[P384_COMB_BLK_NZ]);;

let P384_COMB_NONDEG_RT = prove
 (`!n j. j <= 10
         ==> ~((p384_comb_R n (j + 1) + (p384_comb_T n j 0 + p384_comb_T n j 1)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) - (p384_comb_T n j 0 + p384_comb_T n j 1)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) + (p384_comb_T n j 2 + p384_comb_T n j 3)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) - (p384_comb_T n j 2 + p384_comb_T n j 3)
                == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 11` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THENL
   [P384_COMB_NONDEG_Q0_TAC `16`; P384_COMB_NONDEG_Q0_TAC `16`;
    P384_COMB_NONDEG_Q0_TAC `0`; P384_COMB_NONDEG_Q0_TAC `0`] THEN
  ASM_SIMP_TAC[P384_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The lookups: entry idx n j s of table s, complemented iff neg n j s,      *)
(* encodes T n j s G for j = 11 and -T n j s G for j < 11.                   *)
(* ========================================================================= *)

let P384_COMB_BITS7 = prove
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

let P384_COMB_TENT_IDX = prove
 (`!n j s. p384_comb_tent s (p384_comb_idx n j s) =
           if p384_comb_top n j s then p384_comb_T n j s
           else --(p384_comb_T n j s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\u. (p384_comb_b n DIV 2 EXP (96 * s + 12 * u + j)) MOD 2`
    P384_COMB_BITS7) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; GSYM p384_comb_win] THEN
  DISCH_TAC THEN
  REWRITE_TAC[p384_comb_tent; p384_comb_T; p384_comb_idx] THEN
  REWRITE_TAC[ARITH_RULE `7 = SUC 6`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_CASES_TAC `p384_comb_top n j s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `hmb_sbit (p384_comb_b n) (96 * s + 84 + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `p384_comb_top n j s` THEN
      REWRITE_TAC[p384_comb_top; hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`];
    SUBGOAL_THEN `hmb_sbit (p384_comb_b n) (96 * s + 84 + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~p384_comb_top n j s` THEN
      REWRITE_TAC[p384_comb_top; hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`] THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let P384_COMB_ENC_COMPL = prove
 (`!P hx v. p384_comb_enc P (&hx,&v) /\ v < 2 EXP 384
            ==> p384_comb_enc (group_inv p384_group P)
                              (&hx,&(2 EXP 384 - 1 - v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_enc] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `--Y rem &p_384`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(2 EXP 384 - 1 - v):int = &2 pow 384 - &1 - &v`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x + &v + &1 = y ==> x = y - &1 - &v:int`) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `v < 2 EXP 384` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN
  MP_TAC P384_COMB_H2_CONG THEN
  UNDISCH_TAC `(Y == &2 * &v - &p384_comb_h2) (mod &p_384)` THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_LOOKUP = prove
 (`!n j s.
     s < 4
     ==> p384_comb_enc
          (group_zpow p384_group G_384
            (if j < 11 then --(p384_comb_T n j s) else p384_comb_T n j s))
          (&(p384_comb_ent_x n j s),&(p384_comb_ent_v n j s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:num`; `p384_comb_idx n j s`] P384_COMB_TAB_ENC) THEN
  ASM_REWRITE_TAC[P384_COMB_IDX_BOUND; P384_COMB_TENT_IDX] THEN
  MP_TAC(SPEC `128 * s + p384_comb_idx n j s` P384_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P384_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_ent_x; p384_comb_ent_v; p384_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * s + p384_comb_idx n j s) p384_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:num`; `v:num`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v < 2 EXP 384` ASSUME_TAC THENL
   [UNDISCH_TAC `v < p_384` THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < 11` THEN ASM_CASES_TAC `p384_comb_top n j s` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P384_COMB_ENC_COMPL
           (CONJ th (ASSUME `v < 2 EXP 384`)))) THEN
    REWRITE_TAC[GSYM HMB_ZPOW_NEG; INT_NEG_NEG] THEN NO_TAC) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The composition over the 12 columns and the final result.                 *)
(* ========================================================================= *)

let P384_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE7 = prove
 (`!t:int#int#int#int#int#int#int. ?a b c d e f g. t = (a,b,c,d,e,f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE13 = prove
 (`!t:int#int#int#int#int#int#int#int#int#int#int#int#int.
     ?a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13.
       t = (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_384)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_384))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let P384_COMB_UV_FACTS = prove
 (`!n j. j <= 10
         ==> p384_comb_U n (j + 1) + p384_comb_V n (j + 1) =
             p384_comb_R n (j + 1) /\
             p384_comb_U n (j + 1) - p384_comb_V n (j + 1) =
             p384_comb_T n (j + 1) 0 + p384_comb_T n (j + 1) 1 -
             p384_comb_T n (j + 1) 2 - p384_comb_T n (j + 1) 3 /\
             p384_comb_U n j =
             p384_comb_R n (j + 1) + p384_comb_T n j 0 + p384_comb_T n j 1 /\
             p384_comb_V n j =
             p384_comb_R n (j + 1) + p384_comb_T n j 2 + p384_comb_T n j 3`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC P384_COMB_UV_SUM THEN ASM_ARITH_TAC;
    REWRITE_TAC[p384_comb_U; p384_comb_V] THEN INT_ARITH_TAC;
    REWRITE_TAC[p384_comb_U];
    REWRITE_TAC[p384_comb_V]]);;

(* For a goal ~((x == y) (mod &n_384)): find an assumption ~((e == &0) ...)
   with x - y = e or y - x = e, given the facts P384_COMB_UV_FACTS at j. *)

let P384_COMB_NOT_CONG_TAC =
  let is_nz c =
    is_neg c &&
    (try fst(dest_const(repeat rator (dest_neg c))) = "==" &&
         rand(rator(dest_neg c)) = `&0:int`
     with Failure _ -> false) in
  MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_nz c then
      let e = rand(rator(rator(dest_neg c))) in
      EXISTS_TAC e THEN CONJ_TAC THENL
       [ACCEPT_TAC th;
        MP_TAC(MP (SPECL [`n:num`; `j:num`] P384_COMB_UV_FACTS) (ASSUME
            `j <= 10`)) THEN
        INT_ARITH_TAC]
    else NO_TAC);;

let P384_COMB_COLUMN_STEP = prove
 (`!n j xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
    oxU oyU oxV oyV oW.
     j <= 10 /\
     p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n (j + 1))))
                   (xU,yU,W) /\
     p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n (j + 1))))
                   (xV,yV,W) /\
     p384_comb_stage0 xU yU xV yV W
        (&(p384_comb_ent_x n j 0)) (&(p384_comb_ent_v n j 0))
        (&(p384_comb_ent_x n j 1)) (&(p384_comb_ent_v n j 1))
        (&(p384_comb_ent_x n j 2)) (&(p384_comb_ent_v n j 2))
        (&(p384_comb_ent_x n j 3)) (&(p384_comb_ent_v n j 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
     p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt =
     (oxU,oyU,oxV,oyV,oW)
     ==> p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n j)))
                       (oxU,oyU,oW) /\
         p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n j)))
                       (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 11 /\ 1 <= j + 1 /\ j + 1 <= 11` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `j:num`; s] P384_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_T01) THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_T23) THEN
  ASSUME_TAC(SPECL [`n:num`; `j + 1`] P384_COMB_NONDEG_UV) THEN
  MP_TAC(SPECL [`n:num`; `j + 1`] P384_COMB_NONDEG_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_RT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (--(p384_comb_U n (j + 1)))`;
    `group_zpow p384_group G_384 (--(p384_comb_V n (j + 1)))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 0))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 1))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 2))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 3))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `&(p384_comb_ent_x n j 0):int`; `&(p384_comb_ent_v n j 0):int`;
    `&(p384_comb_ent_x n j 1):int`; `&(p384_comb_ent_v n j 1):int`;
    `&(p384_comb_ent_x n j 2):int`; `&(p384_comb_ent_v n j 2):int`;
    `&(p384_comb_ent_x n j 3):int`; `&(p384_comb_ent_v n j 3):int`;
    `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P384_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_ADD; HMB_ZPOW_EQ; INT_NEG_NEG] THEN
    REPEAT CONJ_TAC THEN P384_COMB_NOT_CONG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HMB_ZPOW_ADD] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> a /\ b ==> c /\ d`) THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MP (SPECL [`n:num`; `j:num`] P384_COMB_UV_FACTS) (ASSUME
      `j <= 10`)) THEN INT_ARITH_TAC);;

let P384_COMB_ST_STEP = prove
 (`!n i xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt.
     p384_comb_st n i = (xU,yU,xV,yV,W) /\
     p384_comb_stage0 xU yU xV yV W
        (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
        (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
        (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
        (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt)
     ==> p384_comb_st n (SUC i) =
         p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA
           cxAt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p384_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_ST_0 = prove
 (`!n. ?xU yU xV yV W.
        p384_comb_st n 0 = (xU,yU,xV,yV,W) /\
        p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n 11)))
                      (xU,yU,W) /\
        p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n 11)))
                      (xV,yV,W)`,
  GEN_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_begin0
      (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
      (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
      (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
      (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`
   P384_COMB_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
      (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
      (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
      (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
      (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`
   P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p384_comb_st; p384_comb_begin] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `11`; s] P384_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (p384_comb_T n 11 0)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 1)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 2)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 3)`;
    `&(p384_comb_ent_x n 11 0):int`; `&(p384_comb_ent_v n 11 0):int`;
    `&(p384_comb_ent_x n 11 1):int`; `&(p384_comb_ent_v n 11 1):int`;
    `&(p384_comb_ent_x n 11 2):int`; `&(p384_comb_ent_v n 11 2):int`;
    `&(p384_comb_ent_x n 11 3):int`; `&(p384_comb_ent_v n 11 3):int`;
    `cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P384_COMB_BEGIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p384_comb_T n 11 0 - p384_comb_T n 11 1`;
      EXISTS_TAC `p384_comb_T n 11 0 + p384_comb_T n 11 1`;
      EXISTS_TAC `p384_comb_T n 11 2 - p384_comb_T n 11 3`;
      EXISTS_TAC `p384_comb_T n 11 2 + p384_comb_T n 11 3`] THEN
    REWRITE_TAC[P384_COMB_NONDEG_T01; P384_COMB_NONDEG_T23] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_ADD] THEN
  REWRITE_TAC[p384_comb_U; p384_comb_V; ARITH; P384_COMB_R_12; INT_ADD_LID]);;

let P384_COMB_ST_INV = prove
 (`!n i. i <= 11
         ==> ?xU yU xV yV W.
               p384_comb_st n i = (xU,yU,xV,yV,W) /\
               p384_comb_jac
                (group_zpow p384_group G_384 (--(p384_comb_U n (11 - i))))
                (xU,yU,W) /\
               p384_comb_jac
                (group_zpow p384_group G_384 (--(p384_comb_V n (11 - i))))
                (xV,yV,W)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; P384_COMB_ST_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `11 - i = (10 - i) + 1 /\ 11 - SUC i = 10 - i`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_stage0 xU yU xV yV W
      (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
      (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
      (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
      (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3))`
   P384_COMB_TUPLE13) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt`
   P384_COMB_TUPLE5) THEN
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
      `cxAt:int`] P384_COMB_ST_STEP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`n:num`; `10 - i`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
     P384_COMB_COLUMN_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `10 - i <= 10`]]);;

(* The scalar of the result. *)

let P384_COMB_KODD_CONG = prove
 (`!n. (&n == (if p384_comb_flip n then --(&(p384_comb_kodd n))
              else &(p384_comb_kodd n))) (mod &n_384)`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_flip; p384_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_384 <= n_384` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_384:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let P384_COMB_RESULT = prove
 (`!n. ?x y z. p384_comb_result n = (&x,&y,&z) /\
               represents_plain_p384 (group_pow p384_group G_384 n) (x,y,z)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `11`] P384_COMB_ST_INV) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `p384_comb_last xU yU xV yV W` P384_COMB_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`; `Z:int`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (--(p384_comb_U n 0))`;
    `group_zpow p384_group G_384 (--(p384_comb_V n 0))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `X:int`; `Y:int`; `Z:int`] P384_COMB_LAST) THEN
  ASM_REWRITE_TAC[HMB_ZPOW_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THEN
    EXISTS_TAC `p384_comb_T n 0 0 + p384_comb_T n 0 1 -
                p384_comb_T n 0 2 - p384_comb_T n 0 3` THEN
    REWRITE_TAC[P384_COMB_NONDEG_UV] THEN
    REWRITE_TAC[p384_comb_U; p384_comb_V] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HMB_ZPOW_ADD; GSYM HMB_ZPOW_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(--a + --b):int = a + b`] THEN
  SIMP_TAC[P384_COMB_UV_SUM; LE_0; P384_COMB_R_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow p384_group G_384 n =
    if p384_comb_flip n
    then group_inv p384_group
          (group_zpow p384_group G_384 (&(p384_comb_kodd n)))
    else group_zpow p384_group G_384 (&(p384_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` P384_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[HMB_ZPOW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Y'. (if p384_comb_flip n /\ ~(Y = &0) then &p_384 - Y else Y) = Y' /\
         &0 <= Y' /\ Y' < &p_384 /\
         weierstrass_of_jacobian (integer_mod_ring p_384) (X,Y',Z) =
         (if p384_comb_flip n
          then group_inv p384_group
                (group_zpow p384_group G_384 (&(p384_comb_kodd n)))
          else group_zpow p384_group G_384 (&(p384_comb_kodd n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `p384_comb_flip n` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `if Y = &0 then &0 else &p_384 - Y` THEN
      ASM_SIMP_TAC[P384_COMB_NEG_WEIER] THEN
      CONJ_TAC THENL
      [ASM_CASES_TAC `Y = &0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `Y:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`num_of_int X`; `num_of_int Y'`; `num_of_int Z`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[represents_plain_p384; tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT; INT_REM_LT]);;

(* The same, as a represents_plain_p384 statement. *)

let P384_COMB_RESULT_REPRESENTS = prove
 (`!n x y z. p384_comb_result n = (&x,&y,&z)
             ==> represents_plain_p384 (group_pow p384_group G_384 n) (x,y,z)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` P384_COMB_RESULT) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* The same with the final state and the final addition of the code, and
   the optional negation of Y in num form (as the code's last segment). *)

let P384_COMB_RESULT_NUM = prove
 (`!n xU yU xV yV W x y z.
     p384_comb_st n 11 = (xU,yU,xV,yV,W) /\
     p384_comb_last xU yU xV yV W = (&x,&y,&z)
     ==> represents_plain_p384 (group_pow p384_group G_384 n)
          (x,(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y),z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` P384_COMB_RESULT) THEN
  REWRITE_TAC[p384_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':num`; `y':num`; `z':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y) = y'`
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
(* the comb (the column computations and the states p384_comb_st,            *)
(* p384_comb_cross):                                                         *)
(*                                                                           *)
(*   COMB_LET_MATCH def args facts   (the let-chain matching engine)         *)
(*                                                                           *)
(* Unfolding lemmas for the composition:                                     *)
(*   P384_COMB_ST_0_BEGIN   st n 0 = begin1 of begin0's outputs (column 11)  *)
(*   P384_COMB_CROSS_ST     cross n i = stage0 of st n i (column 10 - i)     *)
(*   P384_COMB_CROSS_0      the same for i = 0 (column 10)                   *)
(*   P384_COMB_ST_SUC       st n (SUC i) = stage1 of cross n i               *)
(*   P384_COMB_ST_11        st n 11 = stage1 of cross n 10                   *)
(*   P384_COMB_CROSS_SUC    cross n (SUC i) = stage0 (column 9 - i) of       *)
(*                          stage1 of cross n i                              *)
(*   P384_COMB_RESULT_CROSS the result from cross n 10, stage1 and last      *)
(*                                                                           *)
(* Num forms with bounds (every value < p_384, so it fits a bignum slot):    *)
(*   P384_COMB_CROSS_NUM, P384_COMB_ST_NUM, P384_COMB_BEGIN0_NUM, and for    *)
(*   arbitrary arguments P384_COMB_STAGE0_NUM, P384_COMB_STAGE1_NUM,         *)
(*   P384_COMB_BEGIN1_NUM, P384_COMB_LAST_NUM.                               *)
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
(* p384_comb_stage0, _stage1, _begin0, _begin1, _last (|- !... . f x1 .. xn  *)
(* = let ... in (...)), args the n actual int arguments in the order of      *)
(* x1 .. xn (the argument order, not the quantifier order) and facts a       *)
(* list of theorems among which the node facts |- t = p384_comb_<op> a1 ..   *)
(* (any order; other theorems are ignored, conjunctions are split, a fact    *)
(* p384_comb_<op> a1 .. = t is also accepted), proves                        *)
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

let p384_comb_glue_ops =
  ["p384_comb_add"; "p384_comb_sub"; "p384_comb_mul"; "p384_comb_sqr";
   "p384_comb_half"; "p384_comb_nadd"; "p384_comb_dot"];;

let p384_comb_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p384_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p384_comb_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p384_comb_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p384_comb_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p384_comb_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p384_comb_is_opapp r && not (p384_comb_is_opapp l) then th :: acc
    else if p384_comb_is_opapp l && not (p384_comb_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p384_comb_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p384_comb_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p384_comb_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p384_comb_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p384_comb_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p384_comb_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p384_comb_op_congr find e e0 in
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

let p384_comb_glue_fallbacks = ref 0;;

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
    let facts = p384_comb_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p384_comb_op_key e) (e, th)) (rev facts);
    let cl = lazy (p384_comb_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p384_comb_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p384_comb_canon find e) in
          let th = TRANS th0 (p384_comb_op_congr find e0 e) in
          (incr p384_comb_glue_fallbacks; th)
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
(* P384_COMB_RESULT_NUM or RESULT_CROSS. For begin1, whose x0 .. x3          *)
(* parameters are unused, pass the column-11 terms &(p384_comb_ent_x n 11 s) *)
(* to the engine for them, as ST_0_BEGIN has.                                *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_ST_0_BEGIN = prove
 (`!n W W3_ tA tB mA mA2 lB.
     p384_comb_begin0
       (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
       (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
       (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
       (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3)) =
     (W,W3_,tA,tB,mA,mA2,lB)
     ==> p384_comb_st n 0 =
         p384_comb_begin1 W W3_ tA tB mA mA2 lB
           (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
           (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
           (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
           (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p384_comb_st; p384_comb_begin] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_CROSS_ST = prove
 (`!n i xU yU xV yV W.
     p384_comb_st n i = (xU,yU,xV,yV,W)
     ==> p384_comb_cross n i =
         p384_comb_stage0 xU yU xV yV W
           (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
           (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
           (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
           (&(p384_comb_ent_x n (10 - i) 3))
             (&(p384_comb_ent_v n (10 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p384_comb_cross] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_CROSS_0 = prove
 (`!n xU yU xV yV W.
     p384_comb_st n 0 = (xU,yU,xV,yV,W)
     ==> p384_comb_cross n 0 =
         p384_comb_stage0 xU yU xV yV W
           (&(p384_comb_ent_x n 10 0)) (&(p384_comb_ent_v n 10 0))
           (&(p384_comb_ent_x n 10 1)) (&(p384_comb_ent_v n 10 1))
           (&(p384_comb_ent_x n 10 2)) (&(p384_comb_ent_v n 10 2))
           (&(p384_comb_ent_x n 10 3)) (&(p384_comb_ent_v n 10 3))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_CROSS_ST) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let P384_COMB_ST_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p384_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p384_comb_st n (SUC i) =
         p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `p384_comb_st n i` P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P384_COMB_CROSS_ST th) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[p384_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_ST_11 = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p384_comb_cross n 10 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p384_comb_st n 11 =
         p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_ST_SUC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN DISCH_THEN ACCEPT_TAC);;

(* (9 - i = 10 - SUC i for all i, so no bound on i is needed) *)

let P384_COMB_CROSS_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W'.
     p384_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W')
     ==> p384_comb_cross n (SUC i) =
         p384_comb_stage0 xU yU xV yV W'
           (&(p384_comb_ent_x n (9 - i) 0)) (&(p384_comb_ent_v n (9 - i) 0))
           (&(p384_comb_ent_x n (9 - i) 1)) (&(p384_comb_ent_v n (9 - i) 1))
           (&(p384_comb_ent_x n (9 - i) 2)) (&(p384_comb_ent_v n (9 - i) 2))
           (&(p384_comb_ent_x n (9 - i) 3)) (&(p384_comb_ent_v n (9 - i) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P384_COMB_ST_SUC)
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `p384_comb_st n (SUC i) = (xU,yU,xV,yV,W')`
   (SUBST1_TAC o MATCH_MP P384_COMB_CROSS_ST) THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[ARITH_RULE `10 - SUC i = 9 - i`]]);;

let P384_COMB_RESULT_CROSS = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W' x y z.
     p384_comb_cross n 10 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W') /\
     p384_comb_last xU yU xV yV W' = (&x,&y,&z)
     ==> represents_plain_p384 (group_pow p384_group G_384 n)
          (x,(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y),z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P384_COMB_ST_11)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC P384_COMB_RESULT_NUM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W':int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Num forms with bounds.                                                    *)
(*                                                                           *)
(* Every output of stage0, stage1, begin0 and last, and of begin1 except     *)
(* its W (passed through), is an add/sub/mul/sqr/half/dot result, so it is   *)
(* &c with c < p_384. P384_COMB_NUM_CONV_TAC extra conv proves a goal        *)
(* ?c_0 .. c_k. l = (&c_0, ..., &c_k) /\ c_0 < p_384 /\ ... /\ c_k < p_384   *)
(* from conv l = |- l = (t_0, ..., t_k), each t_i an operation application   *)
(* (witness num_of_int t_i) or &c with a bound |- c < p_384 in extra.        *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_OP_RANGE = prove
 (`(!a b. &0 <= p384_comb_add a b /\ p384_comb_add a b < &p_384) /\
   (!a b. &0 <= p384_comb_sub a b /\ p384_comb_sub a b < &p_384) /\
   (!a b. &0 <= p384_comb_mul a b /\ p384_comb_mul a b < &p_384) /\
   (!a. &0 <= p384_comb_sqr a /\ p384_comb_sqr a < &p_384) /\
   (!a. &0 <= p384_comb_half a /\ p384_comb_half a < &p_384) /\
   (!a b c d. &0 <= p384_comb_dot a b c d /\ p384_comb_dot a b c d < &p_384)`,
  REWRITE_TAC[p384_comb_add; p384_comb_sub; p384_comb_mul; p384_comb_sqr;
              p384_comb_half; p384_comb_dot] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC);;

let p384_comb_dest_tuple =
  let rec go t =
    try let a, b = dest_pair t in a :: go b with Failure _ -> [t] in
  go;;

let P384_COMB_NUM_WITNESS =
  let pth = prove
   (`!t:int. &0 <= t /\ t < &p_384
             ==> &(num_of_int t) = t /\ num_of_int t < p_384`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT])
  and ranges =
    map (fun th ->
           let t = rand(lhand(snd(strip_forall(concl th)))) in
           fst(dest_const(repeat rator t)), th)
        (CONJUNCTS P384_COMB_OP_RANGE)
  and noi_tm = mk_const("num_of_int",[])
  and lt_tm = `(<):num->num->bool` and p_tm = `p_384` in
  fun extra th ->
    let one t =
      match t with
        Comb(Const("int_of_num",_),c) ->
          let bnd = mk_binop lt_tm c p_tm in
          let b = try find (fun b -> concl b = bnd) extra with Failure _ ->
            failwith ("P384_COMB_NUM_WITNESS: no bound for " ^
                      string_of_term c) in
          c, REFL t, b
      | _ ->
          let f, xs = strip_comb t in
          let rth = try SPECL xs (assoc (fst(dest_const f)) ranges)
                    with Failure _ ->
            failwith ("P384_COMB_NUM_WITNESS: no range for " ^
                      string_of_term t) in
          let m = MP (SPEC t pth) rth in
          mk_comb(noi_tm, t), CONJUNCT1 m, CONJUNCT2 m in
    let wes = map one (p384_comb_dest_tuple(rand(concl th))) in
    let rec tup eqs =
      match eqs with
        [e] -> e
      | e :: es ->
          let r = tup es in
          MK_COMB(AP_TERM (rator(rator(mk_pair(lhs(concl e),lhs(concl r)))))
                          e, r)
      | [] -> failwith "P384_COMB_NUM_WITNESS" in
    let teq = tup (map (fun (_, e, _) -> e) wes) in
    map (fun (w, _, _) -> w) wes,
    end_itlist CONJ (TRANS th (SYM teq) :: map (fun (_, _, b) -> b) wes);;

let P384_COMB_NUM_CONV_TAC extra conv : tactic = fun (asl, w as gl) ->
  let l = lhs(hd(conjuncts(snd(strip_exists w)))) in
  let ws, cth = P384_COMB_NUM_WITNESS extra (conv l) in
  (MAP_EVERY EXISTS_TAC ws THEN ACCEPT_TAC cth) gl;;

let P384_COMB_STAGE0_NUM = prove
 (`!xU yU xV yV W x0 v0 x1 v1 x2 v2 x3 v3.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6 c_7 c_8 c_9 c_10 c_11 c_12.
       p384_comb_stage0 xU yU xV yV W x0 v0 x1 v1 x2 v2 x3 v3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6,&c_7,&c_8,&c_9,&c_10,&c_11,&c_12) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384 /\ c_7 < p_384 /\
       c_8 < p_384 /\ c_9 < p_384 /\ c_10 < p_384 /\ c_11 < p_384 /\
       c_12 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_stage0 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_STAGE1_NUM = prove
 (`!W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     ?c_0 c_1 c_2 c_3 c_4.
       p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
       (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_stage1 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_BEGIN0_NUM = prove
 (`!x0 v0 x1 v1 x2 v2 x3 v3.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6.
       p384_comb_begin0 x0 v0 x1 v1 x2 v2 x3 v3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_begin0 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_BEGIN1_NUM = prove
 (`!w W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3.
     w < p_384
     ==> ?c_0 c_1 c_2 c_3 c_4.
           p384_comb_begin1 (&w) W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3 =
           (&c_0,&c_1,&c_2,&c_3,&c_4) /\
           c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
           c_4 < p_384`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun b -> P384_COMB_NUM_CONV_TAC [b]
   (REWR_CONV p384_comb_begin1 THENC TOP_DEPTH_CONV let_CONV)));;

let P384_COMB_LAST_NUM = prove
 (`!xU yU xV yV W.
     ?c_0 c_1 c_2.
       p384_comb_last xU yU xV yV W = (&c_0,&c_1,&c_2) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_last THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_CROSS_NUM = prove
 (`!n i.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6 c_7 c_8 c_9 c_10 c_11 c_12.
       p384_comb_cross n i =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6,&c_7,&c_8,&c_9,&c_10,&c_11,&c_12) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384 /\ c_7 < p_384 /\
       c_8 < p_384 /\ c_9 < p_384 /\ c_10 < p_384 /\ c_11 < p_384 /\
       c_12 < p_384`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `p384_comb_st n i` P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP P384_COMB_CROSS_ST) THEN
  MATCH_ACCEPT_TAC P384_COMB_STAGE0_NUM);;

let P384_COMB_ST_NUM = prove
 (`!n i.
     ?c_0 c_1 c_2 c_3 c_4.
       p384_comb_st n i = (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MP_TAC(SPECL
     [`&(p384_comb_ent_x n 11 0):int`; `&(p384_comb_ent_v n 11 0):int`;
      `&(p384_comb_ent_x n 11 1):int`; `&(p384_comb_ent_v n 11 1):int`;
      `&(p384_comb_ent_x n 11 2):int`; `&(p384_comb_ent_v n 11 2):int`;
      `&(p384_comb_ent_x n 11 3):int`; `&(p384_comb_ent_v n 11 3):int`]
     P384_COMB_BEGIN0_NUM) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`b_0:num`; `b_1:num`; `b_2:num`; `b_3:num`; `b_4:num`; `b_5:num`;
      `b_6:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP P384_COMB_ST_0_BEGIN)
                               STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC P384_COMB_BEGIN1_NUM THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`n:num`; `i:num`] P384_COMB_CROSS_NUM) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`a_0:num`; `a_1:num`; `a_2:num`; `a_3:num`; `a_4:num`; `a_5:num`;
      `a_6:num`; `a_7:num`; `a_8:num`; `a_9:num`; `a_10:num`; `a_11:num`;
      `a_12:num`] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP P384_COMB_ST_SUC o CONJUNCT1) THEN
    MATCH_ACCEPT_TAC P384_COMB_STAGE1_NUM]);;

prioritize_num();;

(* ========================================================================= *)
(* x86 additions.                                                            *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The byte-plane layout of the table (copied from the ARM proof of          *)
(* p384_jscalarmulbase_alt, machine-independent): p384_comb_bplanes l is the *)
(* concatenation of the 48 byte planes of the numbers in l (plane b the      *)
(* bytes b of the elements, in order), with linear-time conversions on       *)
(* explicit lists and the element lemmas.                                    *)
(* ========================================================================= *)

let p384_comb_lconcat = define
 `p384_comb_lconcat ([]:(A list)list) = [] /\
  p384_comb_lconcat (CONS (h:A list) t) = APPEND h (p384_comb_lconcat t)`;;

let p384_comb_bplanes = new_definition
 `p384_comb_bplanes (l:num list) =
    p384_comb_lconcat (MAP (\b.
                            MAP (\c. word((c DIV 2 EXP (8 * b)) MOD 256):byte)
                              l)
                (list_of_seq (\b. b) 48))`;;

let COMB4_ENTRY_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let COMB4_ENTRY_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let COMB4_ENTRY_CONCAT_CONV : conv =
  let pth0 = CONJUNCT1 p384_comb_lconcat and pth1 = CONJUNCT2 p384_comb_lconcat
    in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC COMB4_ENTRY_APPEND_CONV)) tm in
  conv;;

(* p384_comb_bplanes (MAP f (SUB_LIST(k,128) p384_comb_tab)), f = FST/SND,
   k a numeral: to an explicit list of 6144 bytes word n *)

let COMB4_ENTRY_BPLANES_CONV : conv =
  let lconv =
    RAND_CONV (REWRITE_CONV[p384_comb_tab] THENC SUB_LIST_CONV) THENC
    COMB4_ENTRY_MAP_CONV (REWRITE_CONV[FST; SND]) in
  RAND_CONV lconv THENC
  REWRITE_CONV[p384_comb_bplanes] THENC
  RAND_CONV (RAND_CONV LIST_OF_SEQ_CONV) THENC
  RAND_CONV (COMB4_ENTRY_MAP_CONV (BETA_CONV THENC
     COMB4_ENTRY_MAP_CONV (BETA_CONV THENC NUM_REDUCE_CONV))) THENC
  COMB4_ENTRY_CONCAT_CONV;;

let COMB4_ENTRY_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (p384_comb_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[p384_comb_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let COMB4_ENTRY_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (p384_comb_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; p384_comb_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let COMB4_ENTRY_EL_SUB_LIST = prove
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

let COMB4_ENTRY_LENGTH_BPLANES = prove
 (`!l. LENGTH (p384_comb_bplanes l) = 48 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w))]
                          COMB4_ENTRY_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ARITH_TAC]);;

let COMB4_ENTRY_EL_BPLANES = prove
 (`!l b e. b < 48 /\ e < LENGTH l
           ==> EL (LENGTH l * b + e) (p384_comb_bplanes l) =
               word((EL e l DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w));
                                `b:num`; `e:num`] COMB4_ENTRY_EL_LCONCAT)) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let COMB4_ENTRY_LENGTH_TAB = prove
 (`LENGTH p384_comb_tab = 512`,
  REWRITE_TAC[p384_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let COMB4_ENTRY_LIST_ELS_CONV (conv:conv) : conv =
  let rec lconv tm =
    if is_cons tm then COMB2_CONV (RAND_CONV conv) lconv tm else REFL tm in
  lconv;;

let COMB4_ENTRY_EL_BPLANES_TAB = prove
 (`!f k b e.
        k + 128 <= 512 /\ b < 48 /\ e < 128
        ==> EL (128 * b + e)
               (p384_comb_bplanes (MAP f (SUB_LIST(k,128) p384_comb_tab))) =
            word((f (EL (k + e) p384_comb_tab) DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`MAP (f:num#num->num) (SUB_LIST(k,128) p384_comb_tab)`;
                 `b:num`; `e:num`] COMB4_ENTRY_EL_BPLANES) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; COMB4_ENTRY_LENGTH_TAB] THEN
  SUBGOAL_THEN `MIN 128 (512 - k) = 128` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP o lhand o snd) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; COMB4_ENTRY_LENGTH_TAB] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC COMB4_ENTRY_EL_SUB_LIST THEN
  REWRITE_TAC[COMB4_ENTRY_LENGTH_TAB] THEN ASM_ARITH_TAC);;

(* The standard type priorities for the proofs that load this file. *)

prioritize_int();;
prioritize_real();;
prioritize_num();;
