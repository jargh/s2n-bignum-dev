(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The machine-independent mathematics of the four-table signed comb of      *)
(* p256_montjscalarmulbase (four tables of 128 entries, 8 teeth, 8 columns), *)
(* an instance for P-256 of x86/proofs/utils/p384_comb4_common.ml (itself a  *)
(* copy of arm/proofs/utils/p384_comb4_spec.ml and p384_comb4_math.ml):      *)
(*                                                                           *)
(*  - the field operations as exact functions on integers (p256_comb_add,    *)
(*    _sub, _mul, _sqr, _half, _nadd, _dot), the column computations as      *)
(*    let-chains (p256_comb_begin0, _begin1, _stage0, _stage1, _last, the    *)
(*    chains of the ARM P-384 comb, generic field programs), the recoding of *)
(*    the scalar, the stored table p256_comb_tab, the looked-up entries and  *)
(*    the states of the comb;                                                *)
(*  - the comb mathematics, with the main result P256_COMB_RESULT: the       *)
(*    states represent the intended multiples and no addition before the     *)
(*    last is exceptional;                                                   *)
(*  - the let-chain matching engine COMB_LET_MATCH and the unfolding lemmas  *)
(*    of the composition;                                                    *)
(*  - the Montgomery glue: the code works in the Montgomery domain, and the  *)
(*    mathematics is stated on the decoded values p256_comb_dec v =          *)
(*    v / 2^256 MOD p_256 of the numbers v it stores. Each operation of the  *)
(*    code (a Montgomery multiplication or squaring, an addition, ...)       *)
(*    decodes exactly to the corresponding operation p256_comb_<op> on the   *)
(*    decoded operands (P256_COMB_DEC_MUL etc.), so the column computations  *)
(*    of the code decode to the let-chains;                                  *)
(*  - x86 additions at the end: the byte-plane form of the table and the     *)
(*    lookups (see the x86 code).                                            *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p256_signed_comb.ml";;

(* ========================================================================= *)
(* The field operations of the four-table comb, as exact functions on        *)
(* integers. They act on the decoded values (p256_comb_dec below) of the     *)
(* numbers the code stores; for inputs in range, the decoded result of each  *)
(* local routine of the code is p256_comb_<op> of the decoded inputs. The    *)
(* column computations of the comb (p256_comb_stage0 etc.) are built from    *)
(* these.                                                                    *)
(* ========================================================================= *)

(* The Montgomery decoding (as montgomery_decode (256,p_256), on numbers). *)

let p256_comb_dec = new_definition
 `p256_comb_dec v = (inverse_mod p_256 (2 EXP 256) * v) MOD p_256`;;

(* The constant of the code, h2 = (2^256 - 1) MOD p_256 (raw, not a
   Montgomery form), and its decoding p256_comb_h2, the constant of the
   mathematics: an entry stores (x / 2, y / 2 + H) in Montgomery form with
   2 * H == 2^256 - 1 (mod p_256) raw, so that the bitwise complement
   2^256 - 1 - v of a stored v is the encoding of -y, and the decoded
   entry is (x / 2, y / 2 + p256_comb_h2 / 2). *)

let p256_comb_h2raw = new_definition
 `p256_comb_h2raw = 26959946660873538059280334323183841250350249843923952699046031785984`;;

let p256_comb_h2 = new_definition
 `p256_comb_h2 = 26959946648319334592891477706824406424704094582978235142356758167552`;;

(* (a + b) mod p *)

let p256_comb_add = new_definition
 `p256_comb_add (a:int) (b:int) = (a + b) rem &p_256`;;

(* (a - b) mod p *)

let p256_comb_sub = new_definition
 `p256_comb_sub (a:int) (b:int) = (a - b) rem &p_256`;;

(* (a * b) mod p *)

let p256_comb_mul = new_definition
 `p256_comb_mul (a:int) (b:int) = (a * b) rem &p_256`;;

(* a^2 mod p *)

let p256_comb_sqr = new_definition
 `p256_comb_sqr (a:int) = (a pow 2) rem &p_256`;;

(* a / 2 mod p *)

let p256_comb_half = new_definition
 `p256_comb_half (a:int) = (a * &((p_256 + 1) DIV 2)) rem &p_256`;;

(* -(a + b) mod p (the code's routine nadd stores a value in [0, p_256],
   whose decoding is this) *)

let p256_comb_nadd = new_definition
 `p256_comb_nadd (a:int) (b:int) = (--(a + b)) rem &p_256`;;

(* (a * b + c * d) mod p *)

let p256_comb_dot = new_definition
 `p256_comb_dot (a:int) (b:int) (c:int) (d:int) = (a * b + c * d) rem &p_256`;;

(* ========================================================================= *)
(* The field computations of the four-table comb: the let-chains of ARM's    *)
(* P-384 comb (generic field programs, here on p_256): every let is one      *)
(* field operation, with its operands in the order the code uses them, and   *)
(* the operations are the exact integer functions p256_comb_add, _sub,       *)
(* _mul, _sqr, _half, _nadd and _dot. The x86 code performs the same         *)
(* operations (calls of its local routines, in the Montgomery domain) in an  *)
(* order of its own; the binding of a "sub x (&0)" is a copy, which the x86  *)
(* code omits.                                                               *)
(* ========================================================================= *)

(* Stage 0 of a column: the state after the previous column (the pair of
   points -U, -V with common Jacobian z coordinate W) and the four table
   entries (x_s, v_s) of this column -> the 13 values that cross into
   stage 1. *)

let p256_comb_stage0 = new_definition
 `p256_comb_stage0 (xU:int) (yU:int) (xV:int) (yV:int) (W:int) (x0:int)
    (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int) (v3:int) =
  let eA = p256_comb_sub v1 v0 in
  let eB = p256_comb_sub v3 v2 in
  let sA0 = p256_comb_add v0 v1 in
  let sA = p256_comb_sub sA0 (&p256_comb_h2) in
  let sB0 = p256_comb_add v2 v3 in
  let sB = p256_comb_sub sB0 (&p256_comb_h2) in
  let d0 = p256_comb_sub x1 x0 in
  let d1 = p256_comb_sub x3 x2 in
  let g = p256_comb_mul d0 d1 in
  let d = p256_comb_sub xV xU in
  let Z = p256_comb_mul W d in
  let lA = p256_comb_mul d1 Z in
  let lB = p256_comb_mul d0 Z in
  let mA = p256_comb_mul lA eA in
  let mB = p256_comb_mul lB eB in
  let Q = p256_comb_mul d g in
  let ee = p256_comb_sub yV yU in
  let mR = p256_comb_mul ee g in
  let W' = p256_comb_mul W Q in
  let Q2_ = p256_comb_sqr Q in
  let W2_ = p256_comb_sqr W' in
  let f0 = p256_comb_half Q2_ in
  let f1 = p256_comb_mul Q f0 in
  let sU = p256_comb_add xU xV in
  let tR1 = p256_comb_mul sU f0 in
  let W3_ = p256_comb_mul W' W2_ in
  let x01 = p256_comb_add x0 x1 in
  let tA = p256_comb_mul x01 W2_ in
  let x23 = p256_comb_add x2 x3 in
  let tB = p256_comb_mul x23 W2_ in
  let mA2 = p256_comb_sqr mA in
  let xA0 = p256_comb_sub mA2 tA in
  let xA = p256_comb_sub xA0 tA in
  let xAt = p256_comb_sub xA tA in
  let sY = p256_comb_add yU yV in
  (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)`;;

(* Stage 1 of a column: the 13 crossing values -> the new state. *)

let p256_comb_stage1 = new_definition
 `p256_comb_stage1 (W:int) (W3_:int) (f1:int) (mA:int) (mB:int) (mR:int)
    (sA:int) (sB:int) (sY:int) (tB:int) (tR1:int) (xA:int) (xAt:int) =
  let mB2 = p256_comb_sqr mB in
  let xB0 = p256_comb_sub mB2 tB in
  let xB = p256_comb_sub xB0 tB in
  let yA = p256_comb_dot sA W3_ mA xAt in
  let xBt = p256_comb_sub xB tB in
  let yB = p256_comb_dot sB W3_ mB xBt in
  let mR2 = p256_comb_sqr mR in
  let xR0 = p256_comb_sub mR2 tR1 in
  let xR = p256_comb_sub xR0 tR1 in
  let xRt = p256_comb_sub xR tR1 in
  let yR = p256_comb_dot mR xRt f1 sY in
  let a = p256_comb_sub xA xR in
  let b = p256_comb_sub xB xR in
  let PP = p256_comb_mul a b in
  let dA = p256_comb_sub yR yA in
  let mU = p256_comb_mul dA b in
  let dB = p256_comb_sub yR yB in
  let mV = p256_comb_mul dB a in
  let f1n = p256_comb_sqr PP in
  let nAR = p256_comb_nadd xA xR in
  let nBR = p256_comb_nadd xB xR in
  let W' = p256_comb_mul W PP in
  let n1 = p256_comb_mul xR f1n in
  let P3 = p256_comb_mul PP f1n in
  let xU = p256_comb_dot nAR f1n mU mU in
  let xV = p256_comb_dot nBR f1n mV mV in
  let nUn = p256_comb_sub n1 xU in
  let yU = p256_comb_dot yR P3 mU nUn in
  let nVn = p256_comb_sub n1 xV in
  let yV = p256_comb_dot yR P3 mV nVn in
  (xU,yU,xV,yV,W')`;;

(* The first column (7), part 1: lB, LA, X01, X23, then products C =
   A * (B1 - B2) (with B2 = 0 for the plain products, as in ARM's combined
   table-scan loop), giving the values that part 2 uses. *)

let p256_comb_begin0 = new_definition
 `p256_comb_begin0 (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let lB = p256_comb_sub x1 x0 in
  let LA = p256_comb_sub x3 x2 in
  let X01_ = p256_comb_add x0 x1 in
  let X23_ = p256_comb_add x2 x3 in
  let dd0 = p256_comb_sub lB (&0) in
  let W = p256_comb_mul LA dd0 in
  let dd1 = p256_comb_sub W (&0) in
  let W2_ = p256_comb_mul W dd1 in
  let dd2 = p256_comb_sub W2_ (&0) in
  let W3_ = p256_comb_mul W dd2 in
  let dd3 = p256_comb_sub W2_ (&0) in
  let tA = p256_comb_mul X01_ dd3 in
  let dd4 = p256_comb_sub W2_ (&0) in
  let tB = p256_comb_mul X23_ dd4 in
  let dd6 = p256_comb_sub v1 v0 in
  let mA = p256_comb_mul LA dd6 in
  let dd7 = p256_comb_sub mA (&0) in
  let mA2 = p256_comb_mul mA dd7 in
  (W,W3_,tA,tB,mA,mA2,lB)`;;

(* The first column, part 2: -> the first state. *)

let p256_comb_begin1 = new_definition
 `p256_comb_begin1 (W:int) (W3_:int) (tA:int) (tB:int) (mA:int) (mA2:int)
    (lB:int) (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int) (x3:int)
    (v3:int) =
  let eB = p256_comb_sub v3 v2 in
  let sA0 = p256_comb_add v0 v1 in
  let sA = p256_comb_sub sA0 (&p256_comb_h2) in
  let sB0 = p256_comb_add v2 v3 in
  let sB = p256_comb_sub sB0 (&p256_comb_h2) in
  let mB = p256_comb_mul lB eB in
  let xA0 = p256_comb_sub mA2 tA in
  let xU = p256_comb_sub xA0 tA in
  let mB2 = p256_comb_sqr mB in
  let xB0 = p256_comb_sub mB2 tB in
  let xV = p256_comb_sub xB0 tB in
  let xAt = p256_comb_sub xU tA in
  let yU = p256_comb_dot sA W3_ mA xAt in
  let xBt = p256_comb_sub xV tB in
  let yV = p256_comb_dot sB W3_ mB xBt in
  (xU,yU,xV,yV,W)`;;

let p256_comb_begin = new_definition
 `p256_comb_begin (x0:int) (v0:int) (x1:int) (v1:int) (x2:int) (v2:int)
    (x3:int) (v3:int) =
  let (W,W3_,tA,tB,mA,mA2,lB) = p256_comb_begin0 x0 v0 x1 v1 x2 v2 x3 v3 in
  p256_comb_begin1 W W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3`;;

(* The final addition U + V of the state after column 0: Jacobian
   (X, Y, Z), before the optional negation of Y. *)

let p256_comb_last = new_definition
 `p256_comb_last (xU:int) (yU:int) (xV:int) (yV:int) (W:int) =
  let d = p256_comb_sub xV xU in
  let e = p256_comb_sub yV yU in
  let q = p256_comb_sqr d in
  let ZZ = p256_comb_mul W d in
  let c = p256_comb_half q in
  let sU = p256_comb_add xU xV in
  let t1 = p256_comb_mul c sU in
  let sY = p256_comb_add yU yV in
  let u = p256_comb_mul d sY in
  let e2 = p256_comb_sqr e in
  let X0_ = p256_comb_sub e2 t1 in
  let XX = p256_comb_sub X0_ t1 in
  let oo = p256_comb_mul u c in
  let Xt = p256_comb_sub XX t1 in
  let Y0 = p256_comb_mul e Xt in
  let YY = p256_comb_add Y0 oo in
  (XX,YY,ZZ)`;;

(* ========================================================================= *)
(* The scalar recoding, the table and the lookups of the four-table comb,    *)
(* and the sequence of states it computes. It uses the operations            *)
(* p256_comb_* and the column computations p256_comb_stage0, _stage1,       *)
(* _begin and _last.                                                         *)
(*                                                                           *)
(* Scalar n: k = n MOD n_256; flip <=> k even; K = n_256 - k if flip, else   *)
(* k (so K is odd, 1 <= K <= n_256); B = K DIV 2 + 2^255, so that            *)
(* K = sum_{i<256} (2 * B_i - 1) * 2^i. Bit i = 64 * s + 8 * u + j of B is   *)
(* tooth u (0..7) of column j (0..7) in table s (0..3); the 8 tooth bits     *)
(* form win n j s, the top one (u = 7) is top n j s. Table s has 128         *)
(* entries: entry e is the point (2^(64s+56) + sum_{u<7} (2 e_u - 1)         *)
(* 2^(64s+8u)) * G stored as the Montgomery forms of x/2 and y/2 + H         *)
(* (EL (128 * s + e) p256_comb_tab). The lookup for (j, s) takes entry       *)
(* idx n j s and complements its y part iff neg n j s; columns j < 7 are     *)
(* looked up negated.                                                        *)
(* ========================================================================= *)

let p256_comb_flip = new_definition
 `p256_comb_flip n <=> EVEN(n MOD n_256)`;;

let p256_comb_kodd = new_definition
 `p256_comb_kodd n =
    if EVEN(n MOD n_256) then n_256 - n MOD n_256 else n MOD n_256`;;

let p256_comb_b = new_definition
 `p256_comb_b n = p256_comb_kodd n DIV 2 + 2 EXP 255`;;

let p256_comb_win = new_definition
 `p256_comb_win n j s =
    nsum (0..7) (\u.
                 2 EXP u * (p256_comb_b n DIV 2 EXP (64 * s + 8 * u + j)) MOD
                   2)`;;

let p256_comb_top = new_definition
 `p256_comb_top n j s <=> ODD(p256_comb_b n DIV 2 EXP (64 * s + 56 + j))`;;

let p256_comb_idx = new_definition
 `p256_comb_idx n j s =
    if p256_comb_top n j s then p256_comb_win n j s MOD 128
    else 127 - p256_comb_win n j s MOD 128`;;

let p256_comb_neg = new_definition
 `p256_comb_neg n j s <=>
    if j < 7 then p256_comb_top n j s else ~(p256_comb_top n j s)`;;

(* The stored table: entry e of table s is EL (128 * s + e), the Montgomery
   forms (hx, v) of (x / 2, y / 2 + H) for the point (x,y) of the entry. *)

let p256_comb_tab = new_definition
 `p256_comb_tab:(num#num)list =
    [(0x99d67512b45d04265d8adf6d59fdcccebb1320a172e6388ba23eec659a5bdfb8,0x9b747e7809039bc9218f82b6ec9656d80716d263b5d7550b4a06790f24a665bd);
     (0xf6464a59a485e4a5bc529a663693111e664ac5c9993781ea68d82e7c92efe844,0x3984735842c26b8b5d9e0cbb2c1d98fe11182ed57e4c0f3cab1434cf0525d42f);
     (0x5ede8462fa82d292b9be097a1d8fb381a915cd63ea54aef12108597e788713e2,0x11c2fc8e639631bbdb0a69040fa3cea7fe04baf2a1067a740024f2dd53750831);
     (0xde01cbeb7ecdc301ec4a9384ee20b61ed63e9419329bd2a954e77cc503f81a26,0x6122c1f98456cb3d4bc32eb512bee49093e2c8b106880f982632a9157f8fbb5d);
     (0x4d485b72cb6c6dd50e95fb69dcf6cae2c1d1e3945d1313d8bcf8610781a04369,0x269445153b6a4ce351e30af09495dcdaf516f057f7d4a6edc13ab1458f040c3a);
     (0xd27a35c3e4a20ef3cd5a4b17cbbd843a33760ddceb4c44db54f593f34764fe2e,0xdafc6fa8b470f028f69c8b01eed560724b8b95905f575da37d1ea4693f4daf5e);
     (0xae61b565e242b078f0b43a2daf781b0feefd6154f206046f56f95cfcc5956801,0xb31e36b2d2cbb5ea14634e1d7e1d18dcca6d0436ae4335815623afe41e14d75f);
     (0x506cbf689d4f3b40b7e646cf34781525a9d99b58533b5a4b84d4903020cf7b72,0xd4928259f6264dbed185967a225e709fb521cee9760fbff9264ea58ee4b368fb);
     (0x9b06cdea56d57443ef28518c86ba9cef6a2c30eba0c233d34269a79e195173f4,0xfe1ff3509cd9d0f1c270aa485a68adc21300610441a70dfb9f57d94919436a49);
     (0x4ba514815cf67293c64f48fab5adcb5040a441504d4482491133cf30feee6815,0x5fdc82a2c23b26c7d2f8f33fa4ae356c2db2a869c21a940f666c6cf3e85012d6);
     (0x0473ce02be9c653db7fff12c3b6958fe9b9eaf130135e109a129117955efb356,0x268fed29ac6dde63b81f2d95f293ca598f0b28c0292cf1a45038c711d86789d2);
     (0x407cbace1731a54896d5e9906b8229d4acf79104ecdf305942ea43a3102458ac,0x6752b91f933226b188e8a51f065b8f353d005e14f4c52cb6c56a2a91e62658ea);
     (0x7faa443fda862ca8b114d22591d22eb703cb6259734edfcdb8802fee21f55e7c,0x9114d2bbc4bd0d8618ddaba186df57891fc5d8781db78b5b66ed2dcd0301943f);
     (0xfba3d704e2e17e9d7a9a2e0c1b0952bfdd9c90495b0abe5aadce79c474613522,0xc198b08ac2e90aa6f6e306adbaa7ef344104a8e06d111f67a0dc2d32aaaedb23);
     (0x6cecbc389927cbf7dbaf0298d15288087cec9a55bfec8db4e475193cf3efd40a,0x5ae8c4a0cce3847cc26a02bdf389cf49fcd072d5e813534510e96bee4e7b8861);
     (0x5f76a6bfa496d658c37f7c3d8957667e7224385467f132cac0a79629b475fa40,0x925f64e5264ea56d94afff4d3888b7bae616ee88d772a7cc5844b9a2bb35f7db);
     (0xfde0d62cd327ac79d9dc6c49d50cf2a1417d31edb0661895ee184aaf374636d5,0x4e603dd85c2b19f535c4da3760290a4811d672da6a0b48eac957852f5b56b6cd);
     (0x4339cd7ff9b605b3e37a1c72fd83c2148ebca2f91704f90cc077c770d0bfb2c4,0xade1d9233692b3c234e1f0857658a82696acbc79e6e246ae7d5b3744d69471f1);
     (0x6e8bd1bd4f1418790269e3d1cf9246fd691d1ccc6bf0bdebbd9db27ba2e29075,0x2529373fe800bd75e4c5d61ee9a89f8928e4d45968baf1f4e0f01fe68df50024);
     (0xc2fc7b37836301a54d742f4a9a73729392b815db78d41339d58891ed0a2ff70f,0x1a7aceb79e0febb9ba61fd76371d97641985f6c847acbb632bb81fe48e37db9d);
     (0x92b21fc1f734d4c30207342f724a946f061ed251db11d34ed472ee83d3b5c881,0xc7bf8ee440d3866ccfe88e720c91b94c4980a3d0e36958cbf5c212be1c69b368);
     (0x718dafe0c2abd6f1135f4c7817215b8112199e42a961ae8ce646593548f90d1e,0x41a8f86e4cd201fd62c09e257c11f4e6978516787c34a3797c4bb221476a3768);
     (0x6c6de69526aaafbf2cd57088b74904dfddbf439a2ee3e9d6649ceaf69d1794c2,0x2d68fd046d763b9ec4d21b1ac961a6cd815b69f877586752d5e031cee69a098d);
     (0x7d32af5883a57d5acead8633b55c7cfd90e1d880acced3f7e5e6e8e153a4353b,0xbd5b835b6e74c829af268667f2af735c441d7c3608bb34e1050adca2698ec8e4);
     (0xcb1175bb63145c1743710b54e7966dab20d2664a24e416604e0ef92d8c847a69,0x014e26c5d804efc921e1e997a6e8ee699ddd113806dc045cc93f97d5be51e909);
     (0x71632050510966747b010edd3bb90d189dcd5d38d4f72c380b32481c14785da2,0xacb2badc94ddc6dcfa57d749eb67e01a1ed92e7aa2d92c707f0eef6184ea0943);
     (0x661cc6178573f712e0da4d998230ffdde9d27900def317222126ce6f1259249b,0x4fad3f855959ef87a6a0c89be1eb83dbdbbc4a0b0d5a79c4ce6b6db02fe38aa3);
     (0x60cefca3ffacc84abc4e878419ec67ffbb5e4bcbbed704353eb6e4b72a0bb19e,0x53b1e80f1845b5adff7c7ef73436cde83ed3a32e3b93a2a6f6820c0e9c74565d);
     (0xff751c95650aaa8c69b28c068ac69bdcdeef85421a3fd92363adc3d3583b8d21,0x8b2b2baef2d2f35309b3bced94d5cc3b9c7676875ec954f4e51cb84170aefec8);
     (0xcca6c50f18c12392c32e18e9251120f597b123a77956a4b901b46822df60ab7d,0x9700d43303f49c197e8907fe00bb3dfede20a075bacbb8f6e22980c897abd3c4);
     (0x034492001e1a837ceece5a48ef0955640182be41f147128989674341ef65281d,0x8ee1482b6c5a461729124b95ae28a3ac4a5e604a0700805f2f7f1da7e48f48ab);
     (0x32fdcc86fd0d63b322269d93d2bfb70a4be9dd4ec3c2d731ce2217fe915f1e8f,0xc93f698b371ff880fd41f3fe848b731ca6fff6195f31c10af2586628af321ba6);
     (0x0709b220790cfb54ed2922522746fa714b1e48be236dbb53d2e1f9749a6c914d,0xb230c4061f901ef6a25fa473e425da59ff591f26f7285963640127ec4187550a);
     (0xadd76c5e5162780d07c195e3f2aece2e1ec066fdd83c32c865577277c64cc4cc,0xcc66466aebfcac81021939207decc6a221fdc0dfce2f94ef38e33797943f45bb);
     (0xc5630f60603d841de99b93a50be3648fd1ad1b8af7d91557b103a7ea38841636,0x9f308b92cdff523ab20817079a5bc67f35e9aa033cad51d2fc6b5db8779d4c57);
     (0x60bb06209dbd7895336966de98df420f6405c201e8e7d55a1ed852c7fddae253,0x43bf637039dd68894b39b35c88d85719cfa74bfaa0c87f66816eb95f73e8e3fa);
     (0xdde78176def4bf6fd0f50f1869ed1ac61d2bca339ca7f55971ae81a8911e026c,0x35680a72a4abf0bcbed55b9396220d057ac5454369f0a14ddf461408b6332f28);
     (0x9fe67ffebc8faaef2fea3804d74a88884f3bd6ab1af1478d4e7af32a7ee0c174,0x8c9bcb1de375891bd690184c7181e51b8614e74215d6d1f22e8b71b4242c6612);
     (0xc5af75f6ca6ce1d3b5a99e4f07aa9a28b85facff11d6da5314ae03c59e614a44,0xb3f6c0f8bc5b8a18476467edc346fd759892e58f7d42aec42078e709d1c31290);
     (0x06cde464be3b6b289e9166efe5d679370df7b330a470a22d7dda6a7e39232fb7,0x8c2bab8c64edb1e581d16203a18a06bc832e479310aee229bc5b4f45c17a01c5);
     (0xb16138383f46b0afd3778caed41054c4f500c526cb7ff9bf45ef6b9ac8e4fd80,0x30973be6190c69ca0945bef3fa220ccfc4a3282561ea2d13cebae10f268473a3);
     (0xd2997433a3e99a7401f16afdd2a6da6976d327ffedcb735f75c4c9b7af0c4cff,0x58ab83f0fbc261fdfe6ab9b8ddde532395dada28bb9b8f42555fbc7bd118407c);
     (0x68ea1ba7f2d698c0063e04eb59f41579de95b05b3b8711ff795ceb5f84524158,0x96e1d1d7de16aac77d07b02843a4b551ed6a0c54191866f3a8715334d9159b3f);
     (0x1a9db02c281b8693e1ec634803cd304352774962c4e4a6b1ce969f77e1b5a927,0xb9a92eea82d8fb0f0e7286b2ecc4c0a2aa48e3fdc5bd4b61602283239374c6d7);
     (0x14a38ca1206fae5577df2d1f91c36dc645cea1e1bf16d576af49076607a1d0ea,0xfa400c9e74a6963a8387d4a91b5c5b8ac8d96b929220425f797f48d69b5515f9);
     (0xa15eaf8faa84f1990d23a352a54ca845b193466eccbb3b9ac45802fff6a9368e,0x3e156a4e9194fd09a24e6afd45d38faf8a8aa4416ead8fcd122c66cd4bdbcace);
     (0x356a4b959d87458d40991863c5613e7bafa2f36102fa184659a0614cefb205aa,0xb8ab2ece3f1b430187d016a52243982cbbb588986ad6e6f59b0aeeabb5abc447);
     (0xb293e3766b5aeb74d8018e8c6e814b056f5b16fdd66e3543ee51ae29057daeaf,0x19f7bb792c9236c14e147fc3b32b7c95f3c4907c8dddc535a903fb5565aef229);
     (0x8721e71eb177ea14417c39ba6aaeb06a05913227571027a2566fcc3751ee3a9d,0x3a0def5f22be62032e50a6782719ba1bad2e18ddb243156b74bb4edc8693b853);
     (0x88bf813fe983023c1912da38d4ac9ffba6f5263ad27d5b40588ba1cc35b950fb,0x537abfd1f4f5bd49d35f77eb9c381443dd3b94b4119619e34fb094d330dc7920);
     (0x854c719ddf3fb537860a8c89159ac580f653bc59426ba7715d912a4423e94f14,0xdf41a87311af7affe64b940460722daf16f8010adbbdce35a66820550b8b3871);
     (0x2fa3ad22743e49e57a6946ec343eae638e4f83a8ab8235bb74c291a70b3239c3,0x44476968504b42486936f074319d0145ecfc8f3eeaf725f5aaa73a01881c3b41);
     (0x14cf2ea287662280f4479855a7b845703f61e25f32b44e075eb52bcd24158278,0x1efac58b9d37a56f78748551c40623ba86b77f7a575481d68ad7491ab122d3e2);
     (0x3f1cf22e55354c2bf07a350deb3847816efb9e003ed47bb9a4a563224222e398,0xf7abbf23d9a087b73d507f3b337e749105c65e8a822384b75d599f0e727a78ba);
     (0xc6b1dfa9967e590807d92202d145c76e5cc54ed82f6fa8e75acc040d852647bf,0x675022d5a23af1da8be11222405617c346732121bab5238d2c2ee8a2c8825533);
     (0x4f7f03c5e58297367fff363bf5d1492d9efde2b9f4978a2e94c02318ed2e18fd,0xcc0fa829f843bc7c99aff818fcda088a7702a0165b5fd00b458323f745988887);
     (0x8a8796d6f0b4782ebcd3c3a3ee58cecb1dbdeb0230f7933df3c59706a29ff69d,0xc0e5cf1b547329eb176a0cc128e18f4d7080d91898f5369e70d4c421eb1a2301);
     (0xb898fb68c8284d2e80b914d118523a467f112470bfce6b9cc2752a916ad3eb32,0xec168e695b454b06b3008d8b8af2951eafcbed067d477e7bf2c2d33c949366ab);
     (0x592aeddc4913d4daee8b23a30357fdbcdc703df1bc7d666e4ee4e9eb4f99178c,0xcc8a98dce52f779175d267c204ed59f60b8809889260208b8dff998f1e2d261c);
     (0xe6c572501cb6e060d41428bbf183b334a9f59126267b47301a0807123fd34a61,0x0704b681f714323873ee0dfe836bbb79dcdee43f3b2ac192edff1fb29ab2b621);
     (0x57ab172692ce0d84d97910bf43c7c8a35de8495a8c6dc5f34633e32ca31dd08d,0x7e3088ff181ecf55a975732b083984df539d73826baa8a025f85bb0e683dd3cd);
     (0x66f4ee9e945ebd35e7bb7f6e7fa8de42e5efb7d58595725962ca31e84b07a195,0x63d7cb391bda934552f373b42216892251c6d82a770d56c06866d29c0852941a);
     (0xbe23e2404e59c77864900ef6825f5fa97fb2361a8a4e00cbe5f773e9b672eb86,0xf901925af2f0cd06f807abcd0cfd976c90fb3974941b474fdece723f0099ecd4);
     (0xe49cd0641e0ff40ab78029ea365e33b1fa3effd7223db834930d1a7bd2cb5168,0x082fd228ae7745d13f73e010183f9b629032a1931e6f054a45a59eba38dcc333);
     (0xac8721e77129e1991c2e76710a7461bd8d7b0b49f1fb56c416ab1d8f54668d79,0xdbde40242d040e6b6e654e1803ceb5309597899dc21c7b73168aa83559546dfb);
     (0x6c728b77b1c4210138335b8d2f570a5f088ab49ea3e3eb30d94349235299748b,0xdb660889f8c91be2da2082784db448603c679a6401b0548fc31c344e21359f52);
     (0x4d4ae43f0aaf9e624adf87dbf8e333d7223c110bf47c105b5c8adc392189f064,0x26ed1957c0d585fa1ae9104d1d1ecd43814e64d1eadffb2f50909a3026172fce);
     (0x9e4c2ebd3483af294cc0200dc5c967ca0accd1c4d2fdf2f316706d0080b209a4,0xf4e2d164dfbc11af366952bed1447dfc2c5ab2f4a49be0704330ebaa6f2db2bc);
     (0x36e28b3d43c84209265de06f3135987885a61bcbeadebb19b2ab02a729452741,0xaaf48b7945eb19dc9de873f912281555987251c60d43ef26909344276a713d5d);
     (0x41a557586e84e96df3aa8068dada87350508c9f5a78f61e694b963bb693ccc00,0x7f1f65fe3348df49f9e89aae1fe27fd3f15a351e633e58de335961029c192b9b);
     (0x0ddf75e2ae2e4843b49cbdf5b437db3593cc79dd2ec44c7859ec9c8fffd12bbe,0xc36fdea4b7e8a402ddffa35cdaee66c1b4ef6f1ff8332e04baabf8a069f3191d);
     (0xed2ee66319387c28fbda991bf7b4546fd7c9b23eab25a24fdcc54640f69ca1c1,0x93a02e71c384d504c1bc85058d7ce6617342efb80bf5a2aeb62435a644d66376);
     (0xd4e6bdf4ff2cc37f668c0ec0cc173447d2a6aeb7262198af4b2ec1b5175c0003,0x8de6ac3823d87d5c09c80c0496cb352251e76b3d14b9d96d1c6a3bdde3ec61e7);
     (0x9eb0ad7751eb7592e2cf94556feec1c9c42606bcec8a202f23831d7fb2546af2,0x4355a4ec08e35d61651de8fe035ede5ffa2babde6e4ebd9a23300264cba66576);
     (0xa1d3ca9715d1184e845286a14709f903d4cee877c8b6fc239b40dc17b10e8069,0x6fb4af18b93c9875b8bd54d0497779921273d97744ac598cbb387d92bb83484d);
     (0x1532c6fb0842129ee4985f3bee4d9476477391160c009c43e9db489fbae40047,0x646658e5fdc1fea75b791ded5b4908c7d23e4b8eff7831f82658c364108ef338);
     (0x598029d956e1891e5ebf3f4e772c0bfa23bfac6b7a38fab920ddcb831b1e0e35,0xee478480aca609c03f2324d93f1fb6f43e71614d5c4240586f82b6b9f316ab07);
     (0xf7991077e786184a14a92682383934b7bba86c0d76c76bf241f442d573296f5a,0x62e73e9802220ab288ae3aef2df72ae77e7cfc9124daa0030651e3149e0d5c6d);
     (0x7dd59bbbd1da99d1836a62a16bb731ea192a4711b0f995331f1d1e1e724abefe,0xa93f54d068dbe10606eb90d573d68e72738e30c1647cdd1554b824cda693d2ff);
     (0x63dc11a65ccff657583d803bce8f07d6b698a6182e454dd80396435d57bceeb6,0x1e8a65e18529df3328799c932096fad071663cb62c4adaec86bee42487b1e210);
     (0x01ae8df8cabf670c59b14e3e568211c7ed7d63791ad104652f3b4dd8410acfc4,0x196adf8bbc0e6844fd08675c18383ed4d1b42b380a35b60d109460b3a404d53a);
     (0x7b1090c63d660750959354f5967121921987b19febfd4c1b915423f07d95dfa1,0x38fb1f2397e8824e14d27a28bdee5a12d3356cbc380fd2316f49f38215fce538);
     (0xc2de5bc71cdb49efc106e0b83a9861f05ee1276e66fc93dc99a1b855f11e6368,0x317d7d38743751e6b1469f5a5cfb98c71e9e7531bb6efe635c1b5236ee23bdb4);
     (0x2c7e9d13e2b7d76058accc3a597c2db2728b17ec6d669ca25bd7651fcb2fcbac,0x75bc853a087da9dc29f804f2fe8bb470eb0ca0f88f4a1ec0174c3e13535696c3);
     (0x6c6dba61f8eaf51b7a6cd778c33aefa5307137a377f0ca453c83872cd482b5a9,0x80a5fc8b8a78341cdae59389e32a3685ff7f597efa98d0289a86fab274c228d0);
     (0x674b6d1ef67f430b4c5a8ec9c43b103e9a2a8e481bf62b552eb9125cb9946cff,0xefb181580f2bc391be9e15224e83dae682560505021f7d91fda9ef3e3ce15afc);
     (0x9f29d55e1a18aaeda7de48aab870f9a9806a1ea44bbe636fe6177dab8cb99952,0x3bec8c4e43d492838fd3094df159df153562559690d2687f55083ceb912c216b);
     (0x2bd35008093b9a1ab579a78f025af36400e5c5ce317776e10a5de2e45886726b,0x3b8586458414c0886baae4d43c8f5cb35ed0e0464e15e03adf4e397212e0da5d);
     (0x17fb3801c8c7da0c9fe2c961d3455d2863f12909d72f5cfce9a5ab00f928d909,0xc289208bee031ebad3a15e04cbc5d2f9a05e0feb25b92ee8c22b2d145cabcb98);
     (0x9948be5ad6b1ee9765215538bdf9e537a1bfb83e865a150994a5532f99abb003,0x0bdb42ee99950cdc273780051ec3a90aeeefee4106b5074563e990fc1ef78b49);
     (0x3195e8dd82d1b2ec24e80968639fd49e98b6e11f9968ee2b9ad85fb611b0d747,0x122d07b991870ecd47bfa06052bec3cfe15626fccd87bb5bf36a2766a8384caf);
     (0x1a9ed1a8e78da5d3db9f0b86ad4668ed0878e2a09381b12966df80f57a37ed21,0x05292aa1525abc98b79cd4aa88a488a7879627320b8228d8370cd7d250fd4b2a);
     (0x00e89e4209281c17872cc80f06370e998d960d07c7e926ab5697b0696d6557fd,0x58f4e99681a18a9d1ba07b2701d71e4053cda94253ba1482a60bd462132940c4);
     (0xf07d83e8f4b6d424deb8f02bf5fb50b7bae47e07b6ad6e52b77412c2e045c283,0xd5ba60e50bb67b991a70f7dd139f839ebf445d802f6b220b5dcf926b76013c8d);
     (0x3f99482ddcd3a067314a6bf2ad47a01bfc517bdc5df25da75240bbfe03bdeb25,0xfc05fda6c28dce9274fa9d8d51c7e8a2a086a7f34225928df067d1afa852a177);
     (0x6457d098820912a239f9298739e9976a2f9cdce9dfe81d506b02255d51b88527,0xa8b4be28188a90ee53c2f76412f3e487576d2da76e583f9fa955dde69fd1cfca);
     (0xa81fe557196cab2ae0029e6b17946a5ee951c2707c11314989373f4116526c73,0x6b328e6a858de00fbfc742b4e94ba267ba369635595eaee53f7f4cecb0b0841e);
     (0x05c08645e077c5ae57d2a1e279aea36f29b10e96fc0b4e1d205f55ab3cf533a5,0xfcd162dc649a9295be6779bed41995435de5eb8036cf34db8b70464223702803);
     (0xe61154b5f7be689a85e458576e28446f5a72917175b425f9b457c73583733919,0xeb83cd3c65311f4145e3d89bf9cfdd73f9cab49ca74e79fb887e46fa01d1a529);
     (0x0fbed2c84f53de7a2626be986dd0f8719e0689f697e3905a9ac32a890830da21,0xb4ff8cbfc156869a2f3784e94f0a7f9c3b5372e287034e4721d3e1d3ef1e278d);
     (0xc1d97e367784dc0a7ddc22936ba8b4a85fd5c6ed92211a72fabc12804510bdc3,0x3317398c6bf2eeee42fd37dcc9fbbd788a22bcf18359046ae01524e88cce7a6d);
     (0xc28fa3e2b94228ebc0dd536333a0af8032ceaf29acc2b5b16207de770f65ad76,0xf7879717745559f13441a53f3d14901f1562506b4581a8dd75c9c14b3cc57cfd);
     (0xc43787485b44194c08d22e823e2ef13ab6648e54122f77fda027d5c630b5acb9,0xe8f75dbafd36450d8e9184a1a37acd787721094303018fcbdc6da82bc6d6cd76);
     (0x3f95fa0bb71635ee1de855d5bcc2e9fc69e1414ebbab6428c3e91676f05f5e5d,0x5d8a62c31c3b81aa1015c58c32a592299c66aa706ef0e59b89d8cca59ee4e87c);
     (0xdcb59ab4fa3d23dac3b2cd74da62c358f88b2d1b4d19640211aca03a396c0be9,0x0a721809fa88c3ef4ee62a593a7652fdf9a515a9a05b1e072b4e6b7473e0fcd0);
     (0xdff0dd23aafcf25e93c5797916a8fdda629ee691b0981c25672c7aae80684313,0x603bf417d93944445b56b28825dd388e9feb61db131e74db51e818aeea42d752);
     (0xe6962dfd44494e2ca411dcf5c7e1deaba2231458cca5cea287869609478879ed,0x78f5f625fe752768754666a4fd44ccc356fd1e4e9d1c0057639cf21774338a53);
     (0x90a0cc92b2a5651421101f0a5d60c97063b2b86b2583946b2cb155705c381a98,0xaef434aff7a72ed834c2ffd4c23efb31ba8ea83744e3f182ee1e2e6b258bcdb6);
     (0xf4df83e2c81fc172d1b01a7b709e8e84df89d372e3de8300b51e34f8af33157e,0x81b060a183f88e6b1d7a10d41a5e205a87e2f2cb13be2d20801f6ae30e7cbc3d);
     (0x2ecd5956a58da787911ed8a6538f1c364b896413c20fe58c195b8491e50e8fba,0x7b34cec5393a1391bab0dc482640622d07a319df40edfe642c3bfce6c99edbae);
     (0xc69296eb3c48b21f0fc1fe06987a74f4b571a995ef6f43923149bcd3aa743899,0x9b33bd75daf4db1037775342dcc33605244bdd7b7aa6681c6a0822d325bd728b);
     (0x8a67ee30d184cf9dc414c015f7692b53d46f809a32fcd5a71b76329cd235ab7c,0x83bb422c9626a308268dac00378bbf9119ff5d62bc6c120b149ccc6511b48d58);
     (0x8b74f1af6c31708c7d8f3ec8afed22ec5cff52bbf23dfba69a754dfa721b81e1,0xa419981283a70638c816250da25a3a1a63538475d20cbaa3bd415e4fe4d04202);
     (0x39a35a23550e87e0dcc5f81f662194bbce9e95f70ac364c8436770aec7cf3159,0x4385a23fb38c32c1332086c1f849217d909a40acf28d18aa7782a1529ae74c54);
     (0xd1a74a95e0aab4a74d640bf9790e41ab97b2eae816a07c2cd2ddc0dc63863b55,0x8d201b6bafe7a9ad243fd9fb0a234b5242d175b17f63494d4dc0d059a83d5342);
     (0x68fead10201f1d609c5080b22b6a996fa2f3fc4223bfae737c2fbdfcd2d246bf,0x791006f768dfeb049fd1e8da6ccba7bdc858991c6d3b9df83e208e8be3a7df8c);
     (0xfdea57530f8a2acae838f0576dcfe3c06a6f4c23022928e8655347dd79d6ad07,0xefe6ff1328382948e2d130373e2bef10fc86ddcb18b4fc4f608bb6d198eb794c);
     (0x48e7d237cb126750547f947fd8f8def35b9aed04f9526536c926e025fc443039,0x2cc9ace9af39349323eca24ef2b7c4c6796362273f560a2ed50b73d8083281fe);
     (0xecc7d2c67897a0c1a718a928d338cd46b2f5e9090ac60ccc9beb3c77ded52b5b,0x5defa388a041bbabd15ef2725fb2e86386b70e8b849834b0aee9968f77dcfb33);
     (0x57b9c9c50ce763ea8d7e43c00bdc695cf620e507610bd2ed5d9555ebbef499da,0xcc1a38b6663e1d2c7ee8a71d33013543fd24f162543cc366ec262ae571e24db2);
     (0xf7e6e35c6d44752fac53291146197666fe469fbd72ffaf0d487580812d3c5615,0x8aff4508cba627e0f3122c68cb703f7388ae04c539d270d4ce8576c73c56fe14);
     (0xed66f6486db53df2073ef1b15dc402c57852d69b6fded5809ebb146c08456212,0xbb91c4c404d9aed1047dff369bdb9d469345352c855ba43024a6c6ffe9e2412a);
     (0xb2aad4cfc0ff03d02266e5df530ce48680f7211740f5b4ecc91131db1d316f19,0x76bc77a8c877881cf1b1284cd32215c4802e3a898c76dda7170c1457db21e1aa);
     (0x9b3125429fde7dfd35812f897c50d4652ceec8364e9f1c455ff3e37d961db776,0xd7bf5483aff8a8359f076c4d0e7b57503858fdf0edbcf78dec2d3bb782e8ea6b);
     (0x9ba7333f4f305c4f3f98c464933cdabbb30922bd32919a60cda308da6deba8f2,0xa3e1162f75bf03f6dc942b6b858ab32c8179000890d392bc5b7f95911ae81453);
     (0xad5661117292f5c9db035af87d00993fd11730063b65c164ae59a5128d83a96c,0xeeaa5a969900b8eb304df727e2bbd5acb9e909963ef81ea503f3f8abeb2b8927);
     (0x50964d1d2d9f2d1e20d564f7ba89ca9e9d387e4a837c1b99a7217cfde9270109,0xab354b381bbbac3d1d1a62105aeae4c612f419fd7aa7bab1e677e265cfe0ae27);
     (0x152b114f8720f9effd4e2f3d4e257a1ddff307b2dd9eff1053bab6f48c86d656,0x43f0e1ed388627595b0ee79df6a249f497180170fe5d777280c66fb9ebf222a7);
     (0xeb0ca16cfe3cd17f3542f459e242d734e179fbbc91180947a7dd5f1368a03912,0xf1c191814cde32b55c2161d3e46f04bacab0bb5e456da6673f71e489ccfd5884);
     (0x70fcce0aa0873ca54b676754a7ba914f63b7730f4ac8cc08590a03827186f4bc,0x30a4cb7d85606652880e9355bd4768b5316257a6248623b5dc28e21362bc16d2);
     (0x73ad778b74e16dcf54a6dbeb806c696b0d766bff76f5b9571e4e2bf2752912f7,0xc11eb651dabcfc5bf928a3a846f3d08bed16cd3cd2cc28ba0455316f66db988b);
     (0x5dd7c8a68ffdc8392111dbef326dd5d3dba9eddaa184d1645d7551ade76483be,0x18c76520fffe8cb7d219ee66f9a5e25cc007ab37374c37f24b4903842cb8a8b7);
     (0x3d50264b1688c27f971c5f7b6b740b9385d54fba35f8a64c2dc808bc04f0c050,0x47e4ea7018b2a06701070b835410a04c72c201154830825270abbcaa0830adf9);
     (0x1a74513787eefaa1ab3ff78c3b7d4b4ae48d4937460b7dac0de668df3dee4545,0x1efa9a11832e66d6ffb44bd735715db43e6f34b8804ec4553054eadf7b761089);
     (0x026dd1914a5536666001449a270e55387b70a15b52ed16b6d13b7d4e3e1d6c2a,0xd1010bd97ebb2d1ac4dc9304f018f8855635bb6dd178f43d0972267a7e6b186d);
     (0xcea29e985e894f74ec458262b9fdd1ac6ee1c2a397805f2d07a62feadc88e535,0x5e254448271f9fbabf8f91fa45bbabf56c68816705e3ddd97ee21ebca5638a88);
     (0x54b9124edb2fa79d9c0ab41df997926655f4f4df8418e26f4ada0e0ce9a5f66b,0x085f6da6a78e5c1086823fe6760d51b95ff86dd6ae06bdb1aaec8a712148bc60);
     (0xed2f4d2bb0081dbfb2555365f861c4e41a2488a8dedb66dc442d0f8afe9f6360,0xe54afee08cd048dbd75d08680b75c61bbe805cd97fd90061a7a87cfd7d3fb308);
     (0x0c987fd69753dae80be47099e4124d4142945c59f36a3c238b344d8c47a0c183,0x8cfc3f313eece9b74ad1aab43fc8814fa1a466f27d1dd4facb5ed9aea3051ce7);
     (0x5c72a1c48c56a4c57451937f5f7930ab4ab118eac8568c36071c8cf58d8d65c3,0x95c4bf0ba354deb018db800110f494602bdd18459762eeacbe143377f39efe07);
     (0xac030f471b2d716fd743568820891e756566fa52edce4277b6d889c174669c90,0x6d89cf350bd2098dc0e3bfe21e733665a9144b269559b345326611a9808b5869);
     (0xd2101c1989f8090ea2cbc4dbb37fdd167fba15c00559fba37af804b72aa46b91,0x65dad1069af7afb473f1338421ea71a2535d76db13145014661eec8129eeee9e);
     (0xe2ac3d52febf618974e8a11feebb42587c00b7528d169d4a5df51501ff7570b9,0xdd9ee6a59fb1ec52e5def6f44ae2787d79535ba2f7cc379774d88db648eacc38);
     (0x6f3c8b72bf92b6180365fc20d200d28268cb96286da7bdd102ddb5cda8656c16,0x0a67de8fbec59efdce17be17b57a5f04a9892c4210db7f21ea85357bf0f4c660);
     (0xdf690ec095484f6308e37dac645253acfc8c89b7cdf522dfa547ecc4025cf688,0xf0c9b6dc7ab88d80a7474c94eba7446cac11af859819c889b37ef332288d5c2c);
     (0x1eaa0e42a32a6a7153b8e13b91ba06c982510c17e2460890552333bfdfea8c63,0xad1e18cb1e96fb502c3015df00f5510f36b5559c010c3b6b7b62056809eee0b6);
     (0xe669e9f138698d941d7fbdcf4cdfb52e3696023faf61268040a645cd3e604a7b,0xf6a864e8972b9d8cae4aff5ce047b48dd3e410985e470c4aeacc4e413e46ca54);
     (0x1ea4b847a426817b6747160f537e2d2dd848d5e8b441eabe5101379f40f4d282,0xe66b3045b6ddfc4df0808627ce7a8446ee1c1dd1690c884b0296f044035daeb4);
     (0xcd278fdde0c80e3ed55021293656c5084d5f4baa560817f289bbb8cf44ea98c0,0xfb7221fcf4bbf894e1ef7cdcfcf656d174588d426d9462851b3375264fdabade);
     (0x72cda766d5cc3efeabf04601e4f88b445f34c2da1e4ba52696edd5e92b754db0,0xf55b44bb9cc45da1848d65b78b5984df93fce44321ed0503c70da26ab47a4b3e);
     (0x433e33afa61c340e8ab317753682e842ba5b7488b78e13c037edd0f00775312c,0x95f07d032f0e9e395c28e184a24f3d2a53f14db3e3146a1071241f50b45b8fb0);
     (0x8211dbea9681f06e8c031efd61b689a051210433624f12412096f145234b1fd1,0xc3a819b2cce38614723876e4c8c51f649240505e4b63b8a5a8177e9dc6029600);
     (0x52609ca015b7b8af8dbd854f6e3f5c539766c79bd5c3bf9f658104bb4dbf7e14,0x99aa730be4f506fe0d9e83104ef3f85414c97e88d38a7d28d2c021fc8defe246);
     (0x3e7a8b1eb49f9cf32e3a670d741c8c69cb6fb2f951ebb3f1fdfddddf2cd3d445,0x751d28ba5abf7f17bf95aec27d55a056568e77cd0da884e512578d94af00fa6b);
     (0x0b888abadf679b5ad5613067b973240a4c183401d7772d534f96daaaf23c3c87,0xbcef5c57489c50b218cb653f193eda91397c3d376078075f63326c359083d78f);
     (0x653a797e4e8c5bc218f221c9451dfabd68abbe892af7398903651fcfc0538ec1,0x2e536397150d915b5cc5dab91afce1181e827d6f4139bd9437db9433facb1c10);
     (0x390f479564e70ba543f90cccff255a27b513fe514ecfee2e90b05c279a181437,0xf870278066cc23785f0b34d04c51ffc9793e27ec04bb535b0cc77ce723bccb66);
     (0xc4b8c1370824fe4421746911237301d4d6574adb64be64ad7d3efc50059d3c53,0xc9b30c66e634e097df6cfccb6bd4b2c09c7a2ce98e77d4f651ff1dd59048fd29);
     (0x463199e66266d313dcbd299741aae63fae697a2d1e4480d8a429b7559b54a923,0xeb6a4c52761db7dd4cbaae70a5db26a144436cdcec6eed0b79dc66901cff05f3);
     (0xc071e9456a603e8abcc740024ba3fcd388d2590e79a1edb196a8062fe91b6d4f,0x82398ef0fe1b4a008f9fe26155179c47c84c5cc282a82d97d0433fd2f616d931);
     (0xad3597897ed3cfec463a927a3a653e29c63e72c230a6f6667de435b31bf53dd9,0x7147904e02dfa16c59971dcd6392bf8a2eedd7a532f67fc57720970f9a9c069b);
     (0xd257f3f341ad50ebfc9445003cab95703839a2319995cff7fb300e51b2978f26,0xb57219dba8b89c015dd9076f6ecd39c3150dfb04d8c997e915162e4d3bd1883d);
     (0x4d601ebb9c8e036e8e7da6ade2019f62156bd0a9d14883d5db1e4b07af90aeec,0x5c31a55d85fac4fac26ac2c2bb36c669b67195a1443235e9a9b1bdbc17805d18);
     (0x000e7d6d4173f9ca74f1ea5e9f89ff4ab2458dc09e86fbc2b53dd2b4e036a126,0x9c407c89ec4bd516e96744b91e0b03a1b209ed28abd8f60a9b370e2da55bd20c);
     (0x11b632278fcbe2a0123362eb92c4b0a8f50c8f42cf9aaae4acdb6a96b44f3133,0xc6aac55bd2414aaaf1d4df32250dda629f764906ef334095deaa20d6d0705e4d);
     (0x3899a02746b2a64ce51d40120f87cec770bcca6df1538ba6094389feadb9f68d,0x1346bbae4a8bccbd44d50b83884323efcb66f6bd1ab54c695d409726789185ff);
     (0xef5b1f369544494a75287cf142515fae6dca8ff156bc6f93bda99b5e72091f0b,0x1d8cbc101bd5df76c2148886ea323338ea848b05f77ee39d0ca3baa1f0f45b09);
     (0xda908c70fb3c00232a1043df96be4f9ee3b266ab27affcbc88f047e8e7f7375c,0xe6d8153bbc6b7c5b027ba0a764aae62ce6cc399c9bb9ea77af553824ece34be3);
     (0x75f55d8750531a952dc75c23614d9814fd13830488b3accc9564f1534a918986,0xfa1c4242274b5801f6755bfb3548cdd8fd530f28bd85863dbbc1c8ede285b7f6);
     (0x9bf3d985f204ea0cad434fbc1d0cd65c78cf0bb68769365c538bb37fced296d4,0xd21a184264286a8ca948c30728f2496e63a52ab8ca07b509826cd93773732736);
     (0x6e8a39ae019cf634e232785cbac89f9beff1671ed3feb7611ababe9d9aba45c4,0xc825624a6a1ee744b9eb2c28aedbff49174efdf314ac88d1eed187ea5834d1bd);
     (0xa2a19308f57de2249c4674262cb5b102e24ab637a3e9b6cca69d272dadc92504,0xd9b2971786072b18b21ae4c166c794afe4a0d8c10b9931f97c11c50c788a9dc7);
     (0xfbba4d167a2046e9279160b1159376d308cb476000429211ffa9cb39f69ea9a9,0x2439bb67b24312c16abbba17d1ddea42b15c1aa36a7e6c4f6b83ef42e7b4b0ff);
     (0xb5870d3e9e655986a689dd60a01011dbb7a01ff6280f040c01bf62e5b940586d,0x7368b13e21098c1b45278ebb99b514baad55b0ab316a894bdb56f84ae169a2a4);
     (0x27f7b76e488fb8a0393b42c9cd0537338eecde5c7b9dd8a33ccb64bc7b2f8fbf,0xfe3f44dcdc4897f3f9f8d9a64c1322ae0d55188606691a92b47703f1710e7af6);
     (0x2b56b4d6031ef8f7b307723a54dd367c0446dc2ce52f0862a78206dc81f8a3e5,0xc57f352474c1cae4795d345dcc225568edcc006b6bf297e910d4243c7224d81a);
     (0x623749dd6d168b78cb0ea3f20f413d22de1063a537f27d97004ab687847072cb,0xe8192e8b5c8d7f7f74b4e96bf8b01a366aa5ca7f6fa23a574502686ad153642b);
     (0x20fbdf39a36b5645d38b3c904dea7f20fa87f3b898861b58fcb718d60ee975ad,0xbaf75e657ec1f79dfae70dbd0645080602263f8c0fe69078bb3576f4c6945592);
     (0x2924919d1a7477e749ceb2f91e27b408291a6d4beeda0f137556db27e1ebe90f,0x0b9c32580ae5587d5e82eab4bec344e2499efa9922392452eb5fa071f22a0156);
     (0x8b599946b874644442db89fb18033bceaf6b87ec313fd69481c20d36d54eebdd,0x9659dee720b8d4655ef72f1be028b8781887f8c045c4f9f12987a1c4f8b37110);
     (0x58dfd3cfe4a1fc659baf194e1244a1b46943137ce1b85f2fe25388d140583ae8,0x2c18c7ec39e10564464ee3d777b5382467d5e5db58c0941cdbc595cdfd5be593);
     (0x962d8c30c6849750ca86e56b555d37df71fc3883f4de3165828151e817007378,0x1efdcfbeb137c87d95d328be29d2282ce7a27df1df0d3a54a35292813cbcae03);
     (0x693238ec57ecf0c58a91a250ef366d1d43f29a8750367c777e296c23e324176f,0xefb855e25772535b2875446dba15d9c5f8db7451e3dad4748d639cdfac73e044);
     (0x5da3a3f7a0c462f93b9b195b74feb7a6ebbd92df6388d7c45eff7b8757cb62c3,0x4886693a9abf43c2f333c94d8f5dba03dc17c4fb1bee1aaa05fcf336b3712a4a);
     (0x7772ba3e7b64a03fbecf3fec734080710a8e8ded2862b955553467d326e8e360,0x67ce8b0c8ece86dd62c5ee3d77a79cb47c48f6b8cc41258ad934131b4dcd3c28);
     (0x1243af5976e60160216c0fa4dd47bdbdaef9710f2b6f69c0fc8132fdc9aab56c,0x9115df8a8a36224113242202339921261be76a7dacaae7c02df80bda1808da2f);
     (0x4ed310b8edb1ae6c5ae7d6f9d0f9b2ac420ab07530c9e780a7db1e0ca857722f,0xc1e89b3a0d5ea941a2cc29fd02fcd785dc15295e938e5d85b32f6950c2b5e94e);
     (0x652c543c0f96367255ac655fd97e0b9159ec258d96032e91b38c2b8363b51dee,0x24488b972cf7d932e3d6a4a502c23530105869f924451de77f156485cc21cf97);
     (0x4419fe06d10f6d7a49beed000706ac309b261c78578927c138125415c081cf1e,0x8d52e3238bbfebae0af7f5d6920414f3669cdce02c27ce63b5d1a175d12418ad);
     (0x9147e12cd5c6ef4ebfe406105313238d9e37c51f61651795fd7eb0a8a0541f44,0x4c7904e56ce6e193e19e573551d2f6d0b42939b1ee100d590115ec37bef9122c);
     (0xb145e242d3e1e358d786e11d4340fad8073e2da5e30943565f915c14030e0676,0x91015b017b6c0d02dcfd2d88fcbafc541f48809403ccc91ca17984bfe81abad3);
     (0xca071e4323c706eb73600466408d7056cfb99f9e5ff29c94b1299bc5a6aa5d49,0x8287e11dfcdb9fe54e93faf3f0bf523b27f1f4664bf362ae6a956913c82f7c80);
     (0x0ac9cfaef28f06982a0ad27a91d022d823e006424ad6addb379752733afa1ca0,0xfa8e79275507411142322c9a885b559c370da24d44c361e49eb508f62ed14363);
     (0xc78772e392e8aebaa8bb7711cefbfcdcc2cb05421660584dd04036c28affec31,0x8f237210fbf5f778eac2f69e25de9a473540ca13829b8694186e84366dd31ef3);
     (0xf75014c319b760318afbcd787a0de7aee6a208a71a5340e01502a92e16d62676,0x639fdd25256d2ec99eaf42ea8d711d1fb95e1e615f0bb73d18b9df598e6d2e71);
     (0x57e8ff5064481c40b163cc7a5ddd1ff27fe9971857548bd848883c0d02143de7,0x07be3117fe20cb7a9c3074ebeac5e688f7d4a785ab74089c2fc38e794cabce32);
     (0x781f922b3a0f44dd2773fe12f7011ee01d97d53a64b5e9c7e3e249eb81e4c2f6,0x031c56027e72da1e7dd998964cf17da92fe2a54713e156719ae00f1d67c7c36d);
     (0xf3f6265fcd0f35424995835c17ca6af4e1344601f7e63dc35cd678732342cfb4,0x3f0b8e371ae734b5844486f4f108009d3e18b4945c469f312d992979da88fbdf);
     (0x0cf72f20ccbfb7c3af6c9e0e1a1b5a4e006bd03ec024fccb8f7797f6bf7aafd9,0x712420b27bccbd892fc7cf963fc1de24d0bf86080e3c89357f86eb6db7a0b0b5);
     (0x728684c2d5b35fdfe7794d4e85cecf89719c71c1ac97a3360b94c2ca5e2b7f53,0x7297a57de4279aaee7677331282af357098bd26971c9561057de42083decf247);
     (0x90ac54c29445c944715940aba82f290c7281f0c8eb8e614137b6f81164f57f98,0x32750902877d7fc3338080e83fca5b1e5e435f28631c6faae1f15a53b399682f);
     (0x93e663dfdb7270ddf88571f2c9c3160506831fe413597943cc6bb21ca8390a8d,0xf80e5d85f503d6dee9c0efe3999b5f8b6d71456e8d6767c6b568fb1e6067265c);
     (0x1ddb766586114d9d08e735e8be6b271f690a9549707ea00491c4b942f020b018,0xaf01b6e83101ff5dbb72b67649934b8f38993e543f7a4a38a30123e375015b12);
     (0x882dbdeb242e51d309dbc6366854c52af3c3ddb98c0ed1ad8921914e5f0f1068,0x730678a50492a4c9d67792607882d81fc8edb060e38f99d158b25ec339ee8572);
     (0xdfe2e70d633c92ddbdfdea272bb5005d0fbba970f2b4ba1cb79bc9ffbf3c9766,0x35007b8eccfbc2a75b49227c1f4e4f8e700cc2bc1a8147ed307816e2fa0cd1d4);
     (0x81740301fc3e8e0530fcec9f9a40eced447c1489898fdbc76bc8d38b1fec022a,0x967ca4ad9520056abbcc991db838391bf74010e602250b99131de79e92a483e0);
     (0x26fa8e8ee8062ca63ba7c58f497fc21d3fac8178df5d327cd13598c14dee347c,0x84fd600be19e6e4296edd549e394842b3b0bed0b68fec843ec8d2c5e3067678b);
     (0xe8e1a3c0948c78579c0d4f9e7dd207d2970945393098049665999e707cc803c2,0x13eb381445bcff17c0189aeb61c6499c669d4adda74bd732a906cc9d0943794b);
     (0x690d4b8f07c4aea16bdee80e6049dd92fa4aa4cfe4825150e079c9e7755d017d,0xe633833fd7b5d689b0058e7b4462c176bdc51c73a5aca1d6f985ac30a744b0db);
     (0x6e465c4d33fb5d98df9d4286c6c5b34018c954fa6e10759e5baee6cb2a2d8bd9,0x5096f09e641958d3c3f2c41bfcf8a88af94afb77ca4162d18e4aa760870bf0d2);
     (0x2a3f7f91e96ac5e3043c05e75d0218fcb01ade28381b10a374acfa6c3d3924d5,0x2abfa374131cf17a7a72fdd0e7cb2e651e39ddf0eaf952b1d0df81b3d0bcf265);
     (0x11a8b499fd2c3dd0376c7cbc3ea83bc1e7ddf2a3397d3348dc068ac83cfe6799,0xe3e33b664f88b4e6f15d603a24bbe670f4a9505f91337cc232bec299e9e1997d);
     (0xa22b32e39dcfae05b34e098a6f5b4d94a7eff270565be1c80e437a5fd89edbaf,0x227d069d42aa5408ac8a7fdabe2b6e1647148d464731341b21a7b2c0553523e9);
     (0x07ef343d31fcfe88c201dddac5fb5ec34ed34a1c72356760d11b5a89c7843b1c,0x34d76a20519c1d21722858dcdf72065abfced531254fb590e765c1745dc8b565);
     (0x4b1c1f1b5f0838967d645fe2da2107f7420a321d05d126740934679facce648e,0x6a0c71d0cfd58ead1f02e6bf01595d6515038bcac6f9ce091445152c55edd7c6);
     (0x4a1e2535532c411f42fbda673845fcad3d231e403374732b983f24af4212fcf3,0x687a7e3569fcf833020b6bb8f83cde6ecaf6ad4a7d6f806b788e776eb0576baf);
     (0x243c89d6cd4bb80ecbfb85c164a5be3c2c999aeb38ebfd31b725dd4b731b0546,0x0799123be93c8b30883c1cd00f33e9334905f1bebbdf363e7c4a0f0eee1d4095);
     (0x7920143952ec4f80a249b545b2dc32a0cdf80bd3852accaf5b4365756113fd53,0x79888ef9290b5fda90731c386a74ae70254054c5e945254a0c8bf52e4199e9db);
     (0x84b4f2f07ba9a5958cad13cd86258c2f0efec28f489e7d29c06dacf368481f51,0x9f869ae47679468a8b2d59d6d8163a391e8450f8e4f006b4130b81614843b835);
     (0x2a36b9fba95b0b796ee09ac143d8e1b7008bfd46a3e1ad24a9bb0706759191a4,0xc34cf147aa4302f8031fb4a11c47c18ef4fab2f7bef1fb3166e08fcbb731b955);
     (0xde04c965f7b7b74a696dff6622a0f3dc0fcf31a41387018382902892e8734448,0xbb498043333609080c0bec2a86fce8fbb75137550ba6705e10d496015d32d046);
     (0x1ea7a3392e737a087f9b18ef8bf48801721c489d451155905287a01a292313f4,0xc7c93d26e016772e695928bca44dddfb6efd83ddc974d0563a17e06488d64129);
     (0xc2aaad6ebfc6a606d6bee64a1c5f2365ad390c4f4b6f5500982d110f3a596a44,0x6956e7c5031cbe0f39b26c556809aaf644d002e9d87734459eb736674ed7740f);
     (0x0220f23c443903d2748ab1bc0ae45a273aa4124762488dffb1ad235396a7d96d,0x06aa8acb96e50c6e9f7aa03b778e04c5bfe646571f81c3ca761e000a884b1c89);
     (0xe26b359b99ca835ec7bee485c0ea0290830db973b4e374ebe3d9808e59c638ea,0x7b28082d2405739a6ad6fd9e6f97e3d031cd82feaefbfc4eeb8e60900b8e44c7);
     (0x510b4e411158d1c95bdeb9ad52688a553c1cc270c5fb7ba68dd3f5c52c381bf7,0xae202b39a8616a7dc185ae8c967aa419ea11bffff4abbc9627088e952701dd50);
     (0x22c461fae9d84f0326092be4b255384afda298c414721670864ab0f6f3dc1853,0x609bfee71bbd6b145d504b6c90a8ade38c5c7ae0f10bb14e09d17d2621912932);
     (0x29f84ade9064bb6125d1adf1e2246ec339f84a023e70c872f135a4032604f3e9,0x1e719936fdb7fc3f734b4d05c44e6e758e0480b6fd2b85cc76bf346e85abb578);
     (0x35ef7659ece453a446eabcf50d0298296fcee70ddd1f3709d7050044b17142c7,0xdaa11bd9f95407f69080dc687b9cda6098537afd03b8c1fd6c5243388f369211);
     (0x504f7988ddf346062ee563e186c00af7c1d34ba371e064a84597d2d68b8bc0fa,0xd1ccc7391034dc5bad41958fb4c5e49f103b83c40f04ad3308591dc2842643dd);
     (0x84061fe10f23e2cc7e8ff6bdbd37d47550eb536771fdbd0c4ecacd8b614882b6,0xa78f40b7669bb9a5e337bf6e9ccc76d9ab95e191a5baeb4dbb18a65b08020b3e);
     (0xf0afcd680f14eaafc5ce16ee3e3330d2175da601ec0376591e5b40678bb8bd86,0xd926a38e84f2639467e2e32e5f4ca774ff26a9b1824d470d2537dd39d22e36c8);
     (0x4ed75c34e8df33c516d74237c0d0f0e4ce7d0cf3550a6271916041750c8be684,0x31b4a50ecc5f4868c2f82bce8ddbbbf1b682c61d20e6017067033bc8c346aada);
     (0x8a72c081caeda40d953559959387d5a7bbf02d791e891f837941c9a8a550ebfb,0xcb41fead9bfd6ffb3c52361add315bdccf664e87261487db46d08bbda50df15f);
     (0x175048c5819f3d19691ec37da8131d5102073e90497ee878bf97ad704635a50c,0xeb26ae0dae68703262ba45fb41adc1f19d0c1735f8e021d15169db0b930d3e4a);
     (0xadbba4b1c58a84c42e4887bd17631b1a74f2049ed5a74b78ded1685d7d1dbb03,0x13ea984e1421a87f31c6b40a618e32d85a8feb735e9ca00d89efd826b10b2454);
     (0xb6a2fc14c2c154960725f4dcc55fac25f854685434002feee138109087d1342d,0x83f9a01393e02233f2a2bb237e49df650bcbf52b89d54636bf3eb72636351084);
     (0x6cd9a58aa9de2b71822cf055ad491826aaa05da412130d02500ebd71bcd53ccc,0x8b3d691c772cab26e958f52f9089ca05f54aa2ad8b7095f862227df5c3da4fdf);
     (0x3ea984902b673776310e94fcc9b668435f97e234fc23712718f8af7a1f2761ff,0x710b54b722a72662af8307e35e2a8e2e1edad2f9cf43cd66c72686d8ec35af1d);
     (0xa4a638f9f2a49724445f4dbf76ced99d4131f28a9086730f05a384b696124a46,0xd90e64c06fa313cbd9b68cb00f6fbdc71ee9ebffe9e4877f00364431327dbf0f);
     (0xdc3552645fa5d75102c2dc2520ffd53dbea3c8de5332fb6d46975981b16b6ed6,0x6b0aa46e82f0474d39426c153a8a39c1453d210feca4b4748e018e69fdcc9409);
     (0x68d364481c894c92e291b01ff1ce6ba25b586dc7c172e152751a4a4b8eca4788,0x4fcee9255be0e4362a80a9999631cbc24a6e907e20b6595b6f3cf0b6d4f959ad);
     (0xef25db0975e452dce679b84f8c229e1f13b66aeb18fc38bbabd7cf6b81a8c7f3,0xbdefbc123fc44ffa6b5d7059b7abc43bfb34eb7aba04c47907a5c9ed31432a02);
     (0x15ab4cf57b28f60db32021f415fdf376b868d7e1a48d1dd9abacd603af2135a8,0x266713338db928ca2c12d618f614a0bd830ce51b445cb9056cad4b69daa3fd87);
     (0x6e262b217495f23e51b2de451c2dd542c92455f59e323e7315299be456ce6f7a,0xb4c49fbdd48da752f3f6924796666d0f66f0db9d0f1a5eab7637e78b80f0eacb);
     (0xe23a2351336c1537d6628d30fc7cce90c97db320c8f219b45c86d0cc825d8b92,0x26ac0480c93a509e4c69eabff1c5880360c9ba0ba0141e15bae158bc16412934);
     (0x42c672b77753ed061b1046e525c67801415c018432e33bef06833bf6a16d6c5d,0x5cae966564ce39a82a3d34bcdf2eb18b1b0f5eb612d7eb80e6c298f5f147d717);
     (0xd51769f351015487b2903def1c805432f611d9d5cad58cacfdb07cb174371482,0x6c060de422c5e05340748e28332923d706036f1c62dea06d924112992baf46f6);
     (0x2e618ee9790e09d05ab9f8cd49c8228302133b3824510b39ebbcd3a87a34d5cc,0xc1c7a711157512616388d3eba33c8a509ff47aa3fee7f6042bc61b05bf788434);
     (0x3935c04c0c50c89eee2702f7d5bcd114dd39d21a669a315a645255386004f9c0,0x73aa87100018db8bf0e0aca47728df1c89fdc62d007bc10269421c02cac77c7a);
     (0x4148af2ae4f2f80c17a22d906e80365868b01ce7a2f4b64f321db67e9c101a5b,0x5acf9b6435e57461971c838936069efd9f9867ec4bfca2c53895452fcc91b187);
     (0xc3df72fe748128dcac0c5b0cd73e6a80c6d6cf8cc49726af49db5e8511e0d82e,0xf42f24f3f8cfb206d368580861e46f0575a08baf33af0cff3820edd3b8f3e8da);
     (0x6a1967fef031648040b11f2aa8414ae68ca9d292dbae740f35a87b4f190582c5,0x5e17dd7065768a0027aad96c7bc700e07af45666d38d00a5d036bf206bea54ee);
     (0x2da588364b1d156119580d7c4dd1684561ac65e9064218dce35a15c572c28a4a,0x484d7f6e318dd93857672e9250c645aa68d5f283fe900043ae6b0a729339d1e0);
     (0x198a72a63fe13fe116216e0b2e4a737be758382c93c4afa2fdbf7913243ef7ac,0x8180c5bbd84734262c8985279939516165461547b35157b6373f010664f5e65b);
     (0xca087a3a2e4dcbbcfc735914fb862a60fb4e0f8759fdb603564d4679d05c8735,0xd0d1abb547e5b951c74c47ad4900f530939bfecb985bd843ac239b0511546cd4);
     (0x1f5736aeac6affdcb4a0ccc99f0b1d84a206349cc2e77d858e64015711342d14,0x4eb150fe569dc6a09c7f2f267b3936ef5ff30a8f960410908dfaa1533c9d19b3);
     (0xe63471d1311cab490dbd20b4e14b4d49e99295ef2b523199f4f025268b2611d7,0xa0a3c82cc5c92aa7dc1da1a644d9a36ac56bbca387d0c1da0a0b15fce2dfd1e3);
     (0x18758049adf470b3abf23804b9c53c1159891a0c2a168bf9541822901d8249d9,0xe984eb33bcf5a458cf0ea2440648169aa56f50896795fec561504e1206c39d36);
     (0x6344d157f2b84da4fcae1628eace2a7f24590fb3475314c2e88461e10c554d0c,0x01c3d443be2a943cd3a1da0db3550e2c806c7edfa54f0919527de4d5d6befdb4);
     (0x10388123eea22789ceb2f08e725852314bdabca19b4b1c6ad5c9a6843c494cf8,0xdd839350dbcab7a1e6f8f21cf45d5d77e845c732fcd53f0137c04bfb4b32b47b);
     (0xe9139ba6c638adf9b632045a8fc464280038ebb70373989579e7559e9764afd8,0x67cb2012eb88b465616318465ed1eecb639825538e7362beaf16c39e7fd40978);
     (0xc4653fbbc538a4954cc1b4ef074f6ff3231559d5e173df51d5dc24bd2f970930,0xcb1ec474109bcec43e71fba21d30ce6846067c9afed746081a38bc560737ff29);
     (0xbc8e18bbaf5be9fd53cc9bd7cb8b665cead02bffebfcb01789da0e6a4131761a,0xdccacd8dc00ba8283d34472c859a3ae5d9394d12efdead791e2bfd3312c89994);
     (0x916b902d488a3533ba03807a19d6bdebecf52932a368faa539c65b1664a8e7f0,0xaeef78024547d2304814bfbfdbf2c7683ba154a7dc95685d229d3c42bbab00db);
     (0xf03656d89ad07ed716b9dd46ad69178523da73adda4c0f917ec5bf733e73efb3,0xbec5b6803aa786e208fce7b1cd9f9fe20962b68b7d8591b863b95a8365386ceb);
     (0x9cc5668022f223e7a614c9990a9e1083af5898c4280faa31cdd9e0a575c71946,0x2619961a80b225921c52fbc084636f24d4dbff4d34517c11d529b22052aeebe1);
     (0x875061c16d86dda7ccf3159e67755d1eec0834c054d1f08356358204f4e65ac4,0x90a24911756266a4ae4767579f641436b191aaaf90a001f49b9bc09a73875353);
     (0xa1f43c1988c1b2a89dac444b7723a62ebba9bb2d4cc7c1829546f69422fca7e8,0x6d4bebfbd2765582ac8203862722091c7878d79b4897297ecb02f786d836561f);
     (0x08cea95a252ef93e525883ac5211de02e689f77984028da9afc586a7c9db5c7d,0xe34ada54906dec2cf724d3d0feba900356720ae0b75cfd1ee00a6221a0c09a00);
     (0xe6cba8a4320347cd84b4a8c47b05a93775cc9dede495cd38c7a3bea5d871be80,0x4db830de29f8bac8a271da208fe74b83e36397dae9576c5b86f1a6ce669bde43);
     (0x702e939e03c2051742e4961470f042c6105fb65626e30eeea9687b3e7d692502,0x229af2b2cffe4a308de987aab6e347c7aadf74ae013387637951f3bf56be1927);
     (0x74abc77560aa888049b61179e3042ecba81c414607a05b0f5c5f4a500f3644ba,0x261ab8db878877eae74b316baa84eedff77d50f757cadc88dd8b2c6e3e2879d9);
     (0xc45b5b94513897f92dc74227a657b9015b3a8243d316e255d1ca62bb3e4beb13,0xdbe287dba609c00980219b8b20afff5f560d85af07842c3569353d72333990e5);
     (0x9ebd0bd2795051e8f87f36b693484a0f79558dbde09f26d79b6b2bd945acbcf4,0x6fc63c97c638165a5663fe674093e18e3092a2626de5c1ca97a28257916e8667);
     (0x248b226ea36fd44e1161d443323350e80f72989762775b8460b9c878e1a31aff,0x46a756f6a5e11afaeb43e248acfc994e112a8f15c533c5811ad1742ed8aa97f2);
     (0x286b7fa35c1410efcd4992560eaafc7d6e3e209fbd064979649b0a22f00f041b,0x0c8536d947267553d6f75a620bc495de0d1023ea6f9ed42c60641756bc8fc042);
     (0x3c201ed2f400366b2d23ea91e8715d00db3082f47807843945546b3189bee3b3,0xd614a77fe17bfe708212bdb6c55b7163a02adaac5fbe7ca092c8bd8ed2af5938);
     (0x5ac14ca9bebbe997d14eaff6ccc1d05802d51aa8a22ba9571ed9435a33bef780,0xbcbf08ec2dbf2cade5a461dc9b1af8a1314551a0d9dbb15db3b206a49a17f62d);
     (0xa22040301724fe2d62933857c212f647ffbfa94922d70713df10e2cd2e1b4c96,0xb74d5ebcfe3ab4d308be2fb75aa4daf12be479a12dfb25c9b3d765fa41f566a0);
     (0x113d4a21a5c888647495a4216ce54de31c0665cf7e81abf96ad7133db4636af0,0x5a546df5f903fe1bdaa6030832b49e98bcc28bfddac569366fd6920953156840);
     (0xa56d06187cb1790640ec6f42936c6494a75acf8a4ce6a8769f2e68828984fab3,0xc6d18eab304db37591b71502e7d838532dc98410957931b0e78012bc74c5343a);
     (0xd92c707300dc8606de7f02a9755ba6ec61084ae2ea9e6f73a35c3d769be379c3,0x1d51511e58e71f22e8b63bff31fc22d7379b90b917b778f210fbfff7b298962e);
     (0xe330c1209ed413196d15beca6b239f1b1f3d2df2f27effc24c64e36fbb758d76,0x5497a1deed746e870a86f1e5d9f5cda78cf2710406b6405b83b935ff2b612dbe);
     (0x550925f924e5d9b1b6301c3035d33cf2cee7e3d3ef9e3ff2d770c736bca58dbd,0xe1bdaf1433a8b8726841175fbe477ea8819349059edd425bdc7584f7859a79cb);
     (0xbf313001cf27e37428ed3eab593d8ba1aecb866aa0261fb0fbbc1b39392422c9,0xdf3830cbfcd0c8101ebd689e1a787743cdc58015b2fe7f5e94842ebbed9dd43b);
     (0x5d7eb8b5bbad6a4b556f8a11b5ae2acb797c3c8a527af2f26083bf239da4794e,0x6cb64506f8c176ba7df9af5b7744d80afa39e49794057e9009ebf8ad23fb013d);
     (0x2e89647bc6f8b83378c88699791e1c52e8af32045792ef6ce4cfea435cf5bd6e,0x65827fa72c54afd09c27677ad58552c61e8460b9c1ad99686bbdb5129c684921);
     (0x3a1335517fe17467c39bab4417e5215bbf964b831ab9cdadb79225e9120b517e,0xf53731c4260f54414267db1d4db2e2db6a6713d6e52435e3fcf28c7f661deb30);
     (0xff20fae123d78059ea8dd894ecbe99302f14c5de0fabfddbdab05a244c33a65c,0x65a4def817755835e03c325121d51ef2b2ecf417493611146f25e8ae5f5bbc72);
     (0xeba7f2af2436fb5a30837d029e34f903e03f7aa8c2721e4a2beb6010466cbf1b,0x1537c894e3f63cd9b62785d5847a01b3e24e21f1fdec0ec3b2092149f79732c2);
     (0x221fcf3136e570f2a6a8b00bf1dac1582c6d1f714a025dd6fea11a5578cd52b0,0x147acaf64f877751868cb2232c495b179be78c75d3e9c4bf0882837dd4f9e064);
     (0xf9ccdbc45d8d325bf246e47c2228bb2a44f306ac30a35def150956c95bd8dd5f,0xf24a5093326652bc3ae7c92ca7ace7b9e6d4e773d7b83d5f442f1291411730eb);
     (0x8b5391a81033c2e442dd3f8c8ed240c364844725a835e8592e7523dbe68472ba,0xc087e398e88455a991bdf24e0edf9025504569749684d3db98a2b8ddf51ce512);
     (0xd069749af43b2139f0a53fc07d123d8dbb57048dbbef149109869a44e16fd21d,0xea1ab91a82c312d3e794ad80c86f076d838e4322066d17feb63238945e488aaf);
     (0x76d4a6dbeb149053bfce9ccf77210ae5baa0567541d28f7417693cb5c9db4f40,0xdd81c30a1dc59308a1d72d4a5fd6a6d913f91b7cf9af3a2e9cb611ffcc097491);
     (0x201cdb605b598f1824702d6249a42ba576e65f1799489f943c7ce17253d81ad1,0x53192faea58021541bf53e12c0317442f8d221c97015ce9ec9513faabf1cd4f0);
     (0xa25f0225ea27135dedd21a579f9c172cfb51df7d4a53bff7f946f1080f62ba46,0x28bc885bd11d620a2118ecd19d4a1b1bf72e4e136544194b79b0b20b3ca2b2b6);
     (0x7bfa9a33e4313ab1fba817a87fd3a7c3fa292c5881cd34e8e6e7dc705aa86f79,0x6c7cfa5af7d444fcc34a2ccf2cf6fb4b5f1c236a19857c851cc22e7d3b95017e);
     (0xe4f5636ca9b9cb1518bb7c5f0637fc81d7e2a9bf933d5fc8b43c3792fa81b355,0x23fc8c31e6a8d84b820b6a3e692b2f8ccd1e107623d5885994bbc00c880b8bf2);
     (0x452fa5f2df4734a20e9251a8ad71dde3f4448e0d23938c86d728edfdae6635fc,0x8d1b9b8eb090542814ae393ede5d0fd5c7c54dfb5c38fa7c09784b18601d5c09);
     (0xcd11cd105804518c799704b23ca3fc1a1c12e641faa1b71dbe51ce07027ecb40,0x72bd61a4aa7ea0df4bc8587811e6744e1af7e0cb5e5632d723c277ed6702738a);
     (0xab5f38f7aa80ffd04fb10e62faaf2b0af13adf8298a7d983d317751e507e5aa8,0xa11f00584e8622ceca2cb99630a20da35617c659bd12ef6fecdcfe7bf9daed17);
     (0x84ac9b3da0cedb605ce52be051aa1c158c28f1e7fa62bfdb946fb086f735d769,0x1cf22c3488d0c1659c804ba1be7ad7ed5d170ebd0d34ceb06c50e07f068cfbc3);
     (0x1e2df765fc61c3c81caa6453f42084f4a4f346cd67e34230cb1d80aea34b4a8c,0xece511b1a29dcafc1066c4f2cc580e2ec12d6dd2aad9fee594281b23cc3a1c69);
     (0x1a5a89d3f1ec112f3f48a5f4f81d7d5118998f46209bb62c0e1bdba520c01863,0xa0cb22ee62ab6aebdca4057dc5bb81e793c6267b521ed94ace587168457dca27);
     (0x35f2e7a03430be9d07b869c3f25144100dc527f559e02007e1970234609dc025,0x7c16d22c799aedea2a0653e600c3daa7a47065ac675d6b7e11f4d9ed32dd4585);
     (0xdb68a703e4ecfae47defa0a604db0dcea336833359ae4259098dae8798cfc7d6,0x000ab15bbf3461319403684360f9611f925bde23175031b7cce44779b1976988);
     (0xc3cf719c338b42e8f6529a277965eb6b9bb73163d9aafc61ec15b42f6f9e250f,0x8de9f0ac8aeda5ba8434ac6a759be79cd2917af468ad8a24e90a6ebff72ebdae);
     (0x12bdc1067021720031982400adcb343f7be391e8c30a02daa635da2e7f282ef0,0x9b05df06a33f356163e468b9d29c2f4b51d0b33cf32641bfe9412f185e6988b1);
     (0x9dc00fcf0560ceb03cd7ee96291e411f7ec0ed4752039784dd97dfadf1b18efb,0x83d695920ed1f864438625907900325dc290c2809be87d41ecbaf9edb32eb007);
     (0x242ecae789768bc0b4cfd4954aa18ae0e4cd5425ee744f5e511d90030f48c3bd,0x048849287ed3c54863b26a0315807b0c39217f8059b2baef0ae368939cd97829);
     (0x50ea5cde8398cf0255e7ece60239d1d45f41c556be6b9646a838ce83429ed79c,0x7c70778b52037b5d578c13ec664569d1afbef25f5cf24cdb446803732a7e7b0a);
     (0x8cea4c219bbf5387698b20168bdf3f7dfa1120e8342746e522e045f4fc9d3437,0x9459f4fd47c1f205660a4f4fad25d05d649f46c00944900cf415a80bd3b6185b);
     (0x7b84435c50f0359d7cecfc2f85c022687a5c1f21bcf86d58c06da6abba0ac9f0,0x65774f44e5e5b47f2d41a4ba2d229401de0baa381871da71e4418b90170ae0da);
     (0x4cb16774272fc7895989a5c453dd9afa7e552c7efc532ccba36b90ef30703280,0x2fffab88ee66ee4e7c837520ff0d6e56347fd12d013e070216b637771c762203);
     (0x49a2565ea4c14496115a297fe049d0adeda5c52b05c2fd49229d0ecf57a91d2e,0x910bf3545026c984d55502299672fb83058b7e9e4f9dca78f220f1e26882423b);
     (0x96f1b9f3101a633c1a56ea0eb5ce1c00423348ff1a160bf77f73969a2d367e9f,0xe384a3d52910ccdfbf265dc2785c8cc5549e6031399c98f024863cf02e095911);
     (0x711f1869a8d98dde274ce168dcdffd9f9a1072024f8342dcae87c33ebd9c68c6,0xad32a959a213fb18f4f1d6122e95bfe7c5f0e9ba33f133daa24419352473f275);
     (0x50faf7fcda9517ad3d60928795dce094db6af141aaf9f87dd47d4d7e8436769b,0x8b9233895ce86809088659bdd333be1b95492f1cba9fa5321d99c3c16c3dbc48);
     (0x41c2798e5f446848136eb4d2bf1eba8189f5099764d8bbb4a9a0b7a7d6e16ecd,0x5c8b160920a43ddb6347440673f3012a1643f02b224c551505beee1cc0393fc4);
     (0x93343f3f98779c9cc88a249050baa3b7a79cd8ee144c22eb403bbf7ea918090d,0x46ccbfa0b6fad0bc9a88628a90c97c708b8b7330731a43465d7d57a94a867471);
     (0x4b9ed38d2b0a276661fa33cef96aa1d30009d25f4eae29a15f6997084ee058f1,0x95ea59977b6841dca2124a0b807176327cf522ff9f0864cc6b38ea8a3c6d2f1f);
     (0x8e1fe2091acd9e59305d3ecad7361354422732a18d063936f60e759792ccf3be,0x9bcb521c01a58bc71cc2a643884a3af97781c8968027d08c5e66aac199a15650);
     (0x7fc13715e4dfe9ca89453bfefe344112255b7a5755fbc47ac5d7a93d16c72a8c,0xba5236d115cb1d114c5084a620cc5caf432860b87f1033a741e026482e5ee2d5);
     (0x082aef5ab7bcaf20c9ae81a53b863e52cbd63c805d70a3e2ae2bc617d0e75d66,0x0460ffd4ac8a7bba97a8ba7c6d6a36b0da9ede254f4815dc4eb8ba9fc8e981bb);
     (0x6b69f228544c82efbd6b3f0b21e972c9453a244b8b4e77d93a37d4673ebc884d,0xc066136f457685e00cf005f1934e841bed98626edc65309d8df1088db6bcb485);
     (0x9dd09873ef258af7819b01dd1b257cc71492082810fe6c280249d00112190e43,0x765e15aa7fc4bb8c7cd1db9810910270c9a37955b54ccd178e4dbb85101d8359);
     (0xb007c149b334bca5ea6a5e68d7ca761c01312a8e697458c2f6467b1137c057de,0x3ce1306e238dd1b762226e70302abf1ac7a57c7d2b83c619161daf3f4075309d);
     (0xffb8ba15cd345da700d72616d16c5ca24cd4e6b06f941e1149f7d5c5cba0b877,0xef2c48e9a0435a569a7168d7c666403362b106afb0510b64a9b74db104be5da0);
     (0x36236962c0774f02410696f25665d26c6a1ab489094b90229bd7311dcc1c1ab9,0x74114b84cd61621ad694454fe011284f703bf7fc757997c3864fe0105082e648);
     (0xd4c54fd0c6ebccf0d7677af029d031d9bcfa0dad52c55225fd09f5772c7305a7,0x527051e84fb425e4fd53ee36cb8fc1ed91380d818ee73539f928f1c19924c1e7);
     (0x5fcec8c507705ba35e864ec9190adf6f3a9849861f08b74d2dc63229f54d23e3,0xbe9fbf38bc68b5df81264eb624ab59ba5845ee144b50b1945413071ca6951997);
     (0xb8958e2214a52492a0d6250013a02250f64dd948b2147e52bbe64242150886d1,0x08eae726be9f0586571e5274ff9c11d286db9164034e0da6e36c7426ae9e1969);
     (0xf8b962a459410899da4be1010a54009705c381a6e211db8ba46a0e991406c38f,0x6e7279b15678f2a4f9f7d36c6f4819972b2c8373eafe69736b8e8a0327ac2054);
     (0x072738b4ff9430b6296ed015edd89ffb10b30f6697a338ef33d1f8f0c25727fa,0xb680b07d6f4a70e54f52683386fcd7d2464cd2aaa864654d4e2a24968e92b553);
     (0x4242379d83bf796adf3702e302bdb849aec8613f2da0ec80b400f65b73c9d415,0xe5a7522a182b8b19b9fcecfde46537fe1f48da7d42a69627bd38c3cbb2cefb75);
     (0xa4f5444149a6e03688a43e9dcb3bd58053ef143aa32f67b35bc03f069097a067,0xe2b7f029e25478675f6b5c4f0b899693ce26aa64773870249bcdb9ed416a3cc8);
     (0xd34d6e3f78eb4883068eda6d51ee29c206dfba07f62e5453e3f05422ca5d3e8a,0x7f8583f1c9cf5ff90d6f9970626e4c6ec6d35f016be3c424504f7402e42dcdb5);
     (0xfe13c91614cb7d8c32f73b5ebc478924d9f261d50b937315e10b5fd0419e6741,0xd123636487f181ecdf3536c5ba86dd3398fe97b4990ec168991f67b3bae832cd);
     (0xb3e56c4fb54eb0e90eee4ff9fecdc2e1efadec970799eaaaad52d50b1c97485a,0x5add7b25490e63a7e1e0bd6f75f314095496c7ef06f1d40dc151962905a29b01);
     (0x1aff28561e75b0925629c0898def577cc089131a1a8821976b2c25a9b194793f,0x441721e4ad71a0234254f45e5b24c16768a314229fe169e2e77d97ce03f021ed);
     (0x571018465aaae5b367115ddc6012c5b94db6bd1b989279262ac6a3b575f565ca,0xf4f0f130fc0b1e0b48a185a33def6d54514922fdaefaf8fc22a285a452352c02);
     (0x2b54082be664b1154fb7996622ab1412dfe14a6820b288d75fb91539d6af1fb4,0xfaec95fbd52dc39753632620184294b4196b89be621e69594414e06159b2375b);
     (0xae6577726347ce7af308718dc98b480b5e19d362ac236e71cf0e4567103b8f75,0xf6f0d4b4a70cb58969704edf19a076d1cd48eef5dc493b3b91c3c2bdecc2e989);
     (0x21fe75a74dc13176341b093da28aecc2831978a8006d0d75c375547d048136bb,0x70badde88c4f7164c3049231fe75de6e50ce3028cc80cb9d7a733975a9cb1b33);
     (0x8649f902a95dba5c6d99ea27e38a356622ca04bc3631948128c18a7e87a8ab50,0x02dc8ce73d8d0c774671c1ac63279eaad2391e0b8b8279cb9ee134c8f449a883);
     (0x45082b8069c542761a03e7f1fbb4f25760260d20df77b9a34e2ec3e33c2dadd6,0x61f3d5bb26df4ab301f31eec5de4d93700cda431921b03e628233df1e3216844);
     (0xd9539ff84aa48715421da7be7786d4163cae6dd407b97c63782a002e880cb29b,0x4b07a6a431d6cbdf4c76fede7e8f0089e122091bfded21ee22538675b7347c04);
     (0x07d33c87205d81c756642045f801e3d447fb370876123a73231a0319f05cfd69,0x5d7626fee45933cbea11aa4ef61b02bb31ca7a06716dcbd0baca2850b998b3be);
     (0xb90ee4ec4b62be3fb12fec11d94b8be2020f6a1d61b70e44bd2c45a5fe267ac6,0xeec373f42aa91a16aee9bf1a00599fc452f27c742638f6f51cba55dbcc216c99);
     (0xe4c19add4cb742c9d1b3798b04074c1bdc8d0d8b1b842e0deee462af1aeb8891,0x02bf5bf0b6ec71e2dcc5be4ec0f867ab48f1a1b3f07eba48fc6f1c428f749182);
     (0xf304c9c99d5adae8955ded2f804fc7ca2aa7022c67f7bc58813b1c5ac6249c4b,0x5bd93837efb088bfde6e1a200cf837d8bd5f84d80e867a94ec7785107f79e9b8);
     (0x0f2ae0170c5174405fcd702a35d149f179b424142fb86f647a3fc1f44b4339d2,0x5f3e77efc7bae2138751f6d39487f3cd2be69e13226e2efb453a77c5e3eb1924);
     (0x5c3123595455c4f0f893231fad0ed8fd28f46eef315f483e89323d73625e954c,0x6a4cd83cb092f17215d67b4e83550a6b3af3f4fafbabb1e8be142fb477cf2529);
     (0xe673bcba1c15fececcb985376a63237a5bd4d6b131f229c559018af226b72eb2,0xfa4344a4d86122f80387d2261f4c5aeaa84d1491de2aa2ec58fb282f3e9b0e25);
     (0x275f8e890a72b214cb9ddd010dc1bbc125fbd85c6f42259f5ff9e59819ef0b01,0x0d52403fd4dca40238b90f629d7c80e085925af5864849ff64b268d0400fb503);
     (0x4ea65d755be0fa4972e55048c1064bc717884a60fce17cdb2db5433af95e91e0,0xe7eb87d503c1e6dd56bdb1fe91ff0f19c031bf023731feb5a19eba75b133cfc9);
     (0x6dd06631657bc20a303405c535c71d8636aeba610bb51746fd4994acbe5b7a80,0x413b9e9c765a9383a7b974f5dcce5d37bbdc765142a134857d769f1fb86dd156);
     (0xb2cbda52c82db4b49d6f244bd5ef8a6ae6b6b6589e9ea354459b7211c9c43a24,0xe2852651a3eb4e2ae1863580137f7c1537cd6cdf5bf987ad8a366926e065d2c3);
     (0x6dc2856b23a1a5bf12276a0b4a1991bc6eb7c50e833eac4d3e6438a0a33a444a,0xb47d1380b809bd4ed8f56f549fad44ea3cfd3091700f0248ede77b3846a2a058);
     (0xd86868e51490e53136f38503d020b3d1128e152ad4b857d283a8f4eb9aee5715,0xbf7c9aa0224464757d34aa54a36ac11e789086d8fed0062896402bb9d13ea988);
     (0x0ffa96bd2e6a3d3c56296ccb17f0dbc0cfa8d08ee21e5357deaa83fb09ee68a2,0x8409e09305180987e806be3cee02495d539774087635445db504c1ffa430867b);
     (0x411ad299947438309fd1df899ccebb262b4df470527000b1d355c1213524c9b3,0x96ec63abf82a8a35ab42b603fb2bedad861788abf2202fe652c4d13667c21a72);
     (0x8863c068681b10bb3272c285ad6ccf7acf5296b332c805c01f7dd9018294a3e7,0xd5a3b4e3719b4b077475623289a80004c3fd24c2c448c69699dfa524fd5763c5);
     (0x900b0ace356e4391452dc1805da9fd8b2c219407a08fa605c7e25237bff190e5,0xf7608b38356a14864eac00ab8a97a1d085914cd03cd47f830926c64047fc1d3f);
     (0x67d6080fb38443b22db9a0da93db446c176bf6566e7360391814a1078a27f996,0x85b63141462c124dad557bb083fdb78dcbe538838aac7c56f5d24fe411108660);
     (0xf8cd507ad4de77cabf1b7893403fcf91c804843c2ac242676fea2d43bcd41147,0xcdbf431936f07e6df7ef34872a98c523017caba6c7fe8b1630fb287609cb6174);
     (0xd391750e721620d8604a85e066dba4625641e5148a6a0ec86e87f97e9e286e11,0x8357811c25632103c53c9be265aac5aeddc9637367a56f4018b1dd44656e1a31);
     (0x03d0de1b9c1e23227b65c58c5e1b4704a72d255e53460ed071f6e6aab25151fa,0x6594ad8921795f6301d46092561e6953e05a7aea02b42823a01d85596d22263b);
     (0x3f99b9e10c8c0e30d797cdfdd17a96bcd22bf15f9e858107aed4370103f21061,0xd42896efba0cef1dda5f47c8bba9b463a1a3f2bcde0637cb7c0f7c86dce8668d);
     (0xc34f1c53a4f2c7fdf11c10f5164db7c4a3d6e951e916bbecd5c4126f3d5c3e5a,0x616fd2d1aa3d8133a5abdc533c7a7a62cf4ee792f023bb7036c1ec59046614da);
     (0x04254c21ad32f856e1be42b2c022c3d4a773801ad46e4062186bfa63b59011a2,0xad73f03e5063b4c11bfe9ef3a4394502ebd9d338df64c27def265a384f87cd49);
     (0xf618bffdb0f83fbea220b09bdcc40df1c201712e5f355818267d32e629c96d46,0xc853df63d2765cde0dbeb0b70b12e3da1e1e9f2b80d69e74b35717827d7d6acc);
     (0xafeb8c15eca37e653bfbf488bfe26b006fea6e5402118c3fa00b29defae0bce7,0x8186d746a8320f3eb0a5c5252f35257ab6be327704e2379a5c1127964945652a);
     (0x8a9cdf5fcae06138281e237452e3c73008c4e63f1255b1ea226852ffb2bec3c5,0xec3ab864a34625a40c45f24df788847642a66781b47f171b9dddb221211e11b1);
     (0xc795bc9798845b3b44e43b15be58ffbd94afd00b527306cd01f2aadeff13b493,0x9d4cd58ea5d7e1ff413fc77a7384150cb6942c2f2bf8d5d57702656e9dcd5f2c);
     (0x721a7a4c1996015c1446d3cec4ccb2a3c0270aab3e89449db79b80741a778f37,0xea6da1eedf139467559f0ac5306b8469adef13a24420ffe6f3825d89181b5534);
     (0xc487987ed1c67d410e0adb887ed99e261c036b491121085c5448c0e9b5193c06,0xd5bb1fcafcc556835a6bc29fcf11fa57ecfdeea5ffc69678ec218f199c08239b);
     (0xa55f1a4355f8f7459c9ce16181c832661345faaadd667d68b8e3d135f7546b92,0x7de97781bee9d62ee23d35762a6e70a5ea6f60731f315956da830f26b5d9f993);
     (0x3d258a334661aca8b3cbdb79f98f39fbd9320dec20dd31dc8928a2db22c4be66,0xbb71e86842a121285676188fc549a2feafb720ae35be3495688aeb52fc9769ee);
     (0xf09eb2a60dd1aed18480fe760fb916bbfdd2d65e59baa26974dd63b42ddb9170,0xd9ad22b5b991be303c6c696eb9600329dffe08c3b6f40e2f0efc62519f2607b9);
     (0x82635b93a1e2fd4e568a3b384972079980a13dc97e8bb39bc338216ad137b0ce,0x6d66b93f583304ac427319f74c39ac934dd95018a3bae6190632518ad99ed9bb);
     (0x037873cc11a8b23d9816ec66d07997ef3d905b8f130b2937ed9648c1e20cc625,0x203697b001dec2eea7d33ecfd5ad181976065993bdbe1d980f6ba80cd9ba8064);
     (0xeda5237d42fe7490d877d219b7b3f505647c26305f8e84e15255e95461570762,0xdf4c96540752d4e8d77ee09c24fd71733f3b008cccc4012f01a722e8ad46bf1c);
     (0x8ae12f251d0d09c2fea9c83c78b72b1f1929a12faa6a32066c25dbeddc5dd2fd,0x509a2ab3f9bc0b67ca487efe03897b470cfaf1adf8be76a0d2fd450f28892b11);
     (0x7933333dddf7fef30c7153d9f1a0446bd7f031960fd2cb5cd87729f8118d1c5d,0xdf38b1a14875200a7eedc7de9af0b8cf8fc3279c7a15d9ba3885d7b5013d6691);
     (0x96ec2fdecc984233d4a9d1ae8336d01df336aa5c5888a1cc2b978115471dd366,0x2573353a12f0b86287a72f4f40fef44f731d9e1e173539c654017097f1a1c1bb);
     (0x30a64f1b07282a2d3d6ebe0a514d4ab19f4913bb304b2662fe8fbd2483165166,0xf9c3446561f8b6ef0d94a9fa906c53bbe5df7099e221c453d81b5cb66b1c8bdc);
     (0xe108057d9b1cc62218b459d15747018ca974f0b5931030cd51b0958a898363b2,0x5aa26dfac28d49cadc2d86c0679400f5afe70dd7c239275b80ecebeec2fff103);
     (0x813a0af7fb8e7ee7b59af80c0ca5d87dad90ae6dce8d469774d43d192ca5fb0e,0xd39b9f4aeb7273901e260036ac9eb54d259d877e7cd71afd1bab037d51bbc9c4);
     (0xb7315f0f1fc0ffb0ffcce89315b40f50a5359f44d78e27f0740fdd517f7b4516,0x59ffdbe5955d65793d2af723800effc394df3ca5664810ccc4110605919d26aa);
     (0x7eb41dadd624f7e19358e845d8a9bfc69c250cbe343f51b85b9e8c9f300ca8c1,0x41dbca279a03ce5e8cb7e94613a975ecfe100896f3b35d0e3c824077eb70cf16);
     (0x5f63470195dd8559fb9ad7f20394ee5970970d824c35c0dbdb7903a6ff985da6,0x6633f5305b1d7a28be503489a3601f7c00ba9f303d57a1bf4bdf61c422f0c4f7);
     (0x3dcd4b636317039df3ac21601c6bcd16d2e9bed63e69acfa02f21fa473443c6c,0x71fdc51c05643ce8b4f0938a16900200e60789183eff8c1e1b62634522c5fac2);
     (0x2e252655c89bf2a2dd18fca038103d4a866aeb32909542bc9313d77d84800e9b,0xa446fcce82f4f680f54bc4b1b6b3ef027b441ed43a1d0c8961ea648403be71af);
     (0x93f5478100e565ca3f30125a6b4584231b34f4dff5db69cece67a1e3103cfb45,0x9052a515e9ecfb4643de206abd5e620123e9042dd9befa553fd63b1873127cd8);
     (0x5760165f1cb27013316b9e5c29efed053e5b8456d947570d716a2eb56f40e393,0xaced52f4b64c6c929fafe888dab179819862f9eecd24e50efd29879a8599d79a);
     (0xbb4af19d4d82cde2315882103ee40c68535c8b94bb56b8f7de4d8de83801fdd1,0x1ce273975123495d43ac06cc5a8325324190d521e8998e4ac37d0f63797393ba);
     (0x4050edec7c5d433b92e6f00e8a5a4c239b99d220bd94605d85e738d252ca880a,0xc8796e7ba7255cad118f36a794fdfddf3e3d7c3cdbcf710cfe69d854d5b84ad1);
     (0x376891dacb359e0da367f0cba8a49642a3292a1e21ecaf410d1edeff627fce70,0x3a145014330c41df6055d3493e24279a23f2649bcbe991e6d494f59ef6517682);
     (0x41c615c134e1b5aad5449d08fef42283014e10bc3b0cc071e8b2d25e7722d28d,0xa6745b0eb6c2713120496f2ecfe0183e75f54a866801e1237b18ad50c78c5fd8);
     (0x7ddf54bbe10560a3b1eb2462cf271956321de48d775a9a61a9c623cb47fadb4a,0x4f402b747fa3e5f536e9f10e4341f5b02d14ae1cb25c38755e9863f71f60ff60);
     (0x5b90649a92dc6c0a7661837b2dccdaf7cbdb683696c4617350effbbc22ea379f,0xe11ef28f76e37687e9443bbc812d0e5ed286a57f2dd07933773418a44b6c09f2);
     (0xa046626bdbe86a4347671be5072ed633101c95f6d42be9a43923a60cd33e7f8d,0xb9f7ac38a72674679cf69f1c1765c30c8b5e5770e9a00e6e53c3dc22fad7bc0f);
     (0x3eb5a3425bc9acd1b10f0a96e3bc2e4d75c141de9f3ba21d62b760abe54018f6,0x7dd8aa6f9006a796ecd21843d8aa6c0f913959c5adeb29b0777e76805dd5dc68);
     (0x70d8ec3b0d3e74b92397e971023f213c7d8f2693c4ba6672f5dea69f9cf14966,0x433c4d1ffe7abd515c2da4251d71126516c2c9619ffcd80e0857d8e299acc134);
     (0x6aa2200db5af5b36198f9b6117d50a8f8c085c174ed281d6cebaec3c86348267,0xfd0bad4850e1f29c8bfbbdbbd0b31061efbb6697e3fe0c1294fd0ce93fe53555);
     (0x91104f3b15fee71cebfb31c8470ea0db1e562927e70131bdf9998722a8583ee2,0x1ff5aa96c385f8b23ae2b1b29a203bb49e85002546c81490547fdbbd883d3c8e);
     (0xdfdc7b0460bd39141a0f7b7df537779ce0975fa067ed3e0ba82e3d1c59c1da75,0x3e137a1fe77daa59e9ee162ccb1f760fa4eafed42312832bc15506bd1e0d175c);
     (0x06fec3e28d922221d199083ce5346d35c4d22aadb21a903d0d11e0ee4e67593d,0xd61fea11575b04771ba6512d7bb04e3c219e2d0d35eb567bd949ef0ffa90c406);
     (0x26711644650acbb74b3a75f23088c50f5c149f0203aafe837512420c43ea6efb,0x5ec8f3899162191a0a90a19204bb09a046a6e49a54e9b6690ba1e4c1e090ac19);
     (0x78a7d89535484093a4bc47005cc504de709d3eb27f1237e52328431437264314,0x37fbc70118ee31c0ff31823324b5c3713b81f3bfe4e124d9b98a5c09ceb7d0c1);
     (0x109e5ac059649cf1a3aa22c19356f72062be0042b8aea6e3be0e286f2a8d63e3,0x9d0732c918b2737471ba28d6e4d3beb76804822e2605a20d238eb91902e06282);
     (0xd5bbd674528a6edbd63b628b34f379f5528b5f93c4a61b9acc9dac93456f63ca,0x0348c6938bd5505a89c429ba326c8958a886f02ca657899489382dbb6aa6ba82);
     (0x008a03331bad0b8e4374d6d94ae2c113e4da4c609cba3c1041ccbffedbb56204,0xcb0ba1122596eaa4b20828c8b844c2af4a54e6a6ef2f867251ae288640a5450e);
     (0x2c7733c014cbb6bd5ee08e7d9410b516ab7bea13f67db20e1e6d76b143cb3f64,0x4e7e0c47628b774f13e6ec4d0746f22bea33493a6cd03dd01054dac237ce36c4);
     (0x7b775c40064ac68ddfa0dd075291ca48e79cff9453f29adbe6bb78d5214ad3a0,0xc02a351e03cf3cb9978d0ba05966aa41f981fe5f7aa4d31e3e68a358229e92c4);
     (0xc4cb42a9cfdb1da1001e7e3ed802a09f6acbde597ba614ddba1cb59fd141bc9a,0xdca7ce243c51c88bacf03971a69fbcc13bc745b1e4adef65524d330e5c079f99);
     (0xc624d1145983a729d2288e4f18931a5e11949870f973828d3cb610fa562874cf,0x0428125f04be8995008334f5af8fc51a7db9c594ef9441339b5ac188d6d504a6);
     (0xa0a021b76c22f038d7adc4a4ee106a89de7f8df3173459a2253a275c9f6af5c9,0xe012e4c13cb3fd726e0cf3474d9f73f4bcb393b047ec6fb85c2229a95208844d);
     (0x5e1616c2a0903d3d8716a86abe8351e7e1166e825d4d6e10f3e07138d090a26e,0x1fe444207cde43d8bead47108ba49c12e8b98dc62aa3ea98d7713a38501a0000);
     (0x0407516b61db1d71c806402df4b18cc3fd7487a751860bca5e796039b7584b8d,0x12f3c8e33b817d3337a9e76a7654084eff7a9945140398e9d4ff15294ee7a6e7);
     (0x93bba7cfc0f392cf751dcf27ac4337a64318b56e2a84741798763ae7526f9f2e,0x510e1f487ce0fef80046cbd573658111fd102f36653c79f38cc37272b7182d44);
     (0xe1045aae2a161dd891d38fbec7502626ad1b85bf2de111dc76d967dafef9df0d,0xfeddd4ade4e055c6fdd8c561ef3be05f1d1827c7307408fa55d0c144125b0ab1);
     (0x13d63b98bf0d6567956cf1b8d404bdbb4cc1ea8d99058fe08fea98656f2d62e7,0x71a6da6d6af6333b23b846fe52b08dd1c1bf176b8f5dbf008e7d00cabc040204);
     (0x505f9bd83ff509a726bfbcb364a3f07773f4c00d295355e5106aa412004383fd,0x8a9de10dfdb6044e5bd65d6522f6ee1cc5d36316312db4f726286e453dc2d83a);
     (0x1b8c2911e6d7040bc5c6fad30a9eee96fcc2fe8270c80490090a38d529d7a405,0xed4cca8da452c28da649cdeac09f55f6428506045b7f2cef1b6e2ea2bf4181cb);
     (0x485c5d43ade9d62f9b169d9b63825856bb04f85a311e84b88aeb4319d5831839,0x5ff79a1a0d96d8e290c3ccaa3a11bb576fb1fd4bdc5fdaf97a8d71ac81f77cee);
     (0xc66e93ae3417534082fd41c01fbc8c286dbbf136c7d77c00c8e13113bfe330fe,0x4adb91658d7fe86069ea39490907dc31eca9e83e40384f8a4e1d8f454a6aa599);
     (0x027001d8a9657b53339f2519615c81ff284d91115d997226d6b1199c70a29250,0x2d20b5334f8873720044da2b57825d5884c2dd3f637f2baf1cafc44e90bac5a3);
     (0xa2df685d26ddb458d4a0b8545d03741302e358d12b0d40e94a30cfccfdc2bf69,0xe3570f8afbc08f54174510a0b8d1f385774454f7ec81819ce2d50090226b223e);
     (0x232f3194e50cd48064d6813e85aaca14d04e6f95784c4c23e9a22d6b8cc9dddc,0x02db7be6c06eb820e174ce6441855183476c880448cdae00d6e657d48c3d44d5);
     (0x655e54b0264a130f992e9465866c50756e6270208e8484a03de3a9e36d0f7424,0x2367489e7c536b4f0a26a592d329670c40b1156d1cb49ed39c0e84f16155a211);
     (0x274bffedd7df5c310a5f8e797a59eeb79da34749e1cc512e9a6fad44da982702,0x9a26d8a8883451784b07730c75cf64eeae6c3d9e2995205eed712adc71ec4125);
     (0xabd2c7b65a380209024bb898addd7c2de03c3666df7e87bdd0dfe7ee2c9ace8a,0xa4d27feb74f04b73b24ee36de988db524535b40aaf82622109fd127d894eb58f);
     (0x01f1cfbb5e5beb8ff84e10dc67bd8a6f6cf2c9c89398a2ab99cabffbf6e84bac,0x1caa3f2a1e8070e9355ab7a9997882f7b9b62351f83eb827df5d7d8f9f85aad7);
     (0xa4c982d8a3503b6dd96f82af5add2cc49a808c3c6cb140cfcc633e6048411cf9,0xb94884321ba93f33ebc5f7e9d2b60e735bf4e6b2a4fdffc22529ada0a911d340);
     (0x5622a0f04322ef0874fb5d57d2b28984e34539d802914394a85a37c7bb1345b0,0xe0fc69620df440c2f080db1adf49b88a57b10fb08c940ded82956ebc3eca94ac);
     (0xbe317c1fbfb62cdfcd963820631758e500870152dcd1868918bc4d4be9605865,0xb31cea9738ca3c5da62c68797a5cb19a85c46f91505392263b4e76a85b83f97d);
     (0x0d27ff2c0761ad6612ef846fc15040e6633105a87389488402aac980c1e071ea,0x3983f6cf28ac804b0b9a7e1c14b96690f23a81981498fb22f1438a215422b830);
     (0x6f8cb7f2b22e3212ea9274972c949c9daa4e038894694825eeb2b5c541ac0600,0xa4bd02469cc392f715fe396cfa381b3d60508bc9f1c19a81edb0eee255a9d6a8);
     (0x56b65f0eb0e0d5232701668c4dc58b396cc6963bd0ddf635bd01aff4d04d7b13,0xa841e24dc3112c038384723d83b31944fe17abc8337135590a20903042dfcf33);
     (0xfbd13bd27c29cead0e2f7cba402c6aee30b86d341f0a59a9b38e113fbe3b13e7,0x7eea9642c57bbda05e745ba83f8bc9b9dba4baba2fc85db7452ad8613bac65be);
     (0x232a60ca5561191cd733b1e89245653d1d4979be6f2b3eff17138709020141b2,0x8bfd995d4aeb63d92b4277f568602befde0152d848b9f3a523e0023357998208);
     (0x7fa1dd6879a59bf5706269a9ae62bb8182d4dd31fd328e54481448a1132699fb,0x731d61c3b3f491627605e541bc6904a10f2d906d04404ebfbded1c89f005b85f);
     (0x6e4c783bb1faefc7339e56775a81499e08006919ed3328d59ef39bb462e565f0,0x5e9f454e5dd1e7792bb6ba8ec511fbaea677bca29c263a225e123ff40befd38c);
     (0xd29427ae3adebf93d53d1dc61ae80caeeb5aef2d4fd6a298f419c74e221cf518,0x546f7c085c11bd8069c7a5164484811dc9e5fa67b9df4ddd0d42dc9af4fda6c2);
     (0x682c5f66440556aff859af0d2eba18344a6051c8c2772e830ee3834311efd28c,0x7567e51657af4aa9eddf0f91c34201c1560340d95cfce3afd6d478b88c00309f);
     (0xe9f7bdc1ea42ba3e7d1862af5711ab6ad6a04aab03e65a39fe925521c593f7a0,0x5775ccd397d5dbb8b5b609f6b1e17818549d048aeb4afc9e3da1d095fb177cd1);
     (0xd438a667dec21133542f9051276e5cd618766e0c552c2dc313eb031e30195b81,0xffe1c7a8bb9653505c23b88c503b19bfc214e6577b68725dbb4e4a411af3461b);
     (0x3a1f26b13fb227d899046376d53cab59136a372bdb527ada26298f001e9c1e6f,0x1f338442035a27fca8554031daaf296806f2d3800d63ad276b10ad5c640ee8e1);
     (0x76fda0e2fddd9b3cbb0ceb5991f7f143fb079071cfa8fd082efde654b56d2e60,0x5cbadf07150e83fde70f74df383353748a701377594947564a83ab959dd10919);
     (0x49f00a840e196a3ad2b18e74fa135371702dfdb8313880bf15967d7186d805c1,0xfa37710963888b3e08158aa63491a5f17bd055ffc8293756a3c9a82ac33d42a9);
     (0xc0859508b193c7929221bb68b5c609b518da1da9dec7c0e2839ed5e8a5397b77,0xd16447a71c5dd097cd41ba56c028e871debf2303b0cc1c748460f4e5d18d610c);
     (0x1d4559dbc4930883cde3d7441eb82c4e8fb736b72b0b88d203b2eb7da8e5e3c6,0x7fbb9d64ca13939902d9b85fc0967950cac1cc3dab15b7024e4b13bf30a70ce5);
     (0x3b5ad9c39dd2c78acdfd0a989365616c907bcadfff789c296600ba46a1e87a84,0xf13e9e74aae805f81c86d75e55010eb91596697cd0aba1c204b72ea3ce630bef);
     (0xb412725b383e8c8b3b552427ccdd57d8df52fcf5a193817e39a9ca05f71bb683,0x5aa4b43a0893d432144112698e3732a423428561c11727c97b5ab7408d6912dc);
     (0xc9cfb10167382880dda17d2cbbd2d63d9376579291b46d191f8012b98dcc889c,0xf3eca9a000e729d7faa1d75d1132f6e269f17a73121029fc21822501564368a8);
     (0x3a934f7a633957613f9f203e30218eb730f58884b64af81dec5148f17cd037ed,0x6ae438b6a4832c64e204d710630351749bf147f21eb4d553af34f714fe38694c);
     (0x5ea38c0251273380b9eff73a6eb688227c545f460aa5a7b4d704d3c695c22618,0xd10c46a6106b2c47894422e827560cd0cef393380b0d4fb514c7cdb94ea3c51a);
     (0x5c74951bc6d6113ca816bb7e77b43c99df6cf9bff9ef1b81aab2a3af59389209,0x5ab2b2f4ed1ee2ad3c53f9f3288acd8e9dee4fe0ea04dc5718b3f184f4fd22db);
     (0x2ce1da8cfc2d5b7d582b7baa6282b0b8fd9b1602fbbd190481a056410f9b1c73,0xf4bc993320fc79cdfe30b7b1bac369c5761ec360bc7da93d798e868c47d89802);
     (0x4be12bed43ec6ec5153e34cba7406abfc8702ffa37d2602f733dcd1b56e981da,0x88d1fd2d63889c53e359e329e67ce4444ec190d842a77ebb428b6108a9e0c3af);
     (0xad1aa9fd0f4718efc2352537f2997ceaa7bfa2273b6277c6100ec0597186150c,0x2a9171e03fca69b7d33ead261d84bb5fd4d3485bb564506ac9e8c08c5b418960);
     (0x342cd64f2715eded9ba708c76c918742e90454d8f8fd5365c202a8d5eb1f3bf1,0x4f1ac00d1e3e5601dad0361995db6e7c0b12cfe3e2fa50a17aaa91520774fabb);
     (0xf173300cd638f739ad6bf244ecb111948a2ed56ddda3d0b0fba16a80a5a8c586,0xa9523f15e98501cf1b51e2556b0690127eacc319dc16b6368daffb503afb1c4f);
     (0xdc8fa1780d184b3983bfc829bde11caaa938d647dabbe5d55fedb8d3f446b9f8,0xff7805735058727e10db07061623d4bea934e3a1ec4c73c6a92585ca6476e7cf);
     (0x8e4f87026aa998849f440cb8d482b21f39c9047871ae348307ae41db52fd1e6c,0x730e8d132852704973d283b86514b052d915ae66112881a0d39142e44dd9179b);
     (0x1e8fff8178cce28848c4feef1b3574fd034c057160621bedc218b66af7f7bd52,0x92c0e7b9091ff11d417f6d96557e6372e71274100800d1355f648c3d84a9b718);
     (0xfbeb6237e9386fdad023e207d205fdf015d2b188806dcf33da0a342771ca1448,0x80bbd78fad37ebdf2b31350a60599b215826615a3f27614290c5a04fbba600ac);
     (0xf212001e6e8b6a1d3fa9bd0cf4cec1b0f2355773db7bc8ad7c12c1a1bcbe041d,0x7db6f4a38f675a8532734b24c2addf9323366c5bf7b3cb798feba2dc3bcc3e99);
     (0xb32bb73d84b4a70d273055958cd9b53eeb4ea48cdcfac13b04ebc2d714f4e880,0xecd1e9d371b16173630070977d4f0e69311d59598fcf548c2c66d65b613b9622);
     (0x8b93d61d065a6d4a8827ed4dac42c08d259dfc681169b4b7acfc7f8aa448886e,0x8182c9e0b2d2942fd027a4547713f9813174ef3ef64bca985ef3b7c12862876b);
     (0x6c58334b0c09f60c43e06bcf5bdea2d1b51cc33414a6ffe7e164323069ba1421,0x9fed6d8b62cf77deb35c1a3101e51fa78253287eefe9dde1b83d31be0cc70b5c);
     (0x240a9c709abdb5c20737b560dac790c3c4350ab47c82d4f36acd64bdd17f2ade,0x45600e3b69e5d459dbd684a075f91cfec84c4fff79b5cd5be7a70c7753fee6e3);
     (0xdb3c2a558291aa84e278d1be83daf51e749f5e4288d3239bfb19ec95621f42ec,0xc0f6771538b60c6d7cb7a0af86d7aa0b442e4bf385fce74bcefd8181630253ce);
     (0x7af7192969b50bcd6b8851a653e4ea3a27a5d8b3f2f25e2da3abaeffc1ace7b5,0x0a0bf1a1be4e52f5323e52712a7b6f946cc8f347bc5df27659d029c9a15a0b85);
     (0x8ecb87518dbb44a3f766ecb6f15261882f694455cf1cdcab337d01e5f3fd0353,0xba0796b82d74e6e102a031d4e87c77e9fb6e730d4ce6e27fbd85724168df5ab7);
     (0x764f85eceacd27993175d0d7e6e484f2c01e6105fe058e3bc2d93c267cd6415c,0xd32719c55b7479e023e69af0f958da524922eb97338c3cd62b9897ea54a4f896);
     (0x1c2a9c2e5d5d8fa24361cc0d229d858ac0ca65949da6a21abccc72503eca393b,0xa17b3bfad4af5837b7a62eb2687fc79f89d85f97388e89a89d97e02bf081a0dc);
     (0x81668547dba5d11faaf1ec396858c7d7819f627010f5a65c07cbbaf046bdd2b3,0x903618c2c1d0d8d381a23cea6425248ebc2606bb8eb05820827b0468f7a994c8);
     (0x5854694ce528e5eef9caec02bb7e1efae56e73f5aab09646713e421cc03bdd26,0x499f7ab215875d3bd9a16c08361a4a451c106e09e05a15dd12ddcc6ec407ec5b);
     (0xd669c752fdd7210e9829c641a2c6a72c10bd69ef4fa7fecfba8825f5183a7680,0xf4c64926a81d7e34efce262469709729ef971be65ccf7f50f2e517f1d2ccdc55);
     (0xa267d03155b3fc106888deead598c9b1335fa62c7f31d24cfccd226286bf3a93,0x045173fc37ffa011bdb4a6c744a5cc62888ebd1c7bbd7c61684e26145f20e558);
     (0xabf955cbcec4a57834e7b916a71e611c6e9b8441bd6231d09c15474b8de2420d,0x0bc454a142b56d203edc8018aa3fef8bf236f8713e826548193bc23653e0b309);
     (0x5c2a2764a43afac8ab28de3f4d4df0ec3e762710e4f801e68525b9a9b47d6871,0xfc5ea8d670535fb938ef5a4503cda4c83cca52fca62a85672e4a64e039f509da);
     (0xcc1c7be35c6e9fd42445cd4e8b5c68be98f60a1189ec26445960e35e253db980,0x38af65452961df6aca19f4228a8d7bb6920f0259c2b8e414992c1079bb1e4112);
     (0x28c206e84c2effe67b9ef51ece4a63c9757321daed9a69b4aea1855b5b6432cc,0xbea6936273d4242f2e87fe128f73dc0ef935607e13fd2f886eee5297dd8abc96);
     (0xabbfc601a7070a070852b416671bb5f3eee48f87252fe79fb457bce0f8328645,0x4ee9e310ba1519aee637c203b3e8dc33ea83ad31ba13428950e665081a713f80);
     (0xd993fdf52e32cfe37c87b4043112b314bd8fe1bb8291d8aeed0224835924451b,0xec7a28d2c53f2d7dde6b3dffaa1756fbcf2d50062612c5a920f9b157a0cb1ff3);
     (0x7531d5c22459a80dda0d7efe55c370b5bf6152075825be73552a9d5afff23adb,0x038710d732d9cff68d8b7d144a04613bb02c2409463f7867e9c276b0f31422dc);
     (0x51e38af7902adeb382487975cc98fa3c74e86c858184acc963bf0d1c6ed46d56,0xb6a1186c6a0377c8848db8e8c026bd9443b891b9c8498591dded86749cfd0ea1);
     (0x3ffc5df8d64ce875de54f83713cd3125543838eca4f08b96766fb94021b97d03,0x8d9fb8339001006d546115d97b87b6bded4f025d49cacf20a71b921c30f80ac6);
     (0x7d421b6b5f6c9ea2be15c389529654f5a61053df947c1aeb6dc7eff4edfc8e57,0xe34f7886b918ecb93ffbec20d5287854802563e7d8fe7c31e594d5f2fdad6bc6);
     (0x64c46b9731a965a2aa5cf9b8d009ae1593e6051322db394db4a528569e0bd6a5,0x92336af1204e5a20b695ba1a3c8bfcedff4b292aeb225a555a079974766f34e7);
     (0xca7d5d3bce3d2eae69e39ee3525897b9f6b5f034709d5821e5bae060ac5530e5,0x0134cfe04fc02563752e91167b83f16124f32fa9e9cbe60909492ff818c4bde2);
     (0xa79459d1c40ae10dd2f37061f565d9cace4fa73f3192e5c6fc8b08f8fd23fb08,0x47fbf10f32139b37dfe6e33825d2bde77fad62ac6b0bc9ada2fb36a2cd4cc8b7);
     (0xf26578e664c8c70c0739e05823e5d263d02383bba1d353064ba5ae506649d8f7,0x474028093f1c4415a98d0be768c6d4bef4f7c1b7427355f83136e79677873a94);
     (0x44cc948557b04c962f293eac12b117f272d4d95bfcceaa6137d76d7b3b5ebb1f,0x9e591aedc7ca13f99baea95ffd8e9a0e6a7ee01e5ce5f9f77fad1dac3ba4f7d8);
     (0xc9ba346152991c2b0454ee28d2e10c06857bffdb457e7a35ef1c7d500e1ca804,0x8567a7e0d70e86ad68945bef3f0fbc05a436b1e98424ecbd6f181c20c14c48ed);
     (0x1a26adc2cdb1d480cc8d36850b54b63dfdebf50233f54ebb854e6244b56aa4f8,0x6fa3a5b00bf13fcb07712a03d0132f2a2fc85831914161187ee3416cc0989b26);
     (0x400811c027fcb9d99ba5af463322b1006782b848b3797863854bcb8826caf25f,0xb2ec6cbce78a4f67ac6f124381ff4309cf14cd06da090c3fb6ed9ff0113598de);
     (0x9849332a3f0ab6a3c0aba8e814e96ddd4826ab59c0bc947f2f5f4f0bc45b917b,0xd05b3b3cfa77ff3070f17a1b6c815788e242ecaff7412008ae893eb3ef8202a2);
     (0x92bdf415242337f8e31678972890b4b9f0c3dd96621cf0ccd93a6aa1055db574,0xef72be026f1969407cb6f477c422ed1d4f695da51a4d8bde326294e63fb9c19a);
     (0x9154a71f8ae6cae1e77c00390d24505a44d02fb2f95a8504ea7d4992739e900e,0xd5c1d83822819cace3245c9018c0709ab936f3a3684c6d9f9112bb2f7bd8ee8a);
     (0x16a0dc8ebd7fed35fa3cc94e1013652ea56a6d5c67ec9bcca4faf115c91d2507,0xc62a60c0d5b7a914cfbf708ff96ae5df4a6cbd0c8193a1336cdc76741498fca8);
     (0x3348d831070a10aaca58414238a76ec9b727702d31a94ad82d44d9cbd6856d47,0x7036e4a2b91b6b19faaf5e4f6ffefb92afeb2ca2685c8437dbae8ba0ae4ddb65);
     (0xbbbe2413316636f221f03790207b5c209fe8f8917fc39a9bc956db427fe50b45,0x001a18b39dcd03761e87ce562f2dc3e2541c74cfa7fbe69b6f3f0accdafc8440);
     (0x9753fa5443c7b879aff091b02bb1609ca2c19742359b37589be7168e34e19ec6,0xb4d6409ea95a003f6e0229de3bbe062c20b691f81fee76a6eb99011d15098655);
     (0xc923dbe4bbb101c93b381bc4c9f9ae00be0d43339a37b7011807086b2178f4f0,0x6dc558f9d8e5232628baf66a048cb919f1788cef363036a159a400f1286a690a);
     (0x117edce3a76e6e45096c5d0e1aac4cfdb7700c7fc4a01a2d826f003b4779c6c9,0xa6ea5058ad9078d7a05ae00392e2f6c33f0529e99a1f9c5a15ea17f4a9d5fe44)]`;;

(* The looked-up entry, as stored (x part, possibly complemented y part), and
   its decoding (the entry of the mathematics), for column j and table s. *)

let p256_comb_sent_x = new_definition
 `p256_comb_sent_x n j s =
  FST(EL (128 * s + p256_comb_idx n j s) p256_comb_tab)`;;

let p256_comb_sent_v = new_definition
 `p256_comb_sent_v n j s =
    let v = SND(EL (128 * s + p256_comb_idx n j s) p256_comb_tab) in
    if p256_comb_neg n j s then 2 EXP 256 - 1 - v else v`;;

let p256_comb_ent_x = new_definition
 `p256_comb_ent_x n j s = p256_comb_dec(p256_comb_sent_x n j s)`;;

let p256_comb_ent_v = new_definition
 `p256_comb_ent_v n j s = p256_comb_dec(p256_comb_sent_v n j s)`;;

(* The states: p256_comb_st n i is the state (xU,yU,xV,yV,W) after column
   7 - i (i = 0..7); p256_comb_cross n i are the 13 values that stage 0
   of column 6 - i (i = 0..6) passes to its stage 1. *)

let p256_comb_st = define
 `p256_comb_st n 0 =
    p256_comb_begin
      (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
      (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
      (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
      (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3)) /\
  p256_comb_st n (SUC i) =
    let (xU,yU,xV,yV,W) = p256_comb_st n i in
    let (W',W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) =
      p256_comb_stage0 xU yU xV yV W
        (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
        (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
        (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
        (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3)) in
    p256_comb_stage1 W' W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`;;

let p256_comb_cross = new_definition
 `p256_comb_cross n i =
    let (xU,yU,xV,yV,W) = p256_comb_st n i in
    p256_comb_stage0 xU yU xV yV W
      (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
      (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
      (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
      (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3))`;;

(* The result: the final addition of the state after column 0, then Y
   negated mod p_256 (0 stays 0) iff flip, as the code does at the end. *)

let p256_comb_result = new_definition
 `p256_comb_result n =
    let (xU,yU,xV,yV,W) = p256_comb_st n 7 in
    let (X,Y,Z) = p256_comb_last xU yU xV yV W in
    (X, (if p256_comb_flip n /\ ~(Y = &0) then &p_256 - Y else Y), Z)`;;

(* ========================================================================= *)
(* The mathematics of the four-table comb: the looked-up entries are         *)
(* reduced, every table entry encodes its point (with the machinery of       *)
(* common/p256_signed_comb.ml), the comb states represent the intended       *)
(* multiples and no addition before the last is exceptional, so that         *)
(* p256_comb_result n represents n * G_256 in plain Jacobian coordinates     *)
(* (P256_COMB_RESULT). Then the glue: COMB_LET_MATCH, which proves an        *)
(* equation p256_comb_<f> args = (outputs) from the node facts of a routine  *)
(* proof, and the unfolding lemmas of the composition.                       *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The mathematics of the four-table comb, on the                            *)
(* exact integer functions of its field operations (no machine code is       *)
(* involved here).                                                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   P256_COMB_SENT_BOUNDS (the looked-up entries are reduced mod p_256)     *)
(*   P256_COMB_TAB_ENC     (every table entry encodes its point; also        *)
(*                          P256_COMB_TAB_POINTS)                            *)
(*   P256_COMB_RESULT      (p256_comb_result n represents n * G_256 in       *)
(*                          plain Jacobian coordinates)                      *)
(* and the parts: P256_COMB_LOOKUP, P256_COMB_COLUMN, P256_COMB_BEGIN,       *)
(* P256_COMB_LAST, P256_COMB_NEG_WEIER, P256_COMB_ST_INV, the recoding       *)
(* lemmas (P256_COMB_R_0, P256_COMB_UV_SUM, ...) and the no-exception facts  *)
(* P256_COMB_NONDEG_*.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The x part and the (possibly complemented) y part of every looked-up      *)
(* table entry are reduced mod p_256.                                        *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_TAB_LENGTH = prove
 (`LENGTH p256_comb_tab = 512`,
  REWRITE_TAC[p256_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P256_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_256 /\ SND e < p_256 /\ 2 EXP 256 - 1 - SND e < p_256)
       p256_comb_tab`,
  REWRITE_TAC[p256_comb_tab; ALL] THEN REWRITE_TAC[p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB_IDX_BOUND = prove
 (`!n j s. p256_comb_idx n j s < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let P256_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 512
       ==> FST(EL k p256_comb_tab) < p_256 /\
           SND(EL k p256_comb_tab) < p_256 /\
           2 EXP 256 - 1 - SND(EL k p256_comb_tab) < p_256`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_256 /\ SND e < p_256 /\
                 2 EXP 256 - 1 - SND e < p_256`;
    `p256_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P256_COMB_TAB_REDUCED; P256_COMB_TAB_LENGTH]);;

let P256_COMB_SENT_BOUNDS = prove
 (`!n j s. s < 4
           ==> p256_comb_sent_x n j s < p_256 /\ p256_comb_sent_v n j s < p_256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * s + p256_comb_idx n j s` P256_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P256_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p256_comb_sent_x; p256_comb_sent_v] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

let P256_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_256)) ==> coprime(c,&p_256)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_256 /\ c rem &p_256 < &p_256` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_256`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P256] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_256))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P256_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_256)) /\ (a * c == b * c) (mod &p_256)
           ==> (a == b) (mod &p_256)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P256_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_256)) /\ ~((b == &0) (mod &p_256))
         ==> ~((a * b == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P256_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian representation (z invertible) and the table encoding. *)

let p256_comb_jac = new_definition
 `p256_comb_jac P (x:int,y:int,z:int) <=>
    ~((z == &0) (mod &p_256)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p256_group /\
          (x == X * z pow 2) (mod &p_256) /\ (y == Y * z pow 3) (mod &p_256)`;;

let p256_comb_enc = new_definition
 `p256_comb_enc P (hx:int,v:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p256_group /\
          (X == &2 * hx) (mod &p_256) /\
          (Y == &2 * v - &p256_comb_h2) (mod &p_256)`;;

(* The general chord on affine points of the curve. *)

let P256_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p256_group /\
        SOME(x2,y2) IN group_carrier p256_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_256)
        ==> group_mul p256_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_256,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_P256_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_256`] P256_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_256 /\ &0 <= b /\ b < &p_256
         ==> ((a == b) (mod &p_256) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_256:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P256_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x y.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_256)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_256) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_256) /\
        (y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_256)
        ==> p256_comb_jac
             (group_inv p256_group
               (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv p256_group (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier p256_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_256)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] P256_HMB_P256_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] P256_HMB_P256_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] P256_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_256:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    P256_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[p256_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_256`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_256`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_256:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_256:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_256`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_256`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_256)`;
    `coprime(xb - xa:int,&p_256)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_256)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_256)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_256)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_256)`;
    `(y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_256))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] P256_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P256_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv p256_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_HMB_P256_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_256)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_256) (mod &p_256)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_256) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_256)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_256)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[P256_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP P256_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_256) (mod &p_256)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P256_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC]);;

let P256_COMB_JAC_SOME = prove
 (`!P x y z. p256_comb_jac P (x,y,z)
             ==> ~((z == &0) (mod &p_256)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier p256_group /\
                         (x == xa * z pow 2) (mod &p_256) /\
                         (y == ya * z pow 3) (mod &p_256)`,
  REWRITE_TAC[p256_comb_jac] THEN MESON_TAC[]);;

let P256_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv p256_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[P256_COMB_SAME_X]);;

let P256_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_256))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] P256_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P256_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_256)) ==> ~((a pow k == &0) (mod &p_256))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P256_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[P256_COMB_NZ_MUL]);;

let P256_COMB_ADD_SYM = prove
 (`!xa ya xb yb m z t s x y.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_256)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_256) /\
        (&2 * t == (xa + xb) * z pow 2) (mod &p_256) /\
        (&2 * s == (ya + yb) * z pow 3) (mod &p_256) /\
        (x == m pow 2 - &2 * t) (mod &p_256) /\
        (y == s + m * (x - t)) (mod &p_256)
        ==> p256_comb_jac
             (group_inv p256_group
               (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P256_COMB_ADD_CORE THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&2 * t == (xa + xb) * z pow 2) (mod &p_256)`;
      `(x == m pow 2 - &2 * t) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[P256_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m * (xb - xa) == z * (yb - ya)) (mod &p_256)`;
      `(&2 * t == (xa + xb) * z pow 2) (mod &p_256)`;
      `(&2 * s == (ya + yb) * z pow 3) (mod &p_256)`;
      `(y == s + m * (x - t)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P256_COMB_ADD_JSYM = prove
 (`!P1 P2 x1 y1 x2 y2 w m z t s x y.
        p256_comb_jac P1 (x1,y1,w) /\ p256_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2) /\
        ~((z == &0) (mod &p_256)) /\
        (m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_256) /\
        (&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_256) /\
        (&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_256) /\
        (x == m pow 2 - &2 * t) (mod &p_256) /\
        (y == s + m * (x - t)) (mod &p_256)
        ==> p256_comb_jac (group_inv p256_group (group_mul p256_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MATCH_MP_TAC P256_COMB_ADD_SYM THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `t:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`; `(y1 == ya * w pow 3) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 2` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`;
      `(&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 == ya * w pow 3) (mod &p_256)`;
      `(y2 == yb * w pow 3) (mod &p_256)`;
      `(&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P256_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_256))`,
  REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_256)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[P256_COMB_REDUCED_CONG]);;

let P256_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_256) /\ ~((b == &0) (mod &p_256))
         ==> ~((a == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_256)`;
                         `(a == &0) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_ADD_ONE = prove
 (`!P1 P2 x1 y1 x2 y2 w k z m x y.
        p256_comb_jac P1 (x1,y1,w) /\ p256_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2) /\
        ~((k == &0) (mod &p_256)) /\
        (z == w * k * (x1 - x2)) (mod &p_256) /\
        (m == k * (y2 - y1)) (mod &p_256) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)
        ==> p256_comb_jac (group_inv p256_group (group_mul p256_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN
    EXISTS_TAC `w * k * w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == w * k * (x1 - x2)) (mod &p_256)`;
        `(x1 == xa * w pow 2) (mod &p_256)`;
        `(x2 == xb * w pow 2) (mod &p_256)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT(MATCH_MP_TAC P256_COMB_NZ_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
      MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb)) =
    group_mul p256_group (SOME(xb,yb)) (SOME(xa,ya))`
  SUBST1_TAC THENL
   [MP_TAC ABELIAN_P256_GROUP THEN REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_ADD_CORE THEN
  EXISTS_TAC `--m:int` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`; `(y1 == ya * w pow 3) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(m == k * (y2 - y1)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(y == y2 * (k * (x1 - x2)) pow 3 +
             m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* Congruences of the field operations.                                      *)
(* ========================================================================= *)

let P256_COMB_HALF_CONST = prove
 (`&2 * &((p_256 + 1) DIV 2):int = &p_256 + &1`,
  REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let P256_COMB_LET_CONGS = map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[p256_comb_add; p256_comb_sub; p256_comb_mul; p256_comb_sqr;
               p256_comb_dot; p256_comb_nadd; INT_REM_MOD_SELF] THEN
   TRY(REWRITE_TAC[p256_comb_half] THEN
       MP_TAC(SPECL [`a * &((p_256 + 1) DIV 2):int`; `&p_256:int`]
         INT_REM_MOD_SELF) THEN
       MP_TAC P256_COMB_HALF_CONST THEN
       SPEC_TAC(`(a * &((p_256 + 1) DIV 2)) rem &p_256`,`h:int`) THEN
       SPEC_TAC(`&((p_256 + 1) DIV 2):int`,`k:int`) THEN
       CONV_TAC INTEGER_RULE)))
 [`!a b v. p256_comb_add a b = v ==> (v == a + b) (mod &p_256)`;
  `!a b v. p256_comb_sub a b = v ==> (v == a - b) (mod &p_256)`;
  `!a b v. p256_comb_mul a b = v ==> (v == a * b) (mod &p_256)`;
  `!a v. p256_comb_sqr a = v ==> (v == a pow 2) (mod &p_256)`;
  `!a v. p256_comb_half a = v ==> (&2 * v == a) (mod &p_256)`;
  `!a b v. p256_comb_nadd a b = v ==> (v == --(a + b)) (mod &p_256)`;
  `!a b c d v. p256_comb_dot a b c d = v
               ==> (v == a * b + c * d) (mod &p_256)`];;

let P256_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) P256_COMB_LET_CONGS
  with Failure _ -> th;;

let P256_COMB_LET_CONG_TAC = RULE_ASSUM_TAC P256_COMB_LET_CONG_RULE;;

(* ========================================================================= *)
(* Tactics for the column proofs.                                            *)
(* ========================================================================= *)

(* The variable defined by a congruence assumption (v == e) or (&2 * v == e) *)
let p256_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else
      let op,args = strip_comb l in
      if op = `( * ):int->int->int` && rand(rator l) = `&2:int` &&
         is_var(rand l) then rand l
      else fail()
  with Failure _ -> failwith "p256_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)
let P256_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(p256_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable). *)
let P256_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let P256_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_256) /\ ~((b == &0) (mod &p_256))
           ==> ~((a == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_256)`;
                         `(a == &0) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_256), proved from v == e (mod p_256)  *)
(* (by P256_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).            *)
let P256_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_256:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_MUL; P256_COMB_NZ_POW] THEN
    P256_COMB_CONG_TAC names;
    ALL_TAC];;

(* ========================================================================= *)
(* More group and chord lemmas for the column theorem.                       *)
(* ========================================================================= *)

let P256_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
         ~(X = Y) /\ ~(X = group_inv p256_group Y)
         ==> ~(group_inv p256_group X = group_inv p256_group Y) /\
             ~(group_inv p256_group X =
               group_inv p256_group (group_inv p256_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let P256_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier p256_group /\ Y IN group_carrier p256_group
         ==> group_inv p256_group
              (group_mul p256_group (group_inv p256_group X)
                                    (group_inv p256_group Y)) =
             group_mul p256_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC ABELIAN_P256_GROUP THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:(int#int)option`; `X:(int#int)option`]) THEN
  ASM_REWRITE_TAC[]);;

let P256_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2 w.
        p256_comb_jac P1 (x1,y1,w) /\ p256_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_NZ_MUL THEN ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P256_COMB_JAC_XDIFF_NZ_INV = prove
 (`!X Y x1 y1 x2 y2 w.
        X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
        p256_comb_jac (group_inv p256_group X) (x1,y1,w) /\
        p256_comb_jac (group_inv p256_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p256_group Y)
        ==> ~((x1 - x2 == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv p256_group X:(int#int)option`;
    `group_inv p256_group Y:(int#int)option`;
    `y1:int`; `y2:int`; `w:int`] THEN
  ASM_SIMP_TAC[P256_COMB_INV_NE]);;

let P256_COMB_ADD_ONE_INV = prove
 (`!X Y x1 y1 x2 y2 w k z m x y.
        X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
        p256_comb_jac (group_inv p256_group X) (x1,y1,w) /\
        p256_comb_jac (group_inv p256_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p256_group Y) /\
        ~((k == &0) (mod &p_256)) /\
        (z == w * k * (x1 - x2)) (mod &p_256) /\
        (m == k * (y2 - y1)) (mod &p_256) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)
        ==> p256_comb_jac (group_mul p256_group X Y) (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul p256_group X Y =
    group_inv p256_group (group_mul p256_group (group_inv p256_group X)
                                               (group_inv p256_group Y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[P256_COMB_INV_MUL_INV]; ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_ADD_ONE THEN
  MAP_EVERY EXISTS_TAC
   [`x1:int`; `y1:int`; `x2:int`; `y2:int`; `w:int`; `k:int`; `m:int`] THEN
  ASM_SIMP_TAC[P256_COMB_INV_NE]);;

(* ========================================================================= *)
(* The generic column theorem: stage1 (stage0 ...) adds the four looked-up   *)
(* points to the state (P,Q) -> (E0 + E1 + P + Q, E2 + E3 + P + Q).          *)
(* ========================================================================= *)

let P256_COMB_COLUMN = prove
 (`!P Q E0 E1 E2 E3 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt oxU oyU oxV oyV oW.
     p256_comb_jac P (ixU,iyU,iW) /\ p256_comb_jac Q (ixV,iyV,iW) /\
     p256_comb_enc E0 (ix0,iv0) /\ p256_comb_enc E1 (ix1,iv1) /\
     p256_comb_enc E2 (ix2,iv2) /\ p256_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p256_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p256_group E3) /\
     ~(P = Q) /\ ~(P = group_inv p256_group Q) /\
     ~(group_mul p256_group E0 E1 = group_mul p256_group P Q) /\
     ~(group_mul p256_group E0 E1 =
       group_inv p256_group (group_mul p256_group P Q)) /\
     ~(group_mul p256_group E2 E3 = group_mul p256_group P Q) /\
     ~(group_mul p256_group E2 E3 =
       group_inv p256_group (group_mul p256_group P Q))
     ==> p256_comb_stage0 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
         p256_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
           =
         (oxU,oyU,oxV,oyV,oW)
         ==> p256_comb_jac (group_mul p256_group (group_mul p256_group E0 E1)
                                    (group_mul p256_group P Q)) (oxU,oyU,oW) /\
             p256_comb_jac (group_mul p256_group (group_mul p256_group E2 E3)
                                    (group_mul p256_group P Q)) (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p256_comb_stage0; p256_comb_stage1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_comb_enc]) THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_COMB_JAC_SOME o check
    (fun th -> free_in `P:(int#int)option` (concl th) &&
               can (term_match [] `p256_comb_jac P t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xp:int` (X_CHOOSE_THEN `yp:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_COMB_JAC_SOME o check
    (fun th -> free_in `Q:(int#int)option` (concl th) &&
               can (term_match [] `p256_comb_jac Q t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `xq:int` (X_CHOOSE_THEN `yq:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(xp:int = xq)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d0 == &0) (mod &p_256)) /\ ~((d1 == &0) (mod &p_256)) /\
                ~((d == &0) (mod &p_256))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC P256_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d0"; "ex0"; "ex1"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d1"; "ex2"; "ex3"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `iW pow 2 * (xq - xp):int` THEN EXISTS_TAC `&1:int` THEN
      CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d"; "ixU"; "ixV"];
        MATCH_MP_TAC P256_COMB_NZ_MUL THEN ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P256_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  P256_COMB_NZ_BY_TAC `Q':int` `d * g:int` ["Q'"] THEN
  P256_COMB_NZ_BY_TAC `cW:int` `iW * Q':int` ["cW"] THEN
  SUBGOAL_THEN
   `p256_comb_jac (group_inv p256_group
      (group_mul p256_group (SOME(ex0,ey0)) (SOME(ex1,ey1)))) (cxA,yA,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmA:int`; `tA:int`; `csA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["cmA"; "lA"; "Z"; "cW"; "Q'"; "g"; "d0"; "eA";
                "ex0"; "ex1"; "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      P256_COMB_CONG_TAC ["csA"; "sA0"; "cW3"; "W2_"; "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["cxA"; "xA0"; "mA2"];
      P256_COMB_CONG_TAC ["yA"; "cxAt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p256_comb_jac (group_inv p256_group
      (group_mul p256_group (SOME(ex2,ey2)) (SOME(ex3,ey3)))) (xB,yB,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmB:int`; `ctB:int`; `csB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["cmB"; "lB"; "Z"; "cW"; "Q'"; "g"; "d1"; "eB";
                "ex2"; "ex3"; "ey2"; "ey3"];
      P256_COMB_CONG_TAC ["ctB"; "x23"; "W2_"; "ex2"; "ex3"];
      P256_COMB_CONG_TAC ["csB"; "sB0"; "cW3"; "W2_"; "ey2"; "ey3"];
      P256_COMB_CONG_TAC ["xB"; "xB0"; "mB2"];
      P256_COMB_CONG_TAC ["yB"; "xBt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p256_comb_jac (group_inv p256_group
      (group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq)))) (xR,yR,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_JSYM THEN
    MAP_EVERY EXISTS_TAC [`ixU:int`; `iyU:int`; `ixV:int`; `iyV:int`; `iW:int`;
                          `cmR:int`; `ctR1:int`; `cf1 * csY:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["cmR"; "ee"; "cW"; "Q'"; "d"];
      P256_COMB_CONG_TAC ["ctR1"; "sU"; "f0"; "Q2_"; "cW"];
      P256_COMB_CONG_TAC ["cf1"; "csY"; "f0"; "Q2_"; "cW"];
      P256_COMB_CONG_TAC ["xR"; "xR0"; "mR2"];
      P256_COMB_CONG_TAC ["yR"; "xRt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a == &0) (mod &p_256)) /\ ~((b == &0) (mod &p_256))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_CONG_NZ THENL
     [EXISTS_TAC `cxA - xR:int` THEN CONJ_TAC THENL
      [P256_COMB_CONG_TAC ["a"]; ALL_TAC] THEN
      MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p256_group (SOME(ex0,ey0)) (SOME(ex1,ey1))`;
        `group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yA:int`; `yR:int`; `cW:int`];
      EXISTS_TAC `xB - xR:int` THEN CONJ_TAC THENL
      [P256_COMB_CONG_TAC ["b"]; ALL_TAC] THEN
      MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p256_group (SOME(ex2,ey2)) (SOME(ex3,ey3))`;
        `group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yB:int`; `yR:int`; `cW:int`]] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC P256_COMB_ADD_ONE_INV THENL
   [MAP_EVERY EXISTS_TAC [`cxA:int`; `yA:int`; `xR:int`; `yR:int`; `cW:int`;
                          `b:int`; `mU:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["oW"; "PP"; "a"];
      P256_COMB_CONG_TAC ["mU"; "dA"];
      P256_COMB_CONG_TAC ["oxU"; "nAR"; "f1n"; "PP"; "a"];
      P256_COMB_CONG_TAC ["oyU"; "P3"; "f1n"; "PP"; "a"; "nUn"; "n1"]];
    MAP_EVERY EXISTS_TAC [`xB:int`; `yB:int`; `xR:int`; `yR:int`; `cW:int`;
                          `a:int`; `mV:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["oW"; "PP"; "b"];
      P256_COMB_CONG_TAC ["mV"; "dB"];
      P256_COMB_CONG_TAC ["oxV"; "nBR"; "f1n"; "PP"; "b"];
      P256_COMB_CONG_TAC ["oyV"; "P3"; "f1n"; "PP"; "b"; "nVn"; "n1"]]]);;

(* ========================================================================= *)
(* The first column (p256_comb_begin0/1), the final addition and the final   *)
(* optional negation.                                                        *)
(* ========================================================================= *)

let P256_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 ctA ctB cmA cmA2 clB oxU oyU oxV oyV oW.
     p256_comb_enc E0 (ix0,iv0) /\ p256_comb_enc E1 (ix1,iv1) /\
     p256_comb_enc E2 (ix2,iv2) /\ p256_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p256_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p256_group E3)
     ==> p256_comb_begin0 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,ctA,ctB,cmA,cmA2,clB) /\
         p256_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
           ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 = (oxU,oyU,oxV,oyV,oW)
         ==> p256_comb_jac (group_inv p256_group (group_mul p256_group E0 E1))
                           (oxU,oyU,oW) /\
             p256_comb_jac (group_inv p256_group (group_mul p256_group E2 E3))
                           (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p256_comb_begin0; p256_comb_begin1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_comb_enc]) THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((clB == &0) (mod &p_256)) /\ ~((LA == &0) (mod &p_256))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["clB"; "ex0"; "ex1"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["LA"; "ex2"; "ex3"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P256_COMB_NZ_BY_TAC `dd0:int` `clB:int` ["dd0"] THEN
  P256_COMB_NZ_BY_TAC `oW:int` `LA * dd0:int` ["oW"] THEN
  CONJ_TAC THEN MATCH_MP_TAC P256_COMB_ADD_SYM THENL
   [MAP_EVERY EXISTS_TAC [`cmA:int`; `ctA:int`; `sA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["cmA"; "dd6"; "oW"; "dd0"; "clB"; "ex0"; "ex1";
                          "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["ctA"; "X01_"; "dd4"; "W2_"; "dd1"; "ex0"; "ex1"];
      P256_COMB_CONG_TAC ["sA"; "sA0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey0";
                          "ey1"];
      P256_COMB_CONG_TAC ["oxU"; "xA0"; "cmA2"; "dd7"];
      P256_COMB_CONG_TAC ["oyU"; "xAt"]];
    MAP_EVERY EXISTS_TAC [`mB:int`; `ctB:int`; `sB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mB"; "eB"; "oW"; "dd0"; "LA"; "ex2"; "ex3"; "ey2";
                          "ey3"];
      P256_COMB_CONG_TAC ["ctB"; "X23_"; "dd4"; "W2_"; "dd1"; "ex2"; "ex3"];
      P256_COMB_CONG_TAC ["sB"; "sB0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey2";
                          "ey3"];
      P256_COMB_CONG_TAC ["oxV"; "xB0"; "mB2"];
      P256_COMB_CONG_TAC ["oyV"; "xBt"]]]);;

(* From the Jacobian congruence form to weierstrass_of_jacobian. *)

let P256_COMB_JAC_IN = prove
 (`!P x y z. p256_comb_jac P (x,y,z) ==> P IN group_carrier p256_group`,
  REWRITE_TAC[p256_comb_jac] THEN MESON_TAC[]);;

let P256_COMB_JAC_WEIER = prove
 (`!P x y z. p256_comb_jac P (x,y,z) /\
             &0 <= x /\ x < &p_256 /\ &0 <= y /\ y < &p_256 /\
             &0 <= z /\ z < &p_256
             ==> weierstrass_of_jacobian (integer_mod_ring p_256) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[P256_HMB_P256_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_256`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_256 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_256] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_256))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_256)`;
    UNDISCH_TAC `(y == ya * z pow 3) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The final addition U + V of the last state. *)

let P256_COMB_LAST_RANGE = prove
 (`!xU yU xV yV W X Y Z.
     p256_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_256 /\ &0 <= Y /\ Y < &p_256 /\
         &0 <= Z /\ Z < &p_256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_last] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[p256_comb_sub; p256_comb_add; p256_comb_mul] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC);;

let P256_COMB_JAC_INV_X = prove
 (`!P Q x1 y1 x2 y2 w.
        p256_comb_jac P (x1,y1,w) /\ p256_comb_jac Q (x2,y2,w) /\
        P = group_inv p256_group Q
        ==> (x2 - x1 == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv p256_group Q` THEN
    ASM_REWRITE_TAC[P256_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_256)`;
    `(x2 == xb * w pow 2) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_LAST = prove
 (`!P Q xU yU xV yV W X Y Z.
     p256_comb_jac P (xU,yU,W) /\ p256_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     p256_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_256 /\ &0 <= Y /\ Y < &p_256 /\
         &0 <= Z /\ Z < &p_256 /\
         weierstrass_of_jacobian (integer_mod_ring p_256) (X,Y,Z) =
         group_inv p256_group (group_mul p256_group P Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP P256_COMB_LAST_RANGE th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p256_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  SUBGOAL_THEN `P IN group_carrier p256_group /\ Q IN group_carrier p256_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[P256_COMB_JAC_IN]; ALL_TAC] THEN
  ASM_CASES_TAC `P = group_inv p256_group Q` THENL
   [SUBGOAL_THEN `Z = &0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`Z:int`; `&0:int`] P256_COMB_REDUCED_CONG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_256] THEN INT_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
        P256_COMB_JAC_INV_X) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(Z == W * d) (mod &p_256)`; `(d == xV - xU) (mod &p_256)`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_ID] THEN
      REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[P256_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_JAC_WEIER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC P256_COMB_ADD_JSYM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                        `e:int`; `t1:int`; `oo:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((W == &0) (mod &p_256))` ASSUME_TAC THENL
   [ASM_MESON_TAC[P256_COMB_JAC_SOME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN EXISTS_TAC `xV - xU:int` THEN
    CONJ_TAC THENL [P256_COMB_CONG_TAC ["d"]; ALL_TAC] THEN
    MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `P:(int#int)option`;
                          `yV:int`; `yU:int`; `W:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN EXISTS_TAC `W * d:int` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_MUL] THEN P256_COMB_CONG_TAC ["Z"];
    P256_COMB_CONG_TAC ["e"; "Z"; "d"];
    P256_COMB_CONG_TAC ["t1"; "c"; "q"; "sU"; "Z"];
    P256_COMB_CONG_TAC ["oo"; "u"; "sY"; "c"; "q"; "Z"];
    P256_COMB_CONG_TAC ["X"; "X0_"; "e2"];
    P256_COMB_CONG_TAC ["Y"; "Y0"; "Xt"]]);;

(* The final optional negation of y (0 stays 0). *)

let P256_COMB_NEG_REM = prove
 (`!y. &0 <= y /\ y < &p_256
       ==> (if y = &0 then &0 else &p_256 - y) = --y rem &p_256`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
  SUBGOAL_THEN `&0:int < &p_256` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; p_256] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_NUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_NEG_0; INT_CONG_REFL] THENL
   [ASM_INT_ARITH_TAC;
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE]]);;

let P256_COMB_NEG_WEIER = prove
 (`!x y z. &0 <= y /\ y < &p_256
           ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                 (x,(if y = &0 then &0 else &p_256 - y),z) =
               group_inv p256_group
                (weierstrass_of_jacobian (integer_mod_ring p_256) (x,y,z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_COMB_NEG_REM] THEN
  REWRITE_TAC[weierstrass_of_jacobian; P256_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_LNEG]);;

(* ========================================================================= *)
(* The table: every entry of p256_comb_tab encodes its point.                *)
(* ========================================================================= *)

(* The scalar of entry e of table s:                                         *)
(*   2^(64s+56) + sum_{u<7} (2 e_u - 1) 2^(64s+8u).                         *)

let p256_comb_tent = new_definition
 `p256_comb_tent s e =
    &2 pow (64 * s + 56) +
    isum (0..6) (\u. p256_hmb_sbit e u * &2 pow (64 * s + 8 * u))`;;

let P256_COMB_TENT_CONV =
  REWRITE_CONV[p256_comb_tent; p256_hmb_sbit] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The affine points of the entries of table s, by chords from the tooth     *)
(* points 2^(64s+8u) G (p256_hmb_pow2): entry 0 is the top tooth minus the 7     *)
(* others, and entry idx is entry idx - 2^t plus 2^(64s+8t+1) G for the     *)
(* lowest set bit t of idx.                                                  *)

let p256_comb_row =
  let cache = Array.make 4 [||] in
  fun s ->
    if s < 0 || s > 3 then failwith "p256_comb_row: out of range" else
    if Array.length cache.(s) > 0 then cache.(s) else
    let b = 64 * s in
    let e0 = itlist
     (fun u th -> P256_HMB_CHORD_RULE th (P256_HMB_NEG_RULE (p256_hmb_pow2 (b + 8 * u))))
     (rev(0--6)) (p256_hmb_pow2 (b + 56)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = p256_hmb_lowbit idx in
      arr.(idx) <- P256_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                  (p256_hmb_pow2 (b + 8 * t0 + 1))
    done;
    cache.(s) <- arr; arr;;

let P256_COMB_ENC_INTRO = prove
 (`!P x y hx v.
      P = SOME(&x,&y) /\ P IN group_carrier p256_group /\
      (&x == &2 * &hx) (mod &p_256) /\
      (&y == &2 * &v - &p256_comb_h2) (mod &p_256)
      ==> p256_comb_enc P (&hx,&v)`,
  REWRITE_TAC[p256_comb_enc] THEN MESON_TAC[]);;

(* The inverse of 2^256 mod p_256, and the decoding of a numeral. *)

let P256_COMB_RI = prove
 (`inverse_mod p_256 (2 EXP 256) =
   115792089183396302114378112356516095823261736990586219612555396166510339686400`,
  REWRITE_TAC[p_256] THEN CONV_TAC(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THEN
  CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN REFL_TAC);;

let P256_COMB_DEC_CONV =
  REWR_CONV p256_comb_dec THENC REWRITE_CONV[P256_COMB_RI; p_256] THENC
  NUM_REDUCE_CONV;;

let P256_COMB_ZPOW_IN = prove
 (`!a. group_zpow p256_group G_256 a IN group_carrier p256_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]);;

let p256_comb_h2_num = dest_numeral(rand(concl p256_comb_h2));;

let p256_comb_tab_pair_tm =
  `(&(p256_comb_dec(FST(EL (128 * s + e) p256_comb_tab))),
    &(p256_comb_dec(SND(EL (128 * s + e) p256_comb_tab)))):int#int`;;

(* |- p256_comb_enc (group_zpow p256_group G_256 (p256_comb_tent s e))       *)
(*      (&(p256_comb_dec(FST(EL (128 * s + e) p256_comb_tab))),              *)
(*       &(p256_comb_dec(SND(EL (128 * s + e) p256_comb_tab))))              *)
(* for numerals s, e: the entries are stored in Montgomery form.             *)

let P256_COMB_ENTRY_ENC =
  let s_tm = `s:num` and e_tm = `e:num` and two = p256_hmb_mk_num (num 2) in
  fun s e ->
    let st = mk_small_numeral s and et = mk_small_numeral e in
    let pth0 = (p256_comb_row s).(e) in
    let eth = P256_COMB_TENT_CONV
      (list_mk_comb(`p256_comb_tent`,[st; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let _,x,y = p256_hmb_dest_pt pth in
    let ptm = vsubst [st,s_tm; et,e_tm] p256_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV p256_comb_tab) THENC EL_CONV)
     (rand(rand(rand(lhand ptm)))) in
    let hxv = rand(concl elth) in
    let dxth = P256_COMB_DEC_CONV (mk_comb(`p256_comb_dec`,lhand hxv))
    and dvth = P256_COMB_DEC_CONV (mk_comb(`p256_comb_dec`,rand hxv)) in
    let hx = dest_numeral(rand(concl dxth))
    and v = dest_numeral(rand(concl dvth)) in
    let cx = p256_hmb_cong_prove (p256_hmb_mk_num x)
               (p256_hmb_imul two (p256_hmb_mk_num hx)) in
    let cy0 = p256_hmb_cong_prove (p256_hmb_mk_num y)
      (p256_hmb_isub (p256_hmb_imul two (p256_hmb_mk_num v))
                     (p256_hmb_mk_num p256_comb_h2_num)) in
    let cytm = vsubst [p256_hmb_mk_num y,`yy:int`; p256_hmb_mk_num v,`vv:int`]
      `(yy == &2 * vv - &p256_comb_h2) (mod &p_256)` in
    let cy = EQ_MP (SYM(REWRITE_CONV[p256_comb_h2] cytm)) cy0 in
    let inth = SPEC (rand(lhand(concl pth))) P256_COMB_ZPOW_IN in
    let encth = MATCH_MP P256_COMB_ENC_INTRO
      (end_itlist CONJ [pth; inth; cx; cy]) in
    let peq = REWRITE_CONV[elth; FST; SND; dxth; dvth] ptm in
    CONV_RULE(RAND_CONV(REWR_CONV(SYM peq))) encth;;

let P256_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(rand(rator w)) in
    let s = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    ACCEPT_TAC(P256_COMB_ENTRY_ENC s e));;

let P256_COMB_TAB_ENC = prove
 (`!s e. s < 4 /\ e < 128
         ==> p256_comb_enc (group_zpow p256_group G_256 (p256_comb_tent s e))
               (&(p256_comb_dec(FST(EL (128 * s + e) p256_comb_tab))),
                &(p256_comb_dec(SND(EL (128 * s + e) p256_comb_tab))))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  P256_COMB_TAB_TAC);;

(* The same, with the encoding spelled out: the decoded entry (hx,v) gives   *)
(* the point (x,y) as x == 2 * hx and y == 2 * v - p256_comb_h2.             *)

let P256_COMB_TAB_POINTS = prove
 (`!s e. s < 4 /\ e < 128
         ==> ?x y. group_zpow p256_group G_256 (p256_comb_tent s e) =
                   SOME(x,y) /\
                   (x == &2 * &(p256_comb_dec(FST(EL (128 * s + e) p256_comb_tab))))
                   (mod &p_256) /\
                   (y == &2 * &(p256_comb_dec(SND(EL (128 * s + e) p256_comb_tab))) -
                         &p256_comb_h2) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_TAB_ENC) THEN
  REWRITE_TAC[p256_comb_enc] THEN MESON_TAC[]);;

let P256_COMB_H2_CONG = prove
 (`(&p256_comb_h2raw == &2 pow 256 - &1) (mod &p_256)`,
  REWRITE_TAC[p256_comb_h2raw; p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `-- &1:int` THEN CONV_TAC INT_REDUCE_CONV);;

let P256_COMB_H2_DEC = prove
 (`p256_comb_dec p256_comb_h2raw = p256_comb_h2`,
  CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV p256_comb_h2raw) THENC
                     P256_COMB_DEC_CONV)) THEN
  REWRITE_TAC[p256_comb_h2]);;

(* The decoding as a congruence. *)

let P256_COMB_DEC_CONG = prove
 (`!v. (&(p256_comb_dec v) == &(inverse_mod p_256 (2 EXP 256)) * &v)
       (mod &p_256)`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_dec; GSYM INT_OF_NUM_REM;
                           GSYM INT_OF_NUM_MUL; INT_REM_MOD_SELF]);;

(* ========================================================================= *)
(* Block sums: sum_{q<32} 2^(8q) c_q with |c_q| <= 2^7 is 0 mod n_256      *)
(* only if all c_q are 0.                                                    *)
(* ========================================================================= *)

let p256_comb_bval = new_definition
 `p256_comb_bval (c:num->int) = isum (0..31) (\q. &2 pow (8 * q) * c q)`;;

let P256_COMB_BLOCK_PARTIAL_BOUND = prove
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

let P256_COMB_BLOCK_STEP0 = prove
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

let P256_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 7)
         ==> abs(isum (0..m) (\q. &2 pow (8 * q) * c q)) <
             &2 pow (8 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_BLOCK_PARTIAL_BOUND) THEN
  MP_TAC(ISPECL [`&2:int`; `8 * (m + 1)`] INT_POW_LE) THEN
  REWRITE_TAC[INT_POS] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let P256_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ p256_comb_bval c = &0
       ==> !q. q < 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_bval] THEN STRIP_TAC THEN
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
      P256_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC m = 8 * (m + 1)`] THEN
      MATCH_MP_TAC P256_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P256_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ q0 < 32 /\
          ~(c q0 = &0)
          ==> ~((p256_comb_bval c == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p256_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_256:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] P256_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM p256_comb_bval]] THEN
    REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` P256_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j s (the teeth of column j in table s),      *)
(* C n j (their sum), R n j = sum_{t=j}^{7} 2^(t-j) C n t, and the two      *)
(* partial sums U n j, V n j after column j (U + V = R).                     *)
(* ========================================================================= *)

let p256_comb_T = new_definition
 `p256_comb_T n j s =
    isum (0..7) (\u. p256_hmb_sbit (p256_comb_b n) (64 * s + 8 * u + j) *
                     &2 pow (64 * s + 8 * u))`;;

let p256_comb_C = new_definition
 `p256_comb_C n j =
    p256_comb_T n j 0 + p256_comb_T n j 1 + p256_comb_T n j 2 +
    p256_comb_T n j 3`;;

let p256_comb_R = new_definition
 `p256_comb_R n j = isum (j..7) (\t. &2 pow (t - j) * p256_comb_C n t)`;;

let p256_comb_U = new_definition
 `p256_comb_U n j =
  p256_comb_R n (j + 1) + p256_comb_T n j 0 + p256_comb_T n j 1`;;

let p256_comb_V = new_definition
 `p256_comb_V n j =
  p256_comb_R n (j + 1) + p256_comb_T n j 2 + p256_comb_T n j 3`;;

let p256_comb_blk = new_definition
 `p256_comb_blk n j q =
    isum (j..7) (\t.
                  &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t))`;;

(* Block forms. *)

let P256_COMB_BVAL_ADD = prove
 (`!c d. p256_comb_bval c + p256_comb_bval d = p256_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let P256_COMB_BVAL_SUB = prove
 (`!c d. p256_comb_bval c - p256_comb_bval d = p256_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let P256_COMB_BVAL_NEG = prove
 (`!c. --(p256_comb_bval c) = p256_comb_bval (\q. --(c q))`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_NEG; INT_MUL_RNEG]);;

let P256_COMB_T_BLOCK = prove
 (`!n j s. s < 4
           ==> p256_comb_T n j s =
               p256_comb_bval (\q. if q DIV 8 = s
                                   then p256_hmb_sbit (p256_comb_b n) (8 * q + j)
                                   else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `s < 4 <=> s = 0 \/ s = 1 \/ s = 2 \/ s = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_T; p256_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  CONV_TAC INT_RING);;

let P256_COMB_C_BLOCK = prove
 (`!n j. p256_comb_C n j =
         p256_comb_bval (\q. p256_hmb_sbit (p256_comb_b n) (8 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_comb_C; p256_comb_T; p256_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC INT_RING);;

let P256_COMB_R_BLOCK = prove
 (`!n j. p256_comb_R n j = p256_comb_bval (p256_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_comb_R; P256_COMB_C_BLOCK; p256_comb_bval;
              p256_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let P256_COMB_R_12 = prove
 (`!n. p256_comb_R n 8 = &0`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let P256_COMB_R_STEP = prove
 (`!n j. j <= 7
         ==> p256_comb_R n j = p256_comb_C n j + &2 * p256_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

let P256_COMB_UV_SUM = prove
 (`!n j. j <= 7 ==> p256_comb_U n j + p256_comb_V n j = p256_comb_R n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_COMB_R_STEP] THEN
  REWRITE_TAC[p256_comb_U; p256_comb_V; p256_comb_C] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = p256_comb_kodd n.                     *)
(* ========================================================================= *)

let P256_COMB_ISUM_REINDEX8 = prove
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

let P256_COMB_KODD_PROPS = prove
 (`!n. ODD(p256_comb_kodd n) /\ 1 <= p256_comb_kodd n /\
       p256_comb_kodd n <= n_256`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 < n_256` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_256` MP_TAC THENL
   [REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_256`,`k:num`) THEN SPEC_TAC(`n_256`,`N:num`) THEN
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

let P256_COMB_R_0 = prove
 (`!n. p256_comb_R n 0 = &(p256_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[P256_COMB_R_BLOCK; p256_comb_bval; p256_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..31) (\q. isum (0..7) (\t. &2 pow (8 * q) *
       &2 pow t * p256_hmb_sbit (p256_comb_b n) (8 * q + t))) =
    isum (0..255) (\p. p256_hmb_sbit (p256_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `255 = 8 * 31 + 7`; P256_COMB_ISUM_REINDEX8] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[p256_comb_b] THEN
  MP_TAC(SPEC `n:num` P256_COMB_KODD_PROPS) THEN
  SPEC_TAC(`p256_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_256]) THEN
  SUBGOAL_THEN `(m + 2 EXP 255) MOD 2 EXP 256 = m + 2 EXP 255` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let P256_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let P256_COMB_BLK_BOUND = prove
 (`!n j q. j <= 7 ==> abs(p256_comb_blk n j q) <= &2 pow (8 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t)`;
    `0`; `7 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 7 ==> 7 - j + j = 7`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 7 ==> 8 - j = (7 - j) + 1`] THEN
  MATCH_MP_TAC P256_HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`p256_comb_b n`; `8 * q + p + j`] P256_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P256_COMB_BLK_NZ = prove
 (`!n j q. j <= 7 ==> ~(p256_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[p256_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..7)
      (\t. &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t)) =
    &2 * isum (j + 1..7)
      (\t. &2 pow (t - (j + 1)) * p256_hmb_sbit (p256_comb_b n) (8 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC P256_COMB_ODD_NZ THEN REWRITE_TAC[P256_HMB_SBIT_CASES]]);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_256 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let P256_COMB_SBIT_ABS = prove
 (`!u p. abs(p256_hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P256_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P256_COMB_SBIT_NZ = prove
 (`!u p. ~(p256_hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P256_HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let P256_COMB_BLK_BOUND7 = prove
 (`!n j q. 1 <= j /\ j <= 7 ==> abs(p256_comb_blk n j q) <= &127`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] P256_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`8 - j`; `7`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let P256_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("p256_hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("p256_comb_blk",_),_),_),_) -> true | _ -> false in
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] P256_COMB_SBIT_ABS))
      (find_terms is_sb w)) THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] P256_COMB_BLK_BOUND7))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

let P256_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[P256_COMB_T_BLOCK; P256_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[P256_COMB_BVAL_ADD; P256_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC P256_COMB_BLOCK_NZ;;

let P256_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL [P256_COMB_DIGIT_TAC; ALL_TAC];;

let P256_COMB_NONDEG_T01 = prove
 (`!n j. ~((p256_comb_T n j 0 - p256_comb_T n j 1 == &0) (mod &n_256)) /\
         ~((p256_comb_T n j 0 + p256_comb_T n j 1 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_T23 = prove
 (`!n j. ~((p256_comb_T n j 2 - p256_comb_T n j 3 == &0) (mod &n_256)) /\
         ~((p256_comb_T n j 2 + p256_comb_T n j 3 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `16` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_UV = prove
 (`!n j. ~((p256_comb_T n j 0 + p256_comb_T n j 1 - p256_comb_T n j 2 -
            p256_comb_T n j 3 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 7 ==> ~((p256_comb_R n j == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[P256_COMB_BLK_NZ]);;

let P256_COMB_NONDEG_RT = prove
 (`!n j. j <= 6
         ==> ~((p256_comb_R n (j + 1) + (p256_comb_T n j 0 + p256_comb_T n j 1)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) - (p256_comb_T n j 0 + p256_comb_T n j 1)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) + (p256_comb_T n j 2 + p256_comb_T n j 3)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) - (p256_comb_T n j 2 + p256_comb_T n j 3)
                == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THENL
   [P256_COMB_NONDEG_Q0_TAC `16`; P256_COMB_NONDEG_Q0_TAC `16`;
    P256_COMB_NONDEG_Q0_TAC `0`; P256_COMB_NONDEG_Q0_TAC `0`] THEN
  ASM_SIMP_TAC[P256_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The lookups: entry idx n j s of table s, complemented iff neg n j s,      *)
(* encodes T n j s G for j = 7 and -T n j s G for j < 7.                   *)
(* ========================================================================= *)

let P256_COMB_BITS7 = prove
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

let P256_COMB_TENT_IDX = prove
 (`!n j s. p256_comb_tent s (p256_comb_idx n j s) =
           if p256_comb_top n j s then p256_comb_T n j s
           else --(p256_comb_T n j s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\u. (p256_comb_b n DIV 2 EXP (64 * s + 8 * u + j)) MOD 2`
    P256_COMB_BITS7) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; GSYM p256_comb_win] THEN
  DISCH_TAC THEN
  REWRITE_TAC[p256_comb_tent; p256_comb_T; p256_comb_idx] THEN
  REWRITE_TAC[ARITH_RULE `7 = SUC 6`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_CASES_TAC `p256_comb_top n j s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p256_hmb_sbit (p256_comb_b n) (64 * s + 56 + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `p256_comb_top n j s` THEN
      REWRITE_TAC[p256_comb_top; p256_hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p256_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`];
    SUBGOAL_THEN `p256_hmb_sbit (p256_comb_b n) (64 * s + 56 + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~p256_comb_top n j s` THEN
      REWRITE_TAC[p256_comb_top; p256_hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p256_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`] THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let P256_COMB_ENC_COMPL = prove
 (`!P hx v. p256_comb_enc P (&hx,&(p256_comb_dec v)) /\ v < 2 EXP 256
            ==> p256_comb_enc (group_inv p256_group P)
                              (&hx,&(p256_comb_dec(2 EXP 256 - 1 - v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_enc] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `--Y rem &p_256`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPEC `2 EXP 256 - 1 - v` P256_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `v:num` P256_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `p256_comb_h2raw` P256_COMB_DEC_CONG) THEN
  REWRITE_TAC[P256_COMB_H2_DEC] THEN
  SUBGOAL_THEN `&(2 EXP 256 - 1 - v):int = &2 pow 256 - &1 - &v`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x + &v + &1 = y ==> x = y - &1 - &v:int`) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `v < 2 EXP 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN
  MP_TAC P256_COMB_H2_CONG THEN
  UNDISCH_TAC
   `(Y == &2 * &(p256_comb_dec v) - &p256_comb_h2) (mod &p_256)` THEN
  SPEC_TAC(`&(inverse_mod p_256 (2 EXP 256)):int`,`ri:int`) THEN
  SPEC_TAC(`&(p256_comb_dec (2 EXP 256 - 1 - v)):int`,`dw:int`) THEN
  SPEC_TAC(`&(p256_comb_dec v):int`,`dv:int`) THEN
  SPEC_TAC(`&p256_comb_h2:int`,`h:int`) THEN
  SPEC_TAC(`&p256_comb_h2raw:int`,`hr:int`) THEN
  SPEC_TAC(`(&2 pow 256):int`,`r:int`) THEN SPEC_TAC(`&v:int`,`w:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_LOOKUP = prove
 (`!n j s.
     s < 4
     ==> p256_comb_enc
          (group_zpow p256_group G_256
            (if j < 7 then --(p256_comb_T n j s) else p256_comb_T n j s))
          (&(p256_comb_ent_x n j s),&(p256_comb_ent_v n j s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:num`; `p256_comb_idx n j s`] P256_COMB_TAB_ENC) THEN
  ASM_REWRITE_TAC[P256_COMB_IDX_BOUND; P256_COMB_TENT_IDX] THEN
  MP_TAC(SPEC `128 * s + p256_comb_idx n j s` P256_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P256_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p256_comb_ent_x; p256_comb_ent_v; p256_comb_sent_x;
              p256_comb_sent_v; p256_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * s + p256_comb_idx n j s) p256_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:num`; `v:num`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `v < p_256` THEN REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < 7` THEN ASM_CASES_TAC `p256_comb_top n j s` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P256_COMB_ENC_COMPL
           (CONJ th (ASSUME `v < 2 EXP 256`)))) THEN
    REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; INT_NEG_NEG] THEN NO_TAC) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The composition over the 8 columns and the final result.                 *)
(* ========================================================================= *)

let P256_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_TUPLE7 = prove
 (`!t:int#int#int#int#int#int#int. ?a b c d e f g. t = (a,b,c,d,e,f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_TUPLE13 = prove
 (`!t:int#int#int#int#int#int#int#int#int#int#int#int#int.
     ?a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13.
       t = (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_256)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_256))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_UV_FACTS = prove
 (`!n j. j <= 6
         ==> p256_comb_U n (j + 1) + p256_comb_V n (j + 1) =
             p256_comb_R n (j + 1) /\
             p256_comb_U n (j + 1) - p256_comb_V n (j + 1) =
             p256_comb_T n (j + 1) 0 + p256_comb_T n (j + 1) 1 -
             p256_comb_T n (j + 1) 2 - p256_comb_T n (j + 1) 3 /\
             p256_comb_U n j =
             p256_comb_R n (j + 1) + p256_comb_T n j 0 + p256_comb_T n j 1 /\
             p256_comb_V n j =
             p256_comb_R n (j + 1) + p256_comb_T n j 2 + p256_comb_T n j 3`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC P256_COMB_UV_SUM THEN ASM_ARITH_TAC;
    REWRITE_TAC[p256_comb_U; p256_comb_V] THEN INT_ARITH_TAC;
    REWRITE_TAC[p256_comb_U];
    REWRITE_TAC[p256_comb_V]]);;

(* For a goal ~((x == y) (mod &n_256)): find an assumption ~((e == &0) ...)
   with x - y = e or y - x = e, given the facts P256_COMB_UV_FACTS at j. *)

let P256_COMB_NOT_CONG_TAC =
  let is_nz c =
    is_neg c &&
    (try fst(dest_const(repeat rator (dest_neg c))) = "==" &&
         rand(rator(dest_neg c)) = `&0:int`
     with Failure _ -> false) in
  MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_nz c then
      let e = rand(rator(rator(dest_neg c))) in
      EXISTS_TAC e THEN CONJ_TAC THENL
       [ACCEPT_TAC th;
        MP_TAC(MP (SPECL [`n:num`; `j:num`] P256_COMB_UV_FACTS) (ASSUME
            `j <= 6`)) THEN
        INT_ARITH_TAC]
    else NO_TAC);;

let P256_COMB_COLUMN_STEP = prove
 (`!n j xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
    oxU oyU oxV oyV oW.
     j <= 6 /\
     p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n (j + 1))))
                   (xU,yU,W) /\
     p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n (j + 1))))
                   (xV,yV,W) /\
     p256_comb_stage0 xU yU xV yV W
        (&(p256_comb_ent_x n j 0)) (&(p256_comb_ent_v n j 0))
        (&(p256_comb_ent_x n j 1)) (&(p256_comb_ent_v n j 1))
        (&(p256_comb_ent_x n j 2)) (&(p256_comb_ent_v n j 2))
        (&(p256_comb_ent_x n j 3)) (&(p256_comb_ent_v n j 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
     p256_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt =
     (oxU,oyU,oxV,oyV,oW)
     ==> p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n j)))
                       (oxU,oyU,oW) /\
         p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n j)))
                       (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 7 /\ 1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `j:num`; s] P256_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_T01) THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_T23) THEN
  ASSUME_TAC(SPECL [`n:num`; `j + 1`] P256_COMB_NONDEG_UV) THEN
  MP_TAC(SPECL [`n:num`; `j + 1`] P256_COMB_NONDEG_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_RT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (--(p256_comb_U n (j + 1)))`;
    `group_zpow p256_group G_256 (--(p256_comb_V n (j + 1)))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 0))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 1))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 2))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 3))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `&(p256_comb_ent_x n j 0):int`; `&(p256_comb_ent_v n j 0):int`;
    `&(p256_comb_ent_x n j 1):int`; `&(p256_comb_ent_v n j 1):int`;
    `&(p256_comb_ent_x n j 2):int`; `&(p256_comb_ent_v n j 2):int`;
    `&(p256_comb_ent_x n j 3):int`; `&(p256_comb_ent_v n j 3):int`;
    `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P256_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_ADD; P256_HMB_ZPOW_EQ; INT_NEG_NEG] THEN
    REPEAT CONJ_TAC THEN P256_COMB_NOT_CONG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_ZPOW_ADD] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> a /\ b ==> c /\ d`) THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MP (SPECL [`n:num`; `j:num`] P256_COMB_UV_FACTS) (ASSUME
      `j <= 6`)) THEN INT_ARITH_TAC);;

let P256_COMB_ST_STEP = prove
 (`!n i xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt.
     p256_comb_st n i = (xU,yU,xV,yV,W) /\
     p256_comb_stage0 xU yU xV yV W
        (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
        (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
        (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
        (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt)
     ==> p256_comb_st n (SUC i) =
         p256_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA
           cxAt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p256_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P256_COMB_ST_0 = prove
 (`!n. ?xU yU xV yV W.
        p256_comb_st n 0 = (xU,yU,xV,yV,W) /\
        p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n 7)))
                      (xU,yU,W) /\
        p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n 7)))
                      (xV,yV,W)`,
  GEN_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_begin0
      (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
      (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
      (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
      (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3))`
   P256_COMB_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
      (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
      (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
      (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
      (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3))`
   P256_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p256_comb_st; p256_comb_begin] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `7`; s] P256_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (p256_comb_T n 7 0)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 1)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 2)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 3)`;
    `&(p256_comb_ent_x n 7 0):int`; `&(p256_comb_ent_v n 7 0):int`;
    `&(p256_comb_ent_x n 7 1):int`; `&(p256_comb_ent_v n 7 1):int`;
    `&(p256_comb_ent_x n 7 2):int`; `&(p256_comb_ent_v n 7 2):int`;
    `&(p256_comb_ent_x n 7 3):int`; `&(p256_comb_ent_v n 7 3):int`;
    `cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P256_COMB_BEGIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p256_comb_T n 7 0 - p256_comb_T n 7 1`;
      EXISTS_TAC `p256_comb_T n 7 0 + p256_comb_T n 7 1`;
      EXISTS_TAC `p256_comb_T n 7 2 - p256_comb_T n 7 3`;
      EXISTS_TAC `p256_comb_T n 7 2 + p256_comb_T n 7 3`] THEN
    REWRITE_TAC[P256_COMB_NONDEG_T01; P256_COMB_NONDEG_T23] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_ADD] THEN
  REWRITE_TAC[p256_comb_U; p256_comb_V; ARITH; P256_COMB_R_12; INT_ADD_LID]);;

let P256_COMB_ST_INV = prove
 (`!n i. i <= 7
         ==> ?xU yU xV yV W.
               p256_comb_st n i = (xU,yU,xV,yV,W) /\
               p256_comb_jac
                (group_zpow p256_group G_256 (--(p256_comb_U n (7 - i))))
                (xU,yU,W) /\
               p256_comb_jac
                (group_zpow p256_group G_256 (--(p256_comb_V n (7 - i))))
                (xV,yV,W)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; P256_COMB_ST_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `7 - i = (6 - i) + 1 /\ 7 - SUC i = 6 - i`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_stage0 xU yU xV yV W
      (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
      (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
      (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
      (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3))`
   P256_COMB_TUPLE13) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt`
   P256_COMB_TUPLE5) THEN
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
      `cxAt:int`] P256_COMB_ST_STEP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`n:num`; `6 - i`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
     P256_COMB_COLUMN_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `6 - i <= 6`]]);;

(* The scalar of the result. *)

let P256_COMB_KODD_CONG = prove
 (`!n. (&n == (if p256_comb_flip n then --(&(p256_comb_kodd n))
              else &(p256_comb_kodd n))) (mod &n_256)`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_flip; p256_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 <= n_256` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_256:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let represents_plain_p256 = new_definition
 `represents_plain_p256 P (x,y,z) <=>
        x < p_256 /\ y < p_256 /\ z < p_256 /\
        weierstrass_of_jacobian (integer_mod_ring p_256)
         (tripled (modular_decode (256,p_256)) (x,y,z)) = P`;;

let P256_COMB_RESULT = prove
 (`!n. ?x y z. p256_comb_result n = (&x,&y,&z) /\
               represents_plain_p256 (group_pow p256_group G_256 n) (x,y,z)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `7`] P256_COMB_ST_INV) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `p256_comb_last xU yU xV yV W` P256_COMB_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`; `Z:int`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (--(p256_comb_U n 0))`;
    `group_zpow p256_group G_256 (--(p256_comb_V n 0))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `X:int`; `Y:int`; `Z:int`] P256_COMB_LAST) THEN
  ASM_REWRITE_TAC[P256_HMB_ZPOW_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THEN
    EXISTS_TAC `p256_comb_T n 0 0 + p256_comb_T n 0 1 -
                p256_comb_T n 0 2 - p256_comb_T n 0 3` THEN
    REWRITE_TAC[P256_COMB_NONDEG_UV] THEN
    REWRITE_TAC[p256_comb_U; p256_comb_V] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_ZPOW_ADD; GSYM P256_HMB_ZPOW_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(--a + --b):int = a + b`] THEN
  SIMP_TAC[P256_COMB_UV_SUM; LE_0; P256_COMB_R_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow p256_group G_256 n =
    if p256_comb_flip n
    then group_inv p256_group
          (group_zpow p256_group G_256 (&(p256_comb_kodd n)))
    else group_zpow p256_group G_256 (&(p256_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM P256_HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` P256_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Y'. (if p256_comb_flip n /\ ~(Y = &0) then &p_256 - Y else Y) = Y' /\
         &0 <= Y' /\ Y' < &p_256 /\
         weierstrass_of_jacobian (integer_mod_ring p_256) (X,Y',Z) =
         (if p256_comb_flip n
          then group_inv p256_group
                (group_zpow p256_group G_256 (&(p256_comb_kodd n)))
          else group_zpow p256_group G_256 (&(p256_comb_kodd n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `p256_comb_flip n` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `if Y = &0 then &0 else &p_256 - Y` THEN
      ASM_SIMP_TAC[P256_COMB_NEG_WEIER] THEN
      CONJ_TAC THENL
      [ASM_CASES_TAC `Y = &0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `Y:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[p256_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`num_of_int X`; `num_of_int Y'`; `num_of_int Z`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[represents_plain_p256; tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT; INT_REM_LT]);;

(* The same, as a represents_plain_p256 statement. *)

let P256_COMB_RESULT_REPRESENTS = prove
 (`!n x y z. p256_comb_result n = (&x,&y,&z)
             ==> represents_plain_p256 (group_pow p256_group G_256 n) (x,y,z)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` P256_COMB_RESULT) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* The same with the final state and the final addition of the code, and
   the optional negation of Y in num form (as the code's last segment). *)

let P256_COMB_RESULT_NUM = prove
 (`!n xU yU xV yV W x y z.
     p256_comb_st n 7 = (xU,yU,xV,yV,W) /\
     p256_comb_last xU yU xV yV W = (&x,&y,&z)
     ==> represents_plain_p256 (group_pow p256_group G_256 n)
          (x,(if p256_comb_flip n /\ ~(y = 0) then p_256 - y else y),z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` P256_COMB_RESULT) THEN
  REWRITE_TAC[p256_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':num`; `y':num`; `z':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if p256_comb_flip n /\ ~(y = 0) then p_256 - y else y) = y'`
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
(* the comb (the column computations and the states p256_comb_st,            *)
(* p256_comb_cross):                                                         *)
(*                                                                           *)
(*   COMB_LET_MATCH def args facts   (the let-chain matching engine)         *)
(*                                                                           *)
(* Unfolding lemmas for the composition:                                     *)
(*   P256_COMB_ST_0_BEGIN   st n 0 = begin1 of begin0's outputs (column 7)  *)
(*   P256_COMB_CROSS_ST     cross n i = stage0 of st n i (column 6 - i)     *)
(*   P256_COMB_CROSS_0      the same for i = 0 (column 6)                   *)
(*   P256_COMB_ST_SUC       st n (SUC i) = stage1 of cross n i               *)
(*   P256_COMB_ST_7        st n 7 = stage1 of cross n 6                   *)
(*   P256_COMB_CROSS_SUC    cross n (SUC i) = stage0 (column 5 - i) of       *)
(*                          stage1 of cross n i                              *)
(*   P256_COMB_RESULT_CROSS the result from cross n 6, stage1 and last      *)
(*                                                                           *)
(* Num forms with bounds (every value < p_256, so it fits a bignum slot):    *)
(*   P256_COMB_CROSS_NUM, P256_COMB_ST_NUM, P256_COMB_BEGIN0_NUM, and for    *)
(*   arbitrary arguments P256_COMB_STAGE0_NUM, P256_COMB_STAGE1_NUM,         *)
(*   P256_COMB_BEGIN1_NUM, P256_COMB_LAST_NUM.                               *)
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
(* p256_comb_stage0, _stage1, _begin0, _begin1, _last (|- !... . f x1 .. xn  *)
(* = let ... in (...)), args the n actual int arguments in the order of      *)
(* x1 .. xn (the argument order, not the quantifier order) and facts a       *)
(* list of theorems among which the node facts |- t = p256_comb_<op> a1 ..   *)
(* (any order; other theorems are ignored, conjunctions are split, a fact    *)
(* p256_comb_<op> a1 .. = t is also accepted), proves                        *)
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

let p256_comb_glue_ops =
  ["p256_comb_add"; "p256_comb_sub"; "p256_comb_mul"; "p256_comb_sqr";
   "p256_comb_half"; "p256_comb_nadd"; "p256_comb_dot"];;

let p256_comb_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p256_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p256_comb_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p256_comb_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p256_comb_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p256_comb_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p256_comb_is_opapp r && not (p256_comb_is_opapp l) then th :: acc
    else if p256_comb_is_opapp l && not (p256_comb_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p256_comb_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p256_comb_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p256_comb_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p256_comb_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p256_comb_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p256_comb_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p256_comb_op_congr find e e0 in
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

let p256_comb_glue_fallbacks = ref 0;;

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
    let facts = p256_comb_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p256_comb_op_key e) (e, th)) (rev facts);
    let cl = lazy (p256_comb_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p256_comb_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p256_comb_canon find e) in
          let th = TRANS th0 (p256_comb_op_congr find e0 e) in
          (incr p256_comb_glue_fallbacks; th)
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
(* P256_COMB_RESULT_NUM or RESULT_CROSS. For begin1, whose x0 .. x3          *)
(* parameters are unused, pass the column-7 terms &(p256_comb_ent_x n 7 s) *)
(* to the engine for them, as ST_0_BEGIN has.                                *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_ST_0_BEGIN = prove
 (`!n W W3_ tA tB mA mA2 lB.
     p256_comb_begin0
       (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
       (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
       (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
       (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3)) =
     (W,W3_,tA,tB,mA,mA2,lB)
     ==> p256_comb_st n 0 =
         p256_comb_begin1 W W3_ tA tB mA mA2 lB
           (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
           (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
           (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
           (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p256_comb_st; p256_comb_begin] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P256_COMB_CROSS_ST = prove
 (`!n i xU yU xV yV W.
     p256_comb_st n i = (xU,yU,xV,yV,W)
     ==> p256_comb_cross n i =
         p256_comb_stage0 xU yU xV yV W
           (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
           (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
           (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
           (&(p256_comb_ent_x n (6 - i) 3))
             (&(p256_comb_ent_v n (6 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p256_comb_cross] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P256_COMB_CROSS_0 = prove
 (`!n xU yU xV yV W.
     p256_comb_st n 0 = (xU,yU,xV,yV,W)
     ==> p256_comb_cross n 0 =
         p256_comb_stage0 xU yU xV yV W
           (&(p256_comb_ent_x n 6 0)) (&(p256_comb_ent_v n 6 0))
           (&(p256_comb_ent_x n 6 1)) (&(p256_comb_ent_v n 6 1))
           (&(p256_comb_ent_x n 6 2)) (&(p256_comb_ent_v n 6 2))
           (&(p256_comb_ent_x n 6 3)) (&(p256_comb_ent_v n 6 3))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_CROSS_ST) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let P256_COMB_ST_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p256_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p256_comb_st n (SUC i) =
         p256_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `p256_comb_st n i` P256_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P256_COMB_CROSS_ST th) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[p256_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P256_COMB_ST_7 = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p256_comb_cross n 6 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p256_comb_st n 7 =
         p256_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_ST_SUC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN DISCH_THEN ACCEPT_TAC);;

(* (5 - i = 6 - SUC i for all i, so no bound on i is needed) *)

let P256_COMB_CROSS_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W'.
     p256_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p256_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W')
     ==> p256_comb_cross n (SUC i) =
         p256_comb_stage0 xU yU xV yV W'
           (&(p256_comb_ent_x n (5 - i) 0)) (&(p256_comb_ent_v n (5 - i) 0))
           (&(p256_comb_ent_x n (5 - i) 1)) (&(p256_comb_ent_v n (5 - i) 1))
           (&(p256_comb_ent_x n (5 - i) 2)) (&(p256_comb_ent_v n (5 - i) 2))
           (&(p256_comb_ent_x n (5 - i) 3)) (&(p256_comb_ent_v n (5 - i) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P256_COMB_ST_SUC)
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `p256_comb_st n (SUC i) = (xU,yU,xV,yV,W')`
   (SUBST1_TAC o MATCH_MP P256_COMB_CROSS_ST) THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[ARITH_RULE `6 - SUC i = 5 - i`]]);;

let P256_COMB_RESULT_CROSS = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W' x y z.
     p256_comb_cross n 6 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p256_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W') /\
     p256_comb_last xU yU xV yV W' = (&x,&y,&z)
     ==> represents_plain_p256 (group_pow p256_group G_256 n)
          (x,(if p256_comb_flip n /\ ~(y = 0) then p_256 - y else y),z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P256_COMB_ST_7)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC P256_COMB_RESULT_NUM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W':int`] THEN
  ASM_REWRITE_TAC[]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Montgomery glue. The code stores numbers v < p_256 (Montgomery forms) *)
(* and its local routines compute, for operands in range, the results       *)
(* below (the library theorems of the copies of bignum_montmul_p256 etc.     *)
(* and the code's nadd and dot). Each decodes exactly to the operation of    *)
(* the mathematics on the decoded operands: these are the node facts that    *)
(* COMB_LET_MATCH matches against the let-chains. The constant h2 of the     *)
(* code decodes to p256_comb_h2 (P256_COMB_H2_DEC), and a binding            *)
(* x = sub y (&0) holds for any decoded y.                                   *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_DEC_LT = prove
 (`!v. p256_comb_dec v < p_256`,
  REWRITE_TAC[p256_comb_dec; MOD_LT_EQ; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB_DEC_REM = prove
 (`!v. &(p256_comb_dec v):int = (&(inverse_mod p_256 (2 EXP 256)) * &v) rem &p_256`,
  REWRITE_TAC[p256_comb_dec; INT_OF_NUM_REM; INT_OF_NUM_MUL]);;

(* The inverse property used by the multiplicative operations. *)

let P256_COMB_RI_MUL = prove
 (`(&(inverse_mod p_256 (2 EXP 256)) * &2 pow 256 == &1:int) (mod &p_256)`,
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB_TRANSFER_TAC =
  REPEAT GEN_TAC THEN
  TRY(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[P256_COMB_DEC_REM; p256_comb_add; p256_comb_sub; p256_comb_mul;
              p256_comb_sqr; p256_comb_half; p256_comb_nadd; p256_comb_dot] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_POW] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ];;

let P256_COMB_DEC_MUL = prove
 (`!a b v. v = (inverse_mod p_256 (2 EXP 256) * a * b) MOD p_256
           ==> &(p256_comb_dec v) =
               p256_comb_mul (&(p256_comb_dec a)) (&(p256_comb_dec b))`,
  P256_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_SQR = prove
 (`!a v. v = (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256
         ==> &(p256_comb_dec v) = p256_comb_sqr (&(p256_comb_dec a))`,
  P256_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_DOT = prove
 (`!a b c d v.
        v = (inverse_mod p_256 (2 EXP 256) * (a * b + c * d)) MOD p_256
        ==> &(p256_comb_dec v) =
            p256_comb_dot (&(p256_comb_dec a)) (&(p256_comb_dec b))
                          (&(p256_comb_dec c)) (&(p256_comb_dec d))`,
  P256_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_ADD = prove
 (`!a b v. v = (a + b) MOD p_256
           ==> &(p256_comb_dec v) =
               p256_comb_add (&(p256_comb_dec a)) (&(p256_comb_dec b))`,
  P256_COMB_TRANSFER_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_SUB = prove
 (`!a b v. &v = (&a - &b) rem &p_256
           ==> &(p256_comb_dec v) =
               p256_comb_sub (&(p256_comb_dec a)) (&(p256_comb_dec b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&v:int == &a - &b) (mod &p_256)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_REM_MOD_SELF]; ALL_TAC] THEN
  REWRITE_TAC[P256_COMB_DEC_REM; p256_comb_sub] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_HALF = prove
 (`!a v. v = (inverse_mod p_256 2 * a) MOD p_256
         ==> &(p256_comb_dec v) = p256_comb_half (&(p256_comb_dec a))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[P256_COMB_DEC_REM; p256_comb_half] THEN
  SUBGOAL_THEN `inverse_mod p_256 2 = (p_256 + 1) DIV 2` SUBST1_TAC THENL
   [REWRITE_TAC[p_256] THEN CONV_TAC(LAND_CONV INVERSE_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_NADD = prove
 (`!a b v. v = (if a + b <= p_256 then p_256 - (a + b)
                else 2 * p_256 - (a + b)) /\
           a < p_256 /\ b < p_256
           ==> &(p256_comb_dec v) =
               p256_comb_nadd (&(p256_comb_dec a)) (&(p256_comb_dec b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&v:int == --(&a + &b)) (mod &p_256)` MP_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE
     `a < p /\ b < p ==> a + b <= 2 * p`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[P256_COMB_DEC_REM; p256_comb_nadd] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_DEC_SUB0 = prove
 (`!v. &(p256_comb_dec v) = p256_comb_sub (&(p256_comb_dec v)) (&0)`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_sub; INT_SUB_RZERO] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; P256_COMB_DEC_LT]);;

(* The operand bounds of the library multiplications. *)

let P256_COMB_MUL_BOUND = prove
 (`!a b. a < p_256 /\ b < p_256 ==> a * b <= 2 EXP 256 * p_256`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `p_256 * p_256` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[LT_IMP_LE];
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL; p_256] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let P256_COMB_SQR_BOUND = prove
 (`!a. a < p_256 ==> a EXP 2 <= 2 EXP 256 * p_256`,
  REWRITE_TAC[EXP_2] THEN MESON_TAC[P256_COMB_MUL_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The result in the Montgomery domain: from the state after column 0 and    *)
(* the decoded outputs of the final addition, with the code's final          *)
(* negation of y (p_256 - y if flip and y <> 0) on the stored values.        *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_DEC_EQ_0 = prove
 (`!y. y < p_256 ==> (p256_comb_dec y = 0 <=> y = 0)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[p256_comb_dec; MULT_CLAUSES; MOD_0]] THEN
  REWRITE_TAC[p256_comb_dec; GSYM DIVIDES_MOD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p_256 divides y` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!r t. p divides r * y /\ (r * t == 1) (mod p) ==> p divides y`) THEN
    EXISTS_TAC `inverse_mod p_256 (2 EXP 256)` THEN
    EXISTS_TAC `2 EXP 256` THEN ASM_REWRITE_TAC[INVERSE_MOD_LMUL_EQ] THEN
    REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_256] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

let P256_COMB_DEC_NEG = prove
 (`!y. y < p_256 /\ ~(y = 0)
       ==> p256_comb_dec (p_256 - y) = p_256 - p256_comb_dec y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `y:num` P256_COMB_DEC_EQ_0) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `y:num` P256_COMB_DEC_LT) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  W(MP_TAC o PART_MATCH (rand o rand) P256_COMB_REDUCED_CONG o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; P256_COMB_DEC_LT] THEN
    UNDISCH_TAC `~(p256_comb_dec y = 0)` THEN
    UNDISCH_TAC `p256_comb_dec y < p_256` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC `p_256 - y` P256_COMB_DEC_CONG) THEN
  MP_TAC(SPEC `y:num` P256_COMB_DEC_CONG) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_RESULT_MONT = prove
 (`!n xU yU xV yV W x y z.
     p256_comb_st n 7 = (xU,yU,xV,yV,W) /\
     p256_comb_last xU yU xV yV W =
     (&(p256_comb_dec x),&(p256_comb_dec y),&(p256_comb_dec z)) /\
     x < p_256 /\ y < p_256 /\ z < p_256
     ==> (if p256_comb_flip n /\ ~(y = 0) then p_256 - y else y) < p_256 /\
         weierstrass_of_jacobian (integer_mod_ring p_256)
          (tripled (montgomery_decode (256,p_256))
            (x,(if p256_comb_flip n /\ ~(y = 0) then p_256 - y else y),z)) =
         group_pow p256_group G_256 n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                `p256_comb_dec x`; `p256_comb_dec y`; `p256_comb_dec z`]
               P256_COMB_RESULT_NUM) THEN
  ASM_REWRITE_TAC[represents_plain_p256; tripled; modular_decode] THEN
  ASM_SIMP_TAC[P256_COMB_DEC_EQ_0] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[montgomery_decode; GSYM INT_OF_NUM_MUL;
              GSYM P256_COMB_DEC_REM] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[P256_COMB_DEC_NEG] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; P256_COMB_DEC_LT] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* x86 additions.                                                            *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The byte-plane layout of the table (copied from the ARM proof of          *)
(* p384_jscalarmulbase_alt, machine-independent): p256_comb_bplanes l is the *)
(* concatenation of the 32 byte planes of the numbers in l (plane b the      *)
(* bytes b of the elements, in order), with linear-time conversions on       *)
(* explicit lists and the element lemmas.                                    *)
(* ========================================================================= *)

let p256_comb_lconcat = define
 `p256_comb_lconcat ([]:(A list)list) = [] /\
  p256_comb_lconcat (CONS (h:A list) t) = APPEND h (p256_comb_lconcat t)`;;

let p256_comb_bplanes = new_definition
 `p256_comb_bplanes (l:num list) =
    p256_comb_lconcat (MAP (\b.
                            MAP (\c. word((c DIV 2 EXP (8 * b)) MOD 256):byte)
                              l)
                (list_of_seq (\b. b) 32))`;;

let P256_COMB4_ENTRY_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let P256_COMB4_ENTRY_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let P256_COMB4_ENTRY_CONCAT_CONV : conv =
  let pth0 = CONJUNCT1 p256_comb_lconcat and pth1 = CONJUNCT2 p256_comb_lconcat
    in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC P256_COMB4_ENTRY_APPEND_CONV)) tm in
  conv;;

(* p256_comb_bplanes (MAP f (SUB_LIST(k,128) p256_comb_tab)), f = FST/SND,
   k a numeral: to an explicit list of 4096 bytes word n *)

let P256_COMB4_ENTRY_BPLANES_CONV : conv =
  let lconv =
    RAND_CONV (REWRITE_CONV[p256_comb_tab] THENC SUB_LIST_CONV) THENC
    P256_COMB4_ENTRY_MAP_CONV (REWRITE_CONV[FST; SND]) in
  RAND_CONV lconv THENC
  REWRITE_CONV[p256_comb_bplanes] THENC
  RAND_CONV (RAND_CONV LIST_OF_SEQ_CONV) THENC
  RAND_CONV (P256_COMB4_ENTRY_MAP_CONV (BETA_CONV THENC
     P256_COMB4_ENTRY_MAP_CONV (BETA_CONV THENC NUM_REDUCE_CONV))) THENC
  P256_COMB4_ENTRY_CONCAT_CONV;;

let P256_COMB4_ENTRY_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (p256_comb_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[p256_comb_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let P256_COMB4_ENTRY_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (p256_comb_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; p256_comb_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let P256_COMB4_ENTRY_EL_SUB_LIST = prove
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

let P256_COMB4_ENTRY_LENGTH_BPLANES = prove
 (`!l. LENGTH (p256_comb_bplanes l) = 32 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w))]
                          P256_COMB4_ENTRY_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ARITH_TAC]);;

let P256_COMB4_ENTRY_EL_BPLANES = prove
 (`!l b e. b < 32 /\ e < LENGTH l
           ==> EL (LENGTH l * b + e) (p256_comb_bplanes l) =
               word((EL e l DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w));
                                `b:num`; `e:num`] P256_COMB4_ENTRY_EL_LCONCAT)) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let P256_COMB4_ENTRY_LENGTH_TAB = prove
 (`LENGTH p256_comb_tab = 512`,
  REWRITE_TAC[p256_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P256_COMB4_ENTRY_LIST_ELS_CONV (conv:conv) : conv =
  let rec lconv tm =
    if is_cons tm then COMB2_CONV (RAND_CONV conv) lconv tm else REFL tm in
  lconv;;

let P256_COMB4_ENTRY_EL_BPLANES_TAB = prove
 (`!f k b e.
        k + 128 <= 512 /\ b < 32 /\ e < 128
        ==> EL (128 * b + e)
               (p256_comb_bplanes (MAP f (SUB_LIST(k,128) p256_comb_tab))) =
            word((f (EL (k + e) p256_comb_tab) DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`MAP (f:num#num->num) (SUB_LIST(k,128) p256_comb_tab)`;
                 `b:num`; `e:num`] P256_COMB4_ENTRY_EL_BPLANES) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; P256_COMB4_ENTRY_LENGTH_TAB] THEN
  SUBGOAL_THEN `MIN 128 (512 - k) = 128` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP o lhand o snd) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; P256_COMB4_ENTRY_LENGTH_TAB] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC P256_COMB4_ENTRY_EL_SUB_LIST THEN
  REWRITE_TAC[P256_COMB4_ENTRY_LENGTH_TAB] THEN ASM_ARITH_TAC);;

(* The standard type priorities for the proofs that load this file. *)

prioritize_int();;
prioritize_real();;
prioritize_num();;
