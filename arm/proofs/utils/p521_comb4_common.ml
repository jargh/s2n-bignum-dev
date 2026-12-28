(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The machine-independent mathematics of the four-table signed comb of the  *)
(* ARM p521_jscalarmulbase_alt and of the x86 p521_jscalarmulbase (tables    *)
(* of 8, 8, 8 and 9 teeth at spacing 16). This is a copy of                  *)
(* x86/proofs/utils/p521_comb4_common.ml with the variable X3 of             *)
(* P521_COMB_PAIR and P521_COMB_PAIR_AFF renamed X3' (X3 is a register of    *)
(* the ARM model):                                                           *)
(*                                                                           *)
(*  - the field operations as exact functions (p521_comb_add, _sub, _mul,    *)
(*    _sqr, _dbl, _dsub, _quad), the column computations as let-chains       *)
(*    (p521_comb_begin for the top column, p521_comb_col, p521_comb_last),   *)
(*    the recoding of the scalar, the logical table p521_comb_tab, the       *)
(*    looked-up entries and the states of the comb;                          *)
(*  - the let-chain matching engine P521_COMB_LET_MATCH, which turns the     *)
(*    facts of the calls of a column routine into its let-chain;             *)
(*  - the comb mathematics, with the main results P521_COMB_RESULT and       *)
(*    P521_COMB_RESULT_NUM: the states represent the intended multiples and  *)
(*    no addition before the last is exceptional.                            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p521_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Definitions: the field operations as exact functions (p521_comb_add,      *)
(* _sub, _mul, _sqr, _dbl, _dsub, _quad), the column computations as         *)
(* let-chains (generated, one binding per field operation, operands in the   *)
(* order of the machine code), the recoding of the scalar, the logical table *)
(* p521_comb_tab, the looked-up entries and the states of the comb.          *)
(* ========================================================================= *)

(* (a + b) mod p, for a, b < p_521 (bignum_add_p521) *)

let p521_comb_add = new_definition
 `p521_comb_add (a:int) (b:int) = (a + b) rem &p_521`;;

(* (a - b) mod p, for a, b < p_521 (bignum_sub_p521) *)

let p521_comb_sub = new_definition
 `p521_comb_sub (a:int) (b:int) = (a - b) rem &p_521`;;

(* (a * b) mod p, for a, b < p_521 (bignum_mul_p521) *)

let p521_comb_mul = new_definition
 `p521_comb_mul (a:int) (b:int) = (a * b) rem &p_521`;;

(* a^2 mod p, for a < p_521 (bignum_sqr_p521) *)

let p521_comb_sqr = new_definition
 `p521_comb_sqr (a:int) = (a pow 2) rem &p_521`;;

(* 2 * a mod p, for a < p_521 (bignum_double_p521) *)

let p521_comb_dbl = new_definition
 `p521_comb_dbl (a:int) = (&2 * a) rem &p_521`;;

(* (2 * a - b) mod p, for a, b < p_521 (the local routine dsub) *)

let p521_comb_dsub = new_definition
 `p521_comb_dsub (a:int) (b:int) = (&2 * a - b) rem &p_521`;;

(* 4 * a mod p, for a < p_521 (the local routine quad) *)

let p521_comb_quad = new_definition
 `p521_comb_quad (a:int) = (&4 * a) rem &p_521`;;

(* ========================================================================= *)
(* The column computations, generated from the scheduled machine code (do    *)
(* not edit by hand): every let is one call of a field routine, with its     *)
(* operands in the order the code passes them. A point at scale F is (X, N)  *)
(* with x = X / F^2 and 2 * y = N / F^3; the state (xS,nS,fS,l0,l1) between *)
(* columns holds -R at scale fS = d0 * d1 * z, l0 = d1 * z, l1 = d0 * z,     *)
(* where d0 = x0 - x1 and d1 = x2 - x3 are the differences of the next       *)
(* column's pairs. The sums are chords: -(Pa + Pb) of two points at a common *)
(* scale (names A, B: level 1; U, V: level 2; R: level 3).                   *)
(* ========================================================================= *)

(* The top column (15): its four entries x0, y0 .. x3, y3, already negated,
   and the x parts nx0 .. nx3 of the next column's entries -> the state
   (xS,nS,fS,l0,l1) holding -R at scale fS, prepared for the next column. *)

let p521_comb_begin = new_definition
 `p521_comb_begin (x0:int) (y0:int) (x1:int) (y1:int) (x2:int) (y2:int)
    (x3:int) (y3:int) (nx0:int) (nx1:int) (nx2:int) (nx3:int) =
  let d0 = p521_comb_sub x0 x1 in
  let d1 = p521_comb_sub x2 x3 in
  let g = p521_comb_mul d0 d1 in
  let eA = p521_comb_sub y0 y1 in
  let eB = p521_comb_sub y2 y3 in
  let FF = p521_comb_sqr g in
  let Am = p521_comb_mul eA d1 in
  let Bm = p521_comb_mul eB d0 in
  let sA = p521_comb_add x0 x1 in
  let sB = p521_comb_add x2 x3 in
  let Aw = p521_comb_mul FF sA in
  let Bw = p521_comb_mul FF sB in
  let d2 = p521_comb_sub nx0 nx1 in
  let d3 = p521_comb_sub nx2 nx3 in
  let FFF = p521_comb_mul FF g in
  let dd = p521_comb_mul d2 d3 in
  let Am2 = p521_comb_sqr Am in
  let Bm2 = p521_comb_sqr Bm in
  let XA = p521_comb_sub Am2 Aw in
  let XB = p521_comb_sub Bm2 Bw in
  let rA = p521_comb_add y0 y1 in
  let At = p521_comb_dsub XA Aw in
  let rB = p521_comb_add y2 y3 in
  let Bt = p521_comb_dsub XB Bw in
  let An1 = p521_comb_mul Am At in
  let An2 = p521_comb_mul FFF rA in
  let Bn1 = p521_comb_mul Bm Bt in
  let Bn2 = p521_comb_mul FFF rB in
  let H = p521_comb_sub XA XB in
  let k = p521_comb_mul H dd in
  let NA = p521_comb_add An1 An2 in
  let NB = p521_comb_add Bn1 Bn2 in
  let gH = p521_comb_mul g H in
  let kk = p521_comb_sqr k in
  let eR = p521_comb_sub NA NB in
  let Rm = p521_comb_mul eR dd in
  let q = p521_comb_quad kk in
  let sR = p521_comb_add XA XB in
  let Rw = p521_comb_mul q sR in
  let qk = p521_comb_mul q k in
  let Z = p521_comb_dbl gH in
  let L0n = p521_comb_mul d3 Z in
  let Rm2 = p521_comb_sqr Rm in
  let XR = p521_comb_sub Rm2 Rw in
  let rR = p521_comb_add NA NB in
  let Rt = p521_comb_dsub XR Rw in
  let Rn1 = p521_comb_mul Rm Rt in
  let Rn2 = p521_comb_mul qk rR in
  let L1n = p521_comb_mul d2 Z in
  let Fn = p521_comb_mul d2 L0n in
  let NR = p521_comb_add Rn1 Rn2 in
  (XR,NR,Fn,L0n,L1n)`;;

(* A column (14 .. 1): the state (xS,nS,fS,l0,l1), the four entries and the
   x parts of the next column's entries -> the new state. *)

let p521_comb_col = new_definition
 `p521_comb_col (xS:int) (nS:int) (fS:int) (l0:int) (l1:int) (x0:int) (y0:int)
    (x1:int) (y1:int) (x2:int) (y2:int) (x3:int) (y3:int) (nx0:int) (nx1:int)
    (nx2:int) (nx3:int) =
  let eA = p521_comb_sub y0 y1 in
  let eB = p521_comb_sub y2 y3 in
  let FF = p521_comb_sqr fS in
  let Am = p521_comb_mul eA l0 in
  let Bm = p521_comb_mul eB l1 in
  let sA = p521_comb_add x0 x1 in
  let sB = p521_comb_add x2 x3 in
  let Aw = p521_comb_mul FF sA in
  let Bw = p521_comb_mul FF sB in
  let FFF = p521_comb_mul FF fS in
  let Am2 = p521_comb_sqr Am in
  let Bm2 = p521_comb_sqr Bm in
  let XA = p521_comb_sub Am2 Aw in
  let XB = p521_comb_sub Bm2 Bw in
  let rA = p521_comb_add y0 y1 in
  let At = p521_comb_dsub XA Aw in
  let rB = p521_comb_add y2 y3 in
  let Bt = p521_comb_dsub XB Bw in
  let An1 = p521_comb_mul Am At in
  let An2 = p521_comb_mul FFF rA in
  let Bn1 = p521_comb_mul Bm Bt in
  let Bn2 = p521_comb_mul FFF rB in
  let h0 = p521_comb_sub XA xS in
  let h1 = p521_comb_sub XB xS in
  let e = p521_comb_mul h0 h1 in
  let NA = p521_comb_add An1 An2 in
  let NB = p521_comb_add Bn1 Bn2 in
  let ee = p521_comb_sqr e in
  let eU = p521_comb_sub NA nS in
  let eV = p521_comb_sub NB nS in
  let Um = p521_comb_mul eU h1 in
  let Vm = p521_comb_mul eV h0 in
  let W = p521_comb_quad ee in
  let sU = p521_comb_add XA xS in
  let sV = p521_comb_add XB xS in
  let Uw = p521_comb_mul W sU in
  let Vw = p521_comb_mul W sV in
  let d2 = p521_comb_sub nx0 nx1 in
  let d3 = p521_comb_sub nx2 nx3 in
  let We = p521_comb_mul W e in
  let dd = p521_comb_mul d2 d3 in
  let Um2 = p521_comb_sqr Um in
  let Vm2 = p521_comb_sqr Vm in
  let XU = p521_comb_sub Um2 Uw in
  let XV = p521_comb_sub Vm2 Vw in
  let rU = p521_comb_add NA nS in
  let Ut = p521_comb_dsub XU Uw in
  let rV = p521_comb_add NB nS in
  let Vt = p521_comb_dsub XV Vw in
  let Un1 = p521_comb_mul Um Ut in
  let Un2 = p521_comb_mul We rU in
  let Vn1 = p521_comb_mul Vm Vt in
  let Vn2 = p521_comb_mul We rV in
  let H = p521_comb_sub XU XV in
  let Fe = p521_comb_mul fS e in
  let k = p521_comb_mul H dd in
  let NU = p521_comb_add Un1 Un2 in
  let NV = p521_comb_add Vn1 Vn2 in
  let FeH = p521_comb_mul Fe H in
  let kk = p521_comb_sqr k in
  let eR = p521_comb_sub NU NV in
  let Rm = p521_comb_mul eR dd in
  let q = p521_comb_quad kk in
  let sR = p521_comb_add XU XV in
  let Rw = p521_comb_mul q sR in
  let Z = p521_comb_quad FeH in
  let qk = p521_comb_mul q k in
  let L0n = p521_comb_mul d3 Z in
  let Rm2 = p521_comb_sqr Rm in
  let XR = p521_comb_sub Rm2 Rw in
  let rR = p521_comb_add NU NV in
  let Rt = p521_comb_dsub XR Rw in
  let Rn1 = p521_comb_mul Rm Rt in
  let Rn2 = p521_comb_mul qk rR in
  let L1n = p521_comb_mul d2 Z in
  let Fn = p521_comb_mul d2 L0n in
  let NR = p521_comb_add Rn1 Rn2 in
  (XR,NR,Fn,L0n,L1n)`;;

(* The last column (0): the state and the four entries -> (X,N,Z) holding
   -R at scale Z (true N convention). *)

let p521_comb_last = new_definition
 `p521_comb_last (xS:int) (nS:int) (fS:int) (l0:int) (l1:int) (x0:int)
    (y0:int) (x1:int) (y1:int) (x2:int) (y2:int) (x3:int) (y3:int) =
  let eA = p521_comb_sub y0 y1 in
  let eB = p521_comb_sub y2 y3 in
  let FF = p521_comb_sqr fS in
  let Am = p521_comb_mul eA l0 in
  let Bm = p521_comb_mul eB l1 in
  let sA = p521_comb_add x0 x1 in
  let sB = p521_comb_add x2 x3 in
  let Aw = p521_comb_mul FF sA in
  let Bw = p521_comb_mul FF sB in
  let FFF = p521_comb_mul FF fS in
  let Am2 = p521_comb_sqr Am in
  let Bm2 = p521_comb_sqr Bm in
  let XA = p521_comb_sub Am2 Aw in
  let XB = p521_comb_sub Bm2 Bw in
  let rA = p521_comb_add y0 y1 in
  let At = p521_comb_dsub XA Aw in
  let rB = p521_comb_add y2 y3 in
  let Bt = p521_comb_dsub XB Bw in
  let An1 = p521_comb_mul Am At in
  let An2 = p521_comb_mul FFF rA in
  let Bn1 = p521_comb_mul Bm Bt in
  let Bn2 = p521_comb_mul FFF rB in
  let h0 = p521_comb_sub XA xS in
  let h1 = p521_comb_sub XB xS in
  let e = p521_comb_mul h0 h1 in
  let NA = p521_comb_add An1 An2 in
  let NB = p521_comb_add Bn1 Bn2 in
  let ee = p521_comb_sqr e in
  let eU = p521_comb_sub NA nS in
  let eV = p521_comb_sub NB nS in
  let Um = p521_comb_mul eU h1 in
  let Vm = p521_comb_mul eV h0 in
  let W = p521_comb_quad ee in
  let sU = p521_comb_add XA xS in
  let sV = p521_comb_add XB xS in
  let Uw = p521_comb_mul W sU in
  let Vw = p521_comb_mul W sV in
  let We = p521_comb_mul W e in
  let Um2 = p521_comb_sqr Um in
  let Vm2 = p521_comb_sqr Vm in
  let XU = p521_comb_sub Um2 Uw in
  let XV = p521_comb_sub Vm2 Vw in
  let rU = p521_comb_add NA nS in
  let Ut = p521_comb_dsub XU Uw in
  let rV = p521_comb_add NB nS in
  let Vt = p521_comb_dsub XV Vw in
  let Un1 = p521_comb_mul Um Ut in
  let Un2 = p521_comb_mul We rU in
  let Vn1 = p521_comb_mul Vm Vt in
  let Vn2 = p521_comb_mul We rV in
  let H = p521_comb_sub XU XV in
  let HH = p521_comb_sqr H in
  let q = p521_comb_quad HH in
  let sR = p521_comb_add XU XV in
  let Rw = p521_comb_mul q sR in
  let NU = p521_comb_add Un1 Un2 in
  let NV = p521_comb_add Vn1 Vn2 in
  let Fe = p521_comb_mul fS e in
  let qk = p521_comb_mul q H in
  let eR = p521_comb_sub NU NV in
  let Rm2 = p521_comb_sqr eR in
  let XR = p521_comb_sub Rm2 Rw in
  let rR = p521_comb_add NU NV in
  let Rt = p521_comb_dsub XR Rw in
  let FeH = p521_comb_mul Fe H in
  let Rn1 = p521_comb_mul eR Rt in
  let Rn2 = p521_comb_mul qk rR in
  let Z = p521_comb_quad FeH in
  let NR = p521_comb_add Rn1 Rn2 in
  (XR,NR,Z)`;;

(* ========================================================================= *)
(* The scalar recoding, the table and the lookups, and the sequence of       *)
(* states of the comb.                                                       *)
(*                                                                           *)
(* Scalar n: k = n MOD n_521; flip <=> k even; K = n_521 - k if flip, else k *)
(* (so K is odd, 1 <= K <= n_521); B = K DIV 2 + 2^527, so that              *)
(* K = sum_{p<528} (2 * B_p - 1) * 2^p. Table m (m < 4) has teeth m = 8, 8,  *)
(* 8, 9 teeth at the bit positions base m + 16 * v (base m = 400, 272, 144,  *)
(* 0), and bit base m + 16 * v + j of B is tooth v of table m in column j    *)
(* (j < 16). The teeth of column j of table m form win n j m, the top one    *)
(* (v = teeth m - 1) is top n j m. Table m has 2^(teeth m - 1) entries:      *)
(* entry e is the point (2^(base m + 16 (teeth m - 1)) + sum_{v < teeth m -  *)
(* 1} (2 e_v - 1) 2^(base m + 16 v)) * G (EL (128 * m + e) p521_comb_tab, an *)
(* affine pair). The lookup for (j, m) takes entry idx n j m and negates its *)
(* y iff neg n j m; the entries of the top column 15 are looked up negated.  *)
(* ========================================================================= *)

let p521_comb_base = new_definition
 `p521_comb_base m = if m = 0 then 400 else if m = 1 then 272
                     else if m = 2 then 144 else 0`;;

let p521_comb_teeth = new_definition
 `p521_comb_teeth m = if m = 3 then 9 else 8`;;

let p521_comb_flip = new_definition
 `p521_comb_flip n <=> EVEN(n MOD n_521)`;;

let p521_comb_kodd = new_definition
 `p521_comb_kodd n =
    if EVEN(n MOD n_521) then n_521 - n MOD n_521 else n MOD n_521`;;

let p521_comb_b = new_definition
 `p521_comb_b n = p521_comb_kodd n DIV 2 + 2 EXP 527`;;

let p521_comb_win = new_definition
 `p521_comb_win n j m =
    nsum (0..p521_comb_teeth m - 1)
         (\v. 2 EXP v *
              (p521_comb_b n DIV 2 EXP (p521_comb_base m + 16 * v + j)) MOD 2)`;;

let p521_comb_top = new_definition
 `p521_comb_top n j m <=>
    ODD(p521_comb_b n DIV
        2 EXP (p521_comb_base m + 16 * (p521_comb_teeth m - 1) + j))`;;

let p521_comb_idx = new_definition
 `p521_comb_idx n j m =
    if p521_comb_top n j m
    then p521_comb_win n j m MOD 2 EXP (p521_comb_teeth m - 1)
    else (2 EXP (p521_comb_teeth m - 1) - 1) -
         p521_comb_win n j m MOD 2 EXP (p521_comb_teeth m - 1)`;;

let p521_comb_neg = new_definition
 `p521_comb_neg n j m <=>
    if j = 15 then p521_comb_top n j m else ~(p521_comb_top n j m)`;;

let p521_comb_tab = new_definition
 `p521_comb_tab:(num#num)list =
    [(0x066ee34121d831feeb7745ddffa54a7659390333220795149338f86603753c5b57daf77f3baed894d465677c7900056ed74f73bb6c768018c47937d2b0686dea9e7,
      0x0ed13e279deb131a1f9f21d18b394407e58b92f75821e79803b3bceec96b667056ebb6adf5b5b15d73c7aadb09865ef63936535baad2353daa8e939bccff6fcc6b6);
     (0x0e3a47e27d11b0c24cfe2390813248aed11abf6d78fff51b2baa6ddf04ac56667866b6f99207f39994f9704693c1780d9b58f778aa3a0ed379acaf887ff43779d28,
      0x124762d79b0c34d42566a43c42050dc51c845fe229869e2c2f41e50f048be701e7036982e8bfb62cc2ff88503d876dac087ccaf2b844306089b8632fb7f447540c9);
     (0x0a8e632723cfff523599f6019a789b71de47d8fe9e65d2304f03a1f8279d8ce9722e3330019b0ae2864533d6ef4325a9dc98902d7317f1d675bd54c615c2fafbb2e,
      0x066bb31f9b3d0584425b22fa410c16810a312fc40041bc5830c3d09be5f3e9f664b9cea91b2e2d15e555679955da3bcb458d25e164053a0f4df9e6c77ce193db84b);
     (0x0c7a630ec1d74ea357e35d07ccc250d5db0ed1d317f9e680e638f786fae1a3ac5bf94c9039d0fd3d44602e6079be7507dd1c0478f30435906aa02f741f2bd24fbe0,
      0x1ffd1294e707e3ad1bf0248968a6ba83566846228d4e9462f47912ec65dfe9fb914b471a58b321167d3b072adeee02948ee959eefa5bbab3a2076f43dc6c44d46e5);
     (0x161222079fd15059a12e2f5a7498fbd1aef161a07af0e600ca4c20fc9cf838486888e222113ab1f5819c40317dde1314cde90dad38d18a825b801702a4e670003aa,
      0x1faf09aff6198cfca8234920983933c34264b13b14599e1a36e3e33d82dcd8b3e8e24ded31be31629b254d94fe2953c2ebc7f46319601badc44923490e9d2729851);
     (0x1b2362063b1381003fe3b36b215ab0233536c107c94dbe025ff5bcbcee9733691da662b877f46ebe00245167115106a25ca59257d3937331f8d039455c631f50543,
      0x19006b8687303ab4cdf2c47356cc63efc8750163e240f11ff1806775bd7babfe2b31635504fc974306c5e69ef7e5f342df7d59d1583afa60dc23a31cc296f4af2d0);
     (0x02f4683e9963dfd5af8169c494262d19d103868491d047cf033bb1eb1e03ccb85b8ed7589f690e6261b34f7b8c7199faf01de7a23eb686ade595c7f67b015e1ccc3,
      0x192c444e853e3f0fa768521633ca69af675b063824cc9c13626d08f864c3fcda12ca8129ba0259449d08ae1af077967b8c752b241007503c35f9937ce0c0a79e268);
     (0x1e91b5651bb2fa05f42f28c69cfba44258dcb4a16f2c528d08ef7bf20649ab24e41379c1d38c0e3927f74fcc9455e7e643a4b927272cb8b7139e93208613be3c779,
      0x01f63ac9c8bc35bfa3c31c4b3a9aca6e533fce1d7fab5f3faa44e93de3f6d31e2f75d6cbf5366cc22e5d931b12b00585df8c83decfd3cd9f7d2579e5b25f6d98581);
     (0x1fc40e2a20d41317f1ef52c535b16cb1737b30efa739f5934be12bbc4124d384f83710d14cb39b5b57f7f01a1bc6975620ff009ccd9f8c309b13e38b46acdd3c99b,
      0x07bf70fab950a395760347cb0d52c7ee858d2ebf44961466d37388de6fad917f81ed05e4d3470f35ca28486a8cfe0b62c5c20eca02b83f44121379164a0da0bc690);
     (0x015f9c902190ce195d72fc1fe96c8b51e3992aca1506542abebac2dcdbbe691a5460df78d34df8826eab197a7df8fd8ffd56160a0891e1aa5e645b3cef79198e159,
      0x16198242eee698fc4887063abf9e1e0eb681506e488c8357156818ca35da929d42645be863fe2a8e6615537f050146575b6393a23699366623fd8d78daf960bfb52);
     (0x024beee84bb627134c149cb4fbc31b08f40f4b1b3e8f276235cee01e85f81adc414d7c506e2398aa3f81bd3e54a679c0e050e5deb65a3b4bd84a0275f93ed321755,
      0x0c92cf730d719e058a0c1b8b37f3a2da6650b3e7a2b93dd42d7ff6a1ccb9780dd113b7802ef6f21d097d07226a8f30545098fb444788153cfc012a0cd9fb59a097c);
     (0x0230324d0296dcfe3fef84cead039ea2c672d1dbfbf31467879b1fdf6cb5356ec8c4c29bf82cb045ebd8e2d425b693b2334174f4e161ee31b531f316a83cf2464cd,
      0x0693d13f3be17b18e841d4e9be60f9f73f889bcb88a69a8d657fa1a4b3e4642d3e0dfe59d10bafd9537eee1b27048bfbd688bf7d5092af4573a403e2583841d3645);
     (0x032f176c2f61e969fa092d77c8152e31fced25d7351fc1281b5c08e7fcbeb907289f7a2f06e4474f0a9419ba18c180e6fa4403bdaf394f600fe58378bdcdec90633,
      0x01e4027b6639503e334795b60fa1448e785c7197fe95d4354c036080cbf89633df8e12a5450b75a3b525b81fa4a148d78ad27d50e1625534f601672ffe47a5bb7dd);
     (0x15cf062bc48d69340bb4aa2f65378c1aa6841e3f39d341f67a81d46e8896969d0d5e203cb63c1473971543e508ad9cede9b2e4aef709acb13c1dc12388b8482e528,
      0x0b2cacc0f6e727a75646d9d9e095b116563c0a13a304cdd315451a225d11d332aa427ef2cf5ccccbb30a8ea56cd966f9d21b052a7014e5b2fbc8cdb6a234bfdc4e7);
     (0x156ba1d212e0724b21c77d895a52d90f998b41dd7eca275da6ea6479ddb548f914eb8bad3a59bd173a31e4f9d1d30b95c8741e3de712d8427af588d75835da0b742,
      0x0c75fcc01b55d6eded0de7d78ef9c60ed1e8443ff4d99c121d9042460d4ecd15f426b8135b4807e704e1984e746cf6209b4040fefd21b89772610db2d7d7eb68f1d);
     (0x09063938c03b511305b2830312a9a689b07830e26c6deb7451fc51618980608adda27e7d3d3adddc0585453ccf718d494c0122d8f1d2e2a8bcc97b436531443d9db,
      0x1be47d6c89d1e3f2a7730dcecfa185008f87ace80a879614759c89b558fd1e0f970a6866533fdc3ff18eee04f205d48692244f49494a583c412eb13fdec51488c44);
     (0x1adaa4291ab03c85b889e0e0ad972a5a544ca703341453f9b6cbe11f513ee926858003447ec368762637de0211e6db493de334831f81316d6b6d36730a236e92ad3,
      0x0d4b8c915d86b7e0e34911f2911f68b26e089796efc4c0b530107ca4372f1451abf56d51058d67edb463de874d24dda8e33bf0c30d3b84a74fce54d391425b92f60);
     (0x144f92d01534bed0ff6d9f4895e9737ad27739e3a3fc78b410e44bbe6576f49b71db280ba45dfc88bbeb13367a927f3abe998bc13a9417312e50322ddc3ce7a6737,
      0x0ad5f1ef6531850a3eba3ef2e49d1faedf6f659924644fb7144f0c30304313f3060930ad41408f2fb09ba6068c45e2bf839ead170c2d0844d02e4cda25ecce13877);
     (0x15ffa4ee9a2c2a974a9d131fb70ed8a6069a402daec9783abdcbf5811b9bbae8e2fd9ef9402d30825448ec062fda0c3a3819506e045de487e78f92143ad91ceb128,
      0x123593cfbc7beb0246864d98ddd6a0507e8f6528dcd78d965444c6ce432fddcee8fa8b436bc4069799e7e833286022b7737c8e72e488d04c781f24a14c93427b25d);
     (0x0d166e0305858d253abbac07b0d690a4210ea2c8a9a426358d3cb38276cae7931c36d4f4e1f2fc2f01a0dd65e84a33f8e041f28d47d68892cb1f4ab75ea77f306dd,
      0x0523f6288451edadcaa6e77e233ad41ef75066d663c69b88f02f65492d280d1e79ab94775c13991840b9ba6251a7ff4ba85fe5bdca8734b73f76a3322a574c7a638);
     (0x061b3dafd1eeb5c4859ff24253f65d6c9993b35537936a692b27338a565d5a4bf36d5edde311fc305747afba10385394eef9d1086618f62f66bb2aca31f9faf8751,
      0x1567217339700d43dfeddb0e3a29cee7d2231ba4c0abdaf757211520e26d95913f678872320b75555d36155b22bb3e3a6d102738c9330cf6b2c7c892acd3fec0e12);
     (0x1fb763b09121ac589327b2dae5607ed49e1696d88eb915b45fa6a2d4e00a3549a04c49979888a55903570016255adcda65c70c96e6702a5e3c215975bed28ebf41a,
      0x108dd431dd2b4de78bb23880d2a44f99d1ccd02d747c5c9d346abf72e3b93f036d020af7f7e5bc18f25d57ba0f35e6e594186a20a6a7852d05d85c7aadafdf9f427);
     (0x0a0a857d894433e2645bdc52fad68282fa05b7b28b7cd14f997d1477bb8a92300e447da735e0e8f1ee1e697071a595c7524f98d2d045ecfbe99a413e06b95fc4d55,
      0x06022dc99d8753255e79ee277fab46776687eaa91a4c15ac5513d31ef76c79376b9dba5785da92ad6c0eb6e53e7256ee5764848e1c63cb850b2486e47a8e6957690);
     (0x01fba26057e5f0c48bd601828efa05d7c9c19ad515d8577d52c0894f7ca776c100a7dd55fd1f349647117cc403079cba0b84e23f9accc03e2ac3aaca18a0df9924a,
      0x1ea16165ae5094b78050f5b212e5167418fc8c08482d50e31b521cce352353405065f38671fc256f7e8f8b00075b4bd422535f210af1c0aaf3f528fbff138002c3d);
     (0x0191eb403ff122c919414a49e4c537148879f9bb03c35dcb67e209a3a69e19db43beb4d2b196c1610414aad910fdb47809472240a9529b4e6228ec6319f9bb911e6,
      0x02d9c7b8e24f5e2db61e170ec6030e620c1073b825412212ecd447602c9c8e5f79ccee571247a2b99b9390570abd8efa45010bd0ca72e187166e62506682e06ffd2);
     (0x0b7144d8572e54eaf08e3efaaad7d440e58efac59cc022bf19df636047f02fd162aac798d544fb2fa86c4f90f98eb1d1effd76fd538b030b9cb1e3213044e8300d7,
      0x15601383961b4b7e0ccc8e7da046cd63a124f1e883f0afce2bea0daddd005b042147de801d3adfadcda5271c9475f503cac342b3ad3bdaffef9ab3ee91d43371a73);
     (0x1c0532ba05c94248c073e3d5c249783a5600a7a10031e5ece6b742098a9da93344fd44f4a251ed7f526d16bb1adbf566a079617767d2739252f6129ae7aaaa30dfe,
      0x1fe2cc2fb10dd26c6851bcb5d3f77f95430388cb00ea21ab5a7483553c9f023c570732900838101882f70e3d6ba0488d9a2f141e23505dcdc5715703fea81515589);
     (0x0e3115b1798048a7ce933dec54cf18e06a4f7e6ffe4739a89c77d2cdbf1bf924a12d072a94e8dbb908d0fbf185bcbdf0fe4e0e131a68913e8562a1465bbd2c2d015,
      0x1ab74be92332174e8320a68d78f5319362609faaab6e2851e4d5220ff37c5a39054407e1d4aefb7aa1520e50bbf9fb82e7308bb02a18d745b474ac0da396cad5f83);
     (0x1cc6098b412454d0753e9b3b3369b74f54b315f02a7e223408f4956b86d0332459ceea9ed2852d13643d1163805b8b94174d1e7721a643acd0d9fd6daa519e8bfb5,
      0x0ebb9da02b4066364dc86a175e0f2661494949b7f6a6f264cb1dca912a9880535f95eb39cc6eb5719486c3cf28d1f94602dfa8691c53e94fabdb5485c9dcca2d807);
     (0x17270e3156b1d66373f504c8e1f96bda4afbe1e106dbae54eaea023f7ab37329377c3531da4ecd7cf9a0a7b328238f3dff1194f9b7289bbda8e5f3732b99bb83dee,
      0x1e2daa5e3985cbceed5fceb396f55b71268a7437e935cc8921204cf84c5851ea146e4bedbe87a2f022d8c7072c056725d4190d64df1cce348db483bdb5c19782717);
     (0x0d81abd9ef729583eceb2019418691ccf318db7a100e8a7345d2edf13523bb97ef7ec50c32533e724c9b950674f5a4bd6c9c1a958793c28438b1ed95dcbd3be5522,
      0x1974df333efe1be5344312d5330de4fdbe53a3d0ffa1dbf5cea12f43c4e8acf465996a4e2279a3efa120ed6a8c36497e84f9eb3a5a7ba08d1b204781ea0665426eb);
     (0x0cfcd9917c61fa0d12fbf57cc3cabaa0ebbbffcd572ce4c30082c32b38b7de1d234bfa4cb7c106cd7dfba4c6e4edd7bd7a736226904f1c5f10afa1aa3901f8e3893,
      0x1058bf2a35b8c2e1eb9cdb8a28dc5a4a0e86f2ad08b27b062c29ff1af29263418aeafa4e775c250625bb8e189ceb92ff308f99c05c24a301987b327a44d7b7a766d);
     (0x0ac433d2fea1222e2d8fefffd8d2db2f696896f2311fee53aa100747d2d32662308488fd5623dbd000e27a9368bd2751f6002b80789e47061381c42cc32cb90f88e,
      0x1ecc5d79bc5ec0234673db7ed3ddb8284569db64b74f2b0824715c12aed5b7e2d11ce4f87b02240a1cb9884cdc6812a1e76e8ea306a19e1f65756ed8a4d4c96fbf6);
     (0x0bb3ec5da4251be283f02dd6e104481b42b218ada5bcbd3a5866e8d2aa3734ee48392e8bc2f00fb29a98687a44598a03972655401ab2fa668bd1eab243c22598850,
      0x021f0bffb61e9d05eac6422e1f9e93064f6ce2499de4a8c011711efeb7c1c18d40f9b042a677f20ca56ceda609354ba8c02df60d98f40f8e891a336a9923d50556e);
     (0x1851406e2bf3b130556ec1ecfad45a25c2f3efe91ebdbeb4ee625e2f84668858fae4fc8221b8110be470176fc8ebd93f0402c1fc5dbef150f01e9deeb7c764567b7,
      0x13b8613ae2e6b84c4c46ad9b936aaa4a3bea1b392bc136214749988ffaff68cb026bfedd1c0756577a0bb7f9323b69eddc837818b64522ac89302863120943023c4);
     (0x0e70ed4857348d03118e7611e6f810efa12ab10500e0c3d8b8237b96c55b02c93cd047b5d400d55f4cceff3214e7d6d49621e4d3d36d15111cfee4eeb14cd0d045d,
      0x0ff42817192714adccf08fea416d7cfbe04e72cb5f37a9c99f26eb88418d7ad79fb50abc988085baae51b5195803e3c8fcbcff7d63eb6dc906bdc3817bae899b35e);
     (0x0f80c7ca7aad84aca0be66d853cd6d7936644fc2fcc21cb3cf81a442f3efc130d7114adeaeb1b74ca188c1e9de665916109f0695c923989b9a0cfbb8667e219f67c,
      0x0ad29ae3cd7f8a95400486ef56c1d0813ee9834f35d39e114dc041b8210c2a8d6803c4147fcbd8f07904cafd5f20ff52dc6d64add40f28a17275937f4b1854aae69);
     (0x11a27b30ca4d9929a84c0314b6863fa9f622f4781a9af8aff0b794e6dc93c4f252769c7c015414cbc729a1b5445ca8101b37196e79736b71ef18fe19b5019576109,
      0x0ad4379663e0351cdbaa72f1592f02967b430770c5353319ce99d3e7bb01a462099f866398f41f16d9ea392fa3b547cb97c19ab630d60e715bcaa22b7ca86aeed7e);
     (0x11e4e784c9dca4666c4d09aef54f54a77b653c31c959c81f18478278714de3ea8a60e57d3ea02cc6b6e6c3edeb2a5ed8eab5b42f9bb2ab0e88c75355c815cdf7c22,
      0x07d4aab0bb0831a054c6bcf75084f9d4cb0182db921ef2fac77d17cec7924da45873223d9e9a09ed4b2b5a33972dc3936e5e77b9bb86bad238cbaf7b6f3c14d3dfa);
     (0x043d511036088109621953ede93e23b371cf32aeeb59b27f5517a3e98cb84aa8c59ce0ae1dd742853f7666d1c549f7634adf93afffbd41a050d4b093983d3cac562,
      0x1658129cba945265e998afcf1bfbe3d9189e8ba47830f00c95833cb30cdfd06d4cbc588a44caad074b53ce829987f864938b918ee5d893210cbff6b770fd342ca15);
     (0x0a35a25454c09ff476299439ada975b05297f483eb4aee93341ba3fe1baaa95a463262b6cc3256107f312390c92a61022b82c2abd617f7e1ac726d9e271deace7df,
      0x04e5457a76e6218933f55094ed48b6d87996b4dbbef95108e6409c846c49ef385dcb80544f08eea0df25c3307b5958343de2754f2fbd185dc59b09eb2413759ae1e);
     (0x14e2dfc4b4ee3254e4a064ff2e9a265c3bdfd5fcf49c689fbf8c46a027af79ef048dbef7dcb8000b18bdb65aeb7a3244b2fb56d5d81640e0873d7edae44a15d69f9,
      0x15a2bce0d6e7df9560703c2e169fbdb1680a628a5cf2bfa21b7569871be1f509aebfe3ac8506a280ff3717f73bbee198c2fea2839afe592cd98658ac2acbf5347d9);
     (0x1180d5489cc54fa9dba4a84135c07536efdf6b382829d4657b3b89942283dff2b76a8b23d7649df803b5ed1976c3e17745ea24f3a4423e0a09a5d5d71094eb94d58,
      0x08f209540a495b57ebedb1c536a44432b9b84aedd50b1db596160d6242f5443842d357daf801cd9855767cf0e3fab250ea2b4097e234c7c150969cfbaabbb68943c);
     (0x11aae01f8168088fcdb96b736cd89dd26dbd00a0c137b9f9efa04a675bff3f2c43456e512e50cdabb37590aa29b8559f34159e58c108c73ef4cc8e999564712ce0a,
      0x128aa108d30df4e1f3f772e4ddfb84e80cff213fe53b73a90ee9997bec1f98ea738962dea1cca1901365f24f3b7d598d18e266d1199c6e571d7968b654a3ed98504);
     (0x1280feef29db84eb660a8b9f4785d5559dd6cd3fa338d1e4a513b6f9898e0e3509937103ad38390c541ad09b83c49176c4de8ef43f23f29c7072099bf483fdbc45a,
      0x005fad916e7230e7bc0b1c6753739879530bc8b778b25d1f092058998d0a2cde3ad405b444403c3f9536659bcbc53d578fad14594f2dba2c9f44cc5f38b500f9b74);
     (0x00679c4cd02857a3ea71008854831c0e62ab5061a2d7ce9d6c8532e9986a160eaadccb5372ec8f5d65586c0a84e7ff08693a5258e5e413c903292e13d3e91aec6df,
      0x00f70ecd6effbfcc7fa7c3944a92d12492b934a84c7a5cca4db93f26732ab3ad528feb5e37eea5bcbb5c75e3524d8d276573ebdbbe80b5d9ea9130a92b2e2f18151);
     (0x1b3d119a067c8fb471db404048dfd6582f496729975bbb85363cc31d13d61a6f20b703b403ef778fa97fecd3fd0f681112676c0aef07de0a82f22fb4d3f8cc5e3ba,
      0x00ae181e66097ce1a65b5f968a2013f7ec68ce43d640a016d4fe85ca1e584b155334d2a31ca21af46bc7d779d03e4512e01d7249d3a7e13e365fcfb66726e3563cd);
     (0x19ebc4925ea10e08474e7a1c6a4ea32e8b5f91bd700c1ffe454fe383ee5691d15c46eb1a9df89b560807fa1f598970db9b82dca56608f908a71fa856207077dc171,
      0x10a072b3722cc078dcf209ce82acf98ce71fb1452ccaf5325b70b13bb0a9092562758c54dbb27f71184ab9357c6751c5b11b821c2a4046645d9d51aec79a2c977ac);
     (0x0cc63e66a4dc089f76125517bc659af9758e9dd99b36a5c555f87875a524bace1d101548a2c6056f477a0c1d240ccb977e747d04e534bcdfc9e1cd8fab0346af2ea,
      0x1e577536feb1a2b6332349310ae7445e8ebf04d874f448102f47fd4d374eeeaf91387cae151f87f4750cb62dc4778fdb27912b5f221d9e6dcdf1a2f26397d8784ab);
     (0x00264e1b85a9842bddb348ae85b464e4ae7dc1a97ca000bcfc77d803d1f31936c578d6089358fa929d5d69cc978c158fac2f3da1b7fad787bff30929b3ac1b899de,
      0x1ad8ad8c1f5c2bd451571d80a551e4061bb0fb7dbef0bdfa1fa6e5719fe903b334a642da8330467a2c0ae32b330b6e46f6eaebe437581e0478bb78272c69f4f38c9);
     (0x1dd016cf51fd036ea2f87a414ff8d6895df00fc00c98a4dedad250d6191e28ecdb25f5735a00d9a4f6f9197c53f8b2ba71694f54c2a29ac85d6701ea1fffdd3b34a,
      0x148cb55ad2b4f436a52f6f2003dc4d185fc2176ead56ed4406d71937e6f78b773d025f6a8a5b389ff8fe1b9fd99c463d9934cca36f12a4657a3c82063bc43717bf7);
     (0x17a95df57a5be1da867ea8480216dfb7b53ceb87328b28b6cba700a3740c67f33ae0c162d737cc12c65f53c84d984b2e0c5f7421c58bfd907560d26a138820806f8,
      0x10438b01d221bd3e0f7394cf7b1e3ffeedac47899d8ae4cefb362c4ae00fa1cf367605df4169545f49c279aea9ee080841b20188b59acd9f0a63dca039a43202ce6);
     (0x1cf915f3808199190743640ba463083d137a32910da94561be2a203745dabb290cda3b717d6469bc6c8e3b98af09bef17d12bdd957a4fac467ae4bccf037a19650c,
      0x043f4a47d7ab2e19635764543de52247dba458e33045730eae67e9a0cecd71afead39afda40378405f0967f7d92ad6035f69d6010e2a80b662d3620764d92ab9e9f);
     (0x06aab7b4c4de4a672fa0747dca08e34f707ebcb02c623623173995970bcf226938c3d0dbdc4bb6776f6a6de008118bc269df374bd9d2e5ea1c1b29782f9d90ac080,
      0x1196718a48c7a0ab949373e0cf5e2e3006efd54a08625cd1c6b77aff2c8f5455e6576e1afb219415b117dddd27877d48f8c7284bca4a7c78bae29067c78f22f98c9);
     (0x08489531a122ec11748e18e28fe55fb75f6dcb06e73c001ba16de1960cf64b39ebc9f283457bbb5eb28db8b5d99dc8738f01201eddeb1a09387d13fc26ec07a0d8a,
      0x07cf6b3fc429059968efa6461c85bc157878ec065039257eee263546a555e1088e041b596eda1993aacd9f8d9589b8a360fa1b7a463cba2da1e789f176164752d32);
     (0x0cf4803bd0d24f43e3084be48bd6f18458d1ded6ec01f4872f1bf5736fc6382145cd18005b29d5ffaa0e72a8fe9c33d1b663b3d909131b8b823a9d5579221fe1411,
      0x043618ed22d234a95e3b4a7680906286fdd55f98072c0f09cbdca26298f4b95f76b666222f5c6bf5a07c1c747aa279026274864e612c099e30eac95272a2286fc60);
     (0x18d2b93eefc1787e5adb22f562747055e08c3ba5cf275c7b936428322ae65b10715c7988e6afc07988dac8ba74fa2be9f713eed3bac0375e4b30d88431c1d646312,
      0x1a731a81b36fe2ec1d8efe04d639827dacc843bbc4119c339acf20994d0f778f3204b7ab06b9492a9f364965111e8e209de3b102188cad603f7f834c5dd920ea92b);
     (0x1158a7e209892c5235a68f8017cd6c2c7485deb8cb6369cd10b4ca23f161b730cf5f67d5aa35558eb72ba0bdcf066487c78a0d904a221594a5f2195c2d94cff6681,
      0x03193bbd997f8c6f7750c32f77b22639bafd0bb9623eb48b03b26431a69ed9f6d8bf0d5e999cf585c9a21d858640cd5e3b513baa59edb5396ddb314866d5583d239);
     (0x00d9d5e76138f3741bcbe4f9177793e9c3e0f4f14310bd25ea370c8790ab234ac1d7162fb14d65ead3d54c9b590f5e200e382231f37c7d13a8a585aa45ac800b157,
      0x047bbf9de7b7f1dccfcd603eac93c8e7fd487ab21ffca16b94a706f853f8f4d22bf4a78b5d7966e152eef16fc9b2ad315b285e01446a46a3c4a062d23d6169e6995);
     (0x020e4e5181135380360c038e73bace2732309cc6af5a67a9f9dccb1367f8f779910686e84649e6c08d4e71234e32654455cd109fd81b6af5c4282ba3855719470f6,
      0x1f4d4decbb0aef8262fcf0bad85b731ee5fa2338ac9e5d7c4710904a3a5547a1c63420b62233a02763e68fcc33d8ea58eb546bd10fe2cce92bc1a6d83da294c265e);
     (0x106d3f57b9feae13cf7db63c6c79335ee1c9cd9c1c8773ebec96814baeb813ad422847029adc56ad7acdde83b40c9936850870691ca3ff59f60d3ae89b01bf3e74d,
      0x0e53e4f4b7884b0a2d9b50e8dfb45edf72154c7125d7ea3c9a6d9278c108299a1e1b87c2c5cde4b6e1514ac54381148e90417776c9cd0ee02feada849c524dc1494);
     (0x12514a063effe049b0d8b0033459d5257e01e0068d4adf6d34415ded530afbf7209bc1249a6e6cfa1ede92ac27eb467da3823d4582ee97c46d350660b555a8a0311,
      0x0e91e45647310ed90553f7f02becdd89a4dd826572070e13f9c94b0b1d15c6b04d78aa3c2e2067c49274955529fce8006a8fa8a828da8d3e6062b6a7c0796ff95ef);
     (0x189dfb08c5ac1076cf0a917287743f44bd62250f8eecb4aa8725573c13b3673c784c2703518c9ea53dd83d2e13ab46649de0858e0e47d66be3f7ab9497b38477ecb,
      0x1b6d37b8f8ead51d3cddd218c9f8b18146ee903b324d66365365660070ca2bf9db8e5a9c1964180f253dcf257fa168adc48b1ce67aee8f05a73509051e59878a1fc);
     (0x064f6fb2670bc810c6d06fb643c8abb31e6d29a0add698abf70d436302c84f940c4c147a3904bf4bdb592a819685439156e2b4e86dbef1784556c02d85c965bf57f,
      0x07809fa3e55673911be0063f2c5e60c80c6d3cd7584ccb5cc712d6234239d7c529435a01d30fea7d4daec45e23d1639b3692d4392688362c148fd1e9618325efcd0);
     (0x0cadddc8cb9a256bd6e58753b06af650d697a6857a7e9d65646a5254779dff2b1f2e0d69709c7ca96e200debf84c13e31ea939defbf320a4dc649eeddcdad6b77af,
      0x10fa404b97ff15ec0413b7795a5490efe219e6341056a00218c82d73b3ad80f3777a437f545c8154798248549ec23fe426b16a7c784fd791d4578af04abc80e30d9);
     (0x0ae60af13d6d024ad9c7a750769a5c496b3274601f8a0ad92f987d1190e47c8a20c62fa9ae7efe76539fa9757d4f3d26cde9786a780bd703fcb464e5a7ac9c0daf9,
      0x1209979a4a8232e7c472e48c2600b2168860daf90ac43ba462b6be4c4f6d43a0f06cedcce82df6101d89f858f42ca72020b5a1a7ca5b4c5dfb1a02c8f6fbc353e20);
     (0x1ded41714e926bcf719a71da04ff6c8eb660b7f5d24a8893d94e0d6fcab8ed9c78fd7106c041943f4069e3f4d3b9b2bbb16868531d670231b8d697223550dcda189,
      0x1a506c21b4db55f407bf0dd120d73eee2c227a00551cdea96bf274b64da4c9869968cc368ecab0b9e3123750bf5fd92debc1f5ee0d523557bfa414bce239c13e336);
     (0x10ae50f24f97dae2b7e2275084c340c01e7ebd7c413d8bae990ca771cbbbbba07434306c10e73c48060824734cb163d1647d04544e2d5345bdd32e6fcc78bda2385,
      0x1d804acee8540e3b5a99fe633d54c64ec1269ef12d45ef1a99f9927183281449c48f1f97ecead028abdbdd93fc39e5a0d72f158c57b6b54e9d3f7f89ae801719f4a);
     (0x15519fb9295bd55da7ca33697c53ec79d10c0ff0b8d6cc274f15b5a8ca26a1ddfebc55c46fdc95f62c5639225ab160200162c157d4cbdfc04ac576192156af22ca7,
      0x126716e5f4be8e46888448979416210974be3f5a1d632ce8ea044f516628fa797007943f6ef62cf52ca158e9408f3f68324f134cd50ff0bf6e7e828540d0c72bbe1);
     (0x1ed4673f1d544c7bc748bcd36d82a35c62428a6f93e2c8150269aeba6930db0d0ac83eeb04cd551e4d88b3a734ae998e42a9f67619c22c732e3717ebdc235e900d6,
      0x143f92c771f4091d02e31342091577726ab29e5ac4f754c095db4c1a900e5698d684ca9852702cec6eaee44d3d3cb203d9641ee59de2d2e5941a1a3026d91d161b2);
     (0x15619ef2859f25e3a8edb08e4c206bfc34c0ae6e1f966ac7a15e001b4fd832394c54c33cead19cf579587253168857915b9a530d789c06b74ccd0cd847ff364febe,
      0x09d1b4709699f6aa54be061434916107cbae981d12be586a21cf14f476262e16010d8dd50181401b6de7f9734743ab7caa194cdea1bbdea56bf81c9ddab5c0e0050);
     (0x1bf511756019fd7fe7c3c310df90f06fa28725a7f035f83076dd2dd1d5c811e9e3c83c1658139aa93c4882443fa6f51eca0a86d89c515f7b060b419753c5c1fa348,
      0x0cef2788a4a7bed8ce3f200b24f2ab503d58b9aa55827632852b646c25779a7a36d9db2c214d7a08cd85227df21da3cc4431847fc72783a5ce6fd4e52742215b407);
     (0x03bd8cfe5a1f53b4ced38f652033e9c770085e41fa87058527b14d7dde7cab3004761df4ea805e886463c59fb1fba6d83ee882781ac3965dd93a4a5dc09b6fd45e6,
      0x176faa9a5ab49d4bac6936f55353a824c8bfb6ec86af7252d5eda7c04bbef76a14b626acd2ec6acc6ff389775684cc322d8b3f317087cb419fc80540831433a0b98);
     (0x1c4975398d5e4af8814ff65d014844031e18c8a65abb7c79b1db63fd836b8864ddcba67bf31ec677f421925554ad30da282f5dcdda05bbf1d95e6b74e68dce6babd,
      0x1fb0d5c2c863d73fcfc2f4be1a7bbc5d9524ab0c5d0bd2b4b6d34ebbb5a6b7af1605dc5d21ff1740bc1e82ef908af2f45cfb3eef8d94fd550d96fc27df6894e2381);
     (0x0f501df7641f8d94621fd40577ec0fb64cf97ce261c99150c2c20a6d7e5407ab9d281c31fb91b755c005fd0b8bc9f15608f4389789b74736030a4076cf5fba742dd,
      0x1a98355cb575e88c9a7d08247bfac1bea28671cd7bcaa70bcaafd369713d8ce1ae5827e09c9f7628294282b912f70ea1aec1453542c05d071245b923682bc4ff349);
     (0x139c95253d5af17de28af0d7bec00646c2847609eea706917faa47cf81492954d5f3b66b8c688e79aef3fd1c2c8862de03bb85aff8957c5f6cc66a44f2bee0735fe,
      0x19739f65464fb20820c495cd3c1b38c741b3f8679214672f2eeb1375dfefa31210ad15916257411e30ab2a973c30ceff6edd8aec405159f5626433b8b949b8f2c02);
     (0x0623e0a1a2be547baa3c3e7bff0a5c85cece653e1996e0dc3032b4d113917cd541fe55295d3b18980f3579e085ff58695c7e444da8d2de28b1997818656f33f53c4,
      0x0c6652d8b31075df34b78d0ab4b22169494876009c124162d44326b15a3f4c922559570b97453471afd3dc27636ad7373120b12a028c88ccff76bab3b25d7873124);
     (0x1cfe27de11a7c901ed7a0cf73e98b18d2228e1d1914ea3919b2ba2fad971b47cf358ffce7ad6fd53ce4454491bdb4b99dab0792e615a9bb9c0224049e728bf3ca28,
      0x1a589b702be42f8528b28a7a9878281e7da39c0b1c750404e0edf59c464543a9615cb890d8599d5274a3b9ff20307674deeba494798c76191c797ff5b963233638c);
     (0x0a34bfb1b566aa7c8e514eab5f68b93c2c830840f04860f8a90a498afa97d38ff07dd34864132cfc8c5342dc9e9fc0e3758090b7bfe8fe47124da81490e17181ea1,
      0x012fa3df242e365e5a6ba362d2d195a50e1ee87b0937791034a93c40473b49382e2223c4a0db711bb795bc3158df6d90c021d55022f0ea43706ce174e6fcec2d343);
     (0x15a49f52696c23cc322fa9f8baeec08e8dcdc81c77d2b4d5f98ddf254916164a444f4afc10474bd41cd4b6198da5534cb8d2725933acdc407a5a4c5f3f795500b77,
      0x170e01ae102ef63e6349ff2e551eac08a2bbdbda44dadd8f509287d60ad1d516b37d2e41dbfcd82a0287ba62703e6d2276403e207cabb21a7577c6c4d33fa5de011);
     (0x0486ede09fc37839efe98139e9faec40d8753a3c42f1364abddbdbd97cba66ecc54a631bad35cd5b06a19eefc348a08845e6a7ed2a62ca6d10417ba92cebb3329f8,
      0x1be88e5c01ac55ba242a4c6812d5d358c0587e348b05fd9c35cb0512d8f2a38cd8f566464275e8baf16622a1498c7bd23492e613f35b7681622041eb9216e081353);
     (0x0507aa4621666b0de6d7c9e628a6cb90f661cbce63cbb4a79d3929f1c2bbb19bbe86b53750617d6b3b2973bc0db17d832ac3f56d9d9956da89b9afe51f50312bd03,
      0x03937d8af6e4187edaf507fdc38ced513e82ed9bc8ac2dbb9838c70ecee38fd55320c211cdaf92761c4fe120dbe3d7a69f04b80dda637ef921b7cfbd3573e18efe3);
     (0x1508dee25039a0f5e41fe0f704d7121a2ee326ade9c957fd374e153ea3d2f22bee7853325efa65ec6c8cd7e04820d257e7d492f1dbeb53b7b9574cbf963417867b5,
      0x14f7fc8567e01184bfa51893e4f2faf14347aede1d19a40d94481306ce071c3fccf90dad50a8add7a8026ed324932bbab57c79f079ed061322365ddb0d21bea7632);
     (0x148f5a939ac7cbdd41448a716df33e915c663f0064b3fea4ceb433a33febad63ed35db25305faa0b525a1cceea48c3bdcf0990a8647b62e853d4c49d95699dd2fee,
      0x15920ff5b646cb6795c8f5b003e03df3a5723ce16e5bba5e61e40d1be04283102b0f8edd11ba9f236d05ac4b075a1b15faed1630b3e1750a0522c273bd0501b3dcc);
     (0x1426d58359bfe321dd86a407be6a5906bbd6a0914b2396d43134a147c39b2e24bceed42eb17fdcaeba05e07c08f94bcccb45973adf5bc19ad333391db6c13679a23,
      0x1d51159ffc55d5daba5051530f352f6b644cf9b76d4c00716099d58c565d7a63a67eedd2a0ded05b3dc044fe58bfb28dfcb4f4d9eca2b4b407c3b0e9b3211f4dab7);
     (0x10d04e32e9c05e9a260e8d28b0d00c231ef6c4562041613d10ab8a615505cfeb63e309e2f01bc92ca27cdace4fc17022fb674a2ceb16ab0f84126922635faeadac1,
      0x1dda036ddf419deb93ec706250f4dc5bb568f084f35d93582a354e175bec9e3c2b75784143462f562c8518f57a0b142b93f1357992b9947cf60bfa62a51829e12da);
     (0x00ad1258e29624ddbb9f7e93faa4c5526be402eeb4b66413de4a8c8ce89825c275ff70c8e40a7095eccec3a9529af632c5bcb3f44bd5369478117fa6cba3356b7ac,
      0x0a975193655413a6118020748fc6153f24cefc90062d1780ce5233f33a27d220d53b01bbc186ba3792693ad8aef385b5bdce201969d37b63905ad68ea8aa3442fb3);
     (0x1ecf4d340afc173da3bee42625b4fbefdfe9754e3839545dd65b2c0ca2a3c711211fe074bbb08a8397716af4ebb99e6dac9fb44a33d0523f2e07ddd9afc0d4d1ae9,
      0x0858b3308aedf12ce0b0dd9edc13c4694e1f36597a4e01026111f58b89035446358f009d81611d063e496ff9a824aa32cad5073f2d77209e4d51043445c68e9f324);
     (0x1ea081c42f5f48bd961c8c5eb3ba236b7cb569bca755a075c07f6f4c929712c91e347b79489165fa66ff63c441b133ba14d405b903dc53a14304607445b3dac92bc,
      0x11a2589a3164a8a87874256f9235a6a05fd101cbfc791f274b5b08e7dd41b9ec1e7b08c2dea290cab6166f5060e56e1ab9f4aa7d262753b6dc90117ffc3ff6dcdac);
     (0x1c23c44b87b789155802983c68ceb612141079cb7029204a8275d0f648380c64415e10b0791bd6582dc53268f1c5e9e78df5428b5f6591a70262e924e753c779a31,
      0x071ed8b98ea659be4778cc97e94bc707e777da8b1ff30cebc639891fe38b2cbc89bbd092fae50823213d93603fc010104321c4be353e4bb2a480535f84f7241ca39);
     (0x0ed7a20cda51db8ca235871605e75519df35fb8d11e53f78779442e9fe39a839995a0753e1486d1f922d3da8c9255173f8dad746924ca5f1356b29c44f500f54631,
      0x0bef735df601dcb7485e08cc1e161bb21cc51ea8b8dcd1b7f1fa3ab31f57d2444d1240d90493974b66235090b3c3b0af213ad3448d763a28e6492dda199a5b79903);
     (0x1d45450df9416bbdf11631841035ffee156357655bfa54f254489f828c22235c5e9b2cd40a7a0015d7bbc56be51ba03e38d3a23523a205b3323304c92c7b706c9a2,
      0x12315922d4321615e4e4893a738965c0202356825a8a37104dcaed1063aee80d777771afd011a55a7464cb5fa0d42af5e22c6f346ca2ccea0574f83f740039c232f);
     (0x0cd77e07e64ef1e9aef925676c78c761e813bf2054e312e2258078242a0dd6b4b628475960deacb9a3665ae23c52a27a88db94ec2020fea7166e35f4621fa67a911,
      0x0d94664f33db794be048ff003d656c03151381cfc4718458a90c28d0b0383291846ec41870ddbf9a699ee0aa6d9ff99442d6983289831d6dd9d60d0e634740e2aa7);
     (0x18fa19ca35ffa2c6241dd375867b201100e115c6c870422fdd7776abac84d0da7078b4c2565d6acf853ab9f3358ff4ecbc4f50cafc5303ec6853338fa4b9bb304fa,
      0x0ef422eb836828ec800e392f52e8c9829baab7d81803411fab42f8c9ce2b8696eefb05e54ca45b47b9458784ee88c9b5b0adac0f9edaca4f9e7a169218dc4b585e7);
     (0x180f4f7e2a4c6a925c0048dbbae256e4e346c78b34e904f0806d03897aa84e547bb1e0516a37dede3c2fed0c471577f8df52b40f1a3ff6589b4613e3ea49d9a8796,
      0x1fff9df1f041fe6604852103f3e91d986b39f8277b83dd9f47532b01b403b969c8b1c0de5c77d5d01b4037a6c72fb91815781e87c07cb8530ebc069743121b58f72);
     (0x0086d8b260176d4486bccb115afcebb4a56581ea9fe397aaa949951bf103b2a8f66b33ce119ed411cc76bf60ef7391ddf6eb025abad6dd9457a91c510289d212ceb,
      0x1651b52678479a85d0ea78e3764a3d7b77f1a3a584d1c8ada1d661da634ca10ca8b08c84d4bed79345f6f98a294d41007a81a7bd889f1552f085f0d578b5b6cb643);
     (0x19b6dc1f3ad1ed42f6138c9329e7ce3e7aae8e1d1cdcb9fe1c4d1d37260bd3ff0ec146c7ab193109d85f883a1a9c19b6657f2f8923dd38c2778c8c655c43d87d7b7,
      0x00eb7f5ef9a90eedce005cba3a68d529a9c45e49b83e53cba1a247d14a3fb1ea04ece23828f5a8d5d74cf0c7cd95430f7259ba33e48fb3bcf5b73471937002b43d1);
     (0x1586282ae2f73e0f54e5e6b59479522e3c50d176a2951457b99467530ee16e6dede6e912efed12d9471758da05e903880ad9ff62723d53e366bc6380e35e129d45c,
      0x1361782dce66ecf87d8d94f18cc425d3f3dbd493231def5a090978545e30adf3f3bb42ee208ed68087e01c16d7d65691c7cec9b201731d00be993aaec548209a695);
     (0x0b6c8e2350dd1222891d5af90cfdb1048f5f1cfa9a9742395c3e95c2e23961b9370d9b8a09c598b38b908a2a3ece29ee30d401a0660fdf9554ed44111bbc00c4e55,
      0x0fc2ebb2b96a5c5e53e89742cf5d92a361c719e70fbdcd82e06cb0c993d6973337bc52f9bf5373539f15786b328563fc695f283007fd892d7187c5e33fdeec667ae);
     (0x18f47b0d360daed72b65800ad00acdbc6d7329d4e56140d288b58219e3e9890011f8cf74c02a9b9ef56e395fe55f74a701e7b4ceb822f9e6a15c73faed61e62aaf8,
      0x039fec5746b4441439568e92bfa15197f253ddb86ce49b4a22f5a82b4553c74f1485beecfc16d7e56502326adab6202ab41f3d935e86918010f99f213ef99a4b468);
     (0x0aaa6ca668f9f03b06dbdc0c77039f9a01d6b046d8f51b7f07855e334fb2e8c667096c059776f5fff7114bd6d520ec5d3296ff8d2fa668d1f4666690f39b9b8cd7f,
      0x165b8180ee06f97bbb540e43302789525b604e131e58d85299c80d482bf87715295ab3015011e2b8b5cba47f4a3afebc1704bf8657468daef2d2b572803f8e98da3);
     (0x18fe068d50f692722f529c571d337913ff2215392c432a7913be6e6edfad6b047142d77d8444349b0007f004253ee135b74bd25dd9785d338edff2c17f1d1305308,
      0x10ea2502d4512d6bbdd24a6e831563309370f34190beaa4f1fce29dc8803ab676404ea4aef7906edb53d83e57492375d4b4a95ca0e9e25cfc13780792253358b2f4);
     (0x10d410126227185a577ae5b2e37be01129c541ee8edfe777459623122cd0ec1083aa146ae135fb1fcf40360291b692136876e1b7916bab131aedd1c5b96f6d762d3,
      0x16f2af39129a7a3fc329f8811f369c59194791468e73e1c86d9e0a63a990483f7b0976db72869be2e5e0339b66a0fb4edaed3ebf61414d37031540fbbf21c8bd66a);
     (0x0e9f4b563cb2690a184cd6a7b2d4d271aa4fcc3efb217dc17cdbbfcea9f793b3d304710a0a53dfc0a7f7a254935dab1169512dd3899c91419dd2264e058859b5f0b,
      0x0d0403cf972f96197080fd787d6b6612fc0085920943db08dcfc12b24ea20ccbdcebc847b3d347092cf19149dff8f0105e5dca0d72861f0e4d062eee99f4be4ac48);
     (0x104829694a674e60e9f3ba6f506ee3d2a6fe9a03b85597621e697a66bf118b9053987f1b6b13f6a32a4faea240621c6b551ef81c1eb4f059ab607294babe96c6f0f,
      0x1f7f628bc87349c4a7663075df849897842936923781e8374d726f6d1d845a54120432e538d1b05c6a248666d390a95402c991f472cd39abb63a7efb41a938125ed);
     (0x0ecf3356d95e5bc98e605d255b73f0cbbf0c7c52958f874f53278548db6e52ee66b88fd6a66a0223af5dfafb4f17dd8a05cf43291f0fa1b938c939bbbf54a782f00,
      0x1d8a4dc36e27c4ea6caca907ff6611f83af657729c2f1b17ae2bf73b2a0787bf9fbefe4c5169737dd1758ee90859e9418e2b22fcee508e167de4c57f4a3408f64a9);
     (0x04159c9347121861f76aa1e4aacf9ec80a73da17e13b871f441ddb292c71a65a69a9ece73cb900605893485808b3722a588b5727083b380207c673bdbdac0a7c344,
      0x140fa6fa097dd863f3948bc61e39037bc43d74e30befb86aa31635df91f2d081905b1ffb2fc151d62cbaa3e32ddcd30fc3d6d7e2fb47e862d408eff451c19ec7c6f);
     (0x123f14d22d51ed640d0badc9ae3056d1655c0dce93ff4d528892d5d29b02efaa592758f1a09133a451b171c574de2408980c59444cb37c010f13e8f513bc83f8f43,
      0x1886ee425f207fc00574ab3a8820acb15a6422640902644cf898b8207a53dc7cc73aec9f7dd66c11455947b57340c1c5f0a5441dad0a06e4f96162e718666433c20);
     (0x0e300fa26f4ba0652ed020ef284848237ada628327652790df3b0d3c659e34628467ea00aed6d481c198c2ad697d7f2844c1f61b76a31e47976e57344c43067dd58,
      0x12cde8a38dee4f18085fd4e27b5edea825b9876a2a300c346a39d76f3320d66552524909b7aa5829d08e576385d1b766109e70c36a686dcdb2b5d92c799daa890a6);
     (0x160cf717cd34d787609618349554f250fa2d147922f46680311874d046e800f13ab74dc3c070e4d14ec07e38fb3156d8264cc798473fa5a072a628ec1315df4098e,
      0x158a9738fc4c31759ad8f35c1db7132140582f8d0ff205945ef853d94c5ab128745dc6263723c346e56e5dfffd84a9a6f7c74748be438489385028c8d6f3d9ecf6c);
     (0x10c363f29cda56145add38f1a82548f75014693988a01281930541cce28bfeda2a71bbc299f5e2a2f3ef02daa79969d5c2e1769d5ea083930da4c829b94dd2a2d97,
      0x00169fbcee269b9cd6e0f9fb33c652bead45bf2824c95b1468d8c25569ee38760ce6d2a9934742164f94260e04c766d6ea67e67cc8210fd6ec30224aac1c68933f3);
     (0x00d8b12539805ecec425d6210bf425e25ed7de00c0fb247935bac11956374b4b2a6be7f791db4d17fd424743b30e69aa7c1a18ac6d361b36cc0ef6083683628423b,
      0x0c3cc300b03c46c03dcda999313276dcc87ae4221c8c0b4f3e121fbc9e5b272d86ed9b1f5477fc1e13769d6a7091f71b4f5e2795c1f5692f7732181152811d87ac4);
     (0x0e8ed4cc5793ae0973d08e461ce11a7a40c4cd2a29f296ec848c6492908261f43c07a8ccfa9fd297f520d1748b6658f7ce888243cac99c16676e109b4a2d1fbca6f,
      0x17b1eb2f6c6194eabb0d8f457114081bd4852efdce708fbaad9a2e7e07ff2621d308297617de536c9c42d78f10fea1955f69e46da275fbf9039eb286f063c544cb8);
     (0x1d32822da02970bb2533a4ac4fa61bce91f725413c776f8f49cf81a0804b3c6c3d882ebfd619f89c6694c23a819bef421f978ec1f467a398d9788ecee51b3f99cb4,
      0x030f3e90588d9a63543faa70050885ff0102b70f06d5d92c79d1c9fbaa1dbd3cbfb0b1d11fbe12f077642de394098f8dc43d891c1a464f2b4eb942f718c06365f3e);
     (0x01d6278934b1b6f8ebad60bcff1dbeb6fc3577ffd2529b003c8cf267bcf73f5f2e8cb8692b661d7a76100664d07b0fedcdf84a68e522691130e9663b7ca2ae95387,
      0x11e5bed860ebfa5c4639cd96ba342d485361f4c2bcf00be18f8b00ebdab61f792d07f74506f1cbcb9ba2e788d0f882f478fe8abe7cb62c0dc2d3821ce08bafbbab6);
     (0x16c58a861f66caed3099d0676afe0d6003de076ffe846694014bba6b126d80066b119b10eadd316cd82e04eeb0c24c8c4683b5a5f98ffdf8a1dc3457fd6457bfdd3,
      0x1896ab8a25922b54a1c4a0637644683bed4d4340608b8b3577c401988f837694d3a13e0e06d9389335861926b5d1318d1e1ccaa1d75c89ff8509d7fe1969c93e294);
     (0x1a9a01ceecb53f39b9a9f037676586cbf464512a02e341376c5ed30c81a46a9c208f3588c20b35839d89430ff1e469b4620fcc3e93782e71f61bfa74dba215055b2,
      0x054839a5dc96745faec926526899403e49a65c0ca2091d80b17502880bb46df293ec3e09e918eb8c2bd090a71c38345cac2f5bc83bbc7eb9a593da692ad678cda4a);
     (0x03fbfc911ce34314f69ab0b965c4e39fe91d57e836ba350712e8bd6467adcae1c0f6b80e9c297e3ecd404a931eba2ba67b392cd59a7df3666eba6698ab8ec5184d9,
      0x07346651d7667bee2b5f607b3f9cb249d0f7b3353a2ea4c2bf114e5a673d91601d60aa783a21d47337924d0e025051143b5271272f5f35105e9ee3ea7357fd0e27d);
     (0x0ffbc1b7f88b975a847785871d99a5f461abe5fda6095cd324166700c0b1c4e693f82b8a9a49b6d1a973023fc78bc591d50704545a72d5b85b9acd07432d70fd5da,
      0x0e02a48f96173ad643c512a5284f7fedbc5f392e07df99805615cd1b7ff1c79cc59dbaf203f1d81d6cb034bb2c610809bbe91855bad10382e206fa879f7078118b2);
     (0x0dc8be5ddec84ab43bc33a46697c125e71bcdca093f1f9a8887ec210c9045424213a6ce48154136a3d73e97be8e99afe4be345a542ef737d0a7f90a762e04b4c458,
      0x11ff457a85cca1b24f1bf973b81311c3d6218670df6977aa01f13d66df5dd46c70ad0f67f175f3f933e5f24a2d377810303f5ae35a1aaaf10f47b99888e518b388f);
     (0x140142648353c08c97d99f54ee8b3bf02c59e98a8ed431875cd83290369ed28eb5cd419af273f28ca9f9d7f69d4f246455cd9f1e72ae25ebbf382b008abfaf0d52f,
      0x1cebb824ff90a71c12444eb64f46f05787e6b071b84ab878d28f42da7f1e2cabb8603802e2d1b1d51ed39ae09d70310e99b2de061f71db5ea4fd61b376f74542c53);
     (0x0b8699d18b95a060a9063062349b3cd1e12d612797ed0cdf102a64ea053e269d2a382d82a676f6ed12767618228ea59c8a5efcefd8b7daf226ab7620e0e874887c7,
      0x16d52cf61d149fa192966a757090236e1dd59924e1654e39b82810443de8c5aec345f8dff00a4c9b43f76ddc469535c87ff01658baf243f1d95c687f010e9668427);
     (0x0b657fdb0d3b7831345f41e5a30f2cac020bdb1d801056c31252da26130f7c454d9a8331c90df3c6b5e7cb4768096ef9e2c08f3ff6519ee5586528cdd3c62f43034,
      0x17d37af2ea4951ded496d2f3cef17c3ebd9629c5f9780565f62d95f98d2e62087c06b61355d16023c21a34ffa0323bf9302f592870902654c3173a86a7ad83b0cb7);
     (0x1f1f35611884f714ba48e41404577cbaae25d7c7ca49e34cccf0de79fafab22a0bd5423d98beff1e073d122fef4130341ef79a258d7035cce3c02b3f8830b21365f,
      0x0eaaeef0afa57e2262c1306afa44303f2b2f954bd1afafb0eb19f80d3e6d3f146fb4ef022e3b5c61dda19f9f7bf4b651f9738cf7bfd4b31b7f0c6ca53db6f5627c8);
     (0x10b9fb6eb79bca6f06b87257d8f119733139ec610234d8097a7ff405267d44b5b15791c6273be94a081b536342a8ac9a3fb26d4f9d633c0bb6285f41e86ee2175ea,
      0x1e31505ed66dd41ce78c0f41ef7b2523cde4aa4ae0e1302983ea1ec294655ad1519264e8ebb95ac67aa4d555afca91615a560635aa8da597ecab68855ecd0aaf069);
     (0x05a4d629c3a911c948bc86fd1d5ff883194a436c4f37cdda799205bed1342a38c2560a8d52769a02acd2c3fde6fe1ba0a5a46678e3b8d3711d16fa722ad3b16cf3c,
      0x03dc470d5c8ad13dd24335bc84646d7ae2b19534eec41f7318e6b87c98275c3e06e41bf20997f3de9b9c8e9f990714269ce14abcec7a55b38f62a985beac1ec2ef6);
     (0x0eb21543d8b2200ec032529d86ec2870ef4fe354c5f00dfa0b836072b3ae1e966732f704d2ad7b01fd44131d704e13dd75aa0717c83b122d9a03443fd5e7faac72c,
      0x07b631e74bbf0a8dd5e559baf29769f9f8d9e1efec1a1fc342fd640e331fd317052c5b0a0732dcff0477ec3ad98257da9b0320e8095c5328936ab5a6dc76020030b);
     (0x04ff23a2183532c78240a8947fbc23400288853e3d7a5a40e4d6a7bafc627ec53233482fa2e955be10e6a81196ecbd6b369e967893904b3bcadd3cc702c643eedaf,
      0x06b202129963b8567b01e9364a12976dcb7fcaad6747efd1cafcc0755c6645f835c3224fc5c7eeaf5f3fff91da8a79bc20dd2f030059b9a21fb403995115b5ce472);
     (0x0e5ab412fbcb42d84814360b7e3649f2db845c0e50e7c53aa697b75a98eb10c10e1b58dcc02d064901b0ce1276423ee1a4275dd7148660846842a802af8ff60cead,
      0x04fb4797a61ac2a127ca8319614fca0a4e169fb7ac8405c0a1085305788cfa39964c334c6a0dccc3d8437725d6e89244618f27208a5dd08af86e535608e8fbb1d0f);
     (0x02fcafb0eee78aa8e4c4d4fed03f1ed9c90898322dba584ef89f5175b4b604c8289b857186c4d781925d1dd2312999ecd6cb565bd33d25e52f71135017fc1a42b3a,
      0x0facee6684ec3b83a3f4e114c0cadfe1a53039591d73e64743cf773387aebfb2348aa7b0d10ed46785dc2611a08da3a47d251f0f93c4fb1bb581d7709f518cb5cf4);
     (0x194eb9dd23d1cb418333c8ddb6e1af65b0476278ae84944c5e7a8805af838667cb265d5f44e55c3fe6c0433fcafb6d48fe6aa14ec2cd61a3b24fa62f17421f5bbed,
      0x0ef4139d9c21714415f4f9cb8d641d3e3a7fba81a84ebbc069c734aaee99973d42c59b2058cfef30523227df7f98ac0497853e6aa2e1797622b4acdedadcda3bb19);
     (0x075b23cf59e4c3ccd8e45cb3f9c4bfb30b073c179a5487518607735bd1e7b6dcb9429d655134fe6ac2b47d477f670b638b68cf8b4fb6e501e507d0aa46031e7eed0,
      0x1216efc27d794916bd01c5ffa91b9dc29574e71768aa0ac01273fc31e21b5a05b306ea32a40a3cfdd68a33c3180faa669bb2b8aed7c11bce784ba49ab6d7e501d01);
     (0x18178f24d9323f72a209b917b3f7c17e889c67bb2bab8e21113d081e71e486a41b00bf0ef2967bfaffab498d8b82cc39c4ca969a24955104454b4f460b2ead4427a,
      0x1247dce752f46dffa50796ac4322bca04a2df3e0e99991796e1376621f1eb44fb393751912c0528afc791645d606b1da6396e0de70908e2589204d2ae1c1c6e5d80);
     (0x19847d609200c9eab098bf44089d757e196f91fd49a1d7fec66005d5e9f7441aaacad5963d38b9365ded06d9e6273c1f3d7ffb7d5eff5d3308fb215a40997aadb94,
      0x12157b3aa70140c4f00f854b99dfbd2d826efce5402ed0403701aa5a619d07b42fc8d61838a50bdc8f058c251957f77b6b145f86c986be3f319f4ba0a80813b65e9);
     (0x06316b70b8702b276acf3175046888ea14c1751e7975f5f48ec790e9bfe01ac5c28e1a1aa9e8c19b9a1ad6167733ea85d6302d1d1b1b474b7bd80ff65e1776daa3d,
      0x1894a8b177fa31ba2555a2ce903f90f88e119c89f99261509d65a639e2850ac7251d9ba65d40767205115924e837c4f1f3825687b5ce9d6902c07a42b7d739b2c2a);
     (0x086b184e62de82b0520d141c2812f6b3549c827632aadec1e250974194425293bad9517febfe3e5c3fc01856603834439e9a4f83af6b1f2babee39e0254564a1c4e,
      0x0093f56a09acec8618d0011961e5b0b789086f3da8c17e37bfe46a77eba6faf9605b804b00b240d5f560321a3234841a1bb96c8caef667cfafd6becdc65cde1cf62);
     (0x138a6e3702429b1e43b4861b5bd02521fdd1ca1a03e79ef9ce9b822bedd5ee3372a27875c9285e022a8d1b150bf1e3aac7611e197ef71415929949b9163a55d4e5d,
      0x17f645c2731782af28ffcddc9553fdae94b75ba7b7b1660bc8c8c50ab1d816acbdf90e9b73dbb8312a1a79f472bf66cfa5e00081c313fa3d88c7ad06268e2e283be);
     (0x1a3ae3b8c414553a50e58941f9bb8568c800d92f87930f6484d5b54aba92f55c12954c6d9adc067be6f7f65384946962e401474f8404c0e24c732560f67ee335214,
      0x1bd9b2d037088c1c25212f46a3d9f576ee94d7a6b8406c0124067e3e2e1d9e284f1a986495f070427ea5f58b983300da4715c2ce0234029f8aef0315d377b2f69a4);
     (0x116f37c3b50b96b2d5b1a69785414aebd028ceb5af7d510653933cd63079ca8e9725a19d080766c0fd8f35f75c76433a73c0d462a33e7eb0dc0df2cf64da964a29f,
      0x0a5e79cce7afbe735be211f507ead2b5eb06f7bcddd5e16fc49a4844a2511676aec721eb3dbc0b456d034ee6ca6be8ea9fa8a0d9d0946978c0aa08cbe9946368228);
     (0x16ab152e756df966b1ec8520ef43a04a56d653a6b0064b3d3de3437cf329ca24d35fe019b5be043cee1dfa46c09a1f2f703c235a162a40eb973b2059591d734e3fe,
      0x1802774b8dee7bf6ae3c42dfbda8000a1b30c1b2248aff2493a069957fba0c62b8cf532f92b585f8da796689a8216b9f9712ccf6a3d062fff44deeade7fe2a03091);
     (0x0bfa651feda7061303a6dc8fac79fbf1bceb7291d353ae848ef61bb24bcb8651b79bd39ccb4d1baea4a9e63238f7a2bb19df9f6ec631342d3189eb82d516ae44147,
      0x196e45ab902312500acd0dd205d468b386c924762993869371966fe31c4a223c6e8dc716251f8d642709ba493c9a2b88f2bde055b741b6cf29e6150a188568762dc);
     (0x179755c8d7640158374e22352b2903f2837e11f5800466e9eafb7ec2da1ea470edd0233037191bb57369bbb4bce767a355f4f43ab8bb0d2617fd4f9ba86ba6fd512,
      0x1f070c5735133bfb753544ba67de6204281350fe785dc804b8a8122248d5e4e675b18e0f0bf2b9dda82ae8d45259c6b49e41e41c315e50ca7c717bc10f7e060f58b);
     (0x11f96ace41eaee0d8258450f128297f0abfcef35760c76da25d4ae48b343f07fd2439d2ce85f96c35e005fd9a6cecbfe768c40d9c9bcaaff37412e2894ef4d54280,
      0x11a63f0a7f2d140713006b4b8bb315b7446968a38d16f2d134786843610e353ff8dca6bebce8a0bcfb8f15d58dbad5108152bfcf4b239d1f2042d8bb5e02e61ff60);
     (0x1e29f87973c879c6df37f61538e60eae574aa1f759313312fed856ae74d036b014681b29d60f19373f34f98b3be3e96338b7b34cef621d5bdbe4a3f6fecfd3742ab,
      0x1b141d6db8b96aba02d7481690ac76a7bfc9799272fd68b979a1a0189d0f28e33929be1c06fbd953c1dec46f5fa64603e3183b7680a47a678341f467501bb134653);
     (0x0d4e46ecf41aedb7d01e4a225bbb52de844c624bbc8100c5d694bfe332bda837c1dbf131e929b7021fcf18c5ac8be8bb3fc1da2a1b958d5be51a52534ccbc15e0f9,
      0x03abf43de21141ce623c9b38adb222b904035b9fd4e37fe92b7a8f129d9aa06f0dfdbdbb8a7d03aaaeeed8818a3572519c65b49a1966c9807084bf78934bedb7881);
     (0x09a5434cae883e17be85d2afce1d2a745c457fea181ef90fa2b45e958971fc4a79618208b20f3566caa071dd16cd43a2c96fcb0d3d31fbe78d97e8d9103f296e29c,
      0x1e0f191c4094c63de460cbb64a7daefeba6b5884316377f92071c53011aa49c90b63ceb4a257fe5d90141de3127a75919a22046b97b229312d802d349a842df6fc5);
     (0x11bd68f0411df7198db1cf1db0313d81db3243c04df24921d029d21d536281431bb274561c4128e29579225feb2eec87406d4c4766219107034b621a34046765a01,
      0x0623fa6411857093baa47c55f58a8a2785f89ba1edb3d1a3f1fa5d6674fba776b884785c3609ee7fb8812b5ab47ee102ec61e0f0e5c3ee2a37b28e9e5067253de0f);
     (0x017b9321915f47c09fb6a956fedb6cc0e91447240c70a4dbd01cbae5f3a897203cb9c12a2442cdadb7393dd6b93ab3900b4df74fdfefa49371364b1e5a8e96e4e22,
      0x07ab1ca4938d690765009ad2fe9f21943f8ebb56c9122bba79452572b5463372f34433622a629639876136a1f0489402936ef4234337b002901582528b670efcbe7);
     (0x1a09cab3a742a4a406af2616d4c5d24f52de7c071819823d474ff7e071f7970c39d1fddb450667af679eb8ab0a4f8dcc7567261778d1f8cbdf9a37388b1ed02211c,
      0x0c3cee92f107da36136026cfa6c608d474277bff67627e3c300270bcc646ba6311068f5e9ffc6b367b719f87d35a12636516316cb502788258ff42d4778d62508b2);
     (0x07609f87713c1019ec027489e0b0ef663ea0fc79007cb1feb690e75c548545aa30c78b01d07b666a4660dbcf21fb6d8490777d02f344b99a23a08f113998a25c3ea,
      0x062c2ff8e6f4b50e5c3820249a2024983e77d033313d4947d3c839ff04bd031dce0d0c743b1ad6a7b1f1ff0b73739a18484f4b4d5fffbb4122634d2ef8dd152197c);
     (0x004ac708ea8d42b8737399928ea625146e450db03fe559be2140bb3bc972a963c53b26164168362c41bd3e0b0475b836fc66524900298069ad2e665d1297f035a77,
      0x0ec2441222dd1db34bdc84f5b306ec6bb0df52b569bd88c4530954831748532c7c6cc3d2c4ddfba726012fb79ddab8b96b4a72996140fd17581f36f661c11680970);
     (0x1987e44ea713eec494bce44d920bae1d8014d1e02ebe4ea09072236afa6ec4dab744e4fc3d676a34afaeb133026da7dd2c212e6ef151a0c3fd8d2db8ca38fbc0e87,
      0x043756560f2c4949e4d99a4bf1050ca62b5fca0f029c99a9caee6f38f1528fd0daa4198c7a938b6bd0dcb1b233d94905899007c70d6f3c0d64d130d3600cee9fc1f);
     (0x068d372d5cbd14c0857f8be2e6f4e59a0705c7eb4a99a8cea11853d0eff3e5877646eedb5726fa683241987987efd8a589a076e55948152ad4539ac23cf377e64bb,
      0x0a5d6b42ccab7549f4e5c59ca3fbef9ff3adb0b84b7049f920523d0d89b2afe22d0638bcc51f0685a464cd17d756fc03056e62831ef958f874ff0a2df0b7810ea53);
     (0x12cc8a8da60308c385e2f57d835a6b229adde699fadf49fe122bb14b72bd3a3beade5ff302cdbe139036b201fbc6d4e92f01bb8f19bc160fbf3ee204076172697b9,
      0x16fe5a04c2bd362935d4cbd2d25adf67d22b7bc8f89adc31d30aec21e39f4453e7dbd1826c028e03508ff5a11690394bf46feb1ad7da210c39e11e480d1e35d5a7b);
     (0x1d23b88b39768c06700b76e346f01ad79466ef577cff423b04d5838e57f0239a23cba2da0c0db8e4c05a215bf5566e63d27efe74740bcf0174f41c08818e7b5cad7,
      0x1e47caf9dd68f573a09fe2921423546135b239de7c86782c85bee954f80f48bcc29406012c928875e93c859772f56aa861a40f08d8ba6a5b947ae0b45c2ba264e27);
     (0x111f561096ab2a1f12b68feb13a9915d29f4019a00fb3aef54c4306620793cffe719761d6276ee23a94b3c6230c97c74fa73429bf8252fb7bd25063b9065ebdfb34,
      0x1f171a86ad214cfe2ace3ed7690871c655d0f785ecb066ddb741f2beefd94286a161f74b58f1d12bfec661825eaade37c1ccee3e024d0ade27be3c9752e8f10b687);
     (0x158ab3894003cce67ed31c1e5ab54dc2f39f0c61829e21ce166d98dec5f80fd08a292cb74d201b16ef92ef80d9fdff8d32026581ca590589accf5c6e52c72a2f719,
      0x152fe5a8aa95b31a938c8996d19e4ad7f5f954c2e3e90e2e91895a634f0aca61797729113848bd3d864750166ad9742719759f343f1fa8b77fe04e72d87f21a8821);
     (0x14176958bfb07547912b8cdbbff2cb0cca86642d87f370c0d8feb7445549ed6584c00948c31f88c432a264d4b07812f6280c1e6991a042fe9b0ce87d63a9f1532f8,
      0x1e413a56fdb08e00acde991ae8178e6ff1ced484fcc74c04fe6489b58266a0c9cb497e1373fb13beb06de4d91531dff90ae5e5ec3d3ad4ce8ede57ef97b104fe487);
     (0x0e65ea076f64200dc68b224c4d17a665a42262be70aa0e90971b2ef89e3e8ee328950436535e01b5e17dfdd1112fdaced83c4d5dc1d0a814bd9c811caca643e25ed,
      0x16046fa5961b6c90181e212e59187e5e52e0cf35adb756d512851a6737e24156348ac0087a65b94d9c638cea13974b9420152d1b33fe73ae278ba40e22ae3b36486);
     (0x14492df29a422549634174ddabeb33af111818db2de66372c19261684af1e9d983056713010fd6ecd53e4a88bc1c40282aed8d2081bf3efe03aa35912bde34118dd,
      0x1326dc893422c1da1aa8eac707e076d3f58e05146fc98d34950a189393a9de8519659fc2c534c22ed501655bd1039c7b36fb01120d6b06b76dbecc8c547167452e2);
     (0x1a6b6360677c316dee2680519c565b3ac01d184c4433bc2a825078295611c371a865f5e921f7d03418816f1fcec81276d278691b567645da2278816bd1656126db7,
      0x0d9a706417d69c1e4e21bc435be6570cbbbae3efa35c79219105d8283d9b0812846126c7f17984aa120b67772d1e21dd85a1c812c791b8761858e12a6c3d49c0073);
     (0x18b1ae4b9a87d078794706669c203808aa2ddcc5fb1dfe3454252bead1002c261a34f1aec3f1d9d24cd1707961c01df29f94059f7f6bb5b43901bd68aadc8c9d5d7,
      0x1b2f3686799dfe3a50ca649c206d551597ce1900f2bce708c1a21213b249a2aee0d8cfeb46355a4db2bc6c2dde2711772f90d4bbe816914c5a2ff9417432290a518);
     (0x060bd26f67145109c9108d9fbea1948493593aff3814b97ac379ee7fa298e241e68d644c0bcc4a07da7b7ed9faeedea5b113f969dafe39e0c445c7438b1c539c5ec,
      0x130e3a9f823f20a0892234f7027fb57a30bbef4929149ca8ff50cf53be4d3447d17f50e73dd2cbc495cd79f18b6479e40445bd96504e67a153aa51b5d44e8a19748);
     (0x13ec44210244d423dc6bb0501746124295c7d8def45ac1511d1a10f0b3c3981813d347d451b864d6a29ff4ddbc028c8922570b9e3f92ab634f940c8f3f3cb361ab1,
      0x126740877ada6afe6598fe9c4aba26a4a8dde45abb4777d6181b37505ef874e833bd949f0508b1a8a9fa397f89ea4d7824b292e633aac3d86e386fd070b457278a3);
     (0x06423c7f63b59545e5251bf99c3078fc607dcf16606144903c02fe8aeae833993103e3314d8e3d7b66d9759258d26655290bd73e1bc24b42d09bbb7a50efda2cec3,
      0x156c985d2edb667cff27a1645738e968af769db09a4ec6493aa2287839fba5cb67700314965c83447e8f761f998c602a013e0f38e2528d41f5db0220d8de8cc0def);
     (0x0f7095f61b7edfde00eeab8188c259c3559e23d511b0c8918673d417f9ab2da8c16b132c1f6309a51451fdcd7c6a7187627f5f82157e314dbd40f432f7228fc587f,
      0x0d44624968a666ff022694033c995558b0a859199212eb8f0a42d3d723e4fb3c77075f83ca8cdb778d39eea214cf3cd07607c4c89f2ba577a94d320809e06878150);
     (0x0f2bd5483cb4ea8d01ebe4a54b45cedfa511f3942f24775a07a5d168b71e1ad6ff2690c2685870117d14f6476f3b9d824cb4406a02a3b52cca20824fb7f75c357b0,
      0x19bd81188ba2a4f6316fa3a9b3ea0a868bfebe64ad0dd966d0ed0952c96e9f4bbcf37d036c3678efe8dbbfa991d89273d89b96657bf815b17e9ecdc6b9f297d0a91);
     (0x023816456cc3576baef45fa15b7650bad35d0980ba2bacb92fe7848eb6275a563278a43a197b6965cd3032ffb54688b5a78d86907dce49ebd589fbda55d6e5836ce,
      0x16b2d36fe928ac3c5633688972110d0f10780670e6b7f47fb3abbd31612e9ba45622ee0db487595fe26c1da9051d63b2cd7f94016b13bae3d5d76fb1657ce78e431);
     (0x10498ff7a2aee1ba284877087400fca5c57c136a062c562c171d36be70c6f6127f8951c6ab7db4975feda98a025296dc6b1708c3bb131ab03e4f1ff0536d979e6bb,
      0x19f3300cfbfded2c24d95aeaf2975ad27c45547756c20cfac1ddf5e6ab0f3304e6986b5657abd535348724f6ed9fd4fd89be353d92bbcb7bdb70074bde4b247ec6a);
     (0x0dd56dcc80771ee3e6b53db023bb9df6653b023c5afa42414de062066493148d5779cbeb9a6f83b9475148720e3d06e348914dc77c443bcad83de01dca7010e876c,
      0x17dd216016c81236463687d5bcb0b30ad565ac51f82dc304469a492b632cebbb783f2d52a76eb698e6c2f95e87f7259d2053a5f5fa62182804038644e0f42e50ac5);
     (0x0a544f1ed43e6fb27244620a3057f40072c04f5fbb1646ec602daef579b67759689d3e076537b714e21fee911e9b50594b86923f439383e6e342c24057cadb11396,
      0x0174033611c53d5bfd953a65f7ba16380b5bb31d65c92806978ab3a4b92ee196861cf554ea8f78f37878628d1ef4ffba332c4271bfc6eac16911a81cd24ffad0b32);
     (0x04a1a9aa617fcd35d4bd15212b672eafeca2aeff6af4da965b5e66e8da37864dce2a30180f928883b9362db0ca185c448fde0b339aa40a83f27a2b027b86f051436,
      0x0e5346237b2e6a941d4747d3c19a93f20ae75ff3afc61ae8e9b888a80e925bfc89aae6d8d1c7877c74bbe93bf8658ddca2bfe298494e0d9b06fbda53f2821f268b5);
     (0x0bcc30fc6092a0613bf16b301e71aa1a6f46fc03bbbd6e63d07095082d77ccaa25306df4b68cd641deee119ae165f981f957e614545786850d06cb367b5963e966a,
      0x09ca954d085252180e005b0e0f700dd5c7716be7ec983bb754d3b42371205c43b8daed69e1f18cb5bff13aae0349508b5abb35e41f7ad4aaa3d71d93ddc0a650d70);
     (0x16f09b9c5d978a2e090a14432ddf2529bac908e5f13ebd89c946604d80cd0617499bf80ddc37e5f6d4449bd79963ed5c88925d2d5facd73c1a10b7cdca9dac5c525,
      0x17b78ac23168b55c3dca63c33c06b97bb268b2813a70e5b37727723d8e876c6c6a654f3dd7e7a1b9209189f3e969c80714da574520fbd84966325a79b2a54516229);
     (0x02c2b20a02c9beeb6e89ecbe9ee064ff3b4b30f09471373fae8580e2e182875fa8cc1c785a89011efc345de05ee0d3cf312d46e2dbf93d9006c1e4c36c28312f733,
      0x1181c97dca94ba18bd159aa2a28660087f96c15e7152821e1f62d1380e3432e47b8f5d107cf1deb4c24ed22ca598d63de8b28586b1b8722709330b331e6cbaeeafe);
     (0x1b76f8c94a11a9acac069947a68cbac9934d794e1b69989e967772c9c60cb3a3ae8a6d18f3ebd72ddceaa844c40ed5ced538c5bd74eb5a1d0a6a4885765eabd6a56,
      0x1ac9d968f01dc2a3fced6a8a520add493e80ff597eb2241837b41b8165925a5e64203ddbdc3b58da69d1177bf43780a8afe6e710ded5b6d84322ed267057b54eb89);
     (0x1a88fac1e6cff148056f087415ff17dce3855bfa8d462efbd8fb7ad55d8ac5818025033b0b6381e00800112e4b11fb664ea4ee3b76064688135277531fd949a74ef,
      0x0f90cea2dbbc854a3a070a9b0c5409bc63af9a20e44c7b40013498ab195a6b21a25380d1b3d7f8927bf60ee73a1c7ddf8d1b1a01c4b2c1f3c26379b1d60d008f77f);
     (0x1676da6398e6430cd8220213ff1eab538534c3f03fc7163767daa202ad496e96ff8f5c6fb10865867f4aacc51826806e044346b5ce18f5caf5441a718eccd26302c,
      0x1ab0fb9aa586d0952889227d0775dd330149fc4eea8c47e49ca164fd912f17dac480e6a28b8ce24af63d076b79f3361fbf6cd513e82a2229cef76b9704f263bdf73);
     (0x0c6c855407a764cf444f04dc203881641beadd9aa8234a4adf8d207dd048df8443d703b2938d75b1e237d16afc78ba14e2c952b78e3c7934a67da3433dde7440b8b,
      0x1da2fcb23854354546541dddad24db8e61f548a7fc5c49b7962865dbe0107ff7e6682dde033bfcbb954a0485fef18fda3da7c978db8ed4aa61bc4b290492a7565a5);
     (0x1f1f75a448a0f6c1055728c3eb99f2652f57c281604da6c314134e72cb3ceffd84f2549f0e2cd8a50cf3cfefb484467948987535b09a6f4e3f6ef28157fa8adc119,
      0x1dfd965b1fa19d30b6183aaa1b0baea6bff7fb0a1c07a569527f5db16d53d867e4d203de29251e50e26dd7d729c116bdb8316a55580c36cc9ab105fa0560d9336e9);
     (0x15528f60f7ad7fd7214a5e2e6e8463f641c069c20a24db7bc3835a07e8f26be521955ef690f531cb00f57ca67876fbbb3bc7c8791128a558dc2144042554413f1ef,
      0x0817b6035b250a0049bb7d67ebfa8bbc91cec1a54664c49e369710dc0faabdfa114efb3ccdedcd1b27be6dda9467038808113feb7f7e66bc12edb352340be7a67e0);
     (0x0889b4e21e2992fae1c762a2c25168afaa62909ea1fbee08bd400aba65358cdb3fb02b5dd5efc6eeebb8dc2442afdbc138005f648dd21be462193dea9952b088dd1,
      0x0157988f7dc906cbd7273f3fcf84232231d2f6a10d026bd5f6233f4beb47b5a77c71fee543c72dac4188e1382f134bdb6f710d53176b3482dd786733d0f9c99324d);
     (0x06abc259348e2e04b218ced9c21e8267a02bb82da80978e8a48e75e5aa9b0ed7cf0c887feb68c42820c156ec7230c07aa3ae6e4b53e7461d3fee12b7e895266e71c,
      0x19b6a84c6a24ad6d282e67a4cf5d3ce51d9f47fdd2266addf279b28c7aa40fc46d6e4bc6311aab3d36b32aca112340533da20876e666532dbeecc091e275d82919a);
     (0x01e4ffa1e275458c1690d2b1bc8813de2367a129aa3be3d7f6f95b759750c69cbd8ae54cf12e7da82cd03be317cdd66ab489cc018b919c6e780b236dbac2dba5899,
      0x091c08cea59637d2b8515baa515360a6d915d7a179c8faf29bcd31eb891b71eea9312de5fa78966fe251c015720ff5f0a26577209f507928cdde0e69eb62b3ec577);
     (0x1113c462b0d60ecb0516dc4460b6a1fa15e6179e29e09c151f847da8015d361153bac278e1a00a569b6c50f7dda4c50174f54f48e3daec2b4ae1b517ce708043960,
      0x0b00826e394d68c78ce3c4d34daf8230c211541b02cbbe6ba4d4d5128d5e4e46cfcc016140cba024cf899b30699e6a4b1acbb704e88842b77698aa8f2f9cbcae5c6);
     (0x19c804071fbffde8ce7c1e365497a5d62a38539bfe6b9db92c1ae014f333e84610e8238aec4d25f6c692213b7132e7fc0df7431fae7c8b0febc0a4dfbe5c5a8e544,
      0x1d656f475a16ac8c790ed80a13973e13b57ddef4b3b38412e4e64da672f685a544ec062670facd29b6842068d516c3fdd195618764fa02ce4bdff2e6078f9f1156c);
     (0x0cecfcb4e6e3070a517eea0fdf454c0039886525431858119c782dfeedd33546dac9fa80fcee7c6daf53f50bc4d316c4fd83edd15fd8ea4dac4a6e5d31efc0e2d8e,
      0x1b94feb22c274df6c7e79f2dffcd6b023f380b92bc1bbd3208e46ea5b5aba89d9e947961e4a159b61b20d5ae2315c4950c39fc72e56b655d5f2afa765e7086dab25);
     (0x0f69fc17df4eeaa00c33b2e8e2e54de0fb30c75140e15195aacd70c68f4d3bd66aff02a7e444edbcb8a934382c677bf514be024ef088333605da7a0b88447605c3e,
      0x07567f1295578d559f774f76349ce6fbdfbdee9b3cd1839074be3a9b4cc47ff4437c6e0950eb5083e1739c4aea32f42a792c281a659a612a0ec4866318bd0591917);
     (0x044096bf612f3a857ff08ea50aaf2fd3c18448eb9c62ddb5a4bbb8a37507e4014bada7f99a94b1735ac9b77f628c589282dcca294cf34f93e3b95390e52e9b4efa2,
      0x1a08f8e9cf8aa34f7a642f07ee4d24f37322b3579590fd4b84a48ac5cf74e8cf5ece78f8147f5198491e9eb14e035969eee0c741b2c6894bf7fd85404a723420a29);
     (0x11bb1e1ee7716e3396380aecbd17e4b26f7f75979ff738db61f31cf4e6f57c3baf02c1c007e9530d773a29d8c95676e1096b40b316454c1263f767ed8518589977f,
      0x15304a544cf34e41212bab02458134f23b206639e12108e4c675e8984447af9baabab4282cf917311e2a267bd69af657955557163b9d3d21fd25ba4892463620c84);
     (0x1eff4e92b6ab4af79ddeb0563706157cf9b8a6c43aaa96db76da0a1d971ec6cb28adc33ba6bc160c117edcb6def630b25c70301f514bc8ccb13ece2d8e7af6c1a00,
      0x164a0ac02a9487cba52f8b4446eb76376408e3cb5a715f0fe1e5e7970bcd950a8f0fbeedcef3c249aad9e1820e1a5662dd9edb893373eb36333d153039d56d6c161);
     (0x1ed647d5c0c2fcda3ee55a27af723e02126391900ff0c54049382e19518c8b8ba1ef6ad28debc9056b758cfc96737e7e10178cc6607367f5ac842ba411639c1e7b6,
      0x043460dba635409ff5f2a746d66410e37c3b4fa6800a663b6a988ed33109c0464afdc83f85ca0d8c21c531a9b2d85e898889eac6fe2661f83e151d5c81b48aa3898);
     (0x1e7bdb8a47965547689d5a73c4283c24f89939ab020d72cd27d1141de685a9213ae27a5a6847ffa8c424173c825ff25ddfd40f696da07a9911a4ecc67e7aad760e8,
      0x19c7e6fc06bb2d867ee5755e4c9dd58b7245f14f5f9757e46916c9f85fd714c32f6ec75c791570bd9161cd9fa23e70eddd5195dbaff6d1fd7450cada678087459c0);
     (0x0e3bd760b49899d23effcfb1e9311129ddfd9cddfaad5a982f771719c81847d3d27d304790ff6e33582f63c2d0600b05c2bc68c00e7121f60867f7ea03f8d936893,
      0x1b758643b2e25bc6484188de511c65865d715c21127f9f70cea8752e242cd400f3cdab08e95d6840b7dbbae1c5e4e3aa88d5e84659ce3c61712b737b8261d9f815f);
     (0x0fd6c4076a81dc31938a13c3d7b300e75882e52cbcb539921feb2733e5d7f29d8757a93a5ef7763c8302082870a75cf1732163b1bc84aceec2fb046c2ee3e6d2774,
      0x030173b3680169f90f7d2f0a60b396f1f2df5ad75747768594214b2a87d45be2d1973b4c898aa87709d1123fb8069bca0d387e14b5b73ed611663e6e5a5d2a3cbfa);
     (0x094c558c65c252f3f6a91393ecff8674622f663df7c7511274403b38190fea2da4e71800fa5d711931e075e8a28e4495a0cd8630aaa42c0e740b234255ec3a39b6b,
      0x1ab9d9a8d6f3a097b2509675b8c3d632bd4e5564c1353a41a3fb90705d338ded558cf35ffd43c3aa5f0c4609f80b337a32293135051ab65f1fe6d11400e53d0cadc);
     (0x09d79923e3d90b9fe94bab9d85083a5d355dbb2c4989461e1093c387807bb5ca9084ce98e58a5defa2771f25ed68700c6c97eb2b109a3ad49f9a49ecf46822ab4ef,
      0x066f09d885f6ca7bee2152aef714e7df969f428f4cb888940eae28d89c7f144dfbcf425f54672d398e6fba08a13ce6b943b7370e6d2685c679aa14d0132b7f02f1d);
     (0x094881db8afb6bd1f22367c5120abdd2050d9360beda6f6ac41abebe7c49370eb71d8687a401e228ff0834a8e7180f1c4a36251d7ab30eb9c795b6a9d46376c8570,
      0x07d97dc09e7a1881b6bdab68a4ff702189d4125282779ecdfc43630bbbfab5ff3127a5bb228052d0380a8068b4184b2c14f94f7b23adb5618f4cc1b106ae5bbb869);
     (0x0b01b48954e08eebe258983512c9d9445fc5f9ed2d0e6f92b769ea92e499ebcb5920a69b0ab1570ed28cdaf6fde66a19fa7a47a364aa598d0f90ab88aa53ea844a5,
      0x07b17cb7fa23b3fb462ffd2c832369558e70637ab0b908b2a1ffe8c44f09f528a9bad8c95584865decfbb597f9b83b8442158f4fc7818ae438118a1561683c2064d);
     (0x1bab365bc4a982f79888ac084b6cb0b0013e6e4599cefe76a636601f6d11916375be2e6639b469959042ce221e8558fa8d99203d16c226ff559d0d46334852a937b,
      0x01b47f933faeb071cdf24419a8ed91c714dab493a9e3e0e3a48fab215470c0d63a144433be9da4d060e927aa82d825fa0b1c0723fb7d3ad3e01851ead3723ae5042);
     (0x18f65e006b3d03a90639ef0abfd0a8f7b26cc11efcd63add22aa18f77190e48988c5b232372bedefdd1446667339d392d4d3ed4f03dd947446396451a2d37d2bd5d,
      0x0de718e225b27836a60692a152f47ebd96a704687ef15cb585541017a3dd3321680626480fe74bfe79f480eeb2018c97740dde1e4ab3d89f6a3337045de31535f1f);
     (0x1b0dc36b5c4997a197cbc75ab771288eeb4f1db9f0a3c6d77eab0cad10829fc5242470cca3faf0b3fc13299da342fbfb8a6eb409b8db9bfc8a0856eccf49d31475e,
      0x157531af16f2ead9b074807eedd4338fdd7027a63b1d4431832a00b93a047765c30c5f844a3e9898b5a97c2fbfe49cd3f8cb763be16cd490d916cafe04d7a2ae337);
     (0x01576ef40105fcc89a0f2b2505489d47db76b152fd50e38616063dfdb760a9108db865c073b449bb1f6e489d425c682e8b7aafe66f8615d7c247eb4a0b84bec90af,
      0x0d9722a360620c7f5fc4932fee5aff242cae3dd68c796185d138140175edfa19a8432e6420dbf01fba4d2aaeaa3389f4dafcc2bcee30aae432bc58e2c20da75a75a);
     (0x1b860edc51a54227abf9f1cc5c1412ec93404a7ee2fbb0a90fb5f7f238ea8c83389e1405889412d5f40b0b206d61e843ba069b49e2eec02e677f0068498c60325ec,
      0x0b86cb5f3a0a54ef99a210237ae036860ef0d4e4fbd992e7c9dd5b685226e21b7171eaebac6b86760c73c41a5b27e4fd68815697e6ca6c209916433b2ff42876e53);
     (0x17010b8ad849f3374cd0f887d941b47da8206b4906fb8506dd2cd77ba0d43ccc66dd097e0f2e208769868af80c635a3f6d3ff3d392e0667a7be871b73ae890b385b,
      0x165f6294d1c059eded6d175dcf4068b35c0703449060dc56f289d40c3e2789b96e6669a04b90277f66bc839aac759fec0147ff3da5423f627c92d14fa0fa0494184);
     (0x10a57315daa07b72c6fb511f18baa107d0dc3822226274d9231c77261780a4b7c261543a5e2e96a2936192e210618e748bfba7e4802a1309a292810eba062de9406,
      0x0d1f0d26a6420e2f99c74a09e1fb9bff13a5b48c9d67082a5816b55fe002840c4f4267ebc917c8f31e9caa5484e6975f4488a26b209f191a92cdc30dc1920f416d3);
     (0x1df6377e18d88c6c33239461e076720f66926bf23047dcf3596a937b64211bc48493b4859df89340fe7df31b64a422a00d07a54598ce10b5fd2c2ce1adb8f1b505a,
      0x1d053bf4a39b2b8f12cc04d1bb835c261bae9b6a182aa17fadf8de93018c4ddcd1364dd26446022910cbd1cc1178610eb948cc8fd27f749bb47f235852dc767344c);
     (0x04c679ba289fbbf104a538fa07073cbc94efb93039bb7d3baf954c27248c73776a12a4ea409b252d589a7ed4c801e2fcbb5211a6d775ed2a2e0ea2ecc535ea2410d,
      0x0a0e9997a21c925a6bdab73465f832eb4be6eefeb068386c4a0615bcfd9dbaacef0691267da7c71d3a6109b13997b7ee133d02e9ff3601adf203f1d6c52b665638a);
     (0x155b0ab86cdeef4fcd2a939c1cdb4088a65c0be20438901216b8d44f02306cc0a150678219496816ad4f33e548d19bac0b06a0599a607cdaf9c2dfce7371a5edf8e,
      0x110236d80e095a67d660c1f3af96d43715f9675b94e0400450ce64dba42708bbbf17179bd6d0a3832200d5715755b41581b6cf63e35c8808d3d9ec7eac4d74a7a39);
     (0x13a54953e4b0de7cc534f7441ea026075d831a4d2c5fe9e7d68361cf485c7f3fd01e3e281f120f1c09a476a4ca8eeec108bc36649a2d6e4fc95fa246776556005a7,
      0x0a5784d5c119bbd425303d6201b9b2b2bd0f5cc589343addd3abcb54a740df8496c6ee11a61847c9448352faf772892476300f885babeceb85c0b4d8bff730bea7e);
     (0x03c3a4f1cf6398e5d730d0d49d8243fafb91eaa6137f82f8bc3d184d002721eb40d8bf832b2d2a389470c9a5cc47b7f713e0ee72356143f28c4f3da709583fcf940,
      0x1b2020d6aa4899549ff5d4ffdcc0ea8204ac9372421658b0255d43ab4b1711eec0b7a10164138cb849af0db87e50e0ba76fe3ddd461ed30688ea900fe3ac3f2832f);
     (0x0cd8b36695b855825b1978de3656222ac2aa1cec44ddfd931195e28a38ba7e7848963d7fd8d92575b74dad3e5a7e877c9cb61ee111584af881332a50877a1d19a61,
      0x172b648b46a7fb4b22a8e0469c98eb4f5fbd3ad451b19758a8bb910db5671cf39dd9b55d17d65539f995e0c003c062ba579cdde391db056e460445dcbfd4ada2e38);
     (0x1509c1383f74337785e1f5f42e135c964e493cb88fb40b265cabab9df22552b1f6198ed757a7f3268cd57f3f11f037e20b0b99b6a58c79c3d5d689d18561c79e781,
      0x1ac6e7d34e31dbdc4f8a2edccb0f37ff2d8041d71f21e2a5ad29ed7d528f7290ee476c9a9e4a8d2c5bd9841336095983dbfb047a6af846fc6bd90531dba1cacc3a2);
     (0x16f397272fc31acc2bf4173728c4bec29b6e5fe8209e04ac7602a95a2398733008125d30f38363de2ad3b8401388f643e15fb8a5e7c9408601f1a516fb3bfd4b28c,
      0x041ee7acbb89f9e0632d4a117a6a38a4818bcd838c35f215adf8f9eb259b13fd7fe342563051b376b9396b3985ebb25e6f9dda23ac3d8c3f90c521a704ef4855512);
     (0x1655a967bb59954e652d6c30a1ca59c1e9014bc0afdab5b92652541858648314efb2b06367ce39ac39190b11cb3dd71c84871808503f1948c1478ae73f6485ed0a0,
      0x189f9d07a27db383fcbeecbc04e4b79cd44b285ca4b3c6e22b5fd74e9fea8aecba1925a674509da98f33b92c52aa176577cd588f484a5ac97f62775294de643052f);
     (0x0cf07cc5c49f78d4cbbed46785ac0ff840249c45deb76357e31542daf65291eb7f87d122b1f451192b50c7824eb9e7fc2c2cbd422ca3dfc1bab7e47840629504a81,
      0x0c0615250da8a9ed59e6b40de644014a980e0ea3b411c296f3578e3a759f2616c4f8edd0b805c5ae903ceafebfe1372281da4e795ce6378b4368935ed695c2e05c7);
     (0x051d82009e3961d561c3d932120e1d3fa64cc2f52a98e2a03ca28febf380e8c12ff1d0f6ee9241b0ae1d71f5bd9bff37581e862697f7f5c36b55a58fa7e9225870a,
      0x0b1ae12d4fe5fa2f207ed383ed086bde0a0389b9d0b7119bbda96f543fe79439be041ad2c88cbeff5b66643d9dc8132c8fab92fae6fb153b15ea4a03f57facf341f);
     (0x1e2c1a4b0ee019849442c542b1f25498ee498af6ee30dc55a91ead8e8fc22ac70a7b901cc9742126edcb53bb9fbffc4f85a448ab23bc12b63a7bc35f602554a37d2,
      0x0e4ed6600b367b94e1a92f97b891aad3b36fa4f59d26dec965e4e8dd408e5f787d4e95f1aaf43c0bb29f6e2350284902796ab211a771bd8f5ffcdd84c6f4db0453e);
     (0x1200a6ff9c4fc19919a821e913059eea8c04957cd0099e5a34167c2d64b0185295fe8c1c700d0f8796d6953d5a8a31c50fb0eb82eeb5a71b898ec21c159e9e6abc9,
      0x15b79d45b2285d84abc5edcd4a787bdea85316f588450126a7395ff75888b8fa47e1b6cfe066031209898ec7e48c289868fce8e52a546276ea454d91b9e4309c993);
     (0x0b1ecad64a50b06cb4f4fdc7b5736125ee6615bd24d65598d8e4c8b46fd3a041cea7f888fc5489352f6b59a4700c4b8b0e6e919e36e14383d048233f89cd36971fc,
      0x02feb0ec38efe937465a45016bbbc7f3f3b4bcdbf179272e12aa16ad72d8f768e4cb8b2a694dabe5b2d438cddffcf8d2571bae8bdf31d74afd9c7d401cfa266047f);
     (0x1f67c99b03fe05c6408d3aac5d72dd6d3ce4c692d58cd70d85c07b6bd450d8637fd4dd24de7d4508456b7d526e94af251f29c68785265f1eacddccd6a175bca4eaf,
      0x071b2be5e9900fe9d7d2b2aceeae3ee5f79f995b201d99f74c57815d0fc3db1d5f506f3967b46000454d30df3e1e87c5149b424e926bf037fbec782a4042d7e63cf);
     (0x0e9eb3a9547f4aeb3d9736e34d3dcd3899f40544e4e06051ce081fea6ca8b56adab8b3bcab70bcbf456670275b162039eb98f478d547d65e6a0640e1b7ba6b088a5,
      0x04e0b1322db99c7cc672d45fe30b3bc53454ab159f9d417fc0c005efd47b8ce6965cc2a9fc94e442ef200c91f00f61c3609217fd4f3b99006ed65547ed9cbbc5e68);
     (0x1c095ca85c8636585cdd85fe8b548360054386a2f15fdcaafdef1b6e7a124d1e257b406a4e283ad64d74730a80d6e00a71f7693905f186d519fb8194ad64927a947,
      0x16f50f3c1716abd92e2d8287ee883b052c2a555e63639be9465051dbc567becf417e2b624e153fe29f024af2dc286ea8ea0830d328585686b5d353eaba38488afc4);
     (0x07fdd76a22ab317d95b2554cb7b4a3ee29798c1cbccf867925a49a47ae367771ba69711eee3c609619b65db1a79b9fe5411a2c14cadda91a4d1493c73ef29f2ba11,
      0x0e85b274cdfd9670607b4132a4304835e039796774b9a4108069890d77e98f6f6ee5903bd731ffb8814c930f4c04418733b785f2abf7c99524d84954a42370093ae);
     (0x1de6f4382570703d08ed7f7b566c3b61ea9503f57a03269bc3a617f595ee53828f0fe61501f6e932205e135ce03d7b402977c82381156bf944aacd53bfd61ef88bd,
      0x14857c4d8fcda53ae23c4d7d9d9918ddf26df576b646b767a7283f60ebc8fb0df69b26f389e8bfab9a065d6aefaf1763ff78fd6d4b3f609a6946af9491ba6d33790);
     (0x000aa71ae2a09a8af3664439b8a72693f8bbce86b7211ba29d08a1fe1e8df3818f5164cbbd2bdfe5e0e7d4da5cae9520049235f90a7d6e506230498de80415f93f0,
      0x1fa423c17ca28effba87fffca7a2664cf66a81ea50d33161458eb2c47c13b29c692d89c8ebac7cb5adf7dd8ee182fb51e76af2332acc26b3a3bc6b39798721daa8b);
     (0x08f6e927b379e112cea1f23c75ca3643f99f4c6035a915188ba5f3a033b8e4b078ec691de1fb19f76781f0ecbfeec44ec39749e224b55b511ff15471334db49b88c,
      0x0008d58ab6f38c127f9d84b09634433381a67e7205baac43d6697460e6313627645df1e908bc0325d467ae57ceef7eb9d50bb3ee4494d5a00dea2c6419b1e2a4720);
     (0x0a874170619f1f395baeccd607321ed84be0a5cd0eab7ccf00656e3721a06927bb0ed22b9f5c4eec6c59b385f9ae5a7a08729eccac87f5d14471a903975d7494a8a,
      0x006aabf1a57df6c1a9fbae6e90853e1daaffd3917484d924e73cca01500d38210301bcd12d05a7bfc15059dd0153e85f0367a9475868e2c91da2b38c0860572e98e);
     (0x045dbf142d8f9557dc63d28198a3449b1b3c2020848572938e22730d0f0c6d97abcc946a77418e73e28a35bc527fd370c6dcc39af536c969c4ad463e50d119a0243,
      0x0bf367c0eeef8fa418358be5ad970a642f31a5633ca883c28f784506ba6a4c7d443f19a7ce9f48775fa426704ae90c2d600a12c88924c6188bcdbd70b595da1e98c);
     (0x0c2d3c3f0a3794392a6445822ab7b878bdc6fbd3d2bfc1bae4c9bc983685ab41d927c03cb7de36bbca3b3fdc33e7867d348c1dd17e9564da2200dbf35ea5cd2bbe9,
      0x0238ab8c3bd47436d242b70da7d085fc9b609c859b2b285984c6da119bf572a452b199e03fc5921535ca91ed82aa114d58ec3c515b8db63a30cd75627c18035ed83);
     (0x0d4b0c16f8bfecc6527251a5d853c3a11a5cf5815dc40c8e08a0a5c3cc0c76fc78f5ef2b72a0fe029b30a9cab99dd777c33a61219cde776339679ae39697a98626d,
      0x1be1ebb7be82cf19be928788355949f3f808c62547f38664a7ab54847b469063fecad4454bff34ac5fe93c3b8af77da2d9ece6dc530deecdc1404f913cd89be9773);
     (0x14fa68d36a6f9789dbbcb6ae31c65d337e9b9f3fa6792042264909e389ff3bfcea4a5d58dab6f89471a2157d05b812747736b9a5a7bffba49f1a739fa20a4b52fca,
      0x0918bf46b21008bf90f4a13cc04acb01422e6c109577d6a2540a6fb3fdef2fb06119eff46456e9f4997a8c678b44eeddc453046483a9201948decbdc59e88d4bc5a);
     (0x0f710ad11da7d1d575f6a7e4714a32b7f0e417fbffcb5f8eba6af810a5d482a05a491c299c2c6c9effff2f78337ba6bc6fbdc032273136d999bd9ace8abd36752a7,
      0x0fa3f6989d482140093989748e06d5d812e0e0092f03f2cc79802ca3afaf5fab997da1f6497712e4cd6665fd8d60360a8391351e558670313c2526c4aa93a82031f);
     (0x06ad333d62cf9b0b97ee9603848438eea21bc89b21b8a2fdd6d031e3b5c81df8ac43a8f3d5ee69a52925c0c4597c4bb3258bd879df8ab96ba8d8f0da03941d4fc3b,
      0x11528e94a07232857e3040f9ef57b89a6bb47045421ad7039097a7aad5b536554688a9fce05323600441f77b69af393c511e7d8fdaabd951cff6ff335078f334b7d);
     (0x096950eea504ac88ed90029eb24ca78428acd06d8dd6e273411c6440155848ef2a5e666993dbd5250b16b2dbf0d898f807ac13f95b197dcfa9a73e867d3010e5af2,
      0x1b312e12b037db52d2880209a919a541908aa72506d8555bf99bc6a4c89bb4f4c333c111e3b43a968b2acf16bf15b0b689614ae87afee334d6e0859dc6629f81c29);
     (0x18aa5ae7b55b8b2159781aff513fe54f35cb62c8979711c2c7fb665f3b6ac98b2a59a3f78e3301c49ca0fd7c7b9e9ce8dc270aa629067799eb7d55935e205f64348,
      0x086856c54e112dd871c7eece3ba892683a4094267261aaccfb635b828076092a645281b5c7adc8475b3b4aa34860c1cdecf2e1e3c6381e750f7a70d22d357cc7738);
     (0x0151aaab3bcfa1835497f626e7239d762ce04bb6b1163b436f0cd961bee379dfb1e8d2e082d324c6742b59cae2f57f57f760c6009565945fe6a94db54fee22be7a6,
      0x08d41fa0725816e3d7389283901492e1c50849f1a29bb22b81cdf1f069ddb50ff95046c3f2bd9d81ebe984659b2f53bbf3aa160bbe6ab2f1ae2ce11b579f331e8c7);
     (0x04388737af122ebda5d7d2ec9cfc962b0d0b42d8f7a46c3b3b40916352fc6d987ce2595b3aa5aed5beaaefaf6881a519f4207fb95e3a749364ec8bc9e50709c6a2a,
      0x0cd4e2d571fbfcaa216467ed2eff195056d9a677617273baa03f574dd9751c98f5a4c43d4cba0d3a1b05884235870be1f202065085da298053dafa2adc2aa33e44f);
     (0x0959fa2188981ec8cc564861dbdd28828c3de6af912cfee1e7867698ab8d3dcd925ca82dc4b680d0caae19c43a81aa4ee3ee49f53db480afaee5ab581a6b153de1f,
      0x12a3e31a2ad6fe087b11de4c456344af55dbc3b54e68feaae1c3a718989de5f9dfc139c179045bb00ea1e4de944f9550051d1c3a986f96473eacfd28b66db088e8e);
     (0x1e999db9d919f1e805c98a417897e5b81581e985b65336275843ec8c28b8dc2603cf62af6439e092cc9af990d00816cbb08c230e3f92b66b6ac27c7391ab22a3614,
      0x0a00501d09c273f30f02e71a4a78fbe3b5d00089bdcdcee2a594c3789277f1adcf38953acc2db722fe7e9d1b05715eaa21e6ec34d9f2a3fba3bfe4a8b16c7275355);
     (0x13dbd47740551a7fad2550a737390a4868bf815317371e42692a8f4d333b48900d79dec8c8c2ee35df201d10351a025f44b4298c18081b0fddae49914696d8135ce,
      0x049e80a4a548e4ba445bfa18e3c4443ff09f11eb8e4885bec25cbb76cbd77bd6e5a27c0e727161b308bce3ad078fdcfddfc78f194b01e286f372ebc6325398e611f);
     (0x157091cbc299f4d46e81f89a0063dc01f26e3cbf8a267922cae1171c006c1152b9626156dce2affb53356d7cba8f16499a39d50fd45b872e2a89ee959bee2f0dc31,
      0x1fa7e9ecc6d658b0de1d4d2333aa07f1f31c2a1c57828355bf2b528be608ee743bfbfe5099deec752cbab874986c83cf8c0408d4ef531c3a31a44cce6e6bcb23e0e);
     (0x04f57d9d938744ee07234e5bfbd7e639e830ee0567a5465ebf1125951f33702c8f0fa3e063541f2d25dd7b8df20638b9d2fb4a27fbd09b3d1247c18e64547dc3aac,
      0x0e1522420e555c2b83cc1e378f6ff065ad2771e14db505b740bd34f9eddd49df0cea3dfed9cdb9b7791a6ee2ef698239f17e01b3095af11b0947c2fee0e67222ab8);
     (0x189eaadae427e4e215cf1c809712d86b40a415b3c316d624848fa38bdedb8ef97b2f6b1d3d3e3b9efb53b9839f36f413c2be1675982ccecd6700d1286cbcbfaf86e,
      0x0729700a5fefbcc31ab9cd6906245b582958f2fe08a26f938956b9afc28c2c7958e46ea9986e1235976c031cb32bfcfd95984575a82d86811b378da6ac69fb1298a);
     (0x1934bbff111dc37f0775c36e326ef3a155b3e7ba9952acce2e95dc13c81ffc0d82d66c34c472d14db1e015f0e5568c42f57e56c9f0238c57e6a08da5e94fa318cc4,
      0x182261f40f9e9cebe5a2782de3a007b70811af61cd9ebde34e8128baa84465e87c68cd2beb584a7013a86e28c6f586be7164ecba3659a146fec4de55a775ab6931f);
     (0x11140ce26bddd292589bbe1ed7c673b79e6ecc47dfde878883bfb245cccb247e1e08376b9e972cf2b11b0502b73afd2532f9ffda0deaf3b36c8d8e302ae7e6f75c1,
      0x138eace17d9308a9d1634f79f8c6fc3d45229632c986b46a5b0d134766314632cbc841c5cb364be0636a498d1ae7ab6d7b4b490b4c934c501f7ac5796cd4910e9c7);
     (0x024d8a6107c3fd231e38b517e708d4096358b323d21a111b025410b01af68948e468faeab091ff8d4ebec622c22eecd72534659d0a24fceced984429d5e2c727b0f,
      0x0e8526590128b234116c93240ae4a1987e6bad0827e4d02d461dd6f78b41dc810b81b140dd0ae1e2322f021352a7dcfe762b4b953650e4d42d30aaf607578d3c858);
     (0x0c62c4c1776736412d7b68beba978411226adf45a4187ab688e2b6709e8564d2582629b948305e9021a3e3a1458a4bdd4e91303de2aa0b3a6b74a3932797ed25a38,
      0x062ad72ef8b2751d169e8ab75f2b187c4e7bbdd09a6a2dd100b80b542a2b0d9ae9d6d5dd127d9a83d8a1a10a6d58041a6150f282564831b72c995ab2c2b1b3cab3e);
     (0x0de9b3f868077121c6433889c7bab85076734724ea20d7607ed582a09d845e461e692baad6576a3689621c95e365e0be004fd699e4f7c60c64e63b6d5594f84cd86,
      0x03048cd292badd9e71434294a684da378bf8f598d216c224e859dbf98974ff0d167327c80335056ed456cc69e984b4802218b72b689b155ba03ebf9bcf6da3cd931);
     (0x1888223c635b1bf43f3ed92a9941e98609c0f4a49f6d853ee70d502700ed4c859fe62298aae6c6bf00fc26befe98c26ba020cc6b4de2eeadc0d8e6af7c7388cceda,
      0x1964d108a157c76d081e58783fd6b06329d2133156fa480dfd8f08a50ab1d40153d645e3ed896f55a994e13e22b53c876073681f93497cae7c4436d72c7ae7bed96);
     (0x155978d3f0103befcf51a71192fc5ef195435fa046d4d9d5b6cb0020c610d1a7d25066a73294e4c4ce8d0adcb89be4467edc3ce73f44fe375a32404f3b6d074ce63,
      0x168d666b28e39ccbcebdf2b20948034bf67f642a5f6bcbcec40fccf76538a6e642e56aeb46aaf602d36d43e31c3801341488e167bb7a6004af5700320e30410e619);
     (0x034e97f7ee33ff4570abae4324cd80126afb4f1514e58ae62adf0184521ab4653ec78b819588dfef0669d22edfd9a8db41c70361fad682779099e252a3599c07a28,
      0x0a4f439581a522a7b53cb3f342a42cc2dfb8d35fdd82bca3d524dbc84b1f0b5ff09d32d226bfb9a05c4eeae76616806296fbb12f128e1eb4928a4213b2217bf5818);
     (0x16237e6152bd9c115c0329d73e5e8ce4da3ff2ecbd935546fb28ef80e529eacc45dda5c0450ee19beb32db7d30c3101706452f73b1cc06f32e3498faa0fd772b2dd,
      0x17441b637ca5f554d6231de37768ac4ac14cbf8b4c546fe8f1cfc040cfe3b69922128e8fbc4feb7f3ec9da7cc2743baa03a228f3844ded524ea853dda014b130717);
     (0x11e4a5c76166a7f46f95f9bb8f358324e0b096fa72a5c9626cb46e734e3e8e1820524b831e75c9e155de9f1976857be88b3d5b758ec4fe2f0f65668014163b8504f,
      0x071ba4b24b8fe29ec92f52b3ada152cdf8b80fe2903b89d340ac7cb945b62086147b494ddeaa1d41ae23915a6f7d092d18e7e12eb919b5f44993cae136b8a1caa08);
     (0x038a63ba3ac624dc19caac710f09de8ce913c0f7516220b3101cdd62357006254cc07dba656602f333277af235902636512f580d86bcb59c0fed836d987643286f6,
      0x1ff562d7b8f2b6806d7fd90da540f199c61ec5e4e43d8ec978603f17c4ad5c5712f032a93fc366b78d061c1507e6fefaafd3c63f700e67abc5bf0aa5a2fe8e4fa71);
     (0x06f7f0d4a24b0191dd14d498f6e1777da9793223343ab223878f547fd7608ad3968ae09f3612ef51ad74a4405dbcc4111df084c8cdc864ca188d80fba02c0e2954d,
      0x12971e39b26831a99dfa036e8c6a4490dc27c1cde3c34f423a73e2b0568be0d16e9216f8729dcf173c6dd13df396541dd6f85f5682214c1d2c4a64986297dba5152);
     (0x044c480d8523204fd355916178410b36eed7df5d852ae45dec2c8d8c53b8ffe0d3ebe8bd6da84b4f9b269b75a3f739ab4a1ec6bab7749c28c376913bc41c0c22124,
      0x189c920889245c8de74ea125c12f6ed2ce2253a5b22a6d9f7d4b5688857b2a0007f3b66422a192bdde1a3f033c7df478f88ce094bf93ab3afb5f41b16033c594d53);
     (0x0e7ce692c1b8e4558aef69e911349ebd0d05fef009712aca7b8a5b94a6b3c98396adcb8dadd3104ae506f7c1398f2b4eb14542dd92046ad998ce1f592a2015aa6b9,
      0x0b61afed959495d0e7461d12251885cde355a641c3b69edb31739ee5e4e53c005d962c8412f0fbedca77a3b81d9aadd654a63a9d55dbf27e2bc8a7d6407467e6dd2);
     (0x19cf9498a114e3b7f7567cd327e589e2b5536fb75a15efc833bd18b645363969de405459ec93e8b1d74aeeae34592bd46c90da9e420c9346785d6235da31a5447e5,
      0x1e6d754aa84b65175873e01dd1a4183006a720236cbe7555e8087c112583ff07694bd752f63faaa9a155db81747ec281c8965cec60a40ddc4e46db3a599dff7c9d2);
     (0x18f8e2b8e715059ef5349458202d12283f2e545a733366818f6c10f58988377e6649d40067d9b371d6d809dc2e2d754042df6c430f6d947fc362706a5d74da551c1,
      0x14bcbc44ccdc2cf56794186dce9042c1a1a283cfc5ba0b1c62fc77b9c92befb1797e70b34cbd546c4548aa925fd40e82307fe1193e97033fe25c13486c10a6cfe92);
     (0x14297526c8fdb743b2d417ff7b02293cd0142ad0b5aa15abee6330f1771e6e68a05a6330165bc54f185f9b89a2f5750bf39658e5ff5c158ef938ff417287a6d7284,
      0x1df11e76d71a6d8a2375330426021fecc94db2a6a1694c876ed00c79056559749b209ee2b4bf5dcc5981198ab3b89beaa17ed118c83097cb91e0a90259d052f2860);
     (0x1391067a99d3b3ae0dec432e8805555575f8367e396115a5032a24e1c6f93e999f31665ea6267bed12d8b9c9a01bd2f290777e2e4872e00559d8a17e05860191e46,
      0x0ee29a52cf7dbf0a1f95b037eab3673c8792168365f0fe310e515d4c69ad495974ba561327cfb1d394711b49301c40f27a872945b7b4a08b9800c97f11d699f9953);
     (0x1166dee08a51dedc37de9316afb627b20bd7bcb379b45698aacf2b3adf43866c94172f47b4256b5c8b82be575d98a3d5a65978241fc1aaf2e9e69def5855063ca22,
      0x0f54abe3163aa44fdecb5f74c301321eb12a0481ec6570db8b98ee8fd5d5de98d1e78b0129ead9192135691493dd75cc03ac12fa21e326db7442afac991dc3012d5);
     (0x02c01db9ca392c9ae0632260f453727b3071964908754bd8a924c2101772055fd51a0063365a5af2fd96ba61662ad9626d800ae172c365ecbb967c70ed389682b5f,
      0x173e3347f713e9f4d4d7d5f55c2ac18393e351de7c0e0cb9d3dbf5b547fa852e2838690994041893b0eddcd6627d026809b1a34031c2d67847e464217f22b70987a);
     (0x0d1c8f586f43f0dd47401359321c0cb38649b887483d8edf676bd5d46b42f1b840e62eb419ea61d8de6bef71a0c8ee07b029eaaf582917e73f617a89cd7d24eb48c,
      0x0d79e2f31d7a611a0ff61f3f1daafc2ac51133969159bcdf98a67b0854fc58b9959c1d5c8a04b9b49f4eb8313a0ff4da230b2b25cc17e950d6365f62f41f451e206);
     (0x06ef758b97724f97ab57ffc22f71bee8144909f1b7f0b208a0a448414fca2075cc61f686ab98a34c7ce9fc8a5bed953321cec7826828c0aeebfabfcf25c5290de53,
      0x05d6eb8f9cc4b12ecf4efda4d9817acd90ca1f8a021a54ddb5cf40751a4065be08f1ca0a307b45b6f4f1b785f1380ae66c3e938a37af5b74a3370e71bf3be74e54a);
     (0x15a4d94ac0b674519232aa0f4e4f87655a5cf6bab8bf1a2ca0adf51396a0d40e08da17c544a71774bc9567f838ef7d36de515096431f84967f4405dcafd07b32112,
      0x0beec2c39a5158372c2b84f5083165197648002534d5ac5beda5197ec7e25219deb1d2f6e9decdcb2fb6812e1a65d0ce14dea0058adeeffc02f30f69f7629d7a9c5);
     (0x01dab5247b50a64f0d1b8fcc10e6f784990a28b4896f618c60a85cff2eace1e2c406952f763ebe83d0f0a64fbe6c83ad4b18d1b95d3b59899e85c835c464987c140,
      0x1e571564f77c6608117b9f70349e757eb0cdf3bb615a35e8a5af6dda8ea42036732792321fb8b68d649c133cf08f4b3391d30fc8caf210a56241bea98daf263b990);
     (0x02007c3c734ac974dab5dd979bce62aef5e3bd3f1fa82407466bac63b5931415e91df5f76b455c70b267410a4051df600305cc6e547148e73b477f296e57676903d,
      0x1ac61d28a723bb59d94202e60286262c7a0a8c48f37d572998526f13c2e4d1d2b4c4cc6a1252fa6ba32898f739d014d6610ecfeaba7df7ee409c5f61e1d6b1775ca);
     (0x0807af5d1ad61eac8e4e9aef466d136f20b27e73ec2a9fc83d9b8011216964242f9c16450f278922c09e79f5f10db3801a0682740fcea98966bcadab81cd0436049,
      0x07cd59c2f796e1e4c5731245c1fc851d6d5655c34607a10350cce917412437c0d50ba3eb96b255324a09b854b9cce9c9a9c300287660e97e4a912299eae2b2dc924);
     (0x1f24fe93b1f7e02872aac85887d807929fec95d8cf535c6b0413bb1eb0e1789b8a355bb9fdc2866729e29d9b8a8e79b830be4279b8c4212036df644ebe8d42859f9,
      0x147f5fe06e169618e9a661e0e56d67850ab850819387246f44a34c4ab07640b2f5757a2ed905145acfe92f47b1c6d043c1e0738a41d7115e543a830f6d5e3aa6201);
     (0x1ba986a499fa6ec69b03db8130b0bdc4558ee4ab3e52c0ff175607d9d3baff5d0eb572f04c6ee65ee266fd7e67168f34abbb250c4da2bdd45674ff4ab0475d28946,
      0x079fb7f730480b95ba98d8d3c95ccf91c71228fc680b97cf581a2c93924d494c31fd8e3bcbd4cf0d4df900a3612a6ba18bf93c707b2903a996d779ffb8995bd51fb);
     (0x1d7e8b38d3773655f3bc6bdfb3d0e9cc2e99c0e225a65521145141dfeee25ef351ebd8d93bae849b91de7be42c56014f097731f4e43e20c7344af2a93960f514c71,
      0x18fbd49847fa367d6341be9b6de5d5ca0228cd4b8f614bdd0588ab8fdc2c54949cbccbb234d4d17107bbb64a691684f60a648c60ad97d127309966692fc6dd07de1);
     (0x09a2901f7f04437971b87fc93b46724c2b54c8b74306d62d8a38d1ae77c8c9bbb60c723f6c3ee03056b62aa8cf935f8f6ef8d072b9755f8dbfd0bd27ae96ef67cee,
      0x1d423ddba942cdfff883233ea43d0e94953bb1b2ce49d65e397199dca705d3820c9b128d5ae2346b8fea1c812eeb6331144da58b44720abccfb8f9943bf2a279e95);
     (0x04781844134be70428ad307a9e7367d68e350f5f6ba3704f3cebcee7613846b952deb868e828a57e2a0d4fa956b6748c9cc8c6f2d593852ea7d3dd4e04a0f6aedc4,
      0x046e42607f5a6a48369b4077a98e40dc42ee3cfba0ad25998848f7c38b071734bbbaaba7646ee0ff8a13a3573e576f2143fff79e72f96f16b499b12082e57103d1a);
     (0x03a202eb4bc6e4f902252b13485893562cce18b758f6dbeac05568e7b68abadd7c38c4c30dd6374adc664ca4577cbc60d5e264c16472e2779f8102e27ea6415d396,
      0x0dfad98680af0085ae139d15e9ece5529eb7019c35db57739f74404b280492dae8839ec01d493b73cf362ac7c040086a6b84243c58518884a6d4aa4abdb1cc2338c);
     (0x0e9b2a8904d21a6a2a3dcbe98d5af78e1006534bcef40ba59471fa4acfbb61a5db9e1c8ed0e2448b2281c4ece200b959557e7590e4c2b9e32c448d83e472921ade9,
      0x049bf263c111f9230186a2850ca078a33b76bf1614fe7f630ef24c559926729e8712ed913e61d9ea70c4f75f0798b1b7f61f1e54e46e5c07280d73c25306a20fba5);
     (0x04017be8ecaf38f8c942c740b2d92a1ab9f0ec23d393bb87ddcdc6f2bf2d7fc336a601c1ffaf6274ebdc4e1eb8cc176a56d625c9902fd17a8505dfffe32f7176c79,
      0x0655795adad62cda6e451745dab9e91717bb3a02e28c4ea0c9319df96270196a204354df532dbd3802f3eddaecfa10510f998c5622a0072f94f02615cc53d1f1549);
     (0x1841c0409bf08f4f8d82156281e393adce2883e3e59ebc8529da2bc8273358358c0bc94d1907ff10c43b4b5cd3f952fcf4f188986b1e0ef847d057bafebddebab0d,
      0x111bd971fd56952c3f9fb2e4e0909ba904b6ca6467f7ac7905bab9def341d1f1e8d83ed8dfda3c4b0014cdcb9c927ef792674c2989818ecdf7ee501248630f29222);
     (0x0255261a24810fbc03e290e16f127caeb610e13a86678e93514357649c443645bd948e2c75392b819944ff14dbe586d0ce667c8145375afd817327161efb1833157,
      0x0523732daddcfa74e575a8c50f1345517ebcb2577f22afe5c9e8f23993b7bd005345afe4be3fd6e53fab8095e0cb8a9dd737e7d2647231d7254d482598b34e7f9a0);
     (0x127ce6757cf4a509a14ed01cf4aeb2b2161b1fdebbeed46ad1f5b98ccff56137aff74e2cc38f2689d616a7dd144025a53824368912c7b8034c3682db043b2a6ef4b,
      0x0d6cfa668c54adcaac80521cf5f2d6f58c4ff69a9fe931f50b37f0bb095ed6271ef9564c7cac61b46532f5059baf771653f3b9053ce029e34d29a79d3a2b6b7cc72);
     (0x06b968ae30c3246c593e0198456866fabbdcb77e38bc3e6a8cdc0919ecff70f012b9bee630e253f87decfc51bf9ca31107c2770cc6ed8f09ee5469035748adce4b7,
      0x072b5ebf244046fdbf943a01cb8267dbb4b7a09ebcc6cad0ad08a127200065a96d7bfa3c78f1ed4418691776d09232b7884253c58267e792313d81ca11e96ed50cf);
     (0x07e36b63df6148cc676fd834b9dff425f6064db35323716e69fe7c7e6faca82508459290887b197fa7b9a1ed9f3664ba5b4d77cee51ed9f9375883f4c501bb14a91,
      0x12a6dfc41542fb50a76f991873c037a6e2f5f41999785e54299db3178f07260eb811698c1bb33e2b85ff76ea9db587bfd4ce405347745f301924b2c1b9bf8708f9f);
     (0x07f36f55632465166f21a360f1995b4328b6e36857bae82623ed36535ed992af91e14087ed4b65c8441e7cf716ac71e0d3910488cb30aa41e15819a69acc763147e,
      0x022c3d34b5d98f716f9b16e42544bd098a81776741609fef4aa61dcb9b3c54f04dd1f7a61fd4d34172c72495c961f7a6ecd1468edc2ecddfd615e751df69a94d355);
     (0x1abc14aa6ca22a4508a69dafd091b84e15cfab84c08653fe874ac1ef09582dfebf295ea0dfe4f6cfbeb13a37019b3af2c0ad6059229621226743b5e81604b812321,
      0x070f1b99f1c0ef18fa9781ae8166793cd2161c5a73b5a3107f06ebec7c6b6e7a16cee8bae88caf4e3dd118ac7623303efa72c06548482acced7148abe247bc7c097);
     (0x0c215731b8e1ed8d253e1aeb91171933793b57af9f3467872ad0cb451e65c8cb43c288445efeea21da865dbb7af137b0fce4f9107a1431265292480ca65391b3e8f,
      0x1a8fc5ed086629c5f293537afd5aeff13800816353208c4420351030294c987998f676806fbcb032fe3dea7986ca4be3de2c4e2d6f878f59321f814ee714a2408aa);
     (0x1d8327b98d425adb0db5a80ab028463a8ecb23fd4c1bf85708fdf6f63ca379013d080f172e81ae8f98e7b2556cc56e54bafd4356ddd0eca7421aedf83f43c0e3560,
      0x1c629c1059732301dd4e57d8dfbab42b4ee8017523e24631f3772f327a072355fd8325292bc1d9af274c31d491b2e6803f054ae2bde5d4af1f0bab1b8d1b63ac803);
     (0x01e3a1fd5f513ec7cfe946382f831a1489c630ea5172a5e127ad5a47b4f46522606b35d1814a89399e67e40a7d84fbda45e2dace66e341ec6b618372808f9a5d28b,
      0x0496eb106b49fada14bd69322b27572699f47e4dada1df55cf8a683c2496b85ea4b111fae55c67e1f89f518ac3c656b99be495f3d033ab0ecca9915e45299200460);
     (0x1e8f8142d9316b1dfc0bdd149a2e3f6702f5de14fee7a9a9c93825f951e319c1a870290551000e64918f12f4d39893bff7b71bbcfc536b52af2a9a1988aebb59698,
      0x11794c5681e1151175e87b9a74470c8cda80b8af1e53975bac374cc498c6c6a01cd2ee492377758fc7684925af9db46267d28a1dbb0dc63aba1244969cffca6758a);
     (0x19313d2e97d591113e95b1532807a29eb39778b52a6f85fdc84331533eedfde49fdeaa36e3149e24958816508f4aebe1cd50174fd3dcd7d61559362ad48416ef35e,
      0x0878b266bfd7b1d87567102bb84c8e362df7ae75b1f41a1f98a36717ea1ce1a2e211bc14511a0395780665fcb21ba3f2b50bb3b032f10874f54e0aa7982561ba717);
     (0x10a9437993cecec57a8f0c4df3490b0d335de4279a52796441ba6d14521e2c1dd31c47ddb46b20fb35981896c09e7d1a275f14ef87b01c74a93a03accfd85ae9f2b,
      0x11312471c08c8e8cad3ca53e829d5e59932e9c139eba86d90bb93070b0343d14a2e7ce9121d2be8c3907eae733cb4498f0ac21e0908c9ff18c81297119673d8af98);
     (0x1fbb459ffb73004868b78f6fc08421be40c6d0ad6ac18cb5a452b3d677e6456fc8eb6b61be39150792b09ce256cd7c1406f2a8fe01507c61c519c6f13f5c9301b63,
      0x09395d3ba90b023e397b4a071cc668c8d4334b9c03e1c50bb11afb08763839a01b7510d91fb1a22f48162fbb25adbffc5a91671d1a72968e9920fd45a82a63a6014);
     (0x182b6d16da87a1ee3ccc44b0e08149c9ee7131d22ee1ffee80b1fa2f9dd6dee1ad10718eabbbbe3f765642e0124dc5f22208dbd57e35c2777915ca7b5628717de74,
      0x193803f62695f131a7d3bb9b91374b429f32a2f8f1f56ff85446d65ca4c34d18b38995609583d9cc4e5904c6e48c0766a7b36b6693ea00e4654e748ad2fe72f2b8c);
     (0x08893b538ab7e1472272b7f285c16e58b010b6d167abf3cc7f138637f0b0174bff2ab76e2b020cc3334b01e04ea3295d353a2c5a32b873b3273742cf209692e8478,
      0x0420879a0ade02196ae5d592ddfd8fb4b8311429812ed6f86f012f1f73b649b9c5e02391a748d493c671a7875808f9493bedd17b35795917eb2cf478ad95ee7d133);
     (0x1627c32aa2e96d7845d00366ef854ecdaa24e0c6d97ca757f3f14785d023538b808c210985015efe7461ea4853ed67247b8e3e6515de470ec0e5e3679d524ed80b4,
      0x06a71b06d776d1069634a061c6e9c391e1eb5e54b4a41d682622b0e2d26d7a4ca880a0237065df97bda8e4de106bcbfd8f1d0aeb516105bf90b0724eab612e32fc3);
     (0x14266dc35d06d2892af16570a5db4087c94cfba68159cb1b5d5c93850967c897b10af4bc9c74f007c8428ef7cafd9c9f1e4a7043c90c3d9a4c53921e686a315a608,
      0x0428a5780fe464b2a59161ba3b5fb46cda4bcd3738de3a39c949166f1d5962009ff42aa8b0b4214665ccb78b07e9703baeb23ec196972f1e1e23f45945cf37a1fbb);
     (0x069275034c9941dd3e2ff85139a69fb053500d3902e76482afd01796e63193518c08fa240950ecb4bcd073ad86b5fbe0acb8dd1dd7f00a5df9a5804183218882c91,
      0x02f54bb9c4e98ea4359ee4e5d40ee2681bd5f597428bcab70a0bff0b8d21f5749adb856680d26ea0d862d1f094ff666f6b47ab2c0500200860a076ce8248380f657);
     (0x0c66877d2d303c9e6276ecff07019b89c0767639a14f0d3d10fcb5602a325de66dabfcd45b2f341285b4501280824e23a94ea039bea9d40ce9720d9f4a817f8dd04,
      0x0457d5e159ec474c178158153f34c291d4341e4314db193be618c8d6f6e5ee47c8d9ba7ece4205768a9740746e77c881397d6b75896007ecc1013dc00640957f2fd);
     (0x1b4dd02401b43765482f14ca61ee7ac7412eafac1327ac5ee5b11b9c1da94d5effa88aa7ea43eed79882c1d980f0af80b2af9b550ac0ada8bf6a45d40e4e8c24747,
      0x0875c769ca3184d907886db69792f06cfd1c291df787c49906c431e434e72c32bf470817dc0b70f23cc93080e0431069041ff0b07581e33d96e34c26401a4ec979f);
     (0x1001d40a99a7f29936691b8b3883f797f8258c15ef5ebacb73296c6ab2ca0dfe9171a78306c3bcc674f76f4ca769ee481c6bb6063891f8c1beb94ff8cd79bff8437,
      0x013937ae732b713389ddff3cd30da0b9cf4bc38d19ab25a8774c56fb3de7462f556d97edd3a9d0bf98631d73905258b783d4fac9d22fdff3c290950b4c555748479);
     (0x0cf775efb8ede67e7719cb86291bf89afb60b3f1aac65b5cfc94e38122b835ff6de637df90663fd47d1b3728a87faaf0a126e037efe2fda5099295f2a26f3d1e757,
      0x191683c2f5f2e55bd2aa21fa3aa52b2d7803f8626f3c7aa73c5fded8901a4d13cc9f642d1b46d028046236c255483c73540abcff27968b0815fb9198d8d309d7fd4);
     (0x12f3c0fa16480bd561e771f2e32fc38c467062b0a5e18237a32df1abaab8087020b5136762356a4808d885dadd0771a46c7b9a8c58bd1dcc33741e23efe68b546cb,
      0x16b0001fb1e31d75cc77d729b9a9d3113946fa29a6862057620ce5a0c354f03cb39f88afcb05b20a2c334085270386bb999872d3024cb7c26f4b6df708cbd2c0b47);
     (0x039c4f307d8c6bff27ca86afbbc2a49a49da7b6c229664e7938609e096e0ef62451164581460bc6878d76be52e74dde6306d38ffb60daecfa7430923d5e0799fc9d,
      0x17dd11eb00ca40e805d21d43c25c30f4ea3dcd9887c882eec722fb1a19e0cbd9476a1c61c7e02a0c8104df4c1da5499b2bef3c8bcfe85bc22e2cd03f961a5a57394);
     (0x1a995e505e003a6246c389deaea56db1d42a37aedb870738b7decb14574646183cc1a4813cd928ffec794331e0b6d386efe858054f5a7594cdd23dca96dd1f86042,
      0x1d72a6bb5cee894d3f7294555e9f3df15058f51808e65e2e37025cb1b496a6fd78d9b3d5e8fdcb3f63ae54ad68d9461e467fb38981546d88966094c7dde5f16be7f);
     (0x0ee7cc6b13325d5b3c52f3f361c8b9023f8e0e905eb10e209d1c422e001ed8071d77d90ec3166e2c18fe436afd2aa7fe1d2f575a64d083d7336891ae69cc35e01d2,
      0x02c9486ea5588694d216686e5482c1f647c845d79b61d4d3e3c6b094850fb5d188611d8d88fe71beca90898043a2b66a9f590016b5774b1a8dbbd1a2c8335bf2162);
     (0x18128728cd89dbaef4f6ef32fb0e13ad72dd6bd7a05c18049a694fd0ab60b0ebe85e9b2a9fc0da809ab449f3b7132ec564d7be962669d9ecc311ffd506282124bf3,
      0x1c722be7ecbd2650374e37f45959f8e2d1ec5bb412da6a3a6f64985ac93873e85804288ba15c104a5b3a993f36060b0ef20dfd0bf66d2b226739e92fb226a0b47d7);
     (0x02840257ac9fca6814801f265d58c9ab5e4755c1b7bbf5699f97c258e12c570987f2918c446c29d4241a59279977bf7e85c354f821041e2cccb8a50161d349d4cf1,
      0x190ed005aade2464d732fdba12ae51db801791fa3c3afbb1bf02116e5e3548ef88c29a177fbc783fedd274fc8c1c844ff427d6e0eee2b3c6d1fafd7bcf5a6f2ea5b);
     (0x15d046b00411b6cedfae4b5db31cb248270c36c47fb619c8581d5cf1bc6568b36975752efef1f5b38c6a4d457a279309ce51a499a8674aa60f088b45961fa27d40e,
      0x014239afdc7e4df0c47507bda0a75c9364b27dc48931bbbf83df8fa0ce89433523f17be97a3b9fe2a10d261a7e6a6d90ed1f2cc16b961f082d27a4bee2651c1ffc8);
     (0x1bba2eb7bf6124c7014191c6989a137f05ac69b93839a023200abc82af3f46b3849424b0e7a70643ae5401d3fa18c6a73809a6ad56818536a02a5d9ecb4541f3df8,
      0x01daa76e46f44990f9090b2fba81303ef8334b08b96cdc327a16793621c01d045c5efd1125fa2bd17bf6b2ff45dda56fc699589c62bc13d96475163f7d714f23214);
     (0x116190a29a9ceb98f2e8ff7b890d8b697e579cd7ca9e60fac2fd954dae64a0d759eb04dc2034e57563aaf3ef80e513cf50f0140b0b924acd56a609ced9cbe462ec6,
      0x1be1028c691366449172384e763d8484c3544354b95493c6825c0a153ac3714fad729db16d3674dcc0f8859b301f646c4cd52b180681159336a60832a973e42151d);
     (0x0286e0f9ae84ff9a59c4629c981ed86814baf20e91f73037318aeb673dcd623d98a4456daf1006614cf9a1e35b652be13bb854364d964d5aa1a66a7d0d41bf93f0b,
      0x1c59e33615cf511572c5312a0a270edd6ea243d5eb443e646c81fdd19a1712023993da3719324736ad5fd3e945a7bf2c48f7213ea38bdf9e12c96f161889a641d3c);
     (0x08825dec0e681b73620e23c9edc08979c6b0292ab233ce593f64c4b54f889aa5836afd1f86d5ebe39862b61eb73c4386ebcf084e41a814e8e8d583693d7c2746d57,
      0x17fc861aa773aba15e8df21e51c73c24fe56f53bf25290d9bbb54a662faa4bba566d0ff769188b6cebccdd8445e8632d11e86cd2cb7024a2a5f81d406679930beda);
     (0x185136564e1f03a15de9a118766eb0e841dd7c455abb8d6208bc9bd4259edd775b452c5341e2622a3dd74b98ee14293b45e4a09a63c3ba5eaf1674c6f65c096bb0f,
      0x1538b4f8e1c66d89b9a226f13ac831deacd665dea32d55f1d4486935ab24ca395c72e3301956dc1a83a2de055f3face0e5d28ed6a0d28c0b074956f9b776c27b9e3);
     (0x167127589c6c21d3bc9f1a3b164c076831fa36bb116426ffcc0aac62da3258bc333185f19366fdbbc1682e1fe0ec84a166e4ce194580b5c71540a631dc11bcc9113,
      0x05dfaed599e8b18d9e4c35543cfe121f0f45fb712116e7f644f7d940e9317e08a2145075da58b53560ae8410cc074de5744f7f1cda4f146bfca63194ec1c75725ca);
     (0x1902c0fb356e85f86034ac4ed05c8b03e7aaca0d5c12a82a06f9760f70b1c327e4688ab6a0bea94062d1f398a4002067b89cc6706cec4436a42c2d61d20f1842634,
      0x065fc8a1c95f93cc57fa8500ae5d204e335371cc961ea47a9360de679239980be661961b552310b4f8daba9c2c09972de18798ecde8fc211bd6b1e14a22c6f23d72);
     (0x11b542928936bd08c215b1202fc19add10669f30117af4b544bfcf1fc2d2a40df22383355181794bea30ffac16d6cd38835cbb65861b244321b41a2fb22b1195b1f,
      0x158a7a9caedb6b31ef8253ddc556312822da3396046ec9cbefd2739733f383957504e44c53f10b34183f645f2f86dc45045d613d23523fa6020201aad627f04c485);
     (0x0b12cab09964d24f611e6ece3da9ad7d10f4d90dae87ca6933cf790207d4db9adccb0301b74ddc7ec8d676cf585831c7c2ee7ef9440b1a761ae9da370306bde6bcb,
      0x0b65574b9c44b21fb133d5487b85c575af14e4f16173330a947fc76171c1cb2f6c79c1f0d9b4a29b8610afc21e630a6f2259e0ff0debfebbdf1aea27fc7036959b6);
     (0x12862daf8ec23337d303834fd37104b7e7145a1915efe07b6699bbddcb5ac0edc697f80056c83c52deb035c805b3046beefd4f59c106afc78b1606f60e700944beb,
      0x12e77fcae690be7d7fcb01d80b0ff108a77d915ea1bf16d96640a0b5780530bc7e3511590283c4338c2145aefefacdea20970379871253a02f1660baf70a424536f);
     (0x0c167641e14a18795c2af0dae3b7ec6ce5fb5be86580098f7590f4f94e0bc86dc2cdf2f5591f18b78a2b0a1cfb0fb7e68436e1b266d40b7e52af3061818d558f18f,
      0x01eeb9a7f08d219055da47918e1dacb0440a8ae13d0872c755898d91455a2c21d6592ca3fef28acf991b18910d1f5eeee4a95f645946f3bbc278567f9186e0e8080);
     (0x0f8a61b05c0fa7cb706e685342d119e3a375273aa31ad46234e4db06bf08878637690620f3dbbe0c68966896687cbdd1d9dc7fafe282fa4233ce83c541dfadd5b7e,
      0x18dcb6772a7244f82eb36b85b7c517011ba9addab8018411c840934589fd4d082555a3ed391cede5fe101bee7fa328b155a9ccf899cd958918ab14269e54fb978ea);
     (0x0ebcae53ba8abad9dc68a0495ea42edc4925a3cd2490bca036bea9b9448021e0c9b3ef57b01914fb2003186baafeee8e0f28df0b25d59bf4a3eb07d356a3730bad8,
      0x12e74d1d0104b60f16b9245f6b87e02b38cf6a4a74384e6f878607a7102d5a08ca1efc9f5844896f1cf54fe74c605e78016e7dbd211bf60765bc6fe07bfce322172);
     (0x1b9f16903e9b46031f1d3ab6e856bdb4ab759e94b377422565faf510caf3a32af742e35a7e66e24c68ef65858cb3e79a14c70d0bf2cf306919286cdacb93400cc38,
      0x0297a6b1bf8070750a1aaa49069e98a6b87279f30657764ae0b930490a1786a72a6e2d20c6c56e3b215ecfe7d3402edc42981553751632cbb9cccb961319fd83e48);
     (0x1536481c1e8c394999ddddd3bb4954100b8cb7e5394964cf74efda72b012ec1f073ae172e9a96347b3aefbbe348cd67eada08a57ac8c3a067aa9df454a9c41e322c,
      0x00f347c243a36d771854002c6b08ac3861a287d20697688d23e91e986d8b045d38e2a654f28b466a4110c03527275508e979b948716e5b8e2bfc4d040c612c56632);
     (0x174c5edeccb8ba70e5c14c1bfe81b1ac6eeb5128b5a845f47504f80bf4f37d1718cce1e0fb6199159debe0c61536f3d0936d85ddb8a3b046d6de271304f6f3eecc2,
      0x0743160a4005ef977b84f50daff136737e16c18337bf9d27a059f3af51bc4fa87fae61e2df45e1c8de9697f321e3b19ce6a60531695713d6ec2e5bb4f8a4d1dea47);
     (0x1f0d26444fc71271be6faf809e1a58b585e5fe5d73075f47e173db62229685950fc1b4b37dc2730103d4ea02d943c8d65bca2bbded4af038481deee5994af77a396,
      0x04dbbf9e4531e2c9e64ef51b6e279ae2e60b84ec6cfd53612ffd0b84e829a4eaadd84515fe7ef6104ef00c80b472037e9a3ca65e7236e21b22aabd10052c25aca8e);
     (0x06c0628bc538afc0bb593f151b5b618a43260bb57a355627c69817ac819bf43ca9ef102bccca480b69a07f5452de94dd14d1f6b8b8f24cd87bd83ade3d5c958552a,
      0x167f5c5d5de32b23fb0fd2f6fb5ba4a0c81771cf4eed22fe02208de50404f8c94e86bbafa4daa5e89d85b6c63e4433f1ee44332c4b49f755b8673e0affdd0d3160d);
     (0x11613a25beec9e404e9f29042a01416106ffd37d729d08a9936001f8a2acf7c8d36b22ae05ba5ed68dde38cac84a093d7e0998449b9472c019c7eb2a86c73443765,
      0x14ac6154791cf466af176cfd9a4aaaa44cc7050c1d9a65c17fede28de0b7edb86092a302f856e336ebcfb8b159019aa93d0a85c88fae978fb1a2590f44f22c754ed);
     (0x108f3c76cf7ea1f2f5d9e18a0a30f4e931920f6375c3ee9487ec930ae8f24a6559c1775b8ab975b92438250636710e3aad784d5c6e040ed6b0233f0075cb03c4860,
      0x09b821f8845335116514e23ef4eb6eef8f37d64fe8a245859dabb844662b127775c966465591fa6689b6af1dcc8e79a9d20850c43ad611f23d78c7c1c6045e98b9a);
     (0x176d620a68072c49c375458449366e3d1f51b7e4e62ecf905eb8b124543615bc1305944bcc2cd42f870a77488c01d25572e0a67d388dc5fc94416311900b118fc06,
      0x0fa1d375bf36952c9a86f32d0a2847add937ff4a8cafc190a1e8b25bcf4ea3d9facb16bd74557e42c766f6b06706fc373dfa671a4f2c06fb7d11da64c5828f5523b);
     (0x06eddbeb7f3f29b73eb674c9afab9bb739bcc49b787690aec07bceba29445fbc8839c0ce613f14513dd0d2e2811d52321c6c3137fa8e01e1827020ac29862eebf01,
      0x14d4a3d65139663ad3794074ae6c61d23405747a94b2ffa3e12a61e404d43d7b5fd4fe58f04a7e6d4001a2e61e166227287291bfecf05a8ffae000442626f1b75ce);
     (0x1fb93ddf4cc68417e3ecc46312deb50962fe791908cf1122e627963acb94bdccc6fcde5b516292794587a42e10fb03107caee05fc5424e9c3876f0f690188ee68c2,
      0x05c92897a749bf2377063f6768a9cadd1fb2370a1ff9a9814c79cbc3e8b0c07a002cea1aadd994dad7a7d1aabb4113fb8c5e280c204968c6fdc146143d4a844f00f);
     (0x1d99a0c77bf7508b16604ee53fd9218cd1d3f582f28d59eaf143c1eafd592706a5c9252152c2d08d6f2a80bb39ff09a77f4fba4a2e4a16d48328f3fe9d36b982370,
      0x1b8ad23a36d67632aa2b42bf8b25cfc1defa57848e278ccce9bdff7a7b5241de54977f93b807ef2e233d50a7847fdf753ca8afc1829849cc9248782a879bcf58227);
     (0x01d3b514860381dc400f852024106e37dde74e03e85efa0626685133d6a1fa9caa36218524126ebe44ca9c35ef582342e407d7a1a59b513848924638ea85be7c75d,
      0x078f5bfa92948da0b3c3c3a504f91a84e848b792e6dcbd272e67f79dabd18e5d7d43fc1e040395f73a74be686bcc8aa1dcf3a70fbf2acb71f775abee3089fcda050);
     (0x1c71e8394b14f5ba50e2a5df77a32aef351bcc9ee0268f2fceb73b2b9c3460f02345540124f5eda0a5105e7d0bd37ebf73b999b60f5f3011a35ae880f616b426a0a,
      0x1df19a47c507e1277c9626a9c4d12b290436ba81eb177d4bb4343bfd66add153912643a0e3cd162ff799a3454befb9930088012a1d1458ed349c86d36299cfbc379);
     (0x08e7c35a4c3b6fb54912685e073b0c97e572d5de26ceac17a2fcf8a52cd44c919aa0fe38b10ecc3b71ae549a7ece3c0af5575d90d3f3f43636ab999608d3fa5513d,
      0x0cceb7c6bf9747485ddfe33f387ef367907a42d7d6925e736f69c2e50a833a9f568f752b3ee929426ca3c18c659d83b21e486138c377486c6c65142aa255fd1c7bb);
     (0x0f03a62c37ca016de308decbdce1f6c611e24f2b5e10b6395c6c74451ac8cc4d05a3276c119a4c3bdc7a4d8494057b7d55ca423b4e7e82c1d18bb747f02a008aeef,
      0x08760ee006aed55a20ca944d104890d341b7d1775c4c9f504c6e5f42a6b94815b32f0d197a76db4b3938778e0a0f9361727774776da9161bf50f4baba1992c90e98);
     (0x0a37b688ca7940d9932eb4ac8015b4245ad715b89adcfda3db8fa7c7ec0657d651033e93b048160fbe32a90d451394f15c15c481f7632fb8aac5af37a4e65ef2a3b,
      0x0ea788ac6acac2238beaa0b1b3eae49da0eee6332cb6e1700e8e5676bbc4aa4fb4ec733cb157c2b02d86cad99507ea0b5aba5680f4008c806df98f89100c17af2fe);
     (0x10d376825a7269230d27331e9db15adf2a914f8f7a21f14f7a38e0f6ba05a946377c175251b395ec1b3ff781c6dc4801b3524897de24af9569d8efe67ceb4451e13,
      0x010a79320da1c666f065177545258894cb264f49a2837362601ee4857c735fedb6f0eb8b6052c2ce74671e4b7c3f59c93d97e6d0e0c1821d344337dd30f4eab851c);
     (0x0e7b8454d0c2fcbf75617d53017ad18da22196890404873b887d5968ea33da6c2cfbf19fa81e3555d536f682a74795f4c9b894f4710e5f03e1f7f33cab663db5d52,
      0x1c953f1f6bf709105d8f5b6844914a8f2cf7dad6a52ec8f4446cbe230fa05e40727a11d904a4afa0692428e203142d9799d880f32719848c51453ef68f87448b094);
     (0x001b89c3e985514cd1e775be51b92d5f07cd375dc0c6644c843183b22719b76aa6b90c66bf3008fd22b0da48fcda11c079b48b7af96aff6054e1cb7662ecdc5dfb9,
      0x1d44173ebc48f9261d294c8134a7ff98e0f9e21bf3fa22b443058f82724600552efa6e28655ecf10fabfc8cc78d74bfa93a47e866167136a26a56aaf2f0aad73e82);
     (0x11deefa0f847845593465fc7c356ee8b8efb979ae52cd05d65cca1caa7b415413915fc0c9d2db2e342e9526ba2dd29bd0ec32d9bd5a23521438233a902542e021dd,
      0x1a0803e05fd2073bfc37d73e29e7304c3a3fab39742c54241fc69ee63679cacd15c80b495511664e908b1040993866165770eb41a2e04fa299e82ce4333e9340caf);
     (0x121fd6ef75095fc3fa46ae2de88fb158a1f8da1320dea3e4752bee97a2b774986bd86d6ad63f3505210eddde6304e5699671796083db5b18f5db7b09896830c17df,
      0x0f61e970aae842fee0800edf1c71bc66df9596e2eca3de93bde8bfb74b13d7b663cb8feef7e3dd6819f0c7f82636ef36c9483a63593391f27ddb6e464953b2fe17b);
     (0x1b612799ffe5fefa086218de36989f0a981c4ba6dc6e637b9921135e797a6801cdfe10ab458c343afafe48164eed13a1c61b139ca8c2fc611fc0fae086061c742b4,
      0x1d35772858676c7829b3b00d1860c52aad2657c3a293ff83fc7917fc20aa1a12c2527b0a890e907109dd4559e7c6e9e3535528e8ce52a6438dc81a2ebce15ea0739);
     (0x079411fb6520ba52d1075067cc62d6b633d57514b9650b6c0f462beffc40e89084817bb3650651d90cc6467f18cf3a1779b1b13e6ab03dabc838aa3476efcdd88f3,
      0x14eafb5c31518047ff8b54c6cfbd2f2673f5ad2d1318e26d88783d216c0fe5116253624fab1aeac87484c217fe2c648a601d5429e05327916e636847c6bb9a8ae12);
     (0x1dc7fd62e6590d9fa715e7450290abe27b0eafd6b6e7d27e6f977317fa284e752b5e3c5548ff89c7959ffbcf0f12e469fa89be8ab9ed844228acb1dd840530d792d,
      0x0389132cea7ca20eaddda8e26b220f876b2529b92a03b600acf59f3b61da81f327420bb3bb9b6811887539e1913e88e70bf975513b8587c1f22eee3430e70ad87ab);
     (0x03f083b1bc269cb4f1031e1a369f5ff915a7a487406f63a56ecec7365a33377faef2a2b17dc1f0222874ca0ed06fe3a45faa3946195116f7ec3b78fdad1ef0d8b94,
      0x04778d17d89242e504b6ca441b17a2135ce12128b11657e6192a579e60ac47f7c9adb966664eb9299c726d3c2802b310f30ef4094f154b9437a0b212a273b83847f);
     (0x0f44c266b0d3cc78fcc84b366c8d3e17af3cf92842cac17c07808ddf063e5572abe64efbe112d732f7dc004df076d6b62a57b58035191117719c790f4a9b002c6b3,
      0x1f49144adbef46f3ce16abf9c5a11f3b2c4f9e0458467f61448b608d3cec64feb9f3c18fe0b06db746eacae4ca07e6baa1ec7a5a9d2b36d4cedf229752389077039);
     (0x1d4727aa90e29e0c30c037e031c4669c27dd738b33e3ebfb803d07002caff6f9c9bdea5eeca277e1e20e0391b9edfca251acdf1d2241006d7320aebf7141ada39cf,
      0x18b1b2d469a1e20994d9e63920d7d9a814679fe7c6cea4fa24cea783ec0a90137e405706fd240d4fed345f065c47d33ae06bb65bb2f34b8bf4102a8fb8a4a31421d);
     (0x1718d004ca953b5597341833a77b145eac86473b3e3a53b1f4a7ce8ca72283c3136539444895baa5756f038e761b8bc50a351ed7e2a0f4dfb21cf47830540438917,
      0x145fa92272c584a275df9996070a56d1f59a3190d1fa973c5e054bd2efd7cefbf38240761eacc4f14231124b2d8eee15ef0ae2395370d29a596523852ac27498b41);
     (0x00ddf3cd3d324a23545c0b31774145936ebfb647a93d0fe49ac4e1bd5132eedfb9cf22fca5ece4c467f6878d926d02638625d6ec788495cfbc0b97a23651ca0336e,
      0x021fa5bada89bb1864783687f4b515963afb78202e35066be6c21741cccb0b9c92fffb743291e7f10dbf34b6457bc3d90a73a1632967bab0deb7606757886936651);
     (0x0608304315dd45238e310eb2fddf2bda4aa141849dad34e9070193aa09605f9ac0fa2c1b13da74681b402582dcce444cf57ef214ee325287afbf1e18c3a03e111ed,
      0x19a1662cd560fa0b8085af9f204d9bfdd81f7da52e813cf3d55ea96158515e1917cee7b1ba359db0453fc072e0370c60ff2a7f8f69f9ef5b89d1cec0e8c53465b69);
     (0x0929a36eda984dc7a58522b7ec8902696098be0c90b708b126660de4c438c3dc032c45dc0f06933e4003cc87cef8a6f6563089cbba477d9d1eebbc011a3469350d6,
      0x1e5f7f5e969f381bb89eaa44d8993e25b2262c4593ed77be00f8748efab2a57b3d1e5b59fdbd5db5ace050b36a62c2c78e2a2dbf9b5ce7eab4f30d5152f62bb9062);
     (0x0502f5680822fa670e57480e83ef90022577b74a26aecf7799b026ee8f5e21546ac013d1581ec30c8173acc6b3dd9011edae73a5f8a6953e9548d457b0317315b4f,
      0x079e9adfabfbdf864f569b7661cade273e6330fe87afe38f969ce6f587036125714f61b4bcb8c36dccfb2f86bfab601d07b53ccc0a78c150be2e7f37ec6858b0d67);
     (0x10a32cdd54ff8f6b9e9f200a8bad49eddcbedbb610f02d8ebb69b9067a972312d80dae302b6427d4a3feae9ef0e740950e59b233f67c580cbe76f555677b5260248,
      0x1801e048a4de4c878bcb6498ed546d99710ff43410a0f7f5c162edfdafda9c6afd45352db2d7af2e22c98eed8f2f10c1511309fa278653eeb64f8afbce361f5ccb2);
     (0x0549acb1890901d6d171edccdcd657e237279f168e3f2c143c210cd14b4341e325708502ee0f175c1c614533c1ab12fdde5b420f884b4ab3547dc031d33bc908323,
      0x03096ca13d3b3a33f307f96eed673f636848cde219365b5ac2986291b41f8652461b25d51dd25ffa5750cfd86af65f0364c4afdc66c3c3aea560f6b99e7ca112397);
     (0x0bb4c134c940abd18ff347a0c921be188e1be99d09b5203ea3e6f1bf2b375b0bf09c754fcd3edc19723366386743136fe928b3731ac5c97835a48fed4846e223e5a,
      0x10bce5f64faefa9330ae823d04873a785d8c854ed3705afa9bb719822fed7988be579489034808351bc7f1d9608a4c860b96d3239dfc426e889766042ffe0748a94);
     (0x1951a92a48ff895a702f18d3d444e6437324543e553171d84c5f67d2cf76ed77c8a8d00aef63c71f1c0c9966965cbc0e1fc2c40c693302ddd9c54b948c1f7eeb242,
      0x0d8342a5b87c36c7ba36c0ba3dfeb22b5c6c457bade6816372d6989c7281a4774fc4c99b960f3a652ac9102f23c7b735de7ced93102094d72b784eaf2896adac5a8);
     (0x18782a93e32e30755fefa0b57eb56cb73deae32776de37acbc1cc02433f81f00847a26e47098d193ca39e2e2090f5cebe4a22d6395fa96a99e1ba14a797b64a7e81,
      0x19f8acaa7b04b8e009a628470a27aecf6061e93cf51535dc84d0384f4d28f94077f537261399223621551f092757c68453d7b86fe867388adecf2977f41768d12ed);
     (0x07e732ca0ae77bf698a265394a5efcd266aa08d319aeb6ac1fcc1b23993acd8582cbce185eb97b1b0ebdb1000103f719a129aab15898f9746441531bebd72f0b165,
      0x0579dab04ab72a8574e0f2ac530edd43627e7f1aa7f3263f89a361262fa77036d18ba8a5a5d1ba7c4441deafeab11a2cc71d82bc8d6b4b1e4768071b8de815bdaa4);
     (0x0eba11bbc5e1d925286d6ecc77525d433a223aab605cd43364339d56d491df2df62fbf34c8c8dfd819b66af36b4cd92550e0fec9889b288f7a8db30817eef31ace1,
      0x0d84412ba1decb7c9c5a7aed19ec92e721d231e86f4ba1e23bd8793f41a141317959d7e8a015c4639e154f58feea5d26e0f98932cd0d70d0cfc78c8fbaeee2f90d6);
     (0x18bcd1dcc0e9ae40f3d7228fda35b2c441cf4e8d4775bcde2137b6e2b0b7c71ec69fc21243fe81e409ae542991c91ce8b7594f4eab1baa8d4f478ec8df3744a5b79,
      0x102b2a5de9a0682020f0fd9b138c0f9332d9700693891fd89a5dd8f9ba0755d86c6b967e9412a8594d7a70d92cb97ff14228cc1c052ac6dfd594c3a57ca089e6034);
     (0x08f6326242dbc7d8bcb56cad520e77fee187ab4fbbd9efaff35b52328ddfc83d6358471c6502884c55fb2a0a93fc4ac3bbc509ecf5305910ec59c25d1837f396368,
      0x1b4152e190ce3fa9db482c02c6671420a55d4d938955f84dcfeaacb95adfc5df6d3346fd8ff45ec653b798bb225c31cb80d54cb0acf16785c7681991fb66ef89f78);
     (0x00fba87d71698451b0ada7a9d78ff5c0b0b1ac49547d07e329d1f4e53a69747961e171c39e0eba3f6f9eefbd203844be583e6bc008d5a5e338cd624075e032ba7ad,
      0x04ceae7c9b13bcae4551b3c3ec98981e9a1f4b391995ed8d32ae6423910f807333424397d12d435ce3b3d840a4dd5ae22a00598eb1704af2fd89f3b1777710540f9);
     (0x0c4f59d8245e7b44dd8ae63bf4d3f38d0345786cc97bedd13865ebb408753846ac7563ffff91a67ef7e4257b7c1b4793a07aaf1e932168f86bd9495d11e3c691f82,
      0x05e7601006b5ac06109c0ddd16f4bb1c8693198755aac6f3f2291063abfb1fffc1791f658db68e2d8ec0865c5665b87de46f675a0124937826cb2bf6b69596ccac0);
     (0x1642d91dcf1542ce1b908f80cf0999cd5d3df7810c810caf15ab2a09efe7f84a7197a52fc7d4be0d50a76e76756c9486530dfe09dd23e9ea07e852e0edaef7b140e,
      0x06d0de7ed69911f7fe281c530209cfede8e0698dfa95749a1de98edbcd646b877f9a162536e6042bf0d46752a5f9b3787f9b7c4069430f7673f24cd316d6a2730ec);
     (0x0abac77d857dc39181e6feabc13d0f0258cde1e526adc232fdec68e571ef02c368b692ab1e553eb308ef557b60c5da71ecce795534e4c5d13c2cd9e6e338e6664ac,
      0x11f8248e858e1371581d9e701317ca2dcf999333abe608b614c9de308a02102bf75ec1d9873fdd9679e059ee917c738fdf52eb47a6accff5fb3eaa09314a3b893f7);
     (0x156cf505fb864710ec02e0ac2421a614e181641bf25685d362555081502e64ca6467e4bdc3fee6ad41d865c5a6278af453099fbcb6dd336929bb5c4269843b5bc44,
      0x19f68611af2dd11d1393062941d715bf09827b47492be9d85f9e021104a8196f9b840c3089b438ed6a6303286e20ee4cf2bcaf20286bc2f5c8f41702318b1f7aeee);
     (0x1a264d16a58fbae29a658ad9eb8afc6ea6654b5b737f5c7f31a92bddfdcf2a9f3d63eb176ab47e518367d0f7cdef689b0efb841a6b5aeaf58097f1bc46445abe399,
      0x1d0c276a070c7bba76de6a9e0d8a0cf963a8f153102d6e3a43c45a1817e0d5adebfc49c9b7f8fb70a76392a2143b23e2b71d26e1d17c8883c31b665124d5c811e03);
     (0x1806e06c7d32e0b786bb0425d332feaffb5699df77efd9dd8b05c641ca09406d1febabfc1b64326ef5c8559ea5a8f8fe885e552c2156f4c58959456179aad8a4d7b,
      0x15c73c61d6a24f2af04100951b5d9e98488c3450748ceadd8a20c7ef2096c4d9ac3849bd80a3353728feeea51f96be8a36f4bedea992169c00ab9edadf0da65ce49);
     (0x15d0bbb2b91de1bbecb6965630f58cf229754cd7eb1eef0b0b2c6ba0eea0365b3ddc04c7d95dc37c358176acab27248c3dce2960f40f28d504ebc2c055f28e63a56,
      0x141dae42f220b68e30c97dcd07c0e975af73741829e242b9fed02eca666ec3935ce27bcdb14916780864c1efc177565c6f93c19d555fd045762bf7c5d7af4032d81);
     (0x190a686f7a9c50b8608366eee787e83bed6ea7dec76ac7e4635ae423ed9690777178d9cfeeaa5afa9fe37a412c0b8c9499670f99152c60657474d4f157e5eb15b9d,
      0x1d09c63a531eaf0b0515d11664b61f65cd3ddf7070d8f82567e2978b34b109ef35b11bdc0bc01ab3b9551effea0a61f5d0e7be856989c911f962c29b3299dedb4ad);
     (0x1b7a1ac6b2d8ece91a46072d1e587b89fe56993a91133c1d91bb29b093fc73af315f0fc621bc6ff805fe5aab803c6f2d309b0a63011ba0a707c7ad682f94953751c,
      0x171c3cec9fb905e576d47c9f28627fd10d70be2c0ce690e866733767e68308e665fdb7dc1c1780e37e101b532e1e7353ea000241877f8961a3c358c5d9649c96f57);
     (0x1c3f7357491018e957d3fe9ee4296ae67656b30f10c1272979a263e6fbb8210853aeabcf0aa42591617911c8dd5287aeaa1aa6988c97607e7421fe6f8760ed271f2,
      0x1943704a18fbc7b4c648eb6b092b3175715191104109e17a5978adc38e9dd3d6eada83b8273548a61e70642a4fe0d529ff8c48a9e28749ec62cbe04e5afd6dcf179);
     (0x10b4943546de31c5bf4ac41f5349aa207711b5d5847e07beafeb3064aa26eecf1947643a93602b8ac6ae48b8528a34c4fd67d7893a8456fc51df87d28619912c7aa,
      0x0937ba0afce91803667935db48fff6adfb50bc8ed941acdf5973dedd3bed8bde60bf7313eaf59823c9fd5975e3531ba5f780459703241b034b529467bc5d3e7d928);
     (0x09b231629e39be26ff48d949fe8d4bdc2258ae034cfb95156859d849a06baa816bca899a56fd1e086476cbce7df20c46ad0af13527bb38d1d4413537a801d63cc0c,
      0x04324144534eee2f378f6e99328d481871abb803083ae0c6cef02cb21a6da0fbb466ac1d47fe8cf9b39be63d9e070af7e5bfda864d67109a35f0598a57032ab2ac1);
     (0x05ea36aecc76e319e019ae9fad0bda1875328f137e48c1bc025fcac54e4e9c4da709b895263a59a77950a3445999e0064928a15699e550784a00cba27aa2358bc32,
      0x1295a72b4994fce3c6d55cd8bc35e534081f5c98d490c690e3d056c35c0d395f69bed449158a3e6030295f829222afb0b866298d03ba18460ef7696ece9c5ec7287);
     (0x1b8b5dc22cbec845f7da3b36e5733472c4aca6ed8d1aa13976dfae212589e42eb24f97fe9ad7597aff2561f25d75e95dc54dcf09eeddccda95075c23adaae9b1ddb,
      0x09a9f7e950007441ef63d2a349ad0326cd22e40ae3d7c4104a58143b03881e05d6a34dcb06efcb3ea334f9186adb70ddda7924e49da4d0264ceb85d011204b5c2e9);
     (0x18a6aad7d2a7e51177d500288970b81065812e34b640068459590f31747ae94b510914c25ea83e28b8ba739abe73ef6771c5032946df916c3806618609bfa754e3a,
      0x03f0147017f8b4b337bcb3e7fc5dc4ebffd83ab34cf223c09852d9c096f623d6a807d295313b5999a174730bc68a3f2b14e5db3c01ddc65e464e173e1eaff950058);
     (0x0b9d9896c19229afb80b73561522ad432a1af1a81b82ddc0896850d96e4e16f67f16106e196616b6f5dd6a919b8ead057e1bb54411984b1426d3caed15a6295eb27,
      0x035d571f2ef695581e0867b2a8f66b0b28be1599878c03b4e6c982a050f6929c2a428bfd383bdf5920694531f26530d00e67011c0e231d03f552f6ae7307382bdd5);
     (0x0e5a3e9362fdf0d4697b1d4b3edaaf9570aa024ef8520743f971c01297a1792af47037a9f4c86b42ce67bb9e0d3b8afd49cc2e39033d419e26241bab4e3f26635e9,
      0x0a98af7a4c856ac7d3ae549054005bb1dda8fc60af4858e3b5fd8d0d0764ffe16eb70e28e1c3f61a3fd566ec72cd740d49a98876945fec68eeea6a7caeb3fce5fd0);
     (0x1bf5ce3d24ede8e81551bcb532a068ffb8f0a7dde7ef87f236a7d06940270d92554e5c42b76b1a15d50e06adf13ec42221c6007f7cf8a6f0c028c563254f6cccf0b,
      0x03545bc4dbb8b884273b754e2424d9333ecf895944528a4c73664e96b2c017ccbe234d9e5fc9c9fca2e6d5c6695695eec415ec0c7ea73f689d55ab2f928583f2db3);
     (0x1176e2f09efe9c7c512954144b61a8610400181ebfa50f188830f916a5b4c87f674aa194b0ea4612be62c765b26d0d35cd52460afc648cb510b3fb2c1cc0a2a7663,
      0x1179a11c8000765321cfabcf7069c428b379e30fb19600a7745ddfcad467aa6284a3e8a1a588c23f0aaf0c2a01bcfa3ac534d741d33807df18c4ae3951de727751f);
     (0x14bafa49ef79e6c27940bd7ca557879b051eb6d0b41cc6abb7cc56f292c50359e83efe086fb66cc087243163641527567f376ffa8bd4bba0f308cd53850198ff712,
      0x0009d4ba1412c2cf453525df7e3e25a8085fea7f7cd0bd932dd27fc1a52c22dab388fac6782eab418deb824a104d01443b59dd3960d75859907f5f70e4444229785);
     (0x01d726c6a9ee2dd6fe05062dda27a646a8bd3510f34f03edd5dded97ad40f20989eb0804652c7daf2c983a7591562cdfff09c2d0d056bc057ea29950f9aa0dcbf26,
      0x0694a861dbdda1d4912a1b43c781a15169804df79b23634b401e0e7f3ae409d686a2753ecaac8c1ce7ae764d538517238a9d623b7f62fb9eb3f6bbecc9269fd7ce3);
     (0x0bdab5e8750fad8b6c04539e1acac136df98ba60776852924fe092428d56bfdd54f2d416e780b7d6c2abd4c672ae8fede5c1b19c204e3d13289bee8cd1bb486270c,
      0x1b19afd13681dda4d6b40d55cd656ab0b211ec61d597428ec9102029b92e69f431481f5f9a437c0d5c4641cc2dbbb8eabc2606ee79b32f0a235f19b9761b66ffcec);
     (0x117964bae3e5ec209e6c1b71c1d79b8e5c60d1ba1fe5b283486ae268afa389ab9546c041e9adf60b6a933402078efb741ceddc9bed13abcfa4177a6152bf63e6520,
      0x15a9b9b3e305c90e7049cdb5bc9812c33d39c5d01f4cd5cdbad963a3a586fa76b3aca1d9798add1c37efa68a6fc805ed697052b7e5d3bacac0306dc55ebbc12d4ba);
     (0x15562da4103b4b573e5cf8c2eb80bf11339b45fa2534d2dcc786409a51e7ed9ab1b872b2f4ec0b6a238b1f4ca95d9bf2441e262aeabe8f071cb03c72af5d60f43b0,
      0x1cfd3e6f0c065937c17ff9cba6195e3027ef92b6d33550f784cfae9cbcbeac0df77f009c0f8f80b192f7a9b67120e18d2674052a2304027d956f51d5071674ae120);
     (0x11167c1078e4658a069f3c8fefd0d0999933d7e7cc1667370ba9203d7963e16aa5420709a46ff176f5a1b51721609d99ab9a8eb9f8ac2dd2996a79a0b1e8526321e,
      0x1d1b802e64ad854702fe06b20580fa5c0a8f978560fa25f3d9ee931b7c9494d84787493a694af6e1a3218ca9d77663546373b4431ec7abdc515f825ce090545fe1a);
     (0x11e5897ef12c120dfd4298b45afbf793da2a6780b55182ba0459480090c3e41838a7ca0af50024badcac91ee17790f165ddd06f179a543345e64ed0d9138aea195a,
      0x1e189294f1ac490eb342aed63020c5fb9a49fb1d8513290b702d8d2673c1693d7921f2ac012e5f03f0923dd3df72f53657937912f75ec570cb8867517ad3967b011);
     (0x0cbadce74df357e42add0ff1e2bd8c9e8de4e7ab4dbaf1f01bf8222cd4d45d6cef3e2d8c740f0187a082837603ce15d4282a3ba8bf768fcabf146313bc2fd0f7c44,
      0x0ff1975438597fc732b83434859b6a7b4cf0f1e4303fac7203192515f911c1b7781d7e6629631b4ce967dad6c3d7508a782df26f0f47faa17aa24a3e3295d39dfe1);
     (0x1f37e30348df862694295fec2d52156114eb713a80f75011f19e56eafe977dcd9f4a9ac5b3c3ef6ab2425f9edf59e330c2647dfae78ae651ae252f0643f37200c30,
      0x1effada71e213037555f69ad67a086cc9e8690d29ec0e2bbbc1a70dfb7a63fda4804110b61536ab0c28f1f38895dbf7f576f1a6166722ed476f2738b4442d51a98b);
     (0x0e764e3a756ac71b849ad646366a153d9c9a4daa89af86bb45f97f9a4b09ba8b49d062d464d9c971f24e3dd62e7ef0b5bd8e385bae18d91ffd6a3bbdf8ac4734633,
      0x16a73553c21101165136784d0f8d89022b36c7a6dddab43deb002a96a3ab970437a25ba30e68ce5daeed73f191ae06186bddd6be0e55d62125cac9d5e7233ea2625);
     (0x1bd7ae6f5b586235d0792c18a5e1fc3ab26fa47e12b74b983455167e4b67ba96766601d900fbc10cada715113b8c0041119d7f7d07b7d0a7518185d43565bba537a,
      0x17ac597e7d27ed23924302a8048bcbd484c589a884f044dae9f6b3ed5acb0fdd449acca9118e9524f351bd225369a2125d91419c0df1945ab915ebe6ec092153476);
     (0x01a66808eec3aa9bbccc401cafe03855c0a2963edde42f311c369aca99547c2b82d1b0981f8ad096f7b6499dee44be3d39db43e0a603c1389fcbde8dd73d4da207d,
      0x1bf4b5e65544dc8cc7556240c03d933a3e13ecc84fdb3a9c17ddc5f35008e93673cea465d07e33dc63c0347d0c0ac9b3b95f3364b6323a23ae674343ca4d54c6d18);
     (0x0bac4814e862ff76442fb2223afe5193b55ff0bc39051b8294a7d9a927688f40b5c2b0c3ec606427933d9751d2fbf522a4486372a754233d528ab9508a9733fe036,
      0x0243c4a22bf61d3f7e87b024bc5f88404de299640c48fa0ae9f428a5da20e68199fc4190ce6603df5da2a9d4462d4b59cf0e35082c17c4aaae3ddd7a51db4e50ca6);
     (0x0f2806f8616248f719ed1f09c8f364f624a3615e4aa16248949d388eb71b61406b593d1bdb7d544241cfa2d1489aefc5cd1f7acc71cffb2da636c379a44e49f96c6,
      0x1ffb96057c7de5856747f629b278d454cc90e8dcb4177697d08147a582be3c2074d3cee099045c9c02c1a5b4bc4ec6234d80ba1439aae196bbe275c677174155678);
     (0x03aa5bc176326a06520240a1bb863b17b1e3217246ac1deffe4d213888ec0a3460923d04a38c46a44465925a1c45d442f5c1b54610abec98d3ae594ab7a6cb332b4,
      0x18a99289dd53457d700ad9a437fd6ee01fe3310d8af9b26d2c7e6b1e592df78b132d9c7262443c170d3a3c097effb527ba514aa68810ea9e0081cf4748fbfd03e53);
     (0x0b90b19d5f032881fcb3c224ed8afb2bb2ce5a625c1a4392cb686c5d8c24bf027539f8a6c950fd1bb94a7c3fa93b162bef79d74670119cba11684ffdf9ebb8fffa7,
      0x1f2639fe977bd5d97d1fe4ad14c1d372bba3f0e5ae65f325e8a10f863bf637ffc46ecde9691dd0d9298ffc9a0b6d843a25041992c2c03171f71f7d61bab267a36aa);
     (0x045143697f2e7c803bfeca9aacdaf4d900f279dde0eeecd758be8ac4f5a76603a0294fb01464645da4601fcad3b304a3a7ac8e11b5b65862c21572d9a5f4160ea6c,
      0x1410423886d4ee204ef9e3dcd720da457c33fdd023333138c219d375d5a7fc877024273d5318f79525fb9e26a43855855c44e2e2fca36e4b9e9ff104a6d92c66b29);
     (0x08cb7ed158b31abdf0057b5064c855b2041abfc687258ff28e470987ca9d28ad035b3eed1496dff1402e0507c4334af5c307d5efca235fbdbbf84a8423fba7d28f9,
      0x065f2e9bf7662d49a768ef46c2d8c4eee022ddbb4663ad221a769b8cbc717095651e483fb2d52e0828be4e783e976e0d4c1d5ceb661f862e285a8dfcb6b574f4f89);
     (0x0a5e947b62b0c9c3c062d2cab7a8a8db45b10215d88cc3a38c4170df3f575208df7f669fa48da7daf13de464b4df38ccda71a396ba2727b98f000817bf9efbde18d,
      0x05431725ac2033589b609767e6b84937670b4e1454e24429b59151d0c53a0005d787ee6e1724f4a54fde609129c757100ac79f70250ec0866543676606d3fb5987c);
     (0x1b880dd206ca5be01be1baf0822e6e756b928a8ded392cd54c1af4f49849b01912889417329e8d416bfdb56ff9b0c42f002abda88844160324d71e1638b1b873e04,
      0x0981a8bda4b85ad26c181891bc1c4972777f9d3deb4561ab6f0634a0c910b08d05cec89d221764076c1fa7972796fba2c66ad5a007d91ada3e582042d68378fc744);
     (0x0c708ecf8bb5d67de02f3a83b4cb6e502502e03d31ec20eeee957c5f15e28c71fd66a0aea590e30d3598ca36412ddcf6619ebff4dfc5feb5ed59aa7ce9f88516ec6,
      0x08b66482ce59be9ad8ba4361794c33ccee878df7e6514ee70fc29cdd37b37a71c6bee66d047a4a6e88cfa8a97db0e3bd705ae2f8aef2c9f7020d863abe07e553892);
     (0x0f1ec1063fd2fca8b2b1024ef8071f835f50715d992e10b6b0167240fd6e20fe42bc2a7a333db036bdc8ede09178f75dd974cd2c27768ca3089c3d26679c93ee9d9,
      0x07227838fdb126ae77ae13f8e0e6436f9d36a29963adf5b3cd0f5d79207c702cf71a27a71ebcacb54c4225a5cbd892f26a11cb42d2a1bf47a6d8736185171e02c6a);
     (0x1ba237aecc2c1e87e8bdd63701278d5fa9c62da2ac83b1749de2ef8d7e550d0d4c9882ac9c765036f54dd8f5f6405b3949c570fc4061713ffaeb57680bec2b6c4d2,
      0x16f1cf204f2a2c51c2333412007b2acb56cf39bbeecc186b871517b003de80a6a733f6002500d6bebdcd97ce418433645e77867bf910a91a10504966655a7900c9e);
     (0x119821846ea21b35b8f7bc8c4cf4b9512f7e3c682c023db1ced1e076ed4ae605d06bf0337b9bfef307bc89c89c0d2d8a18911d869f3743ac7a5467c3248a3a098c1,
      0x015ea587ba77ec1cfa2b00c2470ec20c79d585f820de7beb398e52818fe4859e6df1725c6c147bec7f8066c8951ab18ac99b5f3f5dbe1d72eeedad36ef672cef4b4);
     (0x1855736e9577c819ca7711748d0aa5d39f0d077168324283024c07f42c8d8cd84fb275ed833b37bc4861c0a46756c7458b9a3ee1e7b6723d1abd891d8f344329f5e,
      0x064004effa79693758d53df3d94422421c6de07128d80b597913186efc5cd0dc53db7c01d9162835cd13b1a2d53f32b177399a23235ea052279526d09428a49a933);
     (0x013c9f29df030b484ecfbaa4d4186e02cb302304920c6a479f531fa72a73b7d832f246e105d9f94b1dff87f36506ce1eca8f2dfd341607ca0b92fc2c4bea0a7cba9,
      0x1ccbbb3ecdfdb492cb7a1194d84ce9cf3bc20b61df779d108c3e64c7188565c60bde9e94a4dd4effaf533b5f929abcc104c2c7cbffdc663062c0914a3afc42c3d0d);
     (0x0ca3d0764cdaa318b24141b4bc645e54d2687196a11484ea836d0db1cf02b0c5660b7bdb28734ff1e8b163f9dc8b3f6222585dd1830ed64024d9e39f43676a0a0e6,
      0x1aacad2a23b760395879ff21f69330333e7740989ba9affb52c8b4c5234789574665f65276200280008e491e42094fcc3e29ccbadc0334d0a6cc065b00b67326bb4);
     (0x05789a6fd860662212655417edb00a8e35e8b1f537f2f8e05929464ce726a55499c92b9e748c426b6f749f3d110768389b8b7429a7d322c25320829bad54d511bd8,
      0x0bf385341a7b842c510a54826bfb0ac3ce73f98731ec67c816d0f8c1f53709f2e220472ac57989e1bce922881653994bfabf444d853fec8da5e1a736316009efc07);
     (0x183b9219351f3a9877f887f67d36b9cf43e1e15f8ef51a564f04a1933b19e45ee94a06d964c76c7913d7491995b33932a21a708b2f0e0dad95ce55a8688b8fb104e,
      0x0bcb3119e7e0ba402d317aefd3718fc2781b6f7773b3d9eb5aab3fb87c6b969d03ff1355414e129b00fdd7b1491ddd3c1797449a2bf74047b724b6e9347b224579a);
     (0x145192bf00a74e4964d90b40016bc3c017ce990661fc86fb315a024fa7072cf83e0d5363bff317417849d5d140700995e0e24bbed48d6e8869a5c089291ebc7e793,
      0x1cc080fcec4ec7329a464dd8b03916eaa76d7dd09e36ed033de80fbd22beb7468d06929f26bdd8da808a3fd8edd9439ca0f4c183767d0a8ae5a075b4bf978dbb705);
     (0x013206b192a7f38360b59d9d5b45ab18850b4cd02c6097258a066f448c51114ad3329cb012f70f8326912f6a625fbe4e325df9da96f961f50f0ba346a81ec46f322,
      0x1970570872962ed2c41e148ac05aa4c75717791089f37f846096297c19b0f87860290dc9fcd9b162cda1671f4e39d24c93056b683b6edc80909acdf2bb1d514c3de);
     (0x0c0a2831e17aa42d9499b4e9ccc353b704c994986adb8a667dc62cf17b584b909879ee8ffaf34885c57583217a87b28fda2ee0379c8949ee36b4dd43427d284be2c,
      0x18a3dc3df788f986eada3b8a750bbacb0c8f45ac3e1c41f0c77d2c6d4c03ec0f1c88e21bd9595689ed139de85428811410930e5b705ef0ccb90e4116290883099e3);
     (0x0d788dabd25960087065e578409950dd6235d94680ee13110d28037f594a063771e1665711f8afe28146616668c2a31527913bcafde512a3d3033f08b85f2518048,
      0x07da733ce2c7456fc2c3bf3013b90bda133288df6f67ca3433daec0cd4ae99156314f9477c29f5e6d4feba62ac54ba4db24e7a1a4904e6c1988681ee8e7953b6f74);
     (0x050b414af40549a4c773e968e5637f766a73ea47704747dcbb47b8a9cdaa171d72619d07d39c2d17f9679ffd0779726c686596d820e0760f616680918e23b367971,
      0x0085b7e5526b4f20ae15b590882e0c3cdcc2eba1e793c12dbf48cf0f35bea04ecfeccf8c2becb18abfee7deb4f23bb9a6144e05ec090d7321989b4bd2b3f4985c21);
     (0x19ae85c13367ab23c504632bed3dbcb1894c546a0f35b771b1f3887d7d00742bf6606bd2c8a8145814ea4d8e4d09a28a74e8c640d625973cc9abf9b07c78d74044d,
      0x1ecdac25fbc8982d938895a41b97765c983b150a345c9202c4b3747247df57dd00a7e392727b6dfb7bac462dedb620b29152acdd20f8ccfc8e08e8f327258ef5d87);
     (0x1520d3db17c66457a4a793b83bfeaa3970dfb0cb9084fb185fc2e2f0cb6a1fe1a79835acf9917a687c20389f9d125e58995640084315761d3e28959ee0f01f40e52,
      0x091bf9b56cf98c85c787e93ed2727c0fd7486001990cd7447cf2def4763189bef783797ce91fd8ffd172b8087a544aaf3507c982ddbb58b79b40d5b053ca61a37ed);
     (0x142bf82eadb0091b6a22ffbfbe4cf502932b481c73623f9a3b5ecfd64937a4be3dd6843049716a9e331bf849c60e0efd12fd93c4349ab2a8f6a2d095d5d50dd8ee3,
      0x03f6bf72fbf9ec6526c4d1969db1809c2b5dbf2afb79e59eaa44fe89bc365fcd2e98bae2525fda6bff36bdd62b33b804131a493482b618a12121c28e94b6aa84b1e);
     (0x169f0e22dd11c068db1f0c43438646d264712830aae72eb15dfb6efa7ff9efb07185dd6d93a6a8e57dac742e6c8a7b6127611cb5cf6159e8b32e1073d2fbb37465a,
      0x10d5ac2766bb59efcf2a2acdd7cf7e51c38a3b266a80a6f72d9a60abb52a869c5079dc74b04a24ae6504e7ba542d60f72206fb8fbaa5c5b340f01d823b23aa76423);
     (0x0c20d561960a742b8e54346aa89e5b8465eb58c512886593b8a53d2f7584ab49a0d0dea0288409794fb09c5b5275cbf50bfa8b177a05b4621852c90eb9689bf6b54,
      0x025bd56888cfd4cecd303b1370b9dadc1d24210fd01f616ebc66d59270ac0e4ea4e364676db8077b69ce4fdce7e508cf68e4753e6830f4fe976908771db044b9a04);
     (0x1c728b73cebc71290ea21adfd1bcc973b00ac54e6a736da2297bb3da7b7078fc8b94338a0fb0c0698fed05fc5ddd4d70f3888b861745f9b64e5bf5157f2c513878c,
      0x19df3f4796a90457c3aaf3794abfbe9af8a2dd7743d186fe905b4416cb184ef8cd4c0a7c5906107c6262a68dd09cb0d9d75ddb879f8be4bee7b9b228fbac2d2ab2a);
     (0x053bbb5e7f99596fe6c0690514c42103dc1c6155c614d3f4aac866de006aa8702a8d5f77b5d17ef8d092ab5d7be5fb4bd7559a956ecf9aacfff335dcd0efbc54f31,
      0x0fb9f298e0ce218756371592c2e4f15441e11e8587b2a4772025968b63dc7bf6e62c2bf0a055d137e6e29dede36e378602ee3aa91563cbf5caf26d2c468737edf5c);
     (0x08663d048aa1f2d76a932173fe961417f6feb8bc4bae252a0452f911c7100612673d8b924f437957afe12969af56b69e54c6b60a0843d9213a32201e82ebea4e2c6,
      0x1df315b0a8a0c6e3fe6094d26ee5a1aa68c9b46d59f9988e06f1aadbc286a750b1c364339aba46feaed920b2e4ea6af95ae672338a888762ee1b2b8091e7c5ce841);
     (0x0302ebf07a01c4b05453454d5502fa11d61af557262f9e622eba7ed3453ef905b7cc29169b6e6fd5d834d9cb3c878fbc38dada34f0cdf46afbf5d6f524448f63c17,
      0x0278b6d9148fae007e8513427ba4153f5e1d30349f32be2cf1c95e0dcb7f50ab792d15db13bdd5a3ba5527f47e527eb85d13e4a8bc07f4113a9d6ba6e96eb41e4e1);
     (0x13bea7e1b5e6ee04a58bdf325edcde00e450dfee38668bf6abfc35b7933e43dd0d506d72c795b95421e0c6ca0839ecbb215f93b45d53ce09c1ed9e2ad5c56901697,
      0x0b9c448b01f8b73183ed44a8fd649fc71a65b16f7cdf22a94b2254807f59b36d23c453b1a17bdba28e3b3e3d959092f3cdb81b14b554b541b2853f4f71144bc3f46);
     (0x140b606994c25267437191a5b706e34456ed280450006161d130145eef9f1dc0361545f1d1b0c0fba73c9b4c23ba1cdaeb7a4b21ad2d5e2d80d291f8291eb7b6c49,
      0x055509083c7182a9427cc7905630f2f62c6829b2644d9e14f79b0f6f1a54c8f76732b7552a8807ff16fd97af308e1d1cd4d8569b8e8910089303611992e6502d701);
     (0x18e274bb4b44b1a2a887633a3ed281818dad03ac3ba8bd5ceded56b97da6278ea3914c20f4bfa33386448e6dcd7ef99b25ed7b37c6f6551f183af8e27e5d8111b6a,
      0x123ee4236e5b2accb6c543310040f3a01219559675094d067c2e9851d3fbde363063e9ee0718989d1757049fcda2811bbb99144aee917e7a8330642e057aa749603);
     (0x005ddc8a763793c0168251213f53c6f7338d28e6c930c0a56e8e01a81c8f72d355bb1325dab193c96ce7d4d6dea3e7c4bdc4aad33333f59362b72c6a303d1fb5a7b,
      0x1de21f9c2962f4629c0b8987e25b5a765bd14d988c6a2e4946e2b6714257c2fc50cb3f78d8c6d2660d51fef326a23f3a2a3ff0495955fa616ed37806340a9b4db0d);
     (0x03ab3c14da946d3c56134861fac2e0f2e8faa783b88961d1de7b15122fe9d9ad05e6d07d3e27f93449473efcf5346fa38482eed51ab61069a06533f52062dc99172,
      0x00e3ec60d9dc4f81a936091e2f68f10f3d756cba1b064e0f051227a0d6b4e4b90a9c6b66989ecf27eb8e2a416ddc44bd18366c35d3605d354c0947d80814dd83993);
     (0x1372f9fb564f16aa7032b4353ed2ed0eb96c7447efce32dd8c86a061807c7302c9a135ac9510cf01f60d51d5ce401b1e7a574d2ac438a1b93903afce2096d8b77a4,
      0x0602a8cc3e0e09afae60247365688c12acc4bd8113285524ec0bdfaf70ded7670997770b58696d216f6429370667db180b0378f91b4d5bbf5d36bd81130b19e7f69);
     (0x0ebf7011e0b1877b0eb18f156bb924789b8ca74a5c2ad017117ccb24604439daeb4b5d35b258abfee9f765a4d8c15de57e84c4db7ef55d5d9b4ce1e7d67151ed733,
      0x12c7b8bde499ae3aa17387b40657ee196b049b481966c7cae841728e18435c40bbe506d47a9b1e80836045f7c2a1850274b58e70f5a2fa4568d3e5c345bd9b3fd90);
     (0x10eb04ae8da69974ed4476e5ab4cb4efbcaa4a4e410b0a5f73ef62acbbe260eb6645725c8f41b5e02b8be0e2fd2d932d1296477ab100e9c161799968df0c32f96ef,
      0x1b411734e8da61fdd01e461a6ee264bed53c38455cd52c627b53f3d1f5b90d4205e725ee2d78bc119e436e7724267adf394e8ef408d74962e0f1777d5bc823a7c25);
     (0x0dca3475485b9d30978eefa83a285fbc7f74f9d3fd6c66e4e56bfe11fc4ecd6c041857b762e479c9e7e35c81efcd2e6e3f2529be12b378c53b33543071e12542b79,
      0x1804b1e3dbe6ec30260ab780fe848037c21e7e60f8e774466781d0dede8cb6395c9aaf17a40ffb4f4c3dd50d2d92c567fe07812ce4a74fe405fda4304223cd8f5a5);
     (0x0c1f0482602adaf5334444fb2646ebf8042b89f6db24f6a3d3dac8a2332a55eae9b530cd397c0aa93cdc231597537af125bddc892a6883631432dc1e2919c745c90,
      0x17667240f2cb3af14b70c5b97af82ccd66ffae151ba57bb89e9af419ae71811cc9615edfa82147b1cfb2518769ae8afa737eec3f4bec75272a1fbc98c013dff1525);
     (0x0e6b07915a3785745186153033ced5f594d0a96825d0e4bf3b86e50694174e1dfa6b82e8313c67edb5a34a895bc5db17b4c41ffbe635df7fcc685d0aec95f60c614,
      0x15df98efe2ca138efc564c95f1c234e041d9885b5169a5c427ec3f71f8d27aac728e0e5f039ca0b5e8a46d473fcb8efbd74919236501380ea7ee26740ea4cb8b2a1);
     (0x1369c793965bfb6d6fb0833b18d1242a2d85876cfa837270084d49cf80e41b32fcb372cd3db62102b3f13e7283f2886163106c5f5af23b6dcdf0bdcb21bc1455b4c,
      0x086184a12e34be687a3ab06e2753d3dddb105209de52079d216ff9aad86aa3c8a0f044b57509a54d85f0ce9dbe648f352ac6a5ba94f168b0debfcb8f979112ee6b6);
     (0x186290040adfaabe7f8f024dce0648414135eb2240f00d0f8a66a4abfd606ae2dcfe1837d5c0f87c6c0c85276ebd77c4c1f97f5d4f5f00baa178ad202464883622f,
      0x1dcdfd4ca9e3025db39b30ac1d26d900b7b84b0fc725f373c7a05077355793419f7d15afc4e92b43847ca43be7a489aeb7739d9831427d5212f7ef6033085908767);
     (0x016b9ac2ed45d1de7b1110c4041b78e1349bc00f8f69d36b227d3c6981f5da28175b7125a020d58bef0ecf8d6ee94d2ba6cdd6c352f32f1e57a54f07855f4db353d,
      0x1097a61098f328607ea86ae61de3d7069b09be263fb7d18e93671468eceb622b5cb8e63eaa408bb5e29738e0e60c498cbe78540d67705699a1459850be6f9443331);
     (0x0e1e56b11dc2ccd1e9f2a122f11c64c54c961070163710180687375e0334499028a95d2348063a5390abc9bd53eb0106880c56cd4350d14c9ab905e8cd027a3cfc2,
      0x1536d167545950a34190e59d4990e66099d130dbae8152101e2fc3bc63ec6de0e3abc88eb88b1d8e74b61f816c0aa1d2630eedd1fa580d6acb43c25f3f0a302a72d);
     (0x1f0d573b0cc0f4dd0eb0364379304c1623c00afef42ff00f873784e37f78661e73074b69d62ff8508e93858aa8182b0e4c7bf1f86250c76eb090130f8de58d0b9f3,
      0x1b51ce91c416d625eecab15e4a64285646a3edfece959758d85e34a7d19d27538c8888eb2cc57f9620722c0ecf8748a3de8f3a1afbf9940282e8aa6b41255c7c19c);
     (0x07c8dd12cd31c78785f73b188e7c72bfa1c08cbda08148a9287799ff6b8b4eb2e53a8ccce59899436417bb9273fa77bdc54834bfbf70e6b7ba8c054dde5250aa863,
      0x14554e854bf03fda2e64b883c9085eaefd3a9b1da2f96fe3c46013829ca0dc221fd235fbeac5c66e54442f8a10da5792a50abd52e2fcace21a47a6672c80d6246cb);
     (0x12a5f28333663a00118d6339e64f81f909eda4786c08ede2287b99df8606f6f5af453a491fa9a29eb644b45b5bc7496f492291b084e40d99312d683abb2d3a33b6c,
      0x15c29889adefad7521d5caf6c24026aa485a995fc8c25b0741f70dbd78767d3502f6b6001f18c02b1caff44e98508317c1798f55a986a86f9a148dde2c1edd1d196);
     (0x129f8338609012ff5f9896cb8f789fd0fe2a825d0a4071b70941b8cd6d16d129d00d3da707fd727a4147e183a33fbec0280f10de16198679fe3deea59b371d66dfe,
      0x06fe557a0e28398f8dbec66d5a342474c34d66a00e9a008d2ac870331dc99c8befdd4ca45d5b4b467abedc25d2832133129723846e8d90742c7e3349c797694b015);
     (0x0baaf486bb44e1f4f69cd754f0a794b0f3284b37d3df3a97c760e5514945e530d29752d29dbe80b029be3541a20501e07e5078fee0388acd8ea39135d212384a29e,
      0x0b40cee6382e0a83fa59df2a266462f3292ba3a0f105f19468c4712518581e51efdaa8cef4155834aa955f0e19c1f72a50105bda573b3e08a6907bfcc692936d432);
     (0x1b1b9653635727a1fac1ad7a2b68843fe840c2bb65ca92c98320bdeff0162dd36ef52399b4b29ea1229938beff32ba7e96e72decfa1655b417eb30cf0070e5baa5a,
      0x1775f6ca41b2a8cd7d291aa6528abd8b5bc665aec5f4c30b360edc2cd7a66bca0b9f705382fb4db87ca591d4d69a57e75e0a50080924e219d40bad593e748173134);
     (0x00e3c66a562903652702ba0800bb410037255a393c46d2b08a052e0a97858157587d7a8411afdf504618acb1c785af314481f94078afdb72a9870f05348b65b22a1,
      0x02349cfa190b9b496b41c6a75fe2d65fe9e6efd5c056d5b57f2a020eb8c51b581e3ef32f2d3b9933016fec26b23d19a83a78edccd3f99c489fd2a9d39b78c8773f4);
     (0x024260a17310545fb59cc5f94ca11fbabde3af87af419bd726e270664426144aa582513e13c996d6222def777d71afc38ff65807dd00672c2151f0831d428fedf7e,
      0x1ed37f86b85221e0757dd9765e578a0ca406bfe93d0d9571cba7c550878cb40de26661fd283eab26e969b18c6f75d317af235ae003eea5563050c786b00f8efdebd);
     (0x0fd5dc9b58f0845efe2e1d6f674f4fbed5d04a8c49ee7f691a6a7d9b4f1f3ababe0870865ed5e2f0c4034707a8cb0e35ed22af6b0843cdd0b0bd22f6afa7236ea4a,
      0x08e510ac3f22e2af54bed37e1a855c6118445fa0416b25b1c0f1b416ed136c9c25ec228976bc1bdc08ef8ee35690f272c26ec5a56570f8f6dd2d25c6d61e4bb99bb);
     (0x069a5d3b3733afe6f190a177a0ab5ffbd199501c4968fcf7c05d252e638729e72d874ced8fa80e65e9f84f696e20c0b5e588dd5396d7f37482ba934922af3f88d2e,
      0x039d11083a5dbd2db26afa22c48b0410b1676aa76315dbe599d43508153b97265857941c8bebdfb2c35d3ccc1395603d54c52cbbf0e439ffe9b6fa2ee0f3c841d06);
     (0x1c1d54924633d1ab8aa175d6fb1c27505b0223268f276a978c5c5bebd96884cd47b77aca392e0f8ce0be593b461b4747ee424bc114ac6f8b30e2d0fa81972698e85,
      0x0f514de93ff07737059c1a416d3addd5a02106d91e075fbab6892d914e8ab7a8cbf887f8a27ce959f3124bfc4595507b7827538ae5021bcea6a1db46677f0382ae9);
     (0x0b4916df029396c565e2418865f096425559f44f6d184cb107bc50301eefb1b1a803f31f1c58fc4650d0dc1aa3143b1d9be71158f27f5a60a1bfb46c6ac8fe217bc,
      0x19d2a29b667044541a1ecabbed9a5b5c5cf13a7eed9ecf75a6a4ea2c1881d75894bafd919a4f26abc708409bb4cdb0635c5db0097a6c45053f2189e2e9f97c3cb99);
     (0x113ec9e8411b6a22abfbd80c5351e74c1e01424afcc6380d7c468772bad678f7636945b05db02972945b15a240f6c231ded7f7aa3d0caaf29f3273188ceaa5dfa0e,
      0x0e34ddb3cd23df64fdf5a1862f1be3f66b7834ec6c8a41a2fba07ec4a4e64e4003da726c0c1b2829aab4f27fda9de6a8221aa6a314f1c00a5f0735d3d9a94fd4d95);
     (0x0917c03b5290470d55e90aab230f11d77d11e8f2c594e017f6fe6b28e445c900028d1a8f053ee41b6d1f7ad04e2d613e195cc2d8ae328907d7841878c058f522fe1,
      0x1d8a93b44d0667a0e40183a098b0973a3f05590b1ee28744bd634bd9a6935b8253b4cdc0c7185aa870a04ce777a0154f0e6c529ba3f64a86b20b58e611edadb2b44);
     (0x051c789d12227b8ebe8ec0d312692a1b9bcd25d067430f204800f6dec38c938795ac30563b71ec68c111f6ad6311324c58ae86b4ce1e425cfb5d15222b8973f8bcd,
      0x1a5e8e4faf03b98b551565193347fba58bf27eb7a0c2208df061ac0dee88e7504b5faf2bbf0aedc297ec0f7710bd9409f0ac2c406088c87409a829509a60e250a93);
     (0x0d9ba79cd03b8151d54510b7a864583729b9cd1b63e1cbb5a992bf8422c4552200805f4c0640e56fdb23fe7c4052d00714636500f6b7da132e1b124cb6fd6528286,
      0x06dcd0dd4328cfb4a2013813e0092f46474f245f6bd14ef9985380bdc6aab57e59209ab2812b5ad640a3559b4761768e33be7fee26a23ab63d850c9ec13fe81feac);
     (0x000ecf20e42841d5ce187883bec7de963888336b6d98fa13c020a3d4613f788ad0a34448d6c04a06dc954e90f9e70c12b10a5ae73b7618d0a17d45067c846ad9344,
      0x0e77df01040ab4a170f863feffdbc9dbefa6cacdeb5a8015a4a7b4d103808475a7460156648ab1802379386c5cd5e475ec74072513e28b899fae0fdf788df090292);
     (0x1b545fe75352b30e9411f31586cef0ac9bc28f7d6f1d38d6b06a00647b8ef17a5f59b4baeca1a0e882f18cc33f7825222ca119d29ca1d16f092b3911a04ba24f1c9,
      0x1ed97ebe2df33e7ce9b2c522d51ed0e814a2df74fc0d6b6b0c758919fff5853ce7d44408b5ff2e309bb3a232398dce1486fabef97094b240230aa84cdde0bf88e90);
     (0x09899aa01ba35e2c3d463dff7d8cf6fd95df12fc19b2ce1acf8ffe963ed148e85e0a09dfd3b9c404f3bbf25b44d4a57d030b61ee9f88b19376522d667e77f8fc16d,
      0x07b610e90a87cf75f8c273c87960f7c20163f3d700d22553e227fe98030af1f49a76d32209de479e8fd0b39e4633a9551297ea87be5ab7e476b3040bbec49e59a92);
     (0x0bccd035500a3cb23f155366b99dece56dfccc71edfa271e6eaee1d159b4c7a9d088becac32fc5abc323e2e0c0cf96cb3b8c9ff89930f051d4e62c48ae0aa4fe5f8,
      0x06f98ba7de823470f081c7f57895b621fecc1a1e5ec7ec58558dbb723d8fde32680ff985f6488b506a3aaa01843659d4720a62cdb333f27eb70ce5ae1b13f2dda8b);
     (0x0dca9c7c70ebed15790236979d3caf9d884471e11d6eb656c2b7c1b9a72a2dcc4df4542295f89dc3f5dfadb39188b01caf86f5c2b52926c74d25f662c545f53eb39,
      0x12e09b34d1826fcfe7b132191fc91972db01f52a2b45abafc66aec76ba59c7bd1c2533e4893c3237553e2c0b83a1b9850f1af223d62eee252efd984e17e76bb74e6);
     (0x0c7a04387d856324a28a6bbf2bdd3686f12b17fb81d8803825db53ada01745ebb4f2be87a11db44020d2ae87cc4cf3acf6ad21eef0f784f51a81da3f8f9b8f85818,
      0x14f69aad4bac7f98cd1406f34ff796c8af7f2485f877ce5db743d47f46417e9c84fa40e12cbfa399494d3600099a2b3ec6e795239c21cd632adb05e288466618b07);
     (0x16a49e9c8ca5c94826d1b859f3fe393e511cdd75c9e9a789fd865efb27d6beefe4f37a8a870619265aeee2a6f2d794dc2bd6e7d444525e54a2a21c2ae6826448d57,
      0x1ecb4e2c148c96360e24a91c6734b5a1f4f5c0af45152e46e6409fc4bd64952cd67d6efe158c9fba3b6123977119ef4c64b6fd57f53a2248ee4773a0c72a19ebf06);
     (0x12cec46c6399f695ba597227e5615783b16a67856e3db6bfe7f043484ea2e92e7d476a3b07a67ed6634695fbf1b1b4a548fcde979b1410bb83d432745a442a0d96c,
      0x1c2b958ef3e7bcbe74e7ab2b76be6be8eb22a5bfc2866de483619208561f5bd15c53b080add3aa36febbc8f0caf7226acbe12528880d1881867340973f05b31eae4);
     (0x0d07536ce2ffb7521f28b0ac39fab7822081d56543ce4316ca4ca26ea91b3af1b3ffeefe82e8c9d501bbcba7a1fcacd1c9289c4d46d9d9d1e90260a635f4333c800,
      0x00ff599106e56b35303e578b56a2061f45b0217f6a0e5c18f9cb06136a457577daaca43240ff9cce24cec2d6e277bd65b63e31a63c13eb42f8b5f581c1219c385a0);
     (0x1ad7b1368aea72772fa4d349a0861cc9b5bdbdcfce3f33e01c0238198d5279b3a134bdeb57001f432a56fbd8f5ea327ca0aa1b4dd85c01bd5f49a405e70bb619c8d,
      0x053d361b20517e2fdc3e80798c7caf07ae3c8e6405e1ebe10c0ca9f1c9514002d693096662cec008dbc4e1141be16006a33c0048cae65849835451158715b4ddde5);
     (0x191524c7ea9c9ad00ef1bd91377aa61cb9c25942a736bbae5945705f228d533ca6c2acad1266b5fd8b99fd4386fc13fd629741cce943e403888940ab08de49ed214,
      0x0f641bef20e31187e0fd6c0faf821f7ffc82c8bc2a3137f94ee94bd200ced15b14fa523ed8ec8887d99deb48738ca1f6d092d5c0a25fc78d20d8708967977cc3ec7);
     (0x172e5a52e3fa54d9d117ddcd27615d146313c2fa818ad76bbf75502998b6ba3172b17198daaf474750462c49539945a4b69f6973eeea99dac85af9963357e83c2a0,
      0x1a476d2535d82c6afca8a984c132c834abaa05281a01bd090695182e75740bb915b1ccc71d600316dfea88a0293b3fa80e9ebcc386d2a499e0b15ec01f5b39d23ae);
     (0x077c5fab142f9b3d2477975a43af1590c44a8ffcea8f54ab5c7d656fc58b5073ea2b767b8e87ec6032d5146083fdb3098a4d1c8e00b7ad3a36b52f4a467bc8d918d,
      0x0c5fdf003486c6a2c56bd2ab3a5ed14c6ac8e276ed238cddccde826c8f20cbe0ab195802b10d9f8bc4121f7c4ebfc6e10abd00b6fd0bb2107a93cad65984914d19b);
     (0x0c61ba15c8f38ea02237453771e7e1fb25afb81e6918e7e7367603447893cca7486348cf011995767202fefe3a2d55850fe5ece36e79201e3ac195832fcc785c9b3,
      0x124a70bbf266a870be4babb2361dc6dbc12e6780ff7c5786b1a09e3349f9d1ab76ff6e8d6f5b10c5354ba8ea22eb3953f28b2115202ab18af264eec18ac4d814a0f);
     (0x0a72a49096bc2d2e05d3a14b0c5b5911f77c48631bd4f8105fd75e6d84baac9ddea5ee98a7d2afd02d810e959f0465166bb77f6aeb287e41fac3e6793725f78ce8f,
      0x0fc3cf558c83ee24fca9e8cd71e3af2ff1e35a9675444bb4958f0ee128c422b52a6ca052fa7e8a6b5fd7147a5465474aaab1cd7934cdb823cb6823ae671ccbe0a65);
     (0x0d1728f43eed14e83eec45f8651549af6a4e6073d043ab3069513b784725e180dd1417d85ec29613f51d48d2fd0bb657ffda050adfae525227c63e7aa4713457a49,
      0x1cc9fa51908c18fd28278e5c380272cbe6e6e9f2504aaa681da8f0305e2d91a2f76a076645e6c237c551960adbcab4c4b8af5f06b6b20bf9bce559d47fa31bb273f);
     (0x19005a0e2739bfe21c4d31b0a51df2eeefbd6ac85c562865c988ba53a3f8b5432744dd2043775ca85cc44811eb72f5271644555aa5944975d12720917858fd1e8d9,
      0x1effea4a190847c5300e9295cc5172013470e8950cca03afbcb13770be4f47df4ab42ac140f625da297104db0598310fd7232db597bac5660d13b4d9146ef638ae1);
     (0x15fad3820d30acbbce763eb7b137b763ee4d91e67944e852d6d5d32b158c8dd60dc8413329f09572c432ee120b4faefe1be79eed48c0df4b6e7d06ee141091309a8,
      0x15968d79a600e8589c142cb8f01818a40293d00f177ad6159d7985cc7064978b1a225048f74334cd0c7bba6a91adf1a9192bdcd7007d7aac812faec97e4a8419603);
     (0x18b149c6bb4113e1da5bf1011a28c41ec20f9bda529b33b0d3b78a9e6ee1163e5f5d15ecbfc3e91b1dcd7993cd59c233a2366b0e4e88d5b42e88d56582f14b15ed9,
      0x06576ae46c8ab57f0f1a08f9759a33e0aea44118c4d0b64b73ba334c5bb33ac5dcfeac02992461a6fda2d74160f4db2ef62e4ebecfdf8bd02aaf4d2b80c4d0e28d0);
     (0x1eed3e2fe1e129431543730c21bc222755b409aee3a04242c6143d133500b2a5e19396d70cf213022bbe8d02ca53d0faba6678f8a5a414f8374bc4bfd2b5dbc5bae,
      0x0dd5bf5587196ec748affa5c50259843340556952935ca53913b101c2708e9e6537e3ed04ee97243245e5476eeab9736f25b3a8ce79773309587631fdf4aceeec00);
     (0x1e4d53ee5e10cda5b869cbb9c3180bc9513880313c4ca8dbb5afbb900fd81cf9a5dbea15051c386972f89c9502b6f29ac78949c67e0a343140aadeaa3ac5ecb720f,
      0x1e824a8a0ee6f22b14c0584004af1fea35546146c79fc66121c20ce8c8d5cd4b7b636dc3ae88eee9003a180c469ab30243404632d310845623533dd6641b7c20919);
     (0x1f3319ebb2f9217cf3976bb76aae6e4415b102ad54dab96d60e1b7299ae1a1f8c3f47038588cc521c0b9a3abbadfe6769694cba56a84d8504cdfef250926a0a3c49,
      0x0e165b8d67c62f03643d0f86d0350993a4da6dcdc21f2996ea007ea4630a72e26a7ea6a46c81cdf120360502d0cfb9a5d3007d343c1acc9474cca246d829db6aa54);
     (0x13da31a7de6f5abc251e7a33b687ee92219d7bc1461d4f3e41cc7c484537c06eef4d35834fe6d57d97ad8762b06f46605dd90f1a07aebbcbf8dffe5b51119416587,
      0x0b8f2ec51b45fee664fa9aadebd09330e57181d41f346df20a1c79af1e6ea4b7bdbf05575b12e0310ad191e87beaf65382ea49612c69720a85139574c109ae3e8f7);
     (0x03bc0cb8b1aee526c0a7dff0c8f3ce9b46b8497b8844bf70d2b7c156c6ee880cda32d5ed5ba92c3c3fd4c85771b81919b5aba65ed5c1d23b61a7162868da285bf8f,
      0x020ae2953a624be6853ba08a40b7d64f4777528d8e51a2ce9f97d280224f32c28ef008eae7411208e86f10c0a525f6a88dbc862f7b473bb1916bb158bc28996c02d);
     (0x1d019b47b610f4a933a29814613cbe10ed28ee2eee773a31bdb14a6982e8eb4566ebad3a1e6c13850f50472961fae7f42675d03d6ba525cf1e53834750d6178a91c,
      0x0cff0f8e3ab73178291734430c9b1ec0b4fb20acb975681720163efb6cc9fc780b7bfb75989078c47971907eb9147a12ab4be95825e1ccbf6c02c439ca5fe16c702);
     (0x180b20add6e4ddee1db2bf3cc8781b2c09649cb7f9d137000903c15d6a3aff4eb8fae35e3b9c9da037000b9b11f374402235beeb2621814675298ee48f0a12ee7bd,
      0x1181bb26d316563ccc8dbf9ad7271265ccd2be7b7628159a659ab7cf4efefe63945f6f52d87e69d57d0784617a00d361c1a191b5d43fb483b6fdec5016365013bfb);
     (0x1bff7ffedcd74aea314856b1c21351cc3f645b35a8f5b95a1f7c61af4ec49811c0baea29b9ba4e80496b97a10ad61f21a64e78c6a2407a45a8d784bfaf46edbae9f,
      0x1ad2420dc8e540c9aea7ce8d7c15614307f36a74de2377955f9b204c873c8db293588c54e049e8d9c6a46d4391a403e20dd21caaa8ca60189b43a2c030f5668a77d);
     (0x088cbcc4615bc6bf3ed03da356a55630e5c1d437f70c9638e19c05d8ff85cde9a91ce9deb7641fbe198c936e3b78d630e1dde47c6bd3f2934d123e1dc5ff13b23cb,
      0x05a90b5c50462392991a916a8b5c52f794fd17f9756db92b1423cbc4de9b9fab1d113f612ca80bc5bbc9c52822b9b095f411dd898690375f8a9b21c7475f1ce5d8f);
     (0x07326733076490efcb69cc11dcbb4a4da493cb7eb18e27a968f400dc2acb99cd69b90760483dab762e9911d66cb541a51de7b5216e3c01f623abddaa2febd26981d,
      0x0ccf85aa6f27f85946f459388c7075e124bd915ea8b95e6e777b29829df8306339baff71e8c3d413723137be70b9efd24c0df895f0c72b361bca88e8dc6ccebe68a);
     (0x1a12ba8b65eb199747c295c7479b58205da6f33c1b877f86ed82e2f1fa54327615bed17b1ff1de6c614b482279e4a9044261cf50ac912fada5ac6118dfeed53dad2,
      0x06967b1957fd803f8a3d9e02c9bc5bc70d4b7f00d14d536526f74ead65525394381dde653b411589d7b3d99e3fd7967cc96d6d3ab83e322504d1c9a35de118cb389);
     (0x0302a511fd8a5112e5f09b5168435442536f01748fc3ec144c0d31af2bf365e861a5f009134daf72f1e8a57ecf66af3113a5405a0be29feff8597e1882ae507cb52,
      0x17309fa0799a5acb0638c1090ce1c8e482b54adbfd448a5d56ab03eda13a255f5edaab1f13e10a863f73b899e9e3cdab0f9f83fb1ae795b275d916adba7e837f059);
     (0x075b3c39ddc046f3bdaecb89dbbb4d640ec1499519b5b9d59c1b0756702acde9d0db17ebbf1a3e2d286465b37ffa078e1938a5e7dd295c9dac1042285b90d2cde1a,
      0x0c5c670f0664e58c3f4784deadbbb714c9fcda03074eb0ba6acf1b26101e11500a4ba3eea8663b6bf8e3d8482fd60180facc048ef2e9af411bfedf53c39438688dc);
     (0x0e36d8cc716eee1922ff122fc4a0c06986f53b28dc87212d3c107260a9a918192da53a050cf62c785170943c059a64a92c615f92a54c0c31ad46d27f571e8c64f92,
      0x1805a2e8d283201b19aeddc584768e4b47310635715612b2628cebf3bd12a1d11af41dd61bdd99b99c37a4203f358b8fcb5056a846912fd3ef9021785f684e01bc5);
     (0x1233ef7280b332258ab2c4a08eca695b075f33efc3176b324fe357c936af93325a61bc777cec274486eba3def05ae61e7c293e704c5f32a2dfbb1dd7385ef668942,
      0x0824639fc813e91c6bf708bf1445ab70e4fb25531b8eea12d09bc85f6c5dcd9be506459c679ad1f415ffc5814fd588f7dfb8490319dc372bed28218e2eb22c2a63a);
     (0x06ec81a2627f79219d83f5faadcb9315ade5e68f67e883b4a223a22fa863abc28dc92d36119eee4e1236b1b72a717725b799df9493d3811e219602c9b0d23c72636,
      0x026c5bfa907d5a2e7506074dbc23410b82783b5905489e62897c89aef28f36aaff3674ba982ba869b6bb9f7d20a406b3cb8bc8a60a5638f26df513315bfe53eeb9d);
     (0x189fb13b691fb73b5bf737b4794b6d72d8e4eaa7d3ba0396c826768949d85024df36732cff90067417d497285bd187dd333df0185bcf0d1d448549eaa8a7b003a2f,
      0x138aa2530ff24769f10d4faf4ed155556e043a4cac00664d9dc9a2a378c66d301018ff358069792fa1a11a48c5b99806d6f610993e16e955541d856d85d1cdea307);
     (0x0b6faf807f321f4e11b4be59c2a507d1d06b4904bf5a0f581de1bedd71824145d327655dae7a23d0876339085d94ca3ea811a25c4eb09259f4171117babae9b0c71,
      0x13fbd530b98bb35cc0bfc4fe29ced03eaed455ee757abcc09788b76a2634872c96cf740cd2fa1f46324d888b589d6d63d2e4c00f06c6b559d988ec8287decda49b4);
     (0x151b1048bf016794ed3a26630d086dbdc85ef2c3f5b6d0cb80fe8035bd3b668a4a61ed41919cc85ad4c8403144019ecf413d0c0ea3e72a05edf6baf4b48ddeea4fa,
      0x050ba11e15f08713df2f1f7b8e5e2314f714cb431f07ae171b6ab9ba4cc4e798efd2f8c9589ba5af7e5a0d9e6e8cbc9d15a06acff2e5d65b419d01432b7cb0d5900);
     (0x0028c91ea8fdca46b93c599778943b842f0049b265d92f6590be1b0b32f13dec11272f271df14a0c2b942fcd81d15ae9eb83df88217accb788c49983abbf1f2724a,
      0x025c27cf9e713acc9a2f13561bd4ac32c4475234cc5dda44b8f172502ee0c566fb13c570fc97e61f0661a0eb2b4a75793abcfbddb49a6e616f099fe30c7ab23c5e5);
     (0x1020b930768daf60a1740900df299de39324b5e94f0b1af69fca4799e53e4362eb44aa57f91dfeb7280422c6405cdb2cb9eca0761d8249d7e118a8c3be18217a0e5,
      0x00dc7852e8b2a8931eb0c4027771b53adaa8c50575d0a3a49a208ea384f86f4db242e1af31e4441d3bdf81b965d036a32de83cd382d4b4660c66829188dfa297b20);
     (0x1f19266068512c57d506454595e589b6a5ce3bdd189b5346f4116f7eaa7be810115f275ba5471b600ed23eeac786010de37f2f23029a42258c567d80e1d28b4e0c3,
      0x1562823125dd5c39857cbdfbbebace5a04bba2695b3e929b6665f3e386d174ea3e653ebd015fed25ed199f1b4562d78adbba7470cfda20d0be3e9334eb98646d4d3);
     (0x18ee76dfac4d71f9a480c0208f8bf71e9bf4fe8adf7254912478cc6c091784b632d7f8b8694f181a4e27a50a73eb9184d6133ae40cdd75270b665da18a4a31895a0,
      0x0c70132653a564e6468ddf5a45efb3b474fc0437649c148dce8709459b5fd1b81c5d36288efdd5baef5126a502f241a71da9b0db004168b99c007a0f87f6df3a10b);
     (0x18cb18c49fe7a2d63acdb2a7ed29f86481927396a222c6932ed6a8d8283e1dbcf15806aa5a5680b404d65fd161c40aa9ffd59741ce07452734501c0a770a901864d,
      0x033a37501a773f1c7df8dd57b0bd40a65956520fb2f9452e3d38d289ada620613b299271eda316dff47ab8b3a349fb654e2211b34bba5ebac77d471e8bed3d3a70e);
     (0x019b8a9e64e49e0e836a39399d6dd4590f8ad334b9c7f095722055a06333843885ec8ddea3fbaa57b4d5b788f95fe603910b57d3795b15031aba1a49335d2acd38e,
      0x11ef1ec7d9e7dbfc492a5ad686839cd396ae9ecab9b12fcfe921b88e58bd741822098763959cdae5655d582b498760daa9549b768e6c5ed29a5dc6038024817a433);
     (0x1f0083f668e5e5493643bae64df435c13a50692564f4ee73a703b505e50612c077432d514c77023a0066b0a4dffd1570019a6861b94b117ccd31f449fc2ee228374,
      0x1fc8c6bb721e5408d8b08bed8979946ac2a802566b2968773f98eaf7c4ae71a1d161c73ef5d10d51a0a234a6128d375519525d6ec8ac4163c10bac2c69a29267298);
     (0x10657cfa90d0082a63bbccc414f0022058c6d2c94b41fb2cbdd9b6b181913c032a38bfc5a979f78057f784ee04faddb2e3159e89ed5923c66cc959cf476346afdea,
      0x124deb336998021d6a282e6e7bd127dc90da1fb39a52598d45b9700ab2b2b9740d488fc495568ce3188eaea0e0ce011b2483d2adf88806f87e9f9ed19e050b9580e);
     (0x041313f059b7b83c45c128cc82089e821a4eea4f1fc39227391ccba3464c19e6c8402d26be5352157f0200d1e401f7a19b42b9339d4cdb04608cf9929a16795e0db,
      0x012867d3a74c5fa316a045b7ef431313a090d09e53b6a5fa7c1f73bbc977e25f64747fd6139a67d7f6ef2f4a6c14753a7aad98b13f73d02f8cbdd87c96b72f319eb);
     (0x175a503fd8968d57b5c5ada17b9ad7ca6e3d96523ae1f404d85300e334b9fc8f6833d5a337d9d62888575441a3f633df0ec3bb2fb92881042aa266c55cf302d180a,
      0x18dd29382e879e5872058a4d06973908673f0014514c7aa4dd742aeb6df32154aacb79defa226dcdafcf916f63f692925e6e9a0fa47ec0d032db9a0564c63d111b8);
     (0x03555b0d4d2e8cc9c773e73e82bf44806f061ea4d3edf7fe40db5c23b4fc2fa3ffc7dc25ee23f9dd84cfdd5b5845232ae5fb9b1aae37bff56c56dda18159d0a9922,
      0x01beb7667e853a53e854712911db993602d9724465531ead7198063731d90fcceca5d426155a1dbc6bb284324ab04cc40737198255341b20ab98f760f902ccaa36e);
     (0x067ee4c9efe074a467c3388da008cf5852d77277ad7ee5e160b07e3820f93d6f6474de04565c06b45cdac5d40ce8fc336c495de9bb1f52cd82a67e43b483b0f75a9,
      0x1fd5352eadfd229e4cbe26c7488fbe91cb2d82fd2bae74e4ad0c1a46526224562798395817e306f23418a7787e41d3802807f4b1aa6f3986d06cffa1e55604ebc9b);
     (0x1007198549154da7be1a2fbf4001938231dc7a9ec27d1492b721ca9432ed884faf0725dd4cc06a5f2b23ba80aa7c12f95206937b2e5829ae8d2cf0aeb9ea09efce3,
      0x0271792f7c1f91b5560be1c5109f2f14f6203d1fe4569ba6e330b78c40ef9773cdd2cdbafbf7d697e1aaf87b6720a94b5ea6141e7671c2642043bd6aba7e8c44d85);
     (0x1f4f4fdf60e54d9b56cb3d7f07b3d062a859e9266f495887dfc61b44959b5830901ebb46cdac0c6ebdf94b0ecd073b51ebbb4fa9dd7de6a83586425f5ef7a8c99bf,
      0x07791c0206d24cbddbee37528a4aeed6187c2295b9e03859c2dd39abf98ecb5195b06ba51e49f01274a2a6eba4408b7fd1843ffc2a5b1692bb8290851099185670f);
     (0x0320ff4999e00bc4c52b56f045d446fc9f8f436bcb20ef3777b4db8d1a855c028a1c6dcc3a6a759f30e9618494a663b3843d35b6219607ce53b7c0dc1d5581f27bd,
      0x1da906688b97fc9d8fbedcb3eae5287e9df919d88ed134e1def902d58fb5696c03368b9a5cbc47d290a0512030747da6ce5f68750293914124dcc9400fe3e22b882);
     (0x17f9b7131b725b186611005e6c54ec87915a76dd34cd2bbda3ed6d561c0b3cbe71d95c000f16c64a517bfaae7775d871cebe748c937614abeef7940ab02fd199152,
      0x139a045a5f1a1758e172ba50ad8bb13046698b92ac9b7b8a2387e2411dc17bf621e92bfcfed56762eea37e8c878170ca9f28292ae02b538139daa436a9578e58fe3);
     (0x05e98a7c5c99c1de5fb63cccabc9ddd85f2c50288a63cb57ed92a939dafbc387b6936de5562a5ae333a609ff6a6794d137a82b2724b0ece0175e65fc1c85c413b99,
      0x0a826f0621991a9086c21f7463d30cfa946a9a8528e843b344fc0ec5616e869271ff2b70e2ed34ebfc29d434d130f93da7500f46694fefc5daa468943eed86f2624);
     (0x003247d393b702f302a828bc8489f5efb108da35b5a7b09d7c35de2917035cc3b94ec0530ebd9769d5e3e4b9cd07f3efcd26fc9aa8718e36e1ecc2389d1398e60e1,
      0x0bb98db1f1a5238486f63ebffe0d8220ba756ef53fbfd3d3954ffaf954c6b96865f1dccf88e6cb999ade5b132f2c13a690dfe87c62dc57e45944fb4d4bf93451dd3);
     (0x07fad87ed3cea34c037218cbe2df19cfd6250a3441706085ec78d79c7086c1f8e1824a8247218206403d2668174d06c0f76f69b9cde4bd1a5426a89ccb7ea1e27cf,
      0x047993fc66bebfe349bbcd3c3e4b10a44a71198d7b2a7a37a3ffedce96a97ba08915d8848ea57b37addd1435b66a82824f5a293a11a80ea7548ea4d69111904cac6);
     (0x1c94a39202633178258808807f4bdb4ca4337b83a4431899790073e8b2e886a1074f678f29f20bd3a28a3704709cbc4c3b213bd0a42c6d60887f59fdd8d12a593be,
      0x00e817dbf76caf7e064d02773705d235bcb9bde80455a860a3f8564ea2c5d12c610391a2742591eff95bb537d91113be58947fa596f348077a5c6b0b3b8eefaa751);
     (0x1c2e9d5974bcea398d28891ebab41688ef5d5eb702728e2a6a0be61feb133574550d60cf538b6a86194af5d3ce7fae336507e68d3be0102cc0216931fa203552c2a,
      0x1a48477673bc3b644b48cc2c5dc8bff9a8da674424a22c17ceb37f0f67227b105640840b9683af2f1b2f4dd39cff36a8f8770befbdab2727cea0f7d09a813b4717a);
     (0x1d745ca34d452c7788aed40b8b887e4b3c60c9a2cac752b15c4d9ec67357e914444665759361ecb844b9c4427e4c66ea3ba63631c81ad2c680919ccee1fd4a8e43f,
      0x005fbc69e0dac113eee463f7e180753d1d122d4712883109b2113e7fc69cdd9fd9c8a978efe431728bd1780aca863b1e25246b53c355c21e217f71fc23b58b4b6ac);
     (0x0e78ed43970210f66c694d77ec4d147b9a5f8146a819be89878169e9ffe0375d384116d0143832f2d892807786da04ab3a2c5a16c3dad0f02be34b7c41855ac445f,
      0x13a9c80c64e121fcc1a0b9bc9cdeae0773792490ff1fb197efb443e4f4e35a9df48e8ae9e0441a9626a87c7195ab9d2b1e7ad558a78eaf9fcfb95d28cd0ecde4c34);
     (0x17bf354c72ea082c4f12f4351ac98452be37ad629f60315b720c186822080f8f7706e8c124778370a1b891f89f829b90334b0055017e3c7748f1ea9bc07a10b746e,
      0x154ab8a5d790a7652c86af0b7976e68d5da1cda54a5eab35aa08738fd09451ee1d52cf34d8fb5fc65403375718a99885dc4b3576a169ce9e5d5b84c8812fc07922f);
     (0x1b8092c4c2b1d6d7bd0d370dfc31e36a1f3222c3d9cbfa83450fe77fbe86e2259bbfd96ea7d9a1564af8f071d179a3983e6d8c947cbf49273579b36c3fb4165efe8,
      0x097119176d21eaffe61685eae15b8c18e6d78212590f38ccf407d307d3ee1b6e62feacfe7f107e3b1e559a9ff60360a7ab04fc61ee1ca2d5ce66ced766cd3025fa3);
     (0x0fff28e03d882ef5464f2dbc63f8d5bc970e15c4efb4864273034f76674c3bb8e9b7016ec834d0c1b6c4af862b109a4779cd96483f8f6896c12653b6d7600f61a41,
      0x1047771cfb0fc94fbcbf623bc8e79ee5c131fd9d15f6535ba84d534f45b73b0377427318d8d974d2646784b709c767bdb1822069a5c56d8683beef6f76a2eb435db);
     (0x1bf35793f78ad71b64324746a13a555420fa66704a6a6814317e073475b6ef7f01bfd308d7e42351a2e95301ee25123eac32bb13435da1cf880673c30c94d4f217e,
      0x0875d31457a81f666a449039619a1b48d44f6e3389ecb2389576c8f9b8bf207b7233dcc024221500305275dcfe6b4e2b1d0b4f09fdb067871fd19c01df7a583743b);
     (0x15062762742a1e9648f876fbe2ade397c294b13fb18ced6701114a0bd3a4e1c2b694efc93fd0e304c2ce7bf8400f59ae9a0896850420e7516f4bb4f36452b544de7,
      0x05878a8f69ca96a7885713aa8eeacc4f497a2bd39c63b22a54f6f73b4cc1f04c1d3c12c3bee3bd51682bc1758af1c55cc12bff8656bd485fc86dd9425e9ac5f0829);
     (0x0948942b9b8f106867aca6f34ed4ec6e7b0640d1851e12b40ae18cf0cbefe30165e5a3bf875f9ad9dbb78d0640869357e58878c3719dc4fbc448a53812459f2a078,
      0x0cef490d574561c50f230b46fd39f076fd802a8cbe2853d560c9716bd9806cd45a7f51f5beb47608e78a113bbcd3fd2ed302febcf5161f013791c9a286daecfc203);
     (0x0c04394565fc97c55498f68ecb25acf107b6f79a8d1aac358cd162ffb9f993c0b666a37be218734f877b36305bd3c43d30db2044cff2dd0f4f27c8d8dcd04695671,
      0x04c371a11ad532e4713701e6942eb28fe01d99d448ad6a99c643e2c979dd07eba0e84d269040111ad28e6298cd92aeb587eead998db9eb0f961c6ccb8d050cc53c6);
     (0x091c1e42de4f14b90eff9100be609d0a7d78dd0966243449ae061f01ddd8d572697413291748a9aa765f8d33d7db4c6247199c5d89208d5f92a303968d19f3abd53,
      0x1699d4909a77cd500d65002e92def19d7ddceb6a391fce3518a22f35f952266b043f6e820bef1e859451bded1509c62708d66957578382146dcbb3fc0ddde743014);
     (0x054eb113fc35046d64fbc7f867c03eab88198d04d12bd1518e5f03e3156712544bfbf1010b93e6afc38e774de3ffe2a07118cf80b4c6b4b10ecd37c10900d2bc6ed,
      0x1ad9b9d97688962e6f3134134e909393aa2beff55dc54e2908112b718bc3ff0fcc788d3932c2a8cdcc97b44440484129e0737307243d22c54e1a292fa6bb3ac735a);
     (0x1d738cf65a5170479d272967134977d76d597c6146adc898b32d24baf8aa4f886f61e3ace16297632947681eafea3c4804b72b9247ffc7adc85762409a216197345,
      0x13545aa712020efb44677933643b4926a733a702f1afc643dbc23f6683a0b2f20eaee46652ee762248c35de12f2cd7b62ddef0f84880a96524ea0364d2987082919);
     (0x185f502d9a0f717e6f1f82dec029433b64b9fe9f9f89d1369f74c55f7ac7a3bf24e9e67a7b21fdf3960169085a3c6cc7dd8a1abef50f7869a8ca49587cc71becf9b,
      0x0082d5b0de0d0d3e2de7734350b955b3b4bbd4ac308ac8d6dc11b68b382ee60f7675f50d5befe618d3076e2976e809fa6b477bb8a4609bf71326fc1e5cd80f8bd3f);
     (0x0994dc6ef56b336cbe7f7e0d056f73796cd33b987edcd10987ca84efc04fdea80d964bbbe31e7188b0eab19a0f9db0f934f23a1658e3c82bea0d2c27a67b77cb85b,
      0x108ad451106745507e6b7d1079633491d979c200478165ea9998dec3558db350cc5fa800de4380340755348a7ffd667b826cca18eaa6249c1d9d8aaa09bc55d0f3a);
     (0x0b17f9a9212f81ef668de4a52346146c0a0a0fc014b367f9b17d721795115aa5c6999464c6bd1b6627b1eb3f4ccac02b44fcd46b452f539ba9493b5a1bbb3addfbe,
      0x09699158df2bc456338ac3c83a7a07c3232625810b261e302b86ebd0b17eed4a6101f92bbc1c3f357127f433242f309bc85553951504188c7bdfa83efdb2114e394);
     (0x1d2d7086afcbe03da5c64f484b2c6bd12d2ad3555a57dab0d00db28c77aeedcf7b4822a167ee60a323313cf4ab0d66b7b57baae645acc23aa7217a336e7df33bd68,
      0x1420172c767efda192a9b81b1dcedc647a99e4e22758da056aee186e12d72314d28f13476eaf51f751ac31c23f93bf761805775826930e365a4e33db2748074d274);
     (0x122bca263dab34fbe85de2576077ff44595c65754c92c747c2191eaeaac98bb063d40cff8c0c84f9375990f1b097a37f2fba067d340fc4d53392d4bc0f95d2ef91a,
      0x06774c930727b825a0c88b4737032463db868d844310b742492eb29c2bfc67acf614a36ed9e5daf21733df4a2739ee5078f45b9cca9d900ee8dcd4742758ef70fa3);
     (0x094b430f2b79a42cd7e1a8662a0a16e23322b2c871ec01835184dc01aca9fe409394ba0c597ae8bcd937c6ce4fce1a9e7f4cb6c7638a111183814b63bb1151cb843,
      0x1a6ae25c6839d4212bb206ddfdd02992b615c90167afef4de4faf99e76a1d170be5e0a689c2569d6924fd48d085f915e409e9c7cfdcb69cde92ecf96fe5d874affe);
     (0x0acd707518dddfc6ef2e7cb1d042a22e9cd5f99659b0bd74ec4142d59b32ad483ff4617fba76b6e102e7a9e0b2af1de7cbfa382bc1d2d5dcb5ea4f363a77cd007d5,
      0x1bbb3d159c72766e7c1a374afcf9227e3b8a22f588ec4e38ea07df5ffd5d9d1ae4ce4d39c859f8b094f597cb81af031651db6f49112a7b70cc9d91d88dc25f3cbe4);
     (0x01945b3d994cff982af9cd34dceae500e15d6087e4b31c15592f41fce4421efee95b1f0ff1180253b3ce6ff45f59cabf336c2693bed538c45061afa3973c921f161,
      0x03ffda7d4838b6926fd943b48fa021a4dca3b03438d5be5f1f28fa26d7cbeec0a6e68eb555643ec12c6967dc65f9e6de4bc9efe9fe84037cdcf02d73f607480c3bf);
     (0x05faa55752367595a5b3834e3847632362efd01a3727dc29fa719d691190f4b15540155928420d45d44f9d81c0591be16e1d5d3431a079c5c47cd7ee89c97d56bc3,
      0x175dddbe5879de3263c89a494a46695bed2dcf4adb1a7e0c687e6c257a2200aa0586eb13425222e16494db46ebad90c05f6bc1637add35f644c01857e5e2de5b1e5);
     (0x121bdec305ba3acfaec49d980305d38ef3f51046cf7952818220f92dce56c26a479a1f614c13946035782c4138b03da3621613c12ede139b637cc7350de5b81bc41,
      0x0c8b047db6b15a545cf22bef4cf427b3113f91ea07b1ac3e0b8c61660406d32dd7816f418036da7418a1b9f00d314ca65d29a28a5c971bfb4c7081ef206e3cd5e2a);
     (0x1d62cc2a96588a80db7bf5b0b403df1f842190e6197a30989e5369021ff976d9b2ca030c847681604701ca7d18e8921487f6b544e723c05dbb83b64f717b04d45d0,
      0x0ec2961c1f6e784c0d8bdcfdd04a80cb7819788b6154fd10a1f285a337d8bca6cc14b97d50a37b179c2d18b0b19b15037f0abe91721de816cc24989bc405391425d);
     (0x130a5c09215fefec49ae1dafe1b418db3c4d4559d2b6ad91f0fbdb352c151c80dbb21bd4e521a17c857d42b61261ac3d3ac939ec497c9af9b8355b20267db65deee,
      0x0ac1828e1cc7cc1ebe281ab00cc031f01583c5a7c6469d9050789f5d0a55a19d3078891236a4a636bf9759f7272bb9668abfea7a1ae14dec0ad93a0f0fbf2bbecf1);
     (0x0587f11f83901b0a583810bddb7f6b5489074cd87c4435ae7269f861b1daaf6cbfffd0da10c257df28d052a3a693199e7245f41d9031b5a4ca29beaf303e7e40e47,
      0x1f0cfa7974fbf6fb77cd985b8753a3ed1602037522be9596495e523c5e1abbbf6dc51f65857e02308d771e94f6010bec4ab45af6a5c8c0ac88f2cc202fe8f4cf1b5);
     (0x0fd2d1c026e68cde4da51632e9308c76e97e658c7f5680247ea6d1798217d15ba2fae3fbb280416cc06210f08fc9e0957a31137ff0925e00a0c0ff890eb0df3f2a4,
      0x0da9f9359f8f81cc5a7d5c403e4a2979262d6e9deb03132f9e871f77938048410274c4f0b5f6181f18ddf0a93334f6937e10c6630db2c371629081ce4352b68136e);
     (0x07f4797f658192a816e9fca9391f5295782763d1dfaf46ec0503dec04a40f45e6adb1fa85288e8e2081e9b86464cbdc84bfd432215ad7fc0f25a5b318d72424a818,
      0x0abf5912f19e109d93a64115e61e8c7bf4adab163b619d4c1ebc897673024d5fa7d107de0b4e756eb7d508b4c5c1202f53c19e35066487283e2f1e2703ee39b0fc1);
     (0x1f32c7369a05858baaf33c547e150edc29704d9016993756614b82568278b0b1ec86596d3169e96310b73e471ba560df1ffd3f3df1b18a713781d7b84d237d650d4,
      0x1f94375c3fc14fbb252ad897ebc9603abd9afe6eb3714f78dafbf2bf215866f2cbde2ab4fff366ce1933b6e9da00c36ff7451f020550d3db5059d60e652ca2c49d3);
     (0x184efd38ed64b990e70c55e81752abd2b640ffc0e4cf64ff2c2ca78f5c1556760a088a2de0f313a1c9f10b68e71b9adc7a234cb4ea81453ff32944fca1c8fe698c8,
      0x1af1d2d69cd11243cea298a79e3646d755ba12c4ac3e36a42d46d7d4419090f27dca28af64f24a0ab143b9a535e568d15bb0191f14da6b1777f5c6ec627735f1b01);
     (0x08e9a50c1d766801e64ef509d2f82d21c58987e93871deb445943885f44052c2bce03b454dc986fa219244cdf664ac97f466881f1cb0a7cfdc3a0c3c222e4999467,
      0x0968908c1482929d5735bbca119baffa35c5cad65bc5640cf51c1a2c876e25f28e5756cba2eeeef4238e9aa2502b3998667f26d71ec5b97c606e5e4f972cf0b8ceb);
     (0x09e68947fb0a533a16025b5aa1a391bc7a1d4e273527e0f5bb26da1ebcad3dba1f5d5fc45ecc9d10d58ed0994e4eace134ca973054bb3fe3c90d8dab2db3e61eca6,
      0x14357357b37d3c20bd0eaee8bc97229aa803d7441db326d465f2d6c264ceb754def1de9e5c3a689ba77b347983c53f96cb19b19747bd30f66eee457d859f6f7340f);
     (0x0aafc19eeae00fce532b815b33b82593e67d205972400f674040fcb419d08bb3984cac4a443b69779a7a0b21a01cda8dea3e53ae72d87aa08c31e4dbcde746ba929,
      0x1bf2834bff63dd2cad724c792f3f47d07dbbafe79f0fd44a3afed16bd1f1fc8d0ee48a5842b0a0b02f54beaa2b15491658e1cac9e070a7c1d83e1862070f3c5d12b);
     (0x163dc6c14528fdd6091a563e43bec45469edba8cbdef91f8412a20cd85dc3a92135e8fe16e194d6cb47c1179f43c260fe6b77be0a6613133124fc8f8c6555ccb89d,
      0x1190ec72b055e66d95c7679b6ce3fd0a4ff154797409fb745c1309b0048340d52c9eebeb5cc73241150c53a155a7bd57dba9760acca1b0f10cc8f76f13349a76022);
     (0x0a7f3bd493331d42bb43fef07b84140b3df42d5fa2e579f3945ab1c05e274d38ade32fe443014f9fbd95a4db2cdc177f2f6f8ec08c9b9eba01b4a4f4b47270102b0,
      0x121da3fd745de432e256972b0ece596233c4fa8720ee7620102d66559ca87b80fa204d9b881ed5a48b84fe74b5ed686d3054c1a471225b5b84c75d5e70525080309);
     (0x1f929048e0a2ba6641f58adb23826c34a2213c3c9847c2544c5c5d17139cf0a7d5054f065df36c53fe7483033a6dde25655c0dae6b768e5a8872cf57ac6892777d7,
      0x0e24a70381c54a8b365c79fcb7dfbc83aabdd8210bbccb0423dfa72468834a561389dfd1c157742c9e36cdf314279d293769b52cd6c98efe8e9e67d2a0f853228ee);
     (0x1a96decc7b14cb2c7dbac379270b5cfe454c95399a8ca1b34f81958b3eb8133098712eb934262b3b00e123d73383c874de01abeb5595ad97bc48b739eea59a415f2,
      0x0c3b78e7433e64ba42b55f399ad8555a93d4acb0e26378933b974cec35f1f8c9abe7f870428dfb39659cc1bdae489d893ded0fe44e67224f0c1e8c7c52b72015d4b);
     (0x11c32b27f3837f870bad341c789c01c9ef405b31b0d27e2e23d6877aa33d0ed724d81fd325eff6b435c75c1bcf94fe4c5ecd0b17a0a798bd07f74fd4f0f123d005c,
      0x0a4de011eb5324454530ac8c005493017764c1dd53a9fd6972ee147b4d522f3c4c3139357336eb5a6f938782a97031abb9adb5f2abf70421d193c2e4b8ebdef3a30);
     (0x134da04bf7817f77b9e6069a8dd1fe5520fa52bbe51e69aa4f711baea7fa968d99450c66879ca8c075927680cf9a1317316abddde53e0d45333323bec99749c93ad,
      0x17ddd956b2b51c6d3c4ad0d78e947ac1cfa9d309b1dea702e53a724ca3ac39afedfee0beecd9ae6c367700ce0cfcbca9ac363de792a4f505dcc566e21a98c54c169);
     (0x0affdb1ceb53353b425f009922dd78abd4fde10b5d210d1f7936afba0845295cc9ee2cfbf9dbaa86fa69f0768ebde22cbe6264b59d692113cd6bb36967bc8ab7a0d,
      0x1617c5b7d3ae30b8949026b50d67196c98c924d1b393c2cf2917343a4803cc405cd25f270bdf06c2325224ea46a42fe6db883e5caedb7d1c5bb0d2cc6d6104add7c);
     (0x1f4633db5e770d9835dcae73909051f68ed544ea7d6df7b6687a31a279617eb86b9cd1e9781db8032a9a56d48b941a3a5af3177da26e3bc83f81fa9dac86213edde,
      0x04357a3955204a0b6d0225bd17d7cef41b2d177f6d10b64a5d6459af6f279513dd3755e346e260a519750c4a1ecc037010151fc5bbf8d3e810a253562e83407238a);
     (0x0f510b8fd404a1caf9680ade52013f9ae92dc1b76e8c14d98bbcda7da273d80bf4cf538c10d0b22f353d1536d1cce6abf89bb5208c65e107a60f33ac9c53a162e51,
      0x0f9e837aa17821152222561a9c1fcb1b619fe78ecea3b86d8783410e505cceecfb0cf31252cbafe46831f05509a5546fd290342ec5c318073df86a4538fff1a9fd2);
     (0x0d56d2211386839b5ecb29eadbe2790452a89e996238faa049b8d690ceed2276ab54c1e8de0e033605131c46a9f538b5e332a51093315f74daef98b00ed399b0683,
      0x10b4b0825ce587a98fdbb4997d6c06124a1d1e8baad02d7695d789889a9cfa7484e45eb022aadcc6b6cf6b902106471eaf354c2a467284853ddcbf7cb4910d20451);
     (0x134f0525bc5d853123d309384ae6636e63f43e7072ceffcea0229986044eb2a9b98c8fb96e3c37f5841e50be65c6f1600e0180ccd70126f14dde06d034f7893e255,
      0x0f63fe62144abe92aa18aa963df40313dea0e051b0eb5b12e5c2f7e70e0d0e1f96cb01b26307479dc91cda80e2b3569f02b202651f152411319fcf89ce5250cc999);
     (0x095916b3ffc01ea7e10bf09f3da39def663a5682d88503dfc61bc815b47d9ca24d9b5f52a3558c70e18ed539af74de7efaeb91684139c330dfc785aa9e441071424,
      0x02f3da33099440d3aff3770ff08fb0cda895b344c693f984c09d1f4a52a9aa0e0d9019759e5d8a576f4b20daaa85897f858b3e81ac0a33ee5dfc5ffeb5d6d5be69e);
     (0x03e86db8ab2506d126ad33dc384780d580b8c40649227ba2f94f931fd9f2e60ef5165862b72fa18c64c38302e20ceb1426675e7bf584afbb7523c83d1f4b659d3d9,
      0x09a65a08363afc216d9f349f1b61e8c80a4256cbd0d2921132c7ae8ccf271588a1a3fd5bd0a34f691f0e893455b5983e78ec59da8ed1b49c5d75c9fb977076c7e88);
     (0x19fb39fc7ca5baf6b0f043c0ed2a3b74c83cb6ef4643e39e4dc87230293307ce85008e38320f530934f965c314931b91d831dc6c7c6c1f85b4e0a6e602a48de0f95,
      0x049cf4601c580f61ff785bbe8b5c795dddff0957ed453cf0b974d4a9379cc18ee6e35e05eb8c17705cfabc35b395d671fdadaf4dae60948e9b098a780c582165c20);
     (0x082f2288c74d249a2f3ad835e8b0c114de922943d7c833a5f1d92e4722a4b97e4426023cb05cb984ec3932904468ae183a4233993245b7e85285115d7e0bb551824,
      0x16ee30db51bbadd094f4885f1657305a68f83b4fb4be923d401581a9c05b5b95df9d211d01ea47c577ccc07c0ba91f60892070e15aa4438b82fc1507e5a92555e81);
     (0x1326653dd101948057dec624d810a458a45ad93bb3c805f5957306aab2eef39d05df3126f5af4dbaefcfe7a80b86bf6f48dd1c3d548d6e5b3188811a7ea1daf1aac,
      0x1365831ea3430ddeefa8256e187fc13c787a4286ab42efa38398027b48a8e37ff555b62bf710b76e82e2bdcb795e6d0b05cd43a3da4dc92b2a72a8cdaf74d81f9c7);
     (0x107f5256129b951200ff873b078638181541d16c0da67902dbc3c54cbbd380b174fd8074234a7dc313a6a219dd4f37911d5413ddf0eb6d4d1f1619a8177acf9a1e8,
      0x1ec0ec1dd0d78d6d734992c14b87ed55cca2baf4a02d4d5d3e2b380fbf71fab25f325f7dc1b84e1cbeecd0d4f84cc504db4dbb12c9757355e2ce625c41141f89e22);
     (0x0432f0129f11491fa16df0a18efc035601ca68c5ed7cb8f8327aff3c5bfa38ecbc9438fa84ed0e84d6edf2dc0e09914a2ab1e1d08982c4e3d77f5bab987f6cb98b7,
      0x0c20701b2cb76ed1dfd3084b1464f99151afa963cd6f67098c44ce08ebd8742c80f03c632b046b3705652e83f8c49d3880db0213085f271ba945c8f582fd667a6e5);
     (0x0b5295c0b65f2c5ff8fb7743dea7f5f6949755adeb013b3d9d1a905f064082e4cd1888c735db4140397893ed5561178c1bcfae29abfc52b47c133b6e8299bb71ff7,
      0x08490d3249603e09da3149d8001697a148ed337badec16f22c0fa5c47245b148c8f6bc33bc039a60de80f29cb97f2293c4924f5f3576b329ad150ff01a88d596c9e);
     (0x1b4af4b0fe5b7fa93504a5d2cea168c8878e092145c7300cd17032993814a8a1dca7d673aa4ca26f72caabad8bdbc0039d5f0d913d4cbf6662987ccde88d49993c4,
      0x0e717feb3495be32efa4b43c00cc6599548d7bab23ba6ca0e0d0447f4a07e381d381daa60864426a02560f6a28b0054678dc76f20fee334f6f977a069a8b0c5fc59);
     (0x0f831bd96fe5d3b322446601b0f61ad0d13782b63e3f83abfe3f32ebb1acd7c7e3a7e5e50e66a263bb90aba2a0c694c4a78e3151ca711e5d26a184bce509c7ab325,
      0x032d35acb6f75a1e1df3467e854b72fc0af5d72a60524481d479edb1dbc939d4efdb40b3b2eff7d97a3364159b53e20582c331d35220522f8cc7c170cdb49206457);
     (0x1c7ec30008c12298ff6d2bc4fdc6af0780746b35ac670b4ab66dd5179b3e1ee014b07c0bf345cf5fd47df93a5fbe8fdca4ef0706b89ee1543abc5ff48f9c998068e,
      0x1d7bb5d408c4e541f821842b82e9d8b6f49a3a5cf357300843bdccea9a8dc49c7b68390382fa6ff1a4910044c2bf1602cf6b5c375f10c27ac334158500c59a8c8d0);
     (0x0b41c5c60f0401a0409e307fe2a80968c36d902199a8ea2a63d0b2ba6504f7d2a09121a491347b380b6d408c8811981691336aa7f86ade4bf599417bb634fc0ef86,
      0x028ea3f3665f532b5a3da657d4025342fec0680808cf933bf8ae31d121ac1c09c2e93a2174c7e715718181a1f6c75c727c492f36819335b96cf566d5bf38281d736);
     (0x1494766010d1b9fc5bdb708925a0f6defca021a328a468bd4d4b5ecdeedcf7312eee300788c307d8a3e33290862366ca37d25d932b720c9bf72f36c0be9c3a5e678,
      0x116999cde7de4f54b626f88413f07c2823c9d477b8328e85bcb6a9f14a823de64cb61cd5c52fb60c61a9d8b627a56883d45418f462e3ef0f33b0354caedcabce0e7);
     (0x0c66edce4f90e35236752c04f5aa54f38e7106943fc771172754f248c1a669a29129412095c604821c1d5df03a64b47c6f493250942600130a6bbc3d8bdfb1eabb9,
      0x160cbf01fefb84bb04a54fb321a87fa5b0ba6379d5600eb03d65124e59fbc0b1977fd1358fd4fc8e7a48557c55f7fb6cc19282c80122b8020683c9ecd44aa083964);
     (0x1dbace1242b3229a203598eab10e04a971ee9d1290abc6143f17fdc7931ece88c1dccea5d7c0098f216ef3a4dea370ddcd4531bd2c55804a7d0a56a9fcde3cdbcc2,
      0x1bbe5d20c3be6cc7e6f239126c6c1a259941c9a330c8953f6e5e001dc9d9bc7861a1ae4ac11bbe8c4106521d6e851146f1e80d2e1f91a193c4d6161ba3ab27e66df);
     (0x176a388b8a4c1b34aa3c3abc5b2b6d4ebbec21b527e6a3d67ee5c0076368945470d5d4954dc50790dfdb9918c9c1617854b65df2f37976de562b58bc421df25ae02,
      0x194afd288596904da4395f981a58bd39ec17c5fd458e0366c87b53811e11aa405619c1b2555fa94583c7ca4ea2afcfbc095d46554b5f9c557c186b7290765d6f7dc);
     (0x0e8675424a60861ae6fa3c4235a1cbba1dd5e1ae6667bac82336c0848c0dd297a3e6c0ba17b6fc421a134d880f41eee99b058818d80f32ecd57c6d90a791163a2ea,
      0x187045d2a0d50ebf9ba8fd9cf4c96c468a8840589a224a1b36c4a7cb8bffc694050b38a26268f61980692f0a9cd37e4289638f733883ddd2d94bf486e2516668214);
     (0x06f95c777c037e38c5d3890757fbbdf3b0aa8e4b3e05750c8ab939f63e1178b3bb7379c9bc78f3a53154e4966bac6b585afe7ffe34184047dfda1f8a1359b15d87d,
      0x1a2e49a593ed5053cb1d0ff8e4274fbe0bf13298036bb9ccd264cacf3aeb15501c3fb35056121b204bc3ad103970ca6562c4a2697177052c77798d8f72b88d0e5c5);
     (0x03d134528623e201915ad8a4484a50e6ae873d753d8bf5f36f5482e48db4e4f3b6162b9d2df5dbd53796181c8457a2d72f2d12e0870304e2546fbf9bb8277a8536e,
      0x04d9f51a19da68afa5dcb443c37cec1499c6d9db191d3a85b48bad8222c8dfec2eee6a5c915c7b40a9fb96b33296ec2cf93a5f7a1f719c7666713b6ba02b2385a20);
     (0x0c88c96f2573b3a47819a2cdd4e63decb45e87859d9c03883f79bce2ccbb354ed47e53a3a5c764cef6c3bb9379c68561cc65c1c8f8db88c3af3a02eebc6686f75f7,
      0x1df2a17dbc7124fb279f367762ae530004924dfbef49e1d78b35b6b0488f52a267c1314fbe36d4e52a6a08c92323b2090c16e2062beb3d07bd38bcf11589ab1326e);
     (0x1fcabf3cb3cf91a505ed0ca878714609c98fbda11d2c9a8f6d1e86a0df4d7440401bfefe46fa24305fa68395ae3646f020c6a45654ae1e813dfeacbf17acf739170,
      0x1a09930eb9e84b5cd0b5bea8428ed2ec85befb61bcca01a147dfd06f0856f7e721801e534c98d53e567116d47d5cefdb10a4ff5773bdc1d73cec0f70ce00bd90a66);
     (0x174a6bc1b6153d7b69a8a3a94eb72edf2c151a993eebb4ad5c2ccc1380d167edf8867589ff85e6055b39a23d0509a6ee04a702c086e1c0b327f65a63a6f5acb9498,
      0x088850799213ee8ec496b2173cb436a6551530c81f30c0b680ee2b5d3de2c09e5e2590daf4da404f73cb89a2d0c849ab16cfabcbee26aef40a64e75f5e000836e3e);
     (0x1f83781ebf54e087a3c11f1f2ed33834220f84fff2e6d7eace56309b7b29f6fe21ea6a34a63bc752f293ab98daad9c384d86faca32a3292c0f7cf6484457de76f5c,
      0x1152f72ac446d84fb99c067da118bac58d5f27513faccbeec3918d98a0d17a4b2d56802d905ce45a879bfcef56ab4c2ece16d16b34cb88793ba2cb9d152fe153dd4);
     (0x03c6106c2b50d79ea39ca3d909f7f36faa7f7380f0edca680a8117b67f5caa684cc5bb8833c47eda44770f78accb26844650d74081ec7744a71459ff133dbf9bb2c,
      0x11cabdfd1dfd9ecf871cca85fcd44b06a9e67408fdf997572d02dcab71edf104f70bb2a0aa30082b947a71991ca138bd22a9dcb217e2df1cf9ca52e2f52cece46ec);
     (0x15485ff00022a22acb7d5083c9b18c41af3bbed90f26e46ba0cee0fca535afa2ed2cdecddead93c0b384586836367528a5f5b950ef004af2a320b73383fca941fe0,
      0x03851c85c2a9b44cbb01fd3fff4d4c2322fefc0a45247d639abedfa2d87af748e13605457907ddda2a61e17bfad33d318eecedc4660d18cbd96d2690ad1408bd459);
     (0x090920e531118916be886df70b28110a0c85652189463ff16cee1f73f8f837ae3dc6dff6b03038a895244772325fa51b6fe30ebe508a974b8a4505493e75ac09567,
      0x1a4deba195c6d39c6326cb3c091957f97402c1e6fb2653c0a6e57cd5239b1c173786dcb660be4c117962753aeb89191d745065d49a6275b8d3069bc6ef71ec2c8e6);
     (0x0d0aa57639eba1a31ce5058f3edd7dee9dd9fba51ec954d92f0ff2affc0de9cfcbdedb545915ebaaefb779a5084a1414af66b66420fb279c9c05ec28ce2c49a64fa,
      0x0de2caf00c734ea9dfcd059a955a3f586908b56c35215490b2b9da4c02e0f45a339f866fa2ac9b21ddf780cfa145ce107d29f8e254e0d0e85b7a7a4ab73091c5f4c);
     (0x011f93796165336e4c93323adf3e422f73891e88e67920af859f4f4a29fdb401f862e707b888f9e4ebebb442433c8a4ad3ca8a5261418604091c86b8a0971588835,
      0x1c1de451c31567f07392aff465cd882f28bf5f57e12aa5adaa0dc0f2a94dab0ff35e06a90736a066b49a19f77997c62e6ba91bca0933af55768aeac39804038482d);
     (0x1882af928f4b181b0d23a74279eb68568d4ca3be70ad88236ce983e6f5b01eb506fe14b95ebb436c54bad4beeddda800cc82e736972dee059594996f3a904fd579f,
      0x0e4c35e63da1f54b2a9f11b858de07e28771ef2f71c372080fcc7671d9f78bd277e7543329fa50e96b9bcb9378ebc186c167828eab941b6fc680e68afedbc046eec);
     (0x0c53757cfcabb3a41cc1e2300a175377624acb2ee1eefc931ca72d835ab49eb247ce3ea64116b567dce7959f58a7ccc605be8823754dd6886c4b4ec2d59e009040f,
      0x03f1bb76f9e26da7c44fa548304ac8b106b10d55939bf8b74ac6bc25795740fbe29b724d695b7f8e1d2b24608528b1f2408bbcaa332b2dc121bda8402855b3c2f87);
     (0x04371232708f88292430b139590d3d35e3fbdf3b2767c327003749b2646fca6283944076a98062133fc59578c7ba2b0e51926677dd85b29a05d0df7b1581647d43a,
      0x134d78ff8d1a5aec6534a3415e3cc6ed5f69d25223802e8749894b4fb97ae7fd72c6164942f07b61b2b0f6d33f4db13b5ccfba8514423fd8389402177904713d82c);
     (0x03e1f00ef6cac299a868a35e817af2f56ac2b599602f524fe2b072361b59ba65f4e9da323ce935fcdadcce8d964704a742d86a927c71038cc59fd40257ce53143f8,
      0x0e8ec49b93edf55f5c3bcfa572980bd6da2ccd6da9f5269691728402461788f5db64277ff708e8e1db28579a3a0c90675deae24167fd10851555ab10666cb542b7b);
     (0x0f1913e05321ce09857c2f1f7a8c16ac7fd92a5bbca6b5b2e08452cdeaf0627e04feb32fcb75ceb8deac529732af1140d79f4807cd7b671d101c97564efdabe93fe,
      0x1ff713f1054a149ec8ee382821112fbfbea05a62900b3d1d1273e7e513fde32dc41fb4c3792e8fa2fa6a38adb92b9784a6e489cc8ef592e5305d815236ec2848159);
     (0x07531f60844e40758f01bd0bf368fa75a3c61e188ee3c830942c4efc46d59412a3f685a09116237885f45b66b43c153f57c7dc0f5224dfde51b017713082a63149e,
      0x084dd07a9f16e2b1acc17356f81f660dc8c2817c68b4b7241180ad01059221ff525109797992dbdc53dd387c176f1f54d64657de7db5ad8c8e96432339595504e06);
     (0x1f61a50cc3f9e5bf989d7fa65229afab056fdb60543a4bc045903466f5c3a1b21a357e91f6a63d880174434effaa2a18b81538bb54efc58832d6732d621c815c022,
      0x00fdc8519685c7bc47d96c23135cf740cc49ffd07ca06df224d06f4964a56dd62e64711da7f9e1c109c67930e025f2e508fdc6e75bc25f11da0685bb54b5c24c57d);
     (0x00d1d59ffb8a3d4c6808edd0751251bb8e16c00a0720214cf7e65387f0655f6e2962fca44fd7e1cdfbdac97a4732eb44d4d6e81d506203e2adbb75923a51567a28c,
      0x0859a7b07a156cde1eb10a3f0627ba71c83fd79e2514d3e7d3ea48dc2b2b46a81c40ab457ca6b0651f88a282fb84989b33d9173ab1274c1ace6ae27f5b6a47448aa);
     (0x01f24297f337cca50ee2af9a948435346161a1fbfcddc3e8555d0ec38a47dfc0e02d050357f8af842562bd800993d8292b2a7abd0dfe5d26fcace67973102dfc559,
      0x05235c0215708b230d71ee18feee55abc2582edd6609dbd6af13a7c0b2c1be2142216d362f1016d28cd818467922c5f3094b9657fea99cf6b4f58deb7ffca975353);
     (0x1cdf3d667f6624127a1b523c3fcc388ba9dc94f10b3636a59b838a562ef955c2745b299c94bd5be02c0e95712f8b1125f09da6d56c05c62a330ddcbe715bcf5aa76,
      0x057b3c7e642e9a611727213695196062a3146af546b29cee0ee7565fb49e27cdce0d7e114d2723eb3e3e0a7b402c2b362433d94564dd7a0cc8e0b1dc9487c5f2e00);
     (0x0de194b15fd93cfd542b928464a9dd5a86c6a157cd3b0f3f4eccf7669d2cb6f20e5e80401501b4dfadfc409e8bc0aa143683ae3bc498478ea35a49acfd671427402,
      0x0b4f8a8ee385c03413fac4aeef2b32ee6159c55036f609f15757ad84e96d530b76187be702da580c4e94fa23bc243c5b3afeda186636105f691528bc7a84141c24c);
     (0x171ff4b9804c48f35f422b7cdac071eb3091cdfbf3f4005b421a71b6e85565362e0a36ec22a38dbb7a831c1afc7d5c19bc24b3bfce0f1d26f9fae368a13933fb376,
      0x082dd5615dcc479981435f379d54bebd00bb66c1978201cce2f984d4a439b63fced0bd1565d63d5763068acf68595ce4aea36940c1c7ac5d32dfa4384780393888a);
     (0x05866af4a2aeaac5c5b7ab3947df49d80903d4f083012e090d91ed019b7ea33af9a9ee256f916c43b78c6c95ce3ac6cc21dd498f42513c11102294c82b668fd8375,
      0x1ee6329248341f59bc47186a79eb40b45e6dd9a9139979cb5538b4c7bfd3c50c62587bcc298bd8bac529aaae74a849095314abc5022c3880d1dd2896f1d27bfa280);
     (0x193ec7ce60c2ed254947e02e93db3b9fd53f8be228b192d67842dcac741e52a31eaaea341af4552236d1511ff98d76b80041dfe0d04f4e33aabb98e348a6128064e,
      0x0f9acf2d89411619ecaca9b4b07e6d63ad4bd19a9cec9abf3250a4cadf7ff33a04f86a5e5494e7c4861908e7547b628a6f4c20a8ed375a73de0855f604ddf650c4d);
     (0x0641fd12654177ad0866cabdc88d757a2dcac5d7e3cdafa30948083264cb5ac437fedff2602e5b7887c183478ab7f078207570251cbc12296de0181f725421ec48a,
      0x07c05bd19ec6ebee53ed9cb69f9bfc57cca03d807265e2ee9b3fcd7ac9b13402dc91d71c45677e3bc2d67f0d8ef4342f514926ba605b2fed5f9ac658e8523d8b31d);
     (0x1f9353edd2f8442b406c3dbbb0bc2762819d057a90ed57a95fd3e7102557dd98882b7ae1110620bbe285385d1cc0e8f751f9c3befba4e790038f63839f8f56ca322,
      0x06939162a0fb7291c7f0b0dacb85ad4f4a5fb9f03306ff54648bbe142a571b22cc30a2cb8b5d032673806f49432455ecb659e763a66df2b772085f083a87b5ddda4);
     (0x12cb2af0564f57b4e2e3ca638c8affba7f8d3ed2fa55a5f4efd41ce4f74e5a9060d1bcf0ab1158abd781c9354bd7f98d83b6529e161e283fc9045f469c98d0a9d74,
      0x067adb3af5fb5920f0f2afb3698c4a1b82fa295b8c9913a4caedead6af0802bcf2f16b7d646e5f6ee6a0559611c69c70c28d981638fc1ed8504c7ef19ee65b3beba);
     (0x102c4c13de276d541ce7a7159404ac1530cffe1bab5b67eb22ec5f78e9aef84da04512bdd2b4a3524dd52d2821662eb69bc11d716018c468b202299a38f1cf206ed,
      0x04fc9871bc67366b91ec8cd32d3f39ec2f152b0c73ea465ad03a3d5e52fbdd75f5a2f7689246f045bc620f8aab34476a1f18b723c1243504202c8143c88cd2b3578);
     (0x0af117c2d67a987a686128267cef43fe71c61d36b3633ea60a4053e260752a2cc49539d94363673000ab6d562e0939f45bb8ef0a5ef9dfe7ae55b2c76f8509125a4,
      0x0bf651f898da223fe27c4f512176c60c423a1dfb4514a855b23cc3bd6b6611f21c49f3e9c96b10bc5699e0681bafd00d3336ae88ff9e4f610893f16b1efa1370d2c);
     (0x0bbb753efdf431c782bce5d08579e9a25004ac9713d311d62ecb21cacbbf7dff6b2df96b12a910ef2cbb07c97533a6a19b2b73a8635eabac10f4df73690816fe00e,
      0x135ff39be5d191a6c7531d74e8c119292e916d6422d602877ab96074ce735b3daf7a56c546b15bc3e261e8e928684bb7e3789a69ee70ba1b53fe8c7bd0ee7434bd1);
     (0x1bc77066be07e98bb352c9fb711204da722256829247b4e88343ec0b11ce9073ac71e200b11980b964e0ec2493e845ca1b6b0dbbe1088e98351aa397103195d1510,
      0x10a962881c6934315639ee046fb0da5050c64c9903f90fd4fbfb1c708586ef49577f9d5adc108540f6ecbd90077d0a8cafe64850e3c163fcbebd828bf44f3df128b);
     (0x03b139194e18c58c47a93221748d1fdd8ffdb4a3790fb052a7425bd38f0c53a4d93cebf522b9e5b525bcc2f42b9ccfbfeb42faf1a0a54b0e56021ca176227edec4e,
      0x09309e980774d9d43ff6dafb82f5bbc434490c647523d6552907ea107aa00e5e51286c31e724b35ef4eacfd0006a4f7943731a185843a125c28e0291347437423d1);
     (0x0562ad40dc4baa302f989e5b82193c79546f41ae0dbc0c4487b41ececc0423009fdb53abf5885054971f6ea77931cfa68099190df44741b1f9c58b1e86bd49215fe,
      0x17feca2ee7a67f568685c85cdbf148a98db92e490e0cded1751cffaf0c7078b42723fde1010fb51f0c64d958834c78e02d00ba05e3db336ce124b3ccc757ab3f38d);
     (0x1a46c6fb0dfc45c4e6e87666aab1e8a9bd077d358f9d177be3db6925cf4449db24b1ad3fa9ffeaef647f57350ff80455e7778de2bc3b9262da47df012a6c1312cea,
      0x0a48ca9faac91dd4e8b3c6d983b544785ab5a512ca9fa6a9da69f34ced73643f7288f09e3805c213e669f802d6caef1017718cd8117e40052ec1ea097770ea3b2c0);
     (0x193fc83e1079f6ece90457fba10d0f5fb17063d17a2d28c2e47049b1aa5936a7f3527969ee389dcd6342e9b541608919e15d28f143d13857a8dcb5d5ec37ea9d21b,
      0x0e21c10f966c956de70199067810cc8d9bf01cb628b71663dc6159077f68c78e1dceb17fed24d7d7e15d73fd83bd831983ad541491302ce9bc3684e9f5a57179123);
     (0x1f22bc273faa557cbeed58ab161b02b0706b7b09593efd0b5a6c6614363947eabdd0c5d2ae9e1dd37f2295d1672683c6ff81c9cace378b53385880de6acab1aee67,
      0x03f5b66f5b281b6663c6f35395d329efdefea521299773eeefc4a6c422a542d31b003d6b7eee22d3f7b0fd515c548da7d7f35812e18543f6632c53d5272ff93a3ab);
     (0x1c0452b0a55cbbae44c20a9ced331d81f6ebe8aa33cdd42da990d88091881b0dfec83ad1589e7204bf2c9207e04f35642ca3484d08f0a72fccf3189ca338bffa69a,
      0x03f7f8ebf89772d45b4718eb0a2b99768d6a25cba17bfb6c4981958b02df86946d362bf908e52c77bc430e54520285a9a13e0fa5ab8bc93fdfe72c1eca366219b81);
     (0x1f8e08255f256dfb249e184596510b7505c11d082c75e0a443b1e21c782fe3c1677e0d3ee2dcd2993dffd7fc869335d2f2c6680d0d711d0d9a0843496aaf5acaeef,
      0x088b6cda52b0107e60c358badac78643e2cd1f1c72bc089b7bd5ce80a063774d5c878dd2e5357c2fac2d52c9435b854c8da4a62675ef93f2c086e03f704ccb21085);
     (0x17b5a0f014cc8fe128d2f729fefe88bc9b9f4d5e671c74d1639ad6f4ae5ecb44606b3bb0f4496c95becb71ef73063d448efe628b79c029f8556172bb70e9842d9e5,
      0x095e289257a510a853bfeca196b9e1aeb45fa6d909344f2ab3f52424361fc96795dee321701914e8a30b2a803aaa6c7a4138d88489e9aec7db9371189ce519153c7);
     (0x10f92a699cb99ef781b3152bb2dc8e4db370a767d4ed4c5b1c04e326fea0e787cd43256117a39adf3fa3d89209068581902b4a6f20e5541b59c3988866d0c6b65bb,
      0x1f45fca61d315b9357622594699b428be5b402a80539c259f3d52efc1bcb48a149801507d7022e2b0553c69f31fd921245bdcdeda445ef4258d0f0523a3bee70910);
     (0x171e3f7350b539793d688b1c3f3c943fc7c15666af2f97c57b855cbd47cfba57a51f495f4ad24db19a4619e8d1e337ebb19875201207e501226dc4ef8605206aff4,
      0x17a93aecdf5577e9e76d1ccbdb7e54fdcb5bf795b20d6e8a7ccedac3d4212fbcdedb1f3fc7c481ca705e6706abb12fb8878729b5d019a867e27fd12b958900bc31e);
     (0x1e44620ef3b171f6fe263ee11a50045c2e1d9537d9c7cca3af6b70c8fbdfd4f07a01fdb22ae426deadd14d59592853da6442a43d81e5fa97ab5bb8d2857d9d5d70b,
      0x026339a618fce00f28da1fa1283169676cf32a021f260160c0c0e8e64ad9ca7f837d5ba230913c1b2cb8fb3f37d3af1a6a663c23fbf18c1a124564b4f946b1674c1);
     (0x0ebd7b0a944855704e377ccef2417b5f7f49ec4cab958607b05a07eeb61b1bbd4160bb40b903c3954080eaad31dccd3df8542308a838c7a541c8b2cd40bdcc73ac7,
      0x1624962ef2fc32aa032af8d2a270330e760d584f39dd086b51584f4eb34b7b8c02a88bbab6574ebba2e96930cc3f7a84dca09bb46b01b312d83dceafc83a1355202);
     (0x0f6deefaa2d3a472613b93173045f867cfd6fa3dd17cbb1a0fd628e6c494616cfe8d3fba79c08909025ba5da81fd54e24bd524ddff54d77254a5ffce12074e54c0f,
      0x10672e62dbbdeb6ba4ab304e1591fb0330ad919a170bf0c902559327c41fe0890b374074fef1d102f98d9f926a095cca5d55d6556f73de0f537b627c104b1ce0182);
     (0x1cf4073220c123ed9d97b16778d6acdbd07fa9e08f86d0650190b745ce7fc1904f83e8bfc03490f7816cfd921cd1bdcd488be3068f1b308a1ea9ff05d0408c0c2b6,
      0x08d5fd5be79d106fe762d08d24a5f8f5347dbe78822fa675beb8e25e0191dc4589a3ee3fa1f6dd5ece043c42e5a15fa0f63ec0c770e8ffaad16ca4623bd66909c77);
     (0x1a0d5d0ea21628868330db9ab6416901d5a1fcbe1ca727564c9b22ee022cef0f1f4ef1851cb1e0a3c90f1a87da421ab332cbbe415906e6667cd8e6a7bc6526c7d78,
      0x186472d2b35b88bb8b89e29c61218582ceec2fa344e0961123123d0986f6118d9b3a3d30c3c63555528978639b2e77776bea27b922295706c61b154b4c48a583eed);
     (0x03c482cd2363fb7c096cd78d9ab8e1c0500116fc76403f299f16df780b1117747ebd26354e8ebac830e77f9ccc4dc860ac1d82174d486ba7af90ec12607cafa0653,
      0x1e263d2d0bf22d9ac578ee22fdd14eb4d24f3240ab23772bd6b795d6a9ea53cb38f5b1940be0be7fbcc00911d792b93c71d20411eb7c24e734d3649b5fff878269d);
     (0x1d29589c315eea26bf38839ccc45cf3e81f3f3369e0037c7b6a335d96c436035bed9af789ac961904556b073a6c125bd046accb7b06bbb2fb66d3f1467427c2ace0,
      0x040a7a723c5ebd6365caf77191c2f3f05c841ff8f96cf3318894daac91b3c8519b0b4c1c89cd507e57001256566089c33fcd22c1bbe644a5c847fb2af27936921a8);
     (0x1ada74087620e9e044b3f48bae578a24b9fc478525dd06bfc1068defe3430f7be2b6cbbfce0d4835595fba76f276392871a710380c1c4735464fc67dd03ea150fcd,
      0x00edd83e9b6a2b137db6a1021d0e5e24393d52447169f892ed431c8bd89f47749375a83cbbe0401280c284c8abcc68678bc7ba4576976b1ccfe82bb0a4095a4e1f4);
     (0x04369da83ec712677822f523d913955e1caeb58e8346aaa0d7d08aa9b8092d5669db10fa9bb0f46c2c12405fc2c73f5d0b1ba3696d18a3fe17ce7951ea60fcfc299,
      0x157f78ea24df920ba0142445868f2f9f0229a1f83b802e2b82c2f887184b6d2e2eb8daf417672a95feb04666a6ac68f3fb42f6c12de6f26dc0fb39b8aefc6f4b7aa);
     (0x02e6f5ef1f869502e44d5d91e3f6adb19c78ee6d95fee8a6dcc00a2a13ca3c5f3d8a89b1a333abe07c7924c8a7581a0314821c42eb3f10ed98b70a7769237caadf3,
      0x03e08e06e31aecb75668c20e2ea7663d7f1003ea33b7ca1944bd6b881ff4a18bfc5a304d9013022d65bf651af295a3ae58a4665d3c8a925c5cf9adeacdea7e4d561);
     (0x01b382128a5a8e6312cf88c2043b41b6a507c087d6f385f95545df831040406bef579abb342d5df696e063219147e10cd53439c136e2d913334de4e0dca99cb9316,
      0x103fe01d2d744d134547c6afcc734f50fff4e32e1bcf1e2586e3d56f74bcf08985bfc062cd6ca886cff754ce616ba3229b6158e1551703a02fd02923792d803a3b6);
     (0x0233e186e5003835817ffb2e4e3aa6dbfd5544f596ccbb8f3e0b566bd652aac7b59729b4c8de9e2554013deb607cf32888b7a3e66abcd35039d304d0470a02840e0,
      0x0061f0a7bda627e0c0758a3845713ed82689e16add24968c2491a1707566779a8c0282ea4b15b3443f1fd15c0f2c0d4a4d110a3459c4bb1a2f05b707ab8494726c8);
     (0x171687eb6789ad4de8698369d8f9a764b35a3de1968e789ff2f3acdf40e0f2ab620028485b2415aef9fd58ef3de2d031593b21a140dc3515503507181d290e696be,
      0x06516e52b9682030029b40ae02391c34aaac258239270eab04f6e764f90f11736985df4cb46214429bfed19e8fb3cd160d8d9e338d2047d00008d72b38c9c4c26fe);
     (0x1e237a1b7287630ce89684693a2e17dd1524d29aae222742f1692cf722d6e9b07b965a983ebb470643b30d9c7b914e7431bebb4c39ee7b6c3828e16240be8374d4f,
      0x15d2d32fdb86997ba7e4712935c18fea6714f92c6233e0969ab77a9c005cf389c096e17da0ec388fa43cca260bbdd0b41cbdf788c8d1dd8360792d0612c37e161df);
     (0x157312e8556928ec7c7b57453a55469913449fe46c7cd3b12e8e5fdbafb2d0138d1138ecd6d06a2dad67ca269b4c62ccae541aa2af7b3fb1a489cec23c75c6221ac,
      0x128479766a424b8eafb0d5f06f9f487fe39de7a469c32404121af32e9376e9eb162ae3c308329127be852262aae68ea151d20abe51e5ae0eb2107c37b58e11e7478);
     (0x141d78612dc67590ef35462e0e321652824efadb77d7f3adfa2a1058cee68d62a5df17ccdd918abc3979cf7f2120bcb1fe3c2d9b68b77b5dfce7d5aa9094c38f5d6,
      0x12210402b4b9321c24b6caed25fa36a59e7df862f2994a29781661daead10955372cf350de16edc1466a0fdc03e4be5b7887711b616e03335dd98340faa67514a46);
     (0x093f6d5f2d341e5eb99e53ddd5e162dd3c8056610bf1161596512d0e264acad32e80c90dc93f0dd4d061bef7d304c024e4d1360a0f1a696afe1ac2b1423f38cd27f,
      0x1a463b49bca067d48d36a5b01eeeff5352effaaef75acdc2c906e5d84984ae4a546e1302ae1ac6a5da961b0f8586f63cd2a8d07f93ab58a64929a8b9d5509a48b3e);
     (0x193d4a8ddf80d83384f158a98eda5ff9d60e58901bb19329dc590ad1983dfb914d5942b10f846c0b3ec587d70ace1fc54625a38f656f3b74fa3a039a02a15727332,
      0x1389febe803e41fc04e5a24bd080dd13ad14166a11c4d2c3bc65cae82727d7340fc6b61c875a9865695a890b2a55abdd491d55b149a8b58f4462346736686ca250a);
     (0x0ea006a91880f75e763e1f18c2ed780b68b4d19fd661e7232dbdf57aa7e4bba204f95565ef9d20df4594380eac681659e2dc5c9211facc76444e3e9eeee368a8233,
      0x1f4e4278653b36fb2a7f721ddd898ac0dbab046d52c2384a333fa131d4cb519030ebad1b059f797e9bf05937335c7777efe863767db7375ccceb078bd74b4eaa958);
     (0x0a7498f6440a6b87efc0523f6096c979eb0133368d632b1f54320af39f94485c14f8e43b0dbaada3e42a1413d6aa03c6dd63a3a26242112e219a14849e2893d3ffe,
      0x047abae784afc3da1fcb9a6a917cb3713bfbdd2cdd76bb07b069d6a7391369080410caea03bc52e1b56ee31e574b096a2a3757fcb0bf88f1e3e652d43e357a4217c);
     (0x0535333b0026c43edc64b2d4c3f36caa02d2d9d0fa66c597db9c213e75da6c1b074e1d5c45b6702e4d689e2304fdbf7f81f7d7943809f34b737a823da76d050d592,
      0x0c821130e89b1d1f314dd0fe88a90b368cca4999afdabba36c99c232983c1165fff4d5f8adc547df3bd0c0bf663e62e8dd31b2f7d587ac78c971a20ad85a0914372);
     (0x19e0bb99fbd218e94a9a0b5c4c575b12e8bdb41dd792f7d08bbfcc88dbfeb492f00c24374c4687de3750a5c2a41a5cbc11fdf3bb5ec73b6b09457d106af25527f45,
      0x1478580fa0141eeba83a20f95fff865f2d151c5022e5ac2a6a97c70a786c7a2d4ab70ba838bd057d063015f295938969bd8b1eb624238206a798fb2cd2418a64f27);
     (0x1c2b6e6d2da368932c50c35e9ebff38fde153b15e373dc679483e14213f9701f9ade3dbf99e4c16f7417ab73046cd53d43057366922c1868e55e558531a183d14f9,
      0x1f80536e5a35ad0307a9cd520554bbf453d3ba90d2c088a3b9c1cce96642353f91d4858be19fe46bc02a0c92afd17248bf4ce3f036e5fb14196a4ac80119499ed54)]`;;
(* The looked-up entry (x part, y part) for column j and table m. *)

let p521_comb_ent_x = new_definition
 `p521_comb_ent_x n j m =
    FST(EL (128 * m + p521_comb_idx n j m) p521_comb_tab)`;;

let p521_comb_ent_y = new_definition
 `p521_comb_ent_y n j m =
    let y = SND(EL (128 * m + p521_comb_idx n j m) p521_comb_tab) in
    if p521_comb_neg n j m then p_521 - y else y`;;

(* The states: p521_comb_st n i is the state (xS,nS,fS,l0,l1) after column
   15 - i (i = 0..14). The code computes st n 0 in the top-column routine,
   st n (SUC i) in the column routine for column 14 - i, and the result
   from st n 14 in the last-column routine and the final negation. *)

let p521_comb_st = define
 `p521_comb_st n 0 =
    p521_comb_begin
      (&(p521_comb_ent_x n 15 0)) (&(p521_comb_ent_y n 15 0))
      (&(p521_comb_ent_x n 15 1)) (&(p521_comb_ent_y n 15 1))
      (&(p521_comb_ent_x n 15 2)) (&(p521_comb_ent_y n 15 2))
      (&(p521_comb_ent_x n 15 3)) (&(p521_comb_ent_y n 15 3))
      (&(p521_comb_ent_x n 14 0)) (&(p521_comb_ent_x n 14 1))
      (&(p521_comb_ent_x n 14 2)) (&(p521_comb_ent_x n 14 3)) /\
  p521_comb_st n (SUC i) =
    let (xS,nS,fS,l0,l1) = p521_comb_st n i in
    p521_comb_col xS nS fS l0 l1
      (&(p521_comb_ent_x n (14 - i) 0)) (&(p521_comb_ent_y n (14 - i) 0))
      (&(p521_comb_ent_x n (14 - i) 1)) (&(p521_comb_ent_y n (14 - i) 1))
      (&(p521_comb_ent_x n (14 - i) 2)) (&(p521_comb_ent_y n (14 - i) 2))
      (&(p521_comb_ent_x n (14 - i) 3)) (&(p521_comb_ent_y n (14 - i) 3))
      (&(p521_comb_ent_x n (13 - i) 0)) (&(p521_comb_ent_x n (13 - i) 1))
      (&(p521_comb_ent_x n (13 - i) 2)) (&(p521_comb_ent_x n (13 - i) 3))`;;

(* Halving mod p_521 (a rotation right by one bit within 521 bits). *)

let p521_comb_half = new_definition
 `p521_comb_half (a:int) = (a * &((p_521 + 1) DIV 2)) rem &p_521`;;

(* The result: the last column from st n 14, then y = -N / 2 = -(half N),
   not negated (0 stays 0) iff flip, as the final code does. *)

let p521_comb_result = new_definition
 `p521_comb_result n =
    let (xS,nS,fS,l0,l1) = p521_comb_st n 14 in
    let (X,N,Z) =
      p521_comb_last xS nS fS l0 l1
        (&(p521_comb_ent_x n 0 0)) (&(p521_comb_ent_y n 0 0))
        (&(p521_comb_ent_x n 0 1)) (&(p521_comb_ent_y n 0 1))
        (&(p521_comb_ent_x n 0 2)) (&(p521_comb_ent_y n 0 2))
        (&(p521_comb_ent_x n 0 3)) (&(p521_comb_ent_y n 0 3)) in
    let h = p521_comb_half N in
    (X,(if p521_comb_flip n then h else if h = &0 then &0 else &p_521 - h),Z)`;;

prioritize_num();;

(* ========================================================================= *)
(* Glue between the node facts of the code proofs and the definitions of     *)
(* the comb:                                                                 *)
(*                                                                           *)
(*   P521_COMB_LET_MATCH def args facts  (the let-chain matching engine of   *)
(*                                        ARM's p384_comb4_math.ml)          *)
(*                                                                           *)
(* Unfolding lemmas: P521_COMB_ST_0_EQ, P521_COMB_ST_SUC_EQ, and the num     *)
(* forms with bounds (every value < p_521, so it fits a bignum slot):        *)
(* P521_COMB_BEGIN_NUM, P521_COMB_COL_NUM, P521_COMB_LAST_NUM,               *)
(* P521_COMB_ST_NUM; P521_COMB_RESULT_NUM gives the final represents         *)
(* statement from the last state, the last column and the final negation.   *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* P521_COMB_LET_MATCH def args facts, for def one of p521_comb_begin, _col, *)
(* _last (|- !... . f x1 .. xn = let ... in (...)), args the n actual int   *)
(* arguments in the order of x1 .. xn and facts a list of theorems among    *)
(* which the node facts |- t = p521_comb_<op> a1 .. (any order; other       *)
(* theorems are ignored, conjunctions are split, a fact p521_comb_<op> a1   *)
(* .. = t is also accepted), proves  facts' |- f args = (t_1, ..., t_m)     *)
(* where t_i are the value terms of the outputs. One pass over the          *)
(* let-chain, a keyed lookup per binding (with a congruence-closure retry   *)
(* when equal values are computed twice); no arithmetic, no rewriting.      *)
(* ------------------------------------------------------------------------- *)

let p521_comb_glue_ops =
  ["p521_comb_add"; "p521_comb_sub"; "p521_comb_mul"; "p521_comb_sqr";
   "p521_comb_dbl"; "p521_comb_dsub"; "p521_comb_quad"];;

let p521_comb_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p521_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p521_comb_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p521_comb_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p521_comb_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p521_comb_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p521_comb_is_opapp r && not (p521_comb_is_opapp l) then th :: acc
    else if p521_comb_is_opapp l && not (p521_comb_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p521_comb_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p521_comb_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p521_comb_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p521_comb_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p521_comb_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p521_comb_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p521_comb_op_congr find e e0 in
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

let p521_comb_glue_fallbacks = ref 0;;

let P521_COMB_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    (* the quantifier order of a definition is not its argument order *)
    let dth = SPEC_ALL def in
    let vs = snd(strip_comb(lhs(concl dth))) in
    if length vs <> length args then
      failwith ("P521_COMB_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "P521_COMB_LET_MATCH: arguments do not fit the definition" in
    let facts = p521_comb_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p521_comb_op_key e) (e, th)) (rev facts);
    let cl = lazy (p521_comb_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p521_comb_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p521_comb_canon find e) in
          let th = TRANS th0 (p521_comb_op_congr find e0 e) in
          (incr p521_comb_glue_fallbacks; th)
      with Failure _ | Not_found ->
        failwith ("P521_COMB_LET_MATCH: no node fact for binding " ^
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

prioritize_num();;

(* ========================================================================= *)
(* The mathematics of the comb, on the exact integer functions of its field  *)
(* operations (no machine code is involved here). Main results:             *)
(*   P521_COMB_ENT_BOUNDS  (the looked-up entries are reduced mod p_521)     *)
(*   P521_COMB_TAB_POINTS  (every table entry is the affine form of its      *)
(*                          point)                                           *)
(*   P521_COMB_RESULT      (p521_comb_result n represents n * G_521 in       *)
(*                          plain Jacobian coordinates)                      *)
(* and the parts: P521_COMB_LOOKUP, P521_COMB_COLUMN, P521_COMB_BEGIN,       *)
(* P521_COMB_LAST, P521_COMB_ST_INV, the recoding lemmas (P521_COMB_R_0,     *)
(* P521_COMB_R_STEP, ...) and the no-exception facts P521_COMB_NONDEG_*.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The table and the looked-up entries are reduced mod p_521.                *)
(* ------------------------------------------------------------------------- *)

let P521_COMB_TAB_LENGTH = prove
 (`LENGTH p521_comb_tab = 640`,
  REWRITE_TAC[p521_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P521_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_521 /\ SND e < p_521 /\ ~(SND e = 0)) p521_comb_tab`,
  REWRITE_TAC[p521_comb_tab; ALL] THEN REWRITE_TAC[p_521] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P521_COMB_TEETH_CASES = prove
 (`!m. m < 4
       ==> p521_comb_teeth m = 8 /\ m < 3 \/ p521_comb_teeth m = 9 /\ m = 3`,
  REWRITE_TAC[p521_comb_teeth] THEN ARITH_TAC);;

let P521_COMB_IDX_BOUND = prove
 (`!n j m. p521_comb_idx n j m < 2 EXP (p521_comb_teeth m - 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  MP_TAC(SPECL [`2`; `p521_comb_teeth m - 1`] EXP_EQ_0) THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let P521_COMB_IDX_LT = prove
 (`!n j m. m < 4 ==> 128 * m + p521_comb_idx n j m < 640`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `m:num`] P521_COMB_IDX_BOUND) THEN
  FIRST_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
              MATCH_MP P521_COMB_TEETH_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let P521_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 640
       ==> FST(EL k p521_comb_tab) < p_521 /\
           SND(EL k p521_comb_tab) < p_521 /\
           ~(SND(EL k p521_comb_tab) = 0)`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_521 /\ SND e < p_521 /\ ~(SND e = 0)`;
    `p521_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P521_COMB_TAB_REDUCED; P521_COMB_TAB_LENGTH]);;

let P521_COMB_ENT_BOUNDS = prove
 (`!n j m. m < 4
           ==> p521_comb_ent_x n j m < p_521 /\ p521_comb_ent_y n j m < p_521`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * m + p521_comb_idx n j m` P521_COMB_TAB_EL_REDUCED) THEN
  ASM_SIMP_TAC[P521_COMB_IDX_LT] THEN
  REWRITE_TAC[p521_comb_ent_x; p521_comb_ent_y] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

let P521_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_521)) ==> coprime(c,&p_521)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_521 /\ c rem &p_521 < &p_521` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_521`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P521] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_521))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P521_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_521)) /\ (a * c == b * c) (mod &p_521)
           ==> (a == b) (mod &p_521)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P521_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_521)) /\ ~((b == &0) (mod &p_521))
         ==> ~((a * b == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_521))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P521_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian-like representation in the "true N" convention (x = X z^2,     *)
(* n = 2 Y z^3, z invertible) and the affine form of the table entries.    *)

let p521_comb_jac = new_definition
 `p521_comb_jac P (x:int,n:int,z:int) <=>
    ~((z == &0) (mod &p_521)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p521_group /\
          (x == X * z pow 2) (mod &p_521) /\
          (n == &2 * Y * z pow 3) (mod &p_521)`;;

let p521_comb_aff = new_definition
 `p521_comb_aff P (x:int,y:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p521_group /\
          (x == X) (mod &p_521) /\ (y == Y) (mod &p_521)`;;

(* The scale of the next column: z' with l0 = d1 z', l1 = d0 z' and          *)
(* f = d0 d1 z' for the differences d0 = x0 - x1, d1 = x2 - x3.              *)

let p521_comb_prep = new_definition
 `p521_comb_prep (f:int,l0:int,l1:int) (x0:int,x1:int,x2:int,x3:int) <=>
    ?z. ~((z == &0) (mod &p_521)) /\
        (l0 == (x2 - x3) * z) (mod &p_521) /\
        (l1 == (x0 - x1) * z) (mod &p_521) /\
        (f == (x0 - x1) * (x2 - x3) * z) (mod &p_521)`;;

(* The general chord on affine points of the curve. *)

let P521_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p521_group /\
        SOME(x2,y2) IN group_carrier p521_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_521)
        ==> group_mul p521_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_521,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_P521_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P521_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_521`] P521_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521;
              IN_INTEGER_MOD_RING_CARRIER; P521_HMB_P521_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P521_HMB_P521_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P521_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_521 /\ &0 <= b /\ b < &p_521
         ==> ((a == b) (mod &p_521) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_521:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* The third point -(Pa + Pb) of the chord, as a true-N triple: with        *)
(* m = lambda * z, x = m^2 - (xa + xb) z^2 and n = 2 (m (x - xa z^2) +       *)
(* ya z^3).                                                                  *)

let P521_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x n.
        SOME(xa,ya) IN group_carrier p521_group /\
        SOME(xb,yb) IN group_carrier p521_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_521)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_521) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_521) /\
        (n == &2 * (m * (x - xa * z pow 2) + ya * z pow 3)) (mod &p_521)
        ==> p521_comb_jac
             (group_inv p521_group
               (group_mul p521_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,n,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv p521_group (group_mul p521_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier p521_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_521)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] P521_HMB_P521_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] P521_HMB_P521_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] P521_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_521:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    P521_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[p521_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_521`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_521`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[P521_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_521:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_521:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_521`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_521`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_521)`;
    `coprime(xb - xa:int,&p_521)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_521)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_521)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_521)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_521)`;
    `(n == &2 * (m * (x - xa * z pow 2) + ya * z pow 3)) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

let P521_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_521))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] P521_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P521_COMB_FOUR_NZ = prove
 (`~((&4 == &0) (mod &p_521))`,
  MP_TAC(SPECL [`&4:int`; `&0:int`] P521_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P521_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_521))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] P521_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P521_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_521)) ==> ~((a pow k == &0) (mod &p_521))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P521_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[P521_COMB_NZ_MUL]);;

let P521_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p521_group /\
        SOME(xb,yb) IN group_carrier p521_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv p521_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_HMB_P521_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[P521_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_521)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_521) (mod &p_521)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_521) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_521)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_521)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[P521_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_521) (mod &p_521)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P521_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC]);;

let P521_COMB_JAC_SOME = prove
 (`!P x n z. p521_comb_jac P (x,n,z)
             ==> ~((z == &0) (mod &p_521)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier p521_group /\
                         (x == xa * z pow 2) (mod &p_521) /\
                         (n == &2 * ya * z pow 3) (mod &p_521)`,
  REWRITE_TAC[p521_comb_jac] THEN MESON_TAC[]);;

let P521_COMB_AFF_SOME = prove
 (`!P x y. p521_comb_aff P (x,y)
           ==> ?xa ya. P = SOME(xa,ya) /\
                       SOME(xa,ya) IN group_carrier p521_group /\
                       (x == xa) (mod &p_521) /\ (y == ya) (mod &p_521)`,
  REWRITE_TAC[p521_comb_aff] THEN MESON_TAC[]);;

let P521_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p521_group /\
        SOME(xb,yb) IN group_carrier p521_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv p521_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[P521_COMB_SAME_X]);;

let P521_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p521_group /\
        SOME(xb,yb) IN group_carrier p521_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_521))`,
  REWRITE_TAC[P521_HMB_P521_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_521)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[P521_COMB_REDUCED_CONG]);;

let P521_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_521) /\ ~((b == &0) (mod &p_521))
         ==> ~((a == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_521))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_521)`;
                         `(a == &0) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The pair sum of two points at a common scale F, both in true N: the      *)
(* third point -(Pa + Pb) at scale 2 F Q, Q = (Xb - Xa) l, with W = 4 Q^2,  *)
(* C = W Q, m = (Nb - Na) l, X3 = m^2 - W (Xa + Xb) and                     *)
(* N3 = m (2 X3 - W (Xa + Xb)) + C (Na + Nb).                               *)

let P521_COMB_PAIR = prove
 (`!Pa Pb Xa Na Xb Nb Fz l m W C X3' N3.
        p521_comb_jac Pa (Xa,Na,Fz) /\ p521_comb_jac Pb (Xb,Nb,Fz) /\
        ~(Pa = Pb) /\ ~(Pa = group_inv p521_group Pb) /\
        ~((l == &0) (mod &p_521)) /\
        (m == (Nb - Na) * l) (mod &p_521) /\
        (W == &4 * ((Xb - Xa) * l) pow 2) (mod &p_521) /\
        (C == W * ((Xb - Xa) * l)) (mod &p_521) /\
        (X3' == m pow 2 - W * (Xa + Xb)) (mod &p_521) /\
        (N3 == m * (&2 * X3' - W * (Xa + Xb)) + C * (Na + Nb)) (mod &p_521)
        ==> p521_comb_jac (group_inv p521_group (group_mul p521_group Pa Pb))
                          (X3',N3,&2 * Fz * ((Xb - Xa) * l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P521_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_DISTINCT_X THEN
    MAP_EVERY EXISTS_TAC [`ya:int`; `yb:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_ADD_CORE THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC P521_COMB_NZ_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[P521_COMB_TWO_NZ] THEN
    MATCH_MP_TAC P521_COMB_CONG_NZ THEN
    EXISTS_TAC `Fz pow 2 * (xb - xa):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(Xa == xa * Fz pow 2) (mod &p_521)`;
        `(Xb == xb * Fz pow 2) (mod &p_521)`] THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC P521_COMB_NZ_MUL THEN ASM_SIMP_TAC[P521_COMB_NZ_POW] THEN
      MATCH_MP_TAC P521_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    MAP_EVERY UNDISCH_TAC
     [`(Xa == xa * Fz pow 2) (mod &p_521)`;
      `(Xb == xb * Fz pow 2) (mod &p_521)`;
      `(Na == &2 * ya * Fz pow 3) (mod &p_521)`;
      `(Nb == &2 * yb * Fz pow 3) (mod &p_521)`;
      `(m == (Nb - Na) * l) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(Xa == xa * Fz pow 2) (mod &p_521)`;
      `(Xb == xb * Fz pow 2) (mod &p_521)`;
      `(W == &4 * ((Xb - Xa) * l) pow 2) (mod &p_521)`;
      `(X3' == m pow 2 - W * (Xa + Xb)) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(Xa == xa * Fz pow 2) (mod &p_521)`;
      `(Xb == xb * Fz pow 2) (mod &p_521)`;
      `(Na == &2 * ya * Fz pow 3) (mod &p_521)`;
      `(Nb == &2 * yb * Fz pow 3) (mod &p_521)`;
      `(m == (Nb - Na) * l) (mod &p_521)`;
      `(W == &4 * ((Xb - Xa) * l) pow 2) (mod &p_521)`;
      `(C == W * ((Xb - Xa) * l)) (mod &p_521)`;
      `(N3 == m * (&2 * X3' - W * (Xa + Xb)) + C * (Na + Nb))
       (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* The same for two affine points (true y): scale Q = (xb - xa) l, with     *)
(* W = Q^2, C = W Q, m = (yb - ya) l.                                       *)

let P521_COMB_PAIR_AFF = prove
 (`!Pa Pb xa' ya' xb' yb' l m W C X3' N3.
        p521_comb_aff Pa (xa',ya') /\ p521_comb_aff Pb (xb',yb') /\
        ~(Pa = Pb) /\ ~(Pa = group_inv p521_group Pb) /\
        ~((l == &0) (mod &p_521)) /\
        (m == (yb' - ya') * l) (mod &p_521) /\
        (W == ((xb' - xa') * l) pow 2) (mod &p_521) /\
        (C == W * ((xb' - xa') * l)) (mod &p_521) /\
        (X3' == m pow 2 - W * (xa' + xb')) (mod &p_521) /\
        (N3 == m * (&2 * X3' - W * (xa' + xb')) + C * (ya' + yb'))
        (mod &p_521)
        ==> p521_comb_jac (group_inv p521_group (group_mul p521_group Pa Pb))
                          (X3',N3,(xb' - xa') * l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_AFF_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P521_COMB_AFF_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int`
    STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_ADD_CORE THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P521_COMB_NZ_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P521_COMB_CONG_NZ THEN
    EXISTS_TAC `xb - xa:int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(xa' == xa) (mod &p_521)`; `(xb' == xb) (mod &p_521)`] THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC P521_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    MAP_EVERY UNDISCH_TAC
     [`(xa' == xa) (mod &p_521)`; `(xb' == xb) (mod &p_521)`;
      `(ya' == ya) (mod &p_521)`; `(yb' == yb) (mod &p_521)`;
      `(m == (yb' - ya') * l) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(xa' == xa) (mod &p_521)`; `(xb' == xb) (mod &p_521)`;
      `(W == ((xb' - xa') * l) pow 2) (mod &p_521)`;
      `(X3' == m pow 2 - W * (xa' + xb')) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(xa' == xa) (mod &p_521)`; `(xb' == xb) (mod &p_521)`;
      `(ya' == ya) (mod &p_521)`; `(yb' == yb) (mod &p_521)`;
      `(m == (yb' - ya') * l) (mod &p_521)`;
      `(W == ((xb' - xa') * l) pow 2) (mod &p_521)`;
      `(C == W * ((xb' - xa') * l)) (mod &p_521)`;
      `(N3 == m * (&2 * X3' - W * (xa' + xb')) + C * (ya' + yb'))
       (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* Changing the scale of a representation to a congruent one. *)

let P521_COMB_JAC_SCALE = prove
 (`!P x n z z'. p521_comb_jac P (x,n,z) /\ (z' == z) (mod &p_521)
                ==> p521_comb_jac P (x,n,z')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_comb_jac] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC)))
   ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC P521_COMB_CONG_NZ THEN EXISTS_TAC `z:int` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`X:int`; `Y:int`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(z' == z) (mod &p_521)`; `(x == X * z pow 2) (mod &p_521)`;
      `(n == &2 * Y * z pow 3) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* A nonzero x difference of two represented points that are distinct and  *)
(* not opposite.                                                            *)

let P521_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 n1 x2 n2 w.
        p521_comb_jac P1 (x1,n1,w) /\ p521_comb_jac P2 (x2,n2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p521_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_521))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P521_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_521)`;
      `(x2 == xb * w pow 2) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P521_COMB_NZ_MUL THEN ASM_SIMP_TAC[P521_COMB_NZ_POW] THEN
    MATCH_MP_TAC P521_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P521_COMB_AFF_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2.
        p521_comb_aff P1 (x1,y1) /\ p521_comb_aff P2 (x2,y2) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p521_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_521))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_AFF_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P521_COMB_AFF_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int`
    STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_CONG_NZ THEN
  EXISTS_TAC `xa - xb:int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa) (mod &p_521)`; `(x2 == xb) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P521_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P521_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier p521_group /\ Y IN group_carrier p521_group /\
         ~(X = Y) /\ ~(X = group_inv p521_group Y)
         ==> ~(group_inv p521_group X = group_inv p521_group Y) /\
             ~(group_inv p521_group X =
               group_inv p521_group (group_inv p521_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let P521_COMB_JAC_IN = prove
 (`!P x n z. p521_comb_jac P (x,n,z) ==> P IN group_carrier p521_group`,
  REWRITE_TAC[p521_comb_jac] THEN MESON_TAC[]);;

let P521_COMB_AFF_IN = prove
 (`!P x y. p521_comb_aff P (x,y) ==> P IN group_carrier p521_group`,
  REWRITE_TAC[p521_comb_aff] THEN MESON_TAC[]);;

prioritize_num();;

(* ========================================================================= *)
(* Congruences of the field operations, and tactics for the column proofs.  *)
(* ========================================================================= *)

let P521_COMB_LET_CONGS = map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[p521_comb_add; p521_comb_sub; p521_comb_mul; p521_comb_sqr;
               p521_comb_dbl; p521_comb_dsub; p521_comb_quad;
               INT_REM_MOD_SELF]))
 [`!a b v. p521_comb_add a b = v ==> (v == a + b) (mod &p_521)`;
  `!a b v. p521_comb_sub a b = v ==> (v == a - b) (mod &p_521)`;
  `!a b v. p521_comb_mul a b = v ==> (v == a * b) (mod &p_521)`;
  `!a v. p521_comb_sqr a = v ==> (v == a pow 2) (mod &p_521)`;
  `!a v. p521_comb_dbl a = v ==> (v == &2 * a) (mod &p_521)`;
  `!a b v. p521_comb_dsub a b = v ==> (v == &2 * a - b) (mod &p_521)`;
  `!a v. p521_comb_quad a = v ==> (v == &4 * a) (mod &p_521)`];;

let P521_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) P521_COMB_LET_CONGS
  with Failure _ -> th;;

let P521_COMB_LET_CONG_TAC = RULE_ASSUM_TAC P521_COMB_LET_CONG_RULE;;

(* The variable defined by a congruence assumption (v == e) *)

let p521_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else fail()
  with Failure _ -> failwith "p521_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)

let P521_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(p521_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable). *)

let P521_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let P521_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_521) /\ ~((b == &0) (mod &p_521))
           ==> ~((a == &0) (mod &p_521))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_521))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_521)`;
                         `(a == &0) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_521), proved from v == e (mod p_521)  *)
(* (by P521_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).            *)

let P521_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_521:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[P521_COMB_NZ_MUL; P521_COMB_NZ_POW; P521_COMB_TWO_NZ;
                 P521_COMB_FOUR_NZ] THEN
    P521_COMB_CONG_TAC names;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Group facts.                                                              *)
(* ------------------------------------------------------------------------- *)

let P521_COMB_MUL_SYM = prove
 (`!X Y. X IN group_carrier p521_group /\ Y IN group_carrier p521_group
         ==> group_mul p521_group X Y = group_mul p521_group Y X`,
  MP_TAC ABELIAN_P521_GROUP THEN REWRITE_TAC[abelian_group] THEN
  MESON_TAC[]);;

let P521_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier p521_group /\ Y IN group_carrier p521_group
         ==> group_inv p521_group
              (group_mul p521_group (group_inv p521_group X)
                                    (group_inv p521_group Y)) =
             group_mul p521_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  ASM_MESON_TAC[P521_COMB_MUL_SYM]);;

let P521_COMB_MUL_LCANCEL_NE = prove
 (`!R A B. R IN group_carrier p521_group /\ A IN group_carrier p521_group /\
           B IN group_carrier p521_group /\ ~(A = B)
           ==> ~(group_mul p521_group R B = group_mul p521_group R A)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(A:(int#int)option = B)` THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  ASM_MESON_TAC[GROUP_MUL_LCANCEL]);;

let P521_COMB_INV_INV_NE = prove
 (`!X Y. X IN group_carrier p521_group /\ Y IN group_carrier p521_group /\
         ~(X = group_inv p521_group Y)
         ==> ~(Y = group_inv p521_group X)`,
  MESON_TAC[GROUP_INV_INV]);;

(* Targeted tactics for the group side conditions (MESON with the long      *)
(* assumption lists of the column proofs is too slow).                       *)

let P521_COMB_NE_SYM_TAC =
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;;

let P521_COMB_INV_NE_TAC =
  MATCH_MP_TAC P521_COMB_INV_INV_NE THEN ASM_REWRITE_TAC[];;

let P521_COMB_MUL_SYM_TAC =
  MATCH_MP_TAC P521_COMB_MUL_SYM THEN ASM_REWRITE_TAC[];;

let P521_COMB_INS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(MATCH_MP P521_COMB_AFF_IN th));;

(* A group inequality between points in the carrier, from the assumptions:  *)
(* directly, symmetrically, or through group_inv.                            *)

let P521_COMB_GNE_TAC =
  ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV; GROUP_INV_INV] THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; P521_COMB_NE_SYM_TAC; P521_COMB_INV_NE_TAC];;

(* Apply P521_COMB_PAIR or P521_COMB_PAIR_AFF with the witnesses exs (for    *)
(* the variables not fixed by the goal) and the names for the five           *)
(* congruence hypotheses (m, W, C, X3, N3).                                  *)

let P521_COMB_PAIR_APPLY_TAC th exs congs =
  MATCH_MP_TAC th THEN MAP_EVERY EXISTS_TAC exs THEN
  REPEAT CONJ_TAC THENL
   ([ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; P521_COMB_GNE_TAC;
     P521_COMB_GNE_TAC; ASM_REWRITE_TAC[P521_COMB_ONE_NZ]] @
    map P521_COMB_CONG_TAC congs);;

(* ========================================================================= *)
(* The column theorem: p521_comb_col adds the four looked-up points to the   *)
(* state -R, giving -((R + A) + (R + B)) for A = E0 + E1 and B = E2 + E3,    *)
(* prepared for the next column.                                             *)
(* ========================================================================= *)

let P521_COMB_COLUMN = prove
 (`!R E0 E1 E2 E3 xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3
    oX oN oF oL0 oL1.
     R IN group_carrier p521_group /\
     p521_comb_jac (group_inv p521_group R) (xS,nS,fS) /\
     p521_comb_prep (fS,l0,l1) (x0,x1,x2,x3) /\
     p521_comb_aff E0 (x0,y0) /\ p521_comb_aff E1 (x1,y1) /\
     p521_comb_aff E2 (x2,y2) /\ p521_comb_aff E3 (x3,y3) /\
     ~((nx0 - nx1 == &0) (mod &p_521)) /\
     ~((nx2 - nx3 == &0) (mod &p_521)) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p521_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p521_group E3) /\
     ~(R = group_mul p521_group E0 E1) /\
     ~(R = group_inv p521_group (group_mul p521_group E0 E1)) /\
     ~(R = group_mul p521_group E2 E3) /\
     ~(R = group_inv p521_group (group_mul p521_group E2 E3)) /\
     ~(group_mul p521_group E0 E1 = group_mul p521_group E2 E3) /\
     ~(group_mul p521_group R (group_mul p521_group E0 E1) =
       group_inv p521_group
        (group_mul p521_group R (group_mul p521_group E2 E3)))
     ==> p521_comb_col xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3
           nx0 nx1 nx2 nx3 = (oX,oN,oF,oL0,oL1)
         ==> p521_comb_jac
              (group_inv p521_group
                (group_mul p521_group
                  (group_mul p521_group R (group_mul p521_group E0 E1))
                  (group_mul p521_group R (group_mul p521_group E2 E3))))
              (oX,oN,oF) /\
             p521_comb_prep (oF,oL0,oL1) (nx0,nx1,nx2,nx3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_comb_col] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P521_COMB_VAR_EQ_SUBST_TAC THEN P521_COMB_LET_CONG_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:int` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [p521_comb_prep] o check
    (fun th -> can (term_match [] `p521_comb_prep a b`) (concl th))) THEN
  SUBGOAL_THEN
   `E0 IN group_carrier p521_group /\ E1 IN group_carrier p521_group /\
    E2 IN group_carrier p521_group /\ E3 IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL [P521_COMB_INS_TAC; ALL_TAC] THEN
  ABBREV_TAC `A = group_mul p521_group E0 E1` THEN
  ABBREV_TAC `B = group_mul p521_group E2 E3` THEN
  SUBGOAL_THEN
   `A IN group_carrier p521_group /\ B IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((fS == &0) (mod &p_521))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP P521_COMB_JAC_SOME th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((x0 - x1 == &0) (mod &p_521)) /\ ~((x2 - x3 == &0) (mod &p_521))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P521_COMB_AFF_XDIFF_NZ THENL
     [MAP_EVERY EXISTS_TAC [`E0:(int#int)option`; `E1:(int#int)option`;
                            `y0:int`; `y1:int`];
      MAP_EVERY EXISTS_TAC [`E2:(int#int)option`; `E3:(int#int)option`;
                            `y2:int`; `y3:int`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `l0:int` `(x2 - x3) * z0:int` ["l0"] THEN
  P521_COMB_NZ_BY_TAC `l1:int` `(x0 - x1) * z0:int` ["l1"] THEN
  (*** Level 1: -A and -B at scale fS ***)
  SUBGOAL_THEN `p521_comb_jac (group_inv p521_group A) (XA,NA,fS)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x0 - x1) * l0:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["l0"; "fS"]] THEN
    SUBGOAL_THEN `A = group_mul p521_group E1 E0` SUBST1_TAC THENL
     [EXPAND_TAC "A" THEN P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y1:int`; `y0:int`; `Am:int`; `FF:int`; `FFF:int`]
     [["Am"; "eA"];
      ["FF"; "l0"; "fS"];
      ["FFF"; "FF"; "l0"; "fS"];
      ["XA"; "Am2"; "Aw"; "sA"];
      ["NA"; "An1"; "An2"; "At"; "Aw"; "sA"; "rA"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p521_comb_jac (group_inv p521_group B) (XB,NB,fS)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x2 - x3) * l1:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["l1"; "fS"]] THEN
    SUBGOAL_THEN `B = group_mul p521_group E3 E2` SUBST1_TAC THENL
     [EXPAND_TAC "B" THEN P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y3:int`; `y2:int`; `Bm:int`; `FF:int`; `FFF:int`]
     [["Bm"; "eB"];
      ["FF"; "l1"; "fS"];
      ["FFF"; "FF"; "l1"; "fS"];
      ["XB"; "Bm2"; "Bw"; "sB"];
      ["NB"; "Bn1"; "Bn2"; "Bt"; "Bw"; "sB"; "rB"]];
    ALL_TAC] THEN
  (*** The x differences of level 2 ***)
  SUBGOAL_THEN `~((h0 == &0) (mod &p_521)) /\ ~((h1 == &0) (mod &p_521))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P521_COMB_CONG_NZ THENL
     [EXISTS_TAC `XA - xS:int`; EXISTS_TAC `XB - xS:int`] THEN
    (CONJ_TAC THENL [P521_COMB_CONG_TAC ["h0"; "h1"]; ALL_TAC]) THEN
    MATCH_MP_TAC P521_COMB_JAC_XDIFF_NZ THENL
     [MAP_EVERY EXISTS_TAC
       [`group_inv p521_group A`; `group_inv p521_group R`;
        `NA:int`; `nS:int`; `fS:int`];
      MAP_EVERY EXISTS_TAC
       [`group_inv p521_group B`; `group_inv p521_group R`;
        `NB:int`; `nS:int`; `fS:int`]] THEN
    REPEAT CONJ_TAC THEN P521_COMB_GNE_TAC;
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `e:int` `h0 * h1:int` ["e"] THEN
  (*** Level 2: R + A and R + B at scale 2 fS e ***)
  SUBGOAL_THEN
   `p521_comb_jac (group_mul p521_group R A) (XU,NU,&2 * fS * e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `&2 * fS * ((XA - xS) * h1):int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["e"; "h0"]] THEN
    SUBGOAL_THEN
     `group_mul p521_group R A =
      group_inv p521_group (group_mul p521_group (group_inv p521_group R)
                                                 (group_inv p521_group A))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV]; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
     [`nS:int`; `NA:int`; `Um:int`; `W:int`; `We:int`]
     [["Um"; "eU"];
      ["W"; "ee"; "e"; "h0"];
      ["We"; "e"; "h0"];
      ["XU"; "Um2"; "Uw"; "sU"];
      ["NU"; "Un1"; "Un2"; "Ut"; "Uw"; "sU"; "rU"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p521_comb_jac (group_mul p521_group R B) (XV,NV,&2 * fS * e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `&2 * fS * ((XB - xS) * h0):int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["e"; "h1"]] THEN
    SUBGOAL_THEN
     `group_mul p521_group R B =
      group_inv p521_group (group_mul p521_group (group_inv p521_group R)
                                                 (group_inv p521_group B))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV]; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
     [`nS:int`; `NB:int`; `Vm:int`; `W:int`; `We:int`]
     [["Vm"; "eV"];
      ["W"; "ee"; "e"; "h1"];
      ["We"; "e"; "h1"];
      ["XV"; "Vm2"; "Vw"; "sV"];
      ["NV"; "Vn1"; "Vn2"; "Vt"; "Vw"; "sV"; "rV"]];
    ALL_TAC] THEN
  (*** The x difference of level 3 and the next differences ***)
  SUBGOAL_THEN
   `group_mul p521_group R A IN group_carrier p521_group /\
    group_mul p521_group R B IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_mul p521_group R B = group_mul p521_group R A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_MUL_LCANCEL_NE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((H == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_CONG_NZ THEN EXISTS_TAC `XU - XV:int` THEN
    CONJ_TAC THENL [P521_COMB_CONG_TAC ["H"]; ALL_TAC] THEN
    MATCH_MP_TAC P521_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul p521_group R A`; `group_mul p521_group R B`;
      `NU:int`; `NV:int`; `&2 * fS * e:int`] THEN
    ASM_REWRITE_TAC[] THEN P521_COMB_NE_SYM_TAC;
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `d2:int` `nx0 - nx1:int` ["d2"] THEN
  P521_COMB_NZ_BY_TAC `d3:int` `nx2 - nx3:int` ["d3"] THEN
  P521_COMB_NZ_BY_TAC `dd:int` `d2 * d3:int` ["dd"] THEN
  P521_COMB_NZ_BY_TAC `Z:int` `&4 * (fS * e) * H:int` ["Z"; "FeH"; "Fe"] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[p521_comb_prep] THEN EXISTS_TAC `Z:int` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P521_COMB_CONG_TAC ["oL0"; "d3"];
      P521_COMB_CONG_TAC ["oL1"; "d2"];
      P521_COMB_CONG_TAC ["oF"; "oL0"; "d2"; "d3"]]] THEN
  (*** Level 3: -((R + A) + (R + B)) at scale oF ***)
  MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
  EXISTS_TAC `&2 * (&2 * fS * e) * ((XU - XV) * dd):int` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    P521_COMB_CONG_TAC ["oF"; "oL0"; "Z"; "FeH"; "Fe"; "H"; "dd"]] THEN
  SUBGOAL_THEN
   `group_mul p521_group (group_mul p521_group R A) (group_mul p521_group R B) =
    group_mul p521_group (group_mul p521_group R B) (group_mul p521_group R A)`
  SUBST1_TAC THENL [P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
  P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
   [`NV:int`; `NU:int`; `Rm:int`; `q:int`; `qk:int`]
   [["Rm"; "eR"];
    ["q"; "kk"; "k"; "H"];
    ["qk"; "k"; "H"];
    ["oX"; "Rm2"; "Rw"; "sR"];
    ["oN"; "Rn1"; "Rn2"; "Rt"; "Rw"; "sR"; "rR"]]);;

(* ========================================================================= *)
(* The top column (its entries given negated) and the last column.           *)
(* ========================================================================= *)

let P521_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 oX oN oF oL0 oL1.
     E0 IN group_carrier p521_group /\ E1 IN group_carrier p521_group /\
     E2 IN group_carrier p521_group /\ E3 IN group_carrier p521_group /\
     p521_comb_aff (group_inv p521_group E0) (x0,y0) /\
     p521_comb_aff (group_inv p521_group E1) (x1,y1) /\
     p521_comb_aff (group_inv p521_group E2) (x2,y2) /\
     p521_comb_aff (group_inv p521_group E3) (x3,y3) /\
     ~((nx0 - nx1 == &0) (mod &p_521)) /\
     ~((nx2 - nx3 == &0) (mod &p_521)) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p521_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p521_group E3) /\
     ~(group_mul p521_group E0 E1 = group_mul p521_group E2 E3) /\
     ~(group_mul p521_group E0 E1 =
       group_inv p521_group (group_mul p521_group E2 E3))
     ==> p521_comb_begin x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 =
         (oX,oN,oF,oL0,oL1)
         ==> p521_comb_jac
              (group_inv p521_group
                (group_mul p521_group (group_mul p521_group E0 E1)
                                      (group_mul p521_group E2 E3)))
              (oX,oN,oF) /\
             p521_comb_prep (oF,oL0,oL1) (nx0,nx1,nx2,nx3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_comb_begin] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P521_COMB_VAR_EQ_SUBST_TAC THEN P521_COMB_LET_CONG_TAC THEN
  ABBREV_TAC `A = group_mul p521_group E0 E1` THEN
  ABBREV_TAC `B = group_mul p521_group E2 E3` THEN
  SUBGOAL_THEN
   `A IN group_carrier p521_group /\ B IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((x0 - x1 == &0) (mod &p_521)) /\ ~((x2 - x3 == &0) (mod &p_521))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P521_COMB_AFF_XDIFF_NZ THENL
     [MAP_EVERY EXISTS_TAC [`group_inv p521_group E0`;
                            `group_inv p521_group E1`; `y0:int`; `y1:int`];
      MAP_EVERY EXISTS_TAC [`group_inv p521_group E2`;
                            `group_inv p521_group E3`; `y2:int`; `y3:int`]] THEN
    ASM_SIMP_TAC[P521_COMB_INV_NE];
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `d0:int` `x0 - x1:int` ["d0"] THEN
  P521_COMB_NZ_BY_TAC `d1:int` `x2 - x3:int` ["d1"] THEN
  P521_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  (*** Level 1: A and B at scale g ***)
  SUBGOAL_THEN `p521_comb_jac A (XA,NA,g)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x0 - x1) * d1:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["g"; "d0"]] THEN
    SUBGOAL_THEN
     `A = group_inv p521_group
           (group_mul p521_group (group_inv p521_group E1)
                                 (group_inv p521_group E0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV] THEN EXPAND_TAC "A" THEN
      P521_COMB_MUL_SYM_TAC;
      ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y1:int`; `y0:int`; `Am:int`; `FF:int`; `FFF:int`]
     [["Am"; "eA"];
      ["FF"; "g"; "d0"];
      ["FFF"; "FF"; "g"; "d0"];
      ["XA"; "Am2"; "Aw"; "sA"];
      ["NA"; "An1"; "An2"; "At"; "Aw"; "sA"; "rA"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p521_comb_jac B (XB,NB,g)` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x2 - x3) * d0:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["g"; "d1"]] THEN
    SUBGOAL_THEN
     `B = group_inv p521_group
           (group_mul p521_group (group_inv p521_group E3)
                                 (group_inv p521_group E2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV] THEN EXPAND_TAC "B" THEN
      P521_COMB_MUL_SYM_TAC;
      ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y3:int`; `y2:int`; `Bm:int`; `FF:int`; `FFF:int`]
     [["Bm"; "eB"];
      ["FF"; "g"; "d1"];
      ["FFF"; "FF"; "g"; "d1"];
      ["XB"; "Bm2"; "Bw"; "sB"];
      ["NB"; "Bn1"; "Bn2"; "Bt"; "Bw"; "sB"; "rB"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((H == &0) (mod &p_521))` ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_CONG_NZ THEN EXISTS_TAC `XA - XB:int` THEN
    CONJ_TAC THENL [P521_COMB_CONG_TAC ["H"]; ALL_TAC] THEN
    MATCH_MP_TAC P521_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`A:(int#int)option`; `B:(int#int)option`;
                          `NA:int`; `NB:int`; `g:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `d2:int` `nx0 - nx1:int` ["d2"] THEN
  P521_COMB_NZ_BY_TAC `d3:int` `nx2 - nx3:int` ["d3"] THEN
  P521_COMB_NZ_BY_TAC `dd:int` `d2 * d3:int` ["dd"] THEN
  P521_COMB_NZ_BY_TAC `Z:int` `&2 * g * H:int` ["Z"; "gH"] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[p521_comb_prep] THEN EXISTS_TAC `Z:int` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P521_COMB_CONG_TAC ["oL0"; "d3"];
      P521_COMB_CONG_TAC ["oL1"; "d2"];
      P521_COMB_CONG_TAC ["oF"; "oL0"; "d2"; "d3"]]] THEN
  MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
  EXISTS_TAC `&2 * g * ((XA - XB) * dd):int` THEN
  CONJ_TAC THENL
   [ALL_TAC; P521_COMB_CONG_TAC ["oF"; "oL0"; "Z"; "gH"; "H"; "dd"]] THEN
  SUBGOAL_THEN `group_mul p521_group A B = group_mul p521_group B A`
  SUBST1_TAC THENL [P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
  P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
   [`NB:int`; `NA:int`; `Rm:int`; `q:int`; `qk:int`]
   [["Rm"; "eR"];
    ["q"; "kk"; "k"; "H"];
    ["qk"; "k"; "H"];
    ["oX"; "Rm2"; "Rw"; "sR"];
    ["oN"; "Rn1"; "Rn2"; "Rt"; "Rw"; "sR"; "rR"]]);;

(* Two represented points that are opposite have congruent x parts. *)

let P521_COMB_JAC_INV_X = prove
 (`!P Q x1 n1 x2 n2 w.
        p521_comb_jac P (x1,n1,w) /\ p521_comb_jac Q (x2,n2,w) /\
        P = group_inv p521_group Q
        ==> (x2 - x1 == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv p521_group Q` THEN
    ASM_REWRITE_TAC[P521_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_521)`;
    `(x2 == xb * w pow 2) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

let P521_COMB_LAST = prove
 (`!R E0 E1 E2 E3 xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 oX oN oZ.
     R IN group_carrier p521_group /\
     p521_comb_jac (group_inv p521_group R) (xS,nS,fS) /\
     p521_comb_prep (fS,l0,l1) (x0,x1,x2,x3) /\
     p521_comb_aff E0 (x0,y0) /\ p521_comb_aff E1 (x1,y1) /\
     p521_comb_aff E2 (x2,y2) /\ p521_comb_aff E3 (x3,y3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p521_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p521_group E3) /\
     ~(R = group_mul p521_group E0 E1) /\
     ~(R = group_inv p521_group (group_mul p521_group E0 E1)) /\
     ~(R = group_mul p521_group E2 E3) /\
     ~(R = group_inv p521_group (group_mul p521_group E2 E3)) /\
     ~(group_mul p521_group E0 E1 = group_mul p521_group E2 E3)
     ==> p521_comb_last xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 = (oX,oN,oZ)
         ==> (group_mul p521_group
               (group_mul p521_group R (group_mul p521_group E0 E1))
               (group_mul p521_group R (group_mul p521_group E2 E3)) =
              group_id p521_group /\ oZ = &0) \/
             p521_comb_jac
              (group_inv p521_group
                (group_mul p521_group
                  (group_mul p521_group R (group_mul p521_group E0 E1))
                  (group_mul p521_group R (group_mul p521_group E2 E3))))
              (oX,oN,oZ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P521_COMB_VAR_EQ_SUBST_TAC THEN
  SUBGOAL_THEN `&0 <= oZ /\ oZ < &p_521` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `oZ:int`)) THEN
    REWRITE_TAC[p521_comb_quad; INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  P521_COMB_LET_CONG_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:int` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [p521_comb_prep] o check
    (fun th -> can (term_match [] `p521_comb_prep a b`) (concl th))) THEN
  SUBGOAL_THEN
   `E0 IN group_carrier p521_group /\ E1 IN group_carrier p521_group /\
    E2 IN group_carrier p521_group /\ E3 IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL [P521_COMB_INS_TAC; ALL_TAC] THEN
  ABBREV_TAC `A = group_mul p521_group E0 E1` THEN
  ABBREV_TAC `B = group_mul p521_group E2 E3` THEN
  SUBGOAL_THEN
   `A IN group_carrier p521_group /\ B IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((fS == &0) (mod &p_521))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP P521_COMB_JAC_SOME th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((x0 - x1 == &0) (mod &p_521)) /\ ~((x2 - x3 == &0) (mod &p_521))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P521_COMB_AFF_XDIFF_NZ THENL
     [MAP_EVERY EXISTS_TAC [`E0:(int#int)option`; `E1:(int#int)option`;
                            `y0:int`; `y1:int`];
      MAP_EVERY EXISTS_TAC [`E2:(int#int)option`; `E3:(int#int)option`;
                            `y2:int`; `y3:int`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `l0:int` `(x2 - x3) * z0:int` ["l0"] THEN
  P521_COMB_NZ_BY_TAC `l1:int` `(x0 - x1) * z0:int` ["l1"] THEN
  SUBGOAL_THEN `p521_comb_jac (group_inv p521_group A) (XA,NA,fS)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x0 - x1) * l0:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["l0"; "fS"]] THEN
    SUBGOAL_THEN `A = group_mul p521_group E1 E0` SUBST1_TAC THENL
     [EXPAND_TAC "A" THEN P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y1:int`; `y0:int`; `Am:int`; `FF:int`; `FFF:int`]
     [["Am"; "eA"];
      ["FF"; "l0"; "fS"];
      ["FFF"; "FF"; "l0"; "fS"];
      ["XA"; "Am2"; "Aw"; "sA"];
      ["NA"; "An1"; "An2"; "At"; "Aw"; "sA"; "rA"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p521_comb_jac (group_inv p521_group B) (XB,NB,fS)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `(x2 - x3) * l1:int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["l1"; "fS"]] THEN
    SUBGOAL_THEN `B = group_mul p521_group E3 E2` SUBST1_TAC THENL
     [EXPAND_TAC "B" THEN P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR_AFF
     [`y3:int`; `y2:int`; `Bm:int`; `FF:int`; `FFF:int`]
     [["Bm"; "eB"];
      ["FF"; "l1"; "fS"];
      ["FFF"; "FF"; "l1"; "fS"];
      ["XB"; "Bm2"; "Bw"; "sB"];
      ["NB"; "Bn1"; "Bn2"; "Bt"; "Bw"; "sB"; "rB"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h0 == &0) (mod &p_521)) /\ ~((h1 == &0) (mod &p_521))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P521_COMB_CONG_NZ THENL
     [EXISTS_TAC `XA - xS:int`; EXISTS_TAC `XB - xS:int`] THEN
    (CONJ_TAC THENL [P521_COMB_CONG_TAC ["h0"; "h1"]; ALL_TAC]) THEN
    MATCH_MP_TAC P521_COMB_JAC_XDIFF_NZ THENL
     [MAP_EVERY EXISTS_TAC
       [`group_inv p521_group A`; `group_inv p521_group R`;
        `NA:int`; `nS:int`; `fS:int`];
      MAP_EVERY EXISTS_TAC
       [`group_inv p521_group B`; `group_inv p521_group R`;
        `NB:int`; `nS:int`; `fS:int`]] THEN
    REPEAT CONJ_TAC THEN P521_COMB_GNE_TAC;
    ALL_TAC] THEN
  P521_COMB_NZ_BY_TAC `e:int` `h0 * h1:int` ["e"] THEN
  SUBGOAL_THEN
   `p521_comb_jac (group_mul p521_group R A) (XU,NU,&2 * fS * e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `&2 * fS * ((XA - xS) * h1):int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["e"; "h0"]] THEN
    SUBGOAL_THEN
     `group_mul p521_group R A =
      group_inv p521_group (group_mul p521_group (group_inv p521_group R)
                                                 (group_inv p521_group A))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV]; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
     [`nS:int`; `NA:int`; `Um:int`; `W:int`; `We:int`]
     [["Um"; "eU"];
      ["W"; "ee"; "e"; "h0"];
      ["We"; "e"; "h0"];
      ["XU"; "Um2"; "Uw"; "sU"];
      ["NU"; "Un1"; "Un2"; "Ut"; "Uw"; "sU"; "rU"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p521_comb_jac (group_mul p521_group R B) (XV,NV,&2 * fS * e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
    EXISTS_TAC `&2 * fS * ((XB - xS) * h0):int` THEN
    CONJ_TAC THENL [ALL_TAC; P521_COMB_CONG_TAC ["e"; "h1"]] THEN
    SUBGOAL_THEN
     `group_mul p521_group R B =
      group_inv p521_group (group_mul p521_group (group_inv p521_group R)
                                                 (group_inv p521_group B))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[P521_COMB_INV_MUL_INV]; ALL_TAC] THEN
    P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
     [`nS:int`; `NB:int`; `Vm:int`; `W:int`; `We:int`]
     [["Vm"; "eV"];
      ["W"; "ee"; "e"; "h1"];
      ["We"; "e"; "h1"];
      ["XV"; "Vm2"; "Vw"; "sV"];
      ["NV"; "Vn1"; "Vn2"; "Vt"; "Vw"; "sV"; "rV"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul p521_group R A IN group_carrier p521_group /\
    group_mul p521_group R B IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_CASES_TAC
   `group_mul p521_group R A =
    group_inv p521_group (group_mul p521_group R B)` THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC] THEN
    MP_TAC(SPECL [`oZ:int`; `&0:int`] P521_COMB_REDUCED_CONG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_521] THEN INT_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(SPECL [`group_mul p521_group R A`; `group_mul p521_group R B`;
                  `XU:int`; `NU:int`; `XV:int`; `NV:int`; `&2 * fS * e:int`]
      P521_COMB_JAC_INV_X) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(oZ == &4 * FeH) (mod &p_521)`; `(FeH == Fe * H) (mod &p_521)`;
      `(H == XU - XV) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE;
    DISJ2_TAC] THEN
  SUBGOAL_THEN `~(group_mul p521_group R B = group_mul p521_group R A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_COMB_MUL_LCANCEL_NE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_JAC_SCALE THEN
  EXISTS_TAC `&2 * (&2 * fS * e) * ((XU - XV) * &1):int` THEN
  CONJ_TAC THENL
   [ALL_TAC; P521_COMB_CONG_TAC ["oZ"; "FeH"; "Fe"; "H"]] THEN
  SUBGOAL_THEN
   `group_mul p521_group (group_mul p521_group R A) (group_mul p521_group R B) =
    group_mul p521_group (group_mul p521_group R B) (group_mul p521_group R A)`
  SUBST1_TAC THENL [P521_COMB_MUL_SYM_TAC; ALL_TAC] THEN
  P521_COMB_PAIR_APPLY_TAC P521_COMB_PAIR
   [`NV:int`; `NU:int`; `eR:int`; `q:int`; `qk:int`]
   [["eR"];
    ["q"; "HH"; "H"];
    ["qk"; "H"];
    ["oX"; "Rm2"; "Rw"; "sR"];
    ["oN"; "Rn1"; "Rn2"; "Rt"; "Rw"; "sR"; "rR"]]);;

prioritize_num();;

(* ========================================================================= *)
(* Block sums: sum_{q<=32} 2^(16q) c_q with |c_q| <= 2^15 for all q and      *)
(* |c_32| <= 2^8 is 0 mod n_521 only if all c_q are 0.                       *)
(* ========================================================================= *)

let p521_comb_bval = new_definition
 `p521_comb_bval (c:num->int) = isum (0..32) (\q. &2 pow (16 * q) * c q)`;;

let P521_COMB_BLOCK_PARTIAL_BOUND = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 16 - &1)
         ==> abs(isum (0..m) (\q. &2 pow (16 * q) * c q)) <=
             &2 pow (16 * (m + 1)) - &1`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `q <= m ==> q <= SUC m`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `16 * (SUC m + 1) = 16 * (m + 1) + 16`;
                ARITH_RULE `16 * SUC m = 16 * (m + 1)`; INT_POW_ADD] THEN
    MP_TAC(ISPECL [`&2:int`; `16 * (m + 1)`] INT_POW_LE) THEN
    REWRITE_TAC[INT_POS] THEN
    SPEC_TAC(`(&2 pow (16 * (m + 1))):int`,`P:int`) THEN
    SPEC_TAC(`isum (0..m) (\q. &2 pow (16 * q) * c q)`,`S:int`) THEN
    SPEC_TAC(`(c:num->int) (SUC m)`,`d:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`S:int`; `P * d:int`] INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `P * abs d:int <= P * (&2 pow 16 - &1)` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let P521_COMB_BLOCK_STEP0 = prove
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

let P521_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 16 - &1)
         ==> abs(isum (0..m) (\q. &2 pow (16 * q) * c q)) <
             &2 pow (16 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_COMB_BLOCK_PARTIAL_BOUND) THEN
  INT_ARITH_TAC);;

let P521_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q <= 32 ==> abs(c q) <= &2 pow 16 - &1) /\ p521_comb_bval c = &0
       ==> !q. q <= 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_bval] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= 32
        ==> isum (0..32 - k) (\q. &2 pow (16 * q) * c q) = &0 /\
            (!q. 32 - k < q /\ q <= 32 ==> c q = &0)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SUB_0] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `m = 32 - SUC k` THEN
    SUBGOAL_THEN `32 - k = SUC m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`isum (0..m) (\q. &2 pow (16 * q) * c q)`;
                  `(&2 pow (16 * SUC m)):int`; `(c:num->int) (SUC m)`]
      P521_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `16 * SUC m = 16 * (m + 1)`] THEN
      MATCH_MP_TAC P521_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `32`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P521_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 16 - &1) /\
          abs(c 32) <= &2 pow 8 /\ q0 <= 32 /\ ~(c q0 = &0)
          ==> ~((p521_comb_bval c == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!q. q <= 32 ==> abs(c q) <= &2 pow 16 - &1` ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 32` THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `abs(c 32:int) <= &2 pow 8` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p521_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_521:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    REWRITE_TAC[p521_comb_bval] THEN
    REWRITE_TAC[ARITH_RULE `32 = SUC 31`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] P521_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`isum (0..31) (\q. &2 pow (16 * q) * c q)`;
                   `&2 pow (16 * SUC 31) * c (SUC 31):int`]
                  INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
    UNDISCH_TAC `abs(c 32:int) <= &2 pow 8` THEN
    REWRITE_TAC[ARITH_RULE `SUC 31 = 32`] THEN
    REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` P521_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j m (the teeth of column j in table m),      *)
(* C n j (their sum), R n j = sum_{t=j}^{15} 2^(t-j) C n t, and the block    *)
(* digits blk n j q of R n j.                                                *)
(* ========================================================================= *)

let p521_comb_T = new_definition
 `p521_comb_T n j m =
    isum (0..p521_comb_teeth m - 1)
         (\v. p521_hmb_sbit (p521_comb_b n) (p521_comb_base m + 16 * v + j) *
              &2 pow (p521_comb_base m + 16 * v))`;;

let p521_comb_C = new_definition
 `p521_comb_C n j =
    p521_comb_T n j 0 + p521_comb_T n j 1 + p521_comb_T n j 2 +
    p521_comb_T n j 3`;;

let p521_comb_R = new_definition
 `p521_comb_R n j = isum (j..15) (\t. &2 pow (t - j) * p521_comb_C n t)`;;

let p521_comb_blk = new_definition
 `p521_comb_blk n j q =
    isum (j..15) (\t.
                  &2 pow (t - j) * p521_hmb_sbit (p521_comb_b n) (16 * q + t))`;;

(* The blocks (teeth) of table m: q in tq m <=> base m <= 16 q < base m +
   16 * teeth m, i.e. q = 25..32, 17..24, 9..16, 0..8 for m = 0, 1, 2, 3. *)

let p521_comb_tq = new_definition
 `p521_comb_tq m q <=>
    p521_comb_base m <= 16 * q /\
    16 * q < p521_comb_base m + 16 * p521_comb_teeth m`;;

let P521_COMB_BVAL_ADD = prove
 (`!c d. p521_comb_bval c + p521_comb_bval d = p521_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[p521_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let P521_COMB_BVAL_SUB = prove
 (`!c d. p521_comb_bval c - p521_comb_bval d = p521_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[p521_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let P521_COMB_T_BLOCK = prove
 (`!n j m. m < 4
           ==> p521_comb_T n j m =
               p521_comb_bval (\q. if p521_comb_tq m q
                                   then p521_hmb_sbit (p521_comb_b n) (16 * q + j)
                                   else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `m < 4 <=> m = 0 \/ m = 1 \/ m = 2 \/ m = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_T; p521_comb_bval; p521_comb_tq;
              p521_comb_base; p521_comb_teeth] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID; INT_MUL_LZERO] THEN
  REWRITE_TAC[INT_ADD_ASSOC] THEN CONV_TAC INT_RING);;

let P521_COMB_C_BLOCK = prove
 (`!n j. p521_comb_C n j =
         p521_comb_bval (\q. p521_hmb_sbit (p521_comb_b n) (16 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_comb_C; p521_comb_T; p521_comb_bval;
              p521_comb_base; p521_comb_teeth] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC; ADD_CLAUSES] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_ADD_ASSOC] THEN CONV_TAC INT_RING);;

let P521_COMB_R_BLOCK = prove
 (`!n j. p521_comb_R n j = p521_comb_bval (p521_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p521_comb_R; P521_COMB_C_BLOCK; p521_comb_bval;
              p521_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let P521_COMB_R_16 = prove
 (`!n. p521_comb_R n 16 = &0`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let P521_COMB_R_STEP = prove
 (`!n j. j <= 15
         ==> p521_comb_R n j = p521_comb_C n j + &2 * p521_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = p521_comb_kodd n, and B's top bits.   *)
(* ========================================================================= *)

let P521_COMB_ISUM_REINDEX16 = prove
 (`!f k. isum (0..16 * k + 15) f =
         isum (0..k) (\q. isum (0..15) (\t. f (16 * q + t)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `16 * SUC k + 15 = (16 * k + 15) + 16`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(16 * k + 15) + 1 = 0 + 16 * SUC k`;
              ARITH_RULE `(16 * k + 15) + 16 = 15 + 16 * SUC k`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_SYM]);;

let P521_COMB_KODD_PROPS = prove
 (`!n. ODD(p521_comb_kodd n) /\ 1 <= p521_comb_kodd n /\
       p521_comb_kodd n <= n_521`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_521 < n_521` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_521` MP_TAC THENL
   [REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_521`,`k:num`) THEN SPEC_TAC(`n_521`,`N:num`) THEN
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

let P521_COMB_B_BOUNDS = prove
 (`!n. 2 EXP 527 <= p521_comb_b n /\ p521_comb_b n < 2 EXP 527 + 2 EXP 520`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_b] THEN
  MP_TAC(SPEC `n:num` P521_COMB_KODD_PROPS) THEN
  REWRITE_TAC[n_521] THEN ARITH_TAC);;

let P521_COMB_R_0 = prove
 (`!n. p521_comb_R n 0 = &(p521_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[P521_COMB_R_BLOCK; p521_comb_bval; p521_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..32) (\q. isum (0..15) (\t. &2 pow (16 * q) *
       &2 pow t * p521_hmb_sbit (p521_comb_b n) (16 * q + t))) =
    isum (0..527) (\p. p521_hmb_sbit (p521_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `527 = 16 * 32 + 15`; P521_COMB_ISUM_REINDEX16] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[P521_HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[p521_comb_b] THEN
  MP_TAC(SPEC `n:num` P521_COMB_KODD_PROPS) THEN
  SPEC_TAC(`p521_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_521]) THEN
  SUBGOAL_THEN `(m + 2 EXP 527) MOD 2 EXP 528 = m + 2 EXP 527` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The top bits of B: 520..526 are 0 and 527 is 1. *)

let P521_COMB_B_TOPBITS = prove
 (`!n p. 520 <= p /\ p <= 527
         ==> p521_hmb_sbit (p521_comb_b n) p =
             if p = 527 then &1 else -- &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` P521_COMB_B_BOUNDS) THEN
  SPEC_TAC(`p521_comb_b n`,`b:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `b DIV 2 EXP p = 2 EXP (527 - p)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `b - 2 EXP 527` THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN ASM_SIMP_TAC[SUB_ADD] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC LTE_TRANS `2 EXP 520` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p521_hmb_sbit] THEN
  ASM_CASES_TAC `p = 527` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `527 - p = SUC(526 - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP; MOD_MULT] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let P521_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let P521_COMB_SBIT_ABS = prove
 (`!u p. abs(p521_hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P521_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P521_COMB_SBIT_NZ = prove
 (`!u p. ~(p521_hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P521_HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let P521_COMB_BLK_BOUND = prove
 (`!n j q. j <= 15 ==> abs(p521_comb_blk n j q) <= &2 pow (16 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * p521_hmb_sbit (p521_comb_b n) (16 * q + t)`;
    `0`; `15 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 15 ==> 15 - j + j = 15`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 15 ==> 16 - j = (15 - j) + 1`] THEN
  MATCH_MP_TAC P521_HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM; P521_COMB_SBIT_ABS] THEN
  INT_ARITH_TAC);;

let P521_COMB_BLK_BOUND15 = prove
 (`!n j q. 1 <= j /\ j <= 15 ==> abs(p521_comb_blk n j q) <= &2 pow 15 - &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] P521_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`16 - j`; `15`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC]);;

let P521_COMB_BLK_NZ = prove
 (`!n j q. j <= 15 ==> ~(p521_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[p521_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..15)
      (\t. &2 pow (t - j) * p521_hmb_sbit (p521_comb_b n) (16 * q + t)) =
    &2 * isum (j + 1..15)
      (\t. &2 pow (t - (j + 1)) * p521_hmb_sbit (p521_comb_b n) (16 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC P521_COMB_ODD_NZ THEN REWRITE_TAC[P521_HMB_SBIT_CASES]]);;

(* The top block 32: bits 520..526 of B are 0 and bit 527 is 1, so for      *)
(* 1 <= j <= 15 the digit is between 1 and 255.                              *)

let P521_COMB_BLK32_BOUNDS = prove
 (`!n j. 1 <= j /\ j <= 15
         ==> &1 <= p521_comb_blk n j 32 /\ p521_comb_blk n j 32 <= &255`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= j /\ j <= 15 <=> j = 1 \/ j = 2 \/ j = 3 \/
    j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/
    j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p521_comb_blk] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  SIMP_TAC[P521_COMB_B_TOPBITS; ARITH] THEN
  MAP_EVERY (fun p -> MP_TAC(SPECL [`p521_comb_b n`; mk_small_numeral p]
                                   P521_HMB_SBIT_CASES))
   (513--519) THEN
  INT_ARITH_TAC);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_521 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let P521_COMB_SBIT_BOUNDS = prove
 (`!u p. -- &1 <= p521_hmb_sbit u p /\ p521_hmb_sbit u p <= &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P521_HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let P521_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("p521_hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("p521_comb_blk",_),_),_),_) -> true | _ -> false in
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] P521_COMB_SBIT_BOUNDS))
      (find_terms is_sb w)) THEN
  W(fun (asl,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] P521_COMB_BLK_BOUND15) THEN
       ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
       (if q = `32` then
          MP_TAC(SPECL [n; j] P521_COMB_BLK32_BOUNDS) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC]
        else ALL_TAC))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;;

let P521_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[P521_COMB_T_BLOCK; P521_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[P521_COMB_BVAL_ADD; P521_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC P521_COMB_BLOCK_NZ;;

let P521_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN
  REWRITE_TAC[p521_comb_tq; p521_comb_base; p521_comb_teeth] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN P521_COMB_DIGIT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [P521_COMB_DIGIT_TAC; ALL_TAC];;

let P521_COMB_NONDEG_T01 = prove
 (`!n j. ~((p521_comb_T n j 0 - p521_comb_T n j 1 == &0) (mod &n_521)) /\
         ~((p521_comb_T n j 0 + p521_comb_T n j 1 == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P521_COMB_NONDEG_PREP_TAC THEN
  P521_COMB_NONDEG_Q0_TAC `17` THEN REWRITE_TAC[P521_COMB_SBIT_NZ]);;

let P521_COMB_NONDEG_T23 = prove
 (`!n j. ~((p521_comb_T n j 2 - p521_comb_T n j 3 == &0) (mod &n_521)) /\
         ~((p521_comb_T n j 2 + p521_comb_T n j 3 == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P521_COMB_NONDEG_PREP_TAC THEN
  P521_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P521_COMB_SBIT_NZ]);;

let P521_COMB_NONDEG_UV = prove
 (`!n j. ~((p521_comb_T n j 0 + p521_comb_T n j 1 - p521_comb_T n j 2 -
            p521_comb_T n j 3 == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN P521_COMB_NONDEG_PREP_TAC THEN
  P521_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P521_COMB_SBIT_NZ]);;

let P521_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 15 ==> ~((p521_comb_R n j == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN P521_COMB_NONDEG_PREP_TAC THEN
  P521_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[P521_COMB_BLK_NZ]);;

let P521_COMB_NONDEG_RT = prove
 (`!n j. j <= 14
         ==> ~((p521_comb_R n (j + 1) + (p521_comb_T n j 0 + p521_comb_T n j 1)
                == &0) (mod &n_521)) /\
             ~((p521_comb_R n (j + 1) - (p521_comb_T n j 0 + p521_comb_T n j 1)
                == &0) (mod &n_521)) /\
             ~((p521_comb_R n (j + 1) + (p521_comb_T n j 2 + p521_comb_T n j 3)
                == &0) (mod &n_521)) /\
             ~((p521_comb_R n (j + 1) - (p521_comb_T n j 2 + p521_comb_T n j 3)
                == &0) (mod &n_521))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 15` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN P521_COMB_NONDEG_PREP_TAC THENL
   [P521_COMB_NONDEG_Q0_TAC `0`; P521_COMB_NONDEG_Q0_TAC `0`;
    P521_COMB_NONDEG_Q0_TAC `25`; P521_COMB_NONDEG_Q0_TAC `25`] THEN
  ASM_SIMP_TAC[P521_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The table: every entry of p521_comb_tab is the affine form of its point.  *)
(* ========================================================================= *)

(* The scalar of entry e of table m:                                         *)
(*   2^(base m + 16 (teeth m - 1)) + sum_{v < teeth m - 1} (2 e_v - 1)       *)
(*   2^(base m + 16 v).                                                      *)

let p521_comb_tent = new_definition
 `p521_comb_tent m e =
    &2 pow (p521_comb_base m + 16 * (p521_comb_teeth m - 1)) +
    isum (0..p521_comb_teeth m - 2)
         (\v. p521_hmb_sbit e v * &2 pow (p521_comb_base m + 16 * v))`;;

let P521_COMB_TENT_CONV =
  REWRITE_CONV[p521_comb_tent; p521_hmb_sbit; p521_comb_base;
               p521_comb_teeth] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The points 2^p * G for p <= 528, by tangents from G. *)

let p521_comb_pow2 =
  let arr = Array.make 529 P521_HMB_G_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 528 then failwith "p521_comb_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- P521_HMB_TANGENT_RULE arr.(!n - 1); n := !n + 1
     done;
     arr.(k));;

let rec p521_comb_lowbit i =
  if i land 1 = 1 then 0 else 1 + p521_comb_lowbit (i lsr 1);;

(* The affine points of the entries of table m: entry 0 is the top tooth    *)
(* minus the others, and entry idx is entry idx - 2^t plus                   *)
(* 2^(base + 16t + 1) * G for the lowest set bit t of idx.                   *)

let p521_comb_row =
  let cache = Array.make 4 [||] in
  fun m ->
    if m < 0 || m > 3 then failwith "p521_comb_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = [|400; 272; 144; 0|].(m) and t = if m = 3 then 9 else 8 in
    let e0 = itlist
     (fun v th ->
        P521_HMB_CHORD_RULE th (P521_HMB_NEG_RULE (p521_comb_pow2 (b + 16 * v))))
     (rev(0--(t-2))) (p521_comb_pow2 (b + 16 * (t - 1))) in
    let ne = 1 lsl (t - 1) in
    let arr = Array.make ne e0 in
    for idx = 1 to ne - 1 do
      let t0 = p521_comb_lowbit idx in
      arr.(idx) <- P521_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                       (p521_comb_pow2 (b + 16 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let p521_comb_tab_pair_tm =
  `SOME(&(FST(EL (128 * m + e) p521_comb_tab)),
        &(SND(EL (128 * m + e) p521_comb_tab))):(int#int)option`;;

(* |- group_zpow p521_group G_521 (p521_comb_tent m e) =                     *)
(*    SOME(&(FST(EL (128 * m + e) p521_comb_tab)),                           *)
(*         &(SND(EL (128 * m + e) p521_comb_tab)))      for numerals m, e    *)

let P521_COMB_ENTRY_PT =
  let m_tm = `m:num` and e_tm = `e:num` in
  fun m e ->
    let mt = mk_small_numeral m and et = mk_small_numeral e in
    let pth0 = (p521_comb_row m).(e) in
    let eth = P521_COMB_TENT_CONV
      (list_mk_comb(`p521_comb_tent`,[mt; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let ptm = vsubst [mt,m_tm; et,e_tm] p521_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV p521_comb_tab) THENC EL_CONV)
     (rand(rand(lhand(rand ptm)))) in
    let peq = REWRITE_CONV[elth] ptm in
    TRANS pth (SYM peq);;

let P521_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(lhand w) in
    let m = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    MP_TAC(P521_COMB_ENTRY_PT m e) THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN ACCEPT_TAC);;

let P521_COMB_TAB_POINTS = prove
 (`!m e. m < 4 /\ e < 2 EXP (p521_comb_teeth m - 1)
         ==> group_zpow p521_group G_521 (p521_comb_tent m e) =
             SOME(&(FST(EL (128 * m + e) p521_comb_tab)),
                  &(SND(EL (128 * m + e) p521_comb_tab)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[p521_comb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  P521_COMB_TAB_TAC);;

(* ========================================================================= *)
(* The lookups: entry idx n j m of table m, with y negated iff neg n j m,    *)
(* is the affine form of T n j m G for j < 15 and of -T n j m G for j = 15.  *)
(* ========================================================================= *)

let P521_COMB_BITS = prove
 (`!b:num->num k u.
     (!i. b i < 2) /\ u < k
     ==> ((nsum (0..k) (\i. 2 EXP i * b i) MOD 2 EXP k) DIV 2 EXP u) MOD 2 =
         b u /\
         (((2 EXP k - 1) - nsum (0..k) (\i. 2 EXP i * b i) MOD 2 EXP k)
          DIV 2 EXP u) MOD 2 = 1 - b u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum (0..k) (\i. 2 EXP i * b i) MOD 2 EXP k = nsum {i | i < k}
                                                   (\i. 2 EXP i * b i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIGITSUM_MOD; FINITE_NUMSEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(2 EXP k - 1) - nsum {i | i < k} (\i. 2 EXP i * b i) =
    nsum {i | i < k} (\i. 2 EXP i * (1 - b i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x + y = 2 EXP k - 1 ==> 2 EXP k - 1 - x = y`) THEN
    SIMP_TAC[GSYM NSUM_ADD; FINITE_NUMSEG_LT; GSYM LEFT_ADD_DISTRIB] THEN
    SUBGOAL_THEN
      `!i. (b:num->num) i + (1 - b i) = 1` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `i:num`) THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT; NSUM_CLAUSES; EXP] THEN
    ASM_SIMP_TAC[NSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    MP_TAC(SPECL [`2`; `k:num`] EXP_EQ_0) THEN REWRITE_TAC[ARITH_EQ] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIGITSUM_DIV_MOD; FINITE_NUMSEG_LT; IN_ELIM_THM;
               ARITH_RULE `1 - x < 2`]);;

let P521_COMB_TENT_IDX = prove
 (`!n j m. m < 4
           ==> p521_comb_tent m (p521_comb_idx n j m) =
               if p521_comb_top n j m then p521_comb_T n j m
               else --(p521_comb_T n j m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `t = p521_comb_teeth m` THEN
  SUBGOAL_THEN `t = 8 \/ t = 9` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[p521_comb_teeth] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = p521_comb_base m` THEN
  MP_TAC(ISPECL
    [`\v. (p521_comb_b n DIV 2 EXP (b + 16 * v + j)) MOD 2`; `t - 1`]
    P521_COMB_BITS) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN `nsum (0..t - 1) (\i. 2 EXP i *
                   (p521_comb_b n DIV 2 EXP (b + 16 * i + j)) MOD 2) =
                p521_comb_win n j m` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "b"] THEN REWRITE_TAC[p521_comb_win];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[p521_comb_tent; p521_comb_T; p521_comb_idx] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - 1 = SUC(t - 2)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN `SUC(t - 2) = t - 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[p521_comb_top] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p521_comb_b n DIV 2 EXP (b + 16 * (t - 1) + j))` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p521_hmb_sbit (p521_comb_b n) (b + 16 * (t - 1) + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ODD(p521_comb_b n DIV 2 EXP (b + 16 * (t - 1) + j))` THEN
      REWRITE_TAC[p521_hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p521_hmb_sbit] THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    SUBGOAL_THEN `p521_hmb_sbit (p521_comb_b n) (b + 16 * (t - 1) + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~ODD(p521_comb_b n DIV 2 EXP (b + 16 * (t - 1) + j))` THEN
      REWRITE_TAC[p521_hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p521_hmb_sbit] THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let P521_COMB_ZPOW_IN = prove
 (`!a. group_zpow p521_group G_521 a IN group_carrier p521_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]);;

let P521_COMB_AFF_INTRO = prove
 (`!P x y. P = SOME(&x,&y) /\ P IN group_carrier p521_group
           ==> p521_comb_aff P (&x,&y)`,
  REWRITE_TAC[p521_comb_aff] THEN MESON_TAC[INT_CONG_REFL]);;

let P521_COMB_LOOKUP = prove
 (`!n j m.
     m < 4
     ==> p521_comb_aff
          (group_zpow p521_group G_521
            (if j = 15 then --(p521_comb_T n j m) else p521_comb_T n j m))
          (&(p521_comb_ent_x n j m),&(p521_comb_ent_y n j m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `p521_comb_idx n j m`] P521_COMB_TAB_POINTS) THEN
  ASM_REWRITE_TAC[P521_COMB_IDX_BOUND] THEN
  ASM_SIMP_TAC[P521_COMB_TENT_IDX] THEN
  REWRITE_TAC[p521_comb_ent_x; p521_comb_ent_y; p521_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * m + p521_comb_idx n j m) p521_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
  REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MATCH_MP_TAC P521_COMB_AFF_INTRO THEN
  REWRITE_TAC[P521_COMB_ZPOW_IN] THEN
  ASM_CASES_TAC `p521_comb_top n j m` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = 15` THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `j = 15`))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_HMB_P521_NEG o check (is_eq o concl)) THEN
  REWRITE_TAC[INT_NEG_NEG]);;

prioritize_num();;

(* ========================================================================= *)
(* The composition over the 16 columns and the final result.                 *)
(* ========================================================================= *)

let P521_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P521_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P521_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_521)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_521))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let P521_COMB_ZPOW_NE = prove
 (`!a b. ~((a == b) (mod &n_521))
         ==> ~(group_zpow p521_group G_521 a = group_zpow p521_group G_521 b)`,
  REWRITE_TAC[P521_HMB_ZPOW_EQ]);;

(* The x parts of a column's pairs differ: the entries are distinct and not  *)
(* opposite (P521_COMB_NONDEG_T01, _T23).                                    *)

let P521_COMB_ENT_XDIFF = prove
 (`!n j. ~((&(p521_comb_ent_x n j 0) - &(p521_comb_ent_x n j 1) == &0)
           (mod &p_521)) /\
         ~((&(p521_comb_ent_x n j 2) - &(p521_comb_ent_x n j 3) == &0)
           (mod &p_521))`,
  let pair_tac m0 m1 =
    let t0 = subst [m0,`m:num`] `p521_comb_T n j m`
    and t1 = subst [m1,`m:num`] `p521_comb_T n j m` in
    let pt t = mk_comb(`group_zpow p521_group G_521`,
                 mk_cond(`j = 15`,mk_comb(`(--):int->int`,t),t)) in
    MATCH_MP_TAC P521_COMB_AFF_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC
     [pt t0; pt t1;
      subst [m0,`m:num`] `&(p521_comb_ent_y n j m):int`;
      subst [m1,`m:num`] `&(p521_comb_ent_y n j m):int`] THEN
    SIMP_TAC[P521_COMB_LOOKUP; ARITH] THEN
    REWRITE_TAC[GSYM P521_HMB_ZPOW_NEG; P521_HMB_ZPOW_EQ] THEN
    CONJ_TAC THEN MATCH_MP_TAC P521_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC (mk_binop `(-):int->int->int` t0 t1);
      EXISTS_TAC (mk_binop `(+):int->int->int` t0 t1)] THEN
    REWRITE_TAC[P521_COMB_NONDEG_T01; P521_COMB_NONDEG_T23] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC in
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [pair_tac `0` `1`; pair_tac `2` `3`]);;

(* One column step of the induction: from the state for R n (j + 1) to the  *)
(* state for R n j (1 <= j <= 14).                                           *)

let P521_COMB_COLUMN_STEP = prove
 (`!n j xS nS fS l0 l1 oX oN oF oL0 oL1.
     1 <= j /\ j <= 14 /\
     p521_comb_jac (group_zpow p521_group G_521 (--(p521_comb_R n (j + 1))))
                   (xS,nS,fS) /\
     p521_comb_prep (fS,l0,l1)
      (&(p521_comb_ent_x n j 0),&(p521_comb_ent_x n j 1),
       &(p521_comb_ent_x n j 2),&(p521_comb_ent_x n j 3)) /\
     p521_comb_col xS nS fS l0 l1
      (&(p521_comb_ent_x n j 0)) (&(p521_comb_ent_y n j 0))
      (&(p521_comb_ent_x n j 1)) (&(p521_comb_ent_y n j 1))
      (&(p521_comb_ent_x n j 2)) (&(p521_comb_ent_y n j 2))
      (&(p521_comb_ent_x n j 3)) (&(p521_comb_ent_y n j 3))
      (&(p521_comb_ent_x n (j - 1) 0)) (&(p521_comb_ent_x n (j - 1) 1))
      (&(p521_comb_ent_x n (j - 1) 2)) (&(p521_comb_ent_x n (j - 1) 3)) =
     (oX,oN,oF,oL0,oL1)
     ==> p521_comb_jac (group_zpow p521_group G_521 (--(p521_comb_R n j)))
                       (oX,oN,oF) /\
         p521_comb_prep (oF,oL0,oL1)
          (&(p521_comb_ent_x n (j - 1) 0),&(p521_comb_ent_x n (j - 1) 1),
           &(p521_comb_ent_x n (j - 1) 2),&(p521_comb_ent_x n (j - 1) 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun m -> MP_TAC(SPECL [`n:num`; `j:num`; m] P521_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  SUBGOAL_THEN `~(j = 15)` (fun th -> REWRITE_TAC[th; ARITH]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p521_group G_521 (p521_comb_R n (j + 1))`;
    `group_zpow p521_group G_521 (p521_comb_T n j 0)`;
    `group_zpow p521_group G_521 (p521_comb_T n j 1)`;
    `group_zpow p521_group G_521 (p521_comb_T n j 2)`;
    `group_zpow p521_group G_521 (p521_comb_T n j 3)`;
    `xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`;
    `&(p521_comb_ent_x n j 0):int`; `&(p521_comb_ent_y n j 0):int`;
    `&(p521_comb_ent_x n j 1):int`; `&(p521_comb_ent_y n j 1):int`;
    `&(p521_comb_ent_x n j 2):int`; `&(p521_comb_ent_y n j 2):int`;
    `&(p521_comb_ent_x n j 3):int`; `&(p521_comb_ent_y n j 3):int`;
    `&(p521_comb_ent_x n (j - 1) 0):int`; `&(p521_comb_ent_x n (j - 1) 1):int`;
    `&(p521_comb_ent_x n (j - 1) 2):int`; `&(p521_comb_ent_x n (j - 1) 3):int`;
    `oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`]
   P521_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[P521_COMB_ZPOW_IN; P521_COMB_ENT_XDIFF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_ZPOW_NEG]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P521_COMB_NONDEG_RT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P521_COMB_NONDEG_R) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P521_COMB_R_STEP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM P521_HMB_ZPOW_NEG; P521_HMB_ZPOW_ADD] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC P521_COMB_ZPOW_NE THEN
    MATCH_MP_TAC P521_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p521_comb_T n j 0 - p521_comb_T n j 1`;
      EXISTS_TAC `p521_comb_T n j 0 + p521_comb_T n j 1`;
      EXISTS_TAC `p521_comb_T n j 2 - p521_comb_T n j 3`;
      EXISTS_TAC `p521_comb_T n j 2 + p521_comb_T n j 3`;
      EXISTS_TAC `p521_comb_R n (j + 1) -
                  (p521_comb_T n j 0 + p521_comb_T n j 1)`;
      EXISTS_TAC `p521_comb_R n (j + 1) +
                  (p521_comb_T n j 0 + p521_comb_T n j 1)`;
      EXISTS_TAC `p521_comb_R n (j + 1) -
                  (p521_comb_T n j 2 + p521_comb_T n j 3)`;
      EXISTS_TAC `p521_comb_R n (j + 1) +
                  (p521_comb_T n j 2 + p521_comb_T n j 3)`;
      EXISTS_TAC `p521_comb_T n j 0 + p521_comb_T n j 1 -
                  p521_comb_T n j 2 - p521_comb_T n j 3`;
      EXISTS_TAC `p521_comb_R n j`] THEN
    ASM_REWRITE_TAC[P521_COMB_NONDEG_T01; P521_COMB_NONDEG_T23;
                    P521_COMB_NONDEG_UV] THEN
    REWRITE_TAC[p521_comb_C] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P521_HMB_ZPOW_ADD; GSYM P521_HMB_ZPOW_NEG] THEN
  ASM_REWRITE_TAC[p521_comb_C] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

let P521_COMB_ST_INV = prove
 (`!n i. i <= 14
         ==> ?xS nS fS l0 l1.
               p521_comb_st n i = (xS,nS,fS,l0,l1) /\
               p521_comb_jac
                (group_zpow p521_group G_521 (--(p521_comb_R n (15 - i))))
                (xS,nS,fS) /\
               p521_comb_prep (fS,l0,l1)
                (&(p521_comb_ent_x n (14 - i) 0),
                 &(p521_comb_ent_x n (14 - i) 1),
                 &(p521_comb_ent_x n (14 - i) 2),
                 &(p521_comb_ent_x n (14 - i) 3))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0] THEN
    MP_TAC(ISPEC
     `p521_comb_begin
        (&(p521_comb_ent_x n 15 0)) (&(p521_comb_ent_y n 15 0))
        (&(p521_comb_ent_x n 15 1)) (&(p521_comb_ent_y n 15 1))
        (&(p521_comb_ent_x n 15 2)) (&(p521_comb_ent_y n 15 2))
        (&(p521_comb_ent_x n 15 3)) (&(p521_comb_ent_y n 15 3))
        (&(p521_comb_ent_x n 14 0)) (&(p521_comb_ent_x n 14 1))
        (&(p521_comb_ent_x n 14 2)) (&(p521_comb_ent_x n 14 3))`
     P521_COMB_TUPLE5) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`] THEN
    ASM_REWRITE_TAC[p521_comb_st] THEN
    MAP_EVERY (fun m -> MP_TAC(SPECL [`n:num`; `15`; m] P521_COMB_LOOKUP))
     [`0`; `1`; `2`; `3`] THEN
    REWRITE_TAC[ARITH] THEN REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`group_zpow p521_group G_521 (p521_comb_T n 15 0)`;
      `group_zpow p521_group G_521 (p521_comb_T n 15 1)`;
      `group_zpow p521_group G_521 (p521_comb_T n 15 2)`;
      `group_zpow p521_group G_521 (p521_comb_T n 15 3)`;
      `&(p521_comb_ent_x n 15 0):int`; `&(p521_comb_ent_y n 15 0):int`;
      `&(p521_comb_ent_x n 15 1):int`; `&(p521_comb_ent_y n 15 1):int`;
      `&(p521_comb_ent_x n 15 2):int`; `&(p521_comb_ent_y n 15 2):int`;
      `&(p521_comb_ent_x n 15 3):int`; `&(p521_comb_ent_y n 15 3):int`;
      `&(p521_comb_ent_x n 14 0):int`; `&(p521_comb_ent_x n 14 1):int`;
      `&(p521_comb_ent_x n 14 2):int`; `&(p521_comb_ent_x n 14 3):int`;
      `oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`]
     P521_COMB_BEGIN) THEN
    ASM_REWRITE_TAC[P521_COMB_ZPOW_IN; P521_COMB_ENT_XDIFF] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM P521_HMB_ZPOW_NEG; P521_HMB_ZPOW_ADD] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC P521_COMB_ZPOW_NE THEN
      MATCH_MP_TAC P521_COMB_NOT_CONG_FROM THENL
       [EXISTS_TAC `p521_comb_T n 15 0 - p521_comb_T n 15 1`;
        EXISTS_TAC `p521_comb_T n 15 0 + p521_comb_T n 15 1`;
        EXISTS_TAC `p521_comb_T n 15 2 - p521_comb_T n 15 3`;
        EXISTS_TAC `p521_comb_T n 15 2 + p521_comb_T n 15 3`;
        EXISTS_TAC `p521_comb_T n 15 0 + p521_comb_T n 15 1 -
                    p521_comb_T n 15 2 - p521_comb_T n 15 3`;
        EXISTS_TAC `p521_comb_R n 15`] THEN
      REWRITE_TAC[P521_COMB_NONDEG_T01; P521_COMB_NONDEG_T23;
                  P521_COMB_NONDEG_UV] THEN
      SIMP_TAC[P521_COMB_NONDEG_R; ARITH] THEN
      SIMP_TAC[P521_COMB_R_STEP; ARITH; P521_COMB_R_16] THEN
      REWRITE_TAC[p521_comb_C] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[P521_HMB_ZPOW_ADD; GSYM P521_HMB_ZPOW_NEG] THEN
    SIMP_TAC[P521_COMB_R_STEP; ARITH; P521_COMB_R_16; p521_comb_C] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; INT_ADD_ASSOC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `j = 14 - i` THEN
  SUBGOAL_THEN `15 - i = j + 1 /\ 15 - SUC i = j /\ 14 - SUC i = j - 1 /\
                13 - i = j - 1 /\ 1 <= j /\ j <= 14`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p521_comb_col xS nS fS l0 l1
      (&(p521_comb_ent_x n j 0)) (&(p521_comb_ent_y n j 0))
      (&(p521_comb_ent_x n j 1)) (&(p521_comb_ent_y n j 1))
      (&(p521_comb_ent_x n j 2)) (&(p521_comb_ent_y n j 2))
      (&(p521_comb_ent_x n j 3)) (&(p521_comb_ent_y n j 3))
      (&(p521_comb_ent_x n (j - 1) 0)) (&(p521_comb_ent_x n (j - 1) 1))
      (&(p521_comb_ent_x n (j - 1) 2)) (&(p521_comb_ent_x n (j - 1) 3))`
   P521_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oX:int`; `oN:int`; `oF:int`; `oL0:int`; `oL1:int`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[p521_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC P521_COMB_COLUMN_STEP THEN
    MAP_EVERY EXISTS_TAC [`xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`] THEN
    ASM_REWRITE_TAC[]]);;

(* The scalar of the result. *)

let P521_COMB_KODD_CONG = prove
 (`!n. (&n == (if p521_comb_flip n then --(&(p521_comb_kodd n))
              else &(p521_comb_kodd n))) (mod &n_521)`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_flip; p521_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_521 <= n_521` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_521:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

(* From the true-N representation to weierstrass_of_jacobian. *)

let P521_COMB_JAC_WEIER = prove
 (`!P x n y z. p521_comb_jac P (x,n,z) /\ (&2 * y == n) (mod &p_521) /\
               &0 <= x /\ x < &p_521 /\ &0 <= y /\ y < &p_521 /\
               &0 <= z /\ z < &p_521
               ==> weierstrass_of_jacobian (integer_mod_ring p_521) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P521_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[P521_HMB_P521_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_521`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_521 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_521] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_521))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_521)` THEN CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P521_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[P521_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&2 * y == n) (mod &p_521)`; `(n == &2 * ya * z pow 3) (mod &p_521)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P521_COMB_JAC_NEG = prove
 (`!P x n z. P IN group_carrier p521_group /\
             p521_comb_jac (group_inv p521_group P) (x,n,z)
             ==> p521_comb_jac P (x,--n,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP P521_COMB_JAC_SOME)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `P = SOME(xa:int,--ya rem &p_521)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `group_inv p521_group` o
      check (fun th -> is_eq(concl th) && is_comb(lhand(concl th)) &&
                       rator(lhand(concl th)) = `group_inv p521_group`)) THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[P521_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[p521_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `--ya rem &p_521`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`--ya:int`; `&p_521:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(n == &2 * ya * z pow 3) (mod &p_521)` THEN
  CONV_TAC INTEGER_RULE);;

let P521_COMB_HALF_CONG = prove
 (`!a. (&2 * p521_comb_half a == a) (mod &p_521) /\
       &0 <= p521_comb_half a /\ p521_comb_half a < &p_521`,
  GEN_TAC THEN REWRITE_TAC[p521_comb_half] THEN
  SUBGOAL_THEN `~(&p_521:int = &0) /\ &0:int < &p_521` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM] THEN
  MP_TAC(SPECL [`a * &((p_521 + 1) DIV 2):int`; `&p_521:int`]
    INT_REM_MOD_SELF) THEN
  SUBGOAL_THEN `&2 * &((p_521 + 1) DIV 2):int = &p_521 + &1` MP_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SPEC_TAC(`&((p_521 + 1) DIV 2):int`,`c:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P521_COMB_RESULT = prove
 (`!n. ?x y z. p521_comb_result n = (&x,&y,&z) /\
               x < p_521 /\ y < p_521 /\ z < p_521 /\
               weierstrass_of_jacobian (integer_mod_ring p_521) (&x,&y,&z) =
               group_pow p521_group G_521 n`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `14`] P521_COMB_ST_INV) THEN
  REWRITE_TAC[LE_REFL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p521_comb_last xS nS fS l0 l1
      (&(p521_comb_ent_x n 0 0)) (&(p521_comb_ent_y n 0 0))
      (&(p521_comb_ent_x n 0 1)) (&(p521_comb_ent_y n 0 1))
      (&(p521_comb_ent_x n 0 2)) (&(p521_comb_ent_y n 0 2))
      (&(p521_comb_ent_x n 0 3)) (&(p521_comb_ent_y n 0 3))`
   P521_COMB_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `N:int`; `Z:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= X /\ X < &p_521 /\ &0 <= Z /\ Z < &p_521`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `p521_comb_last xS nS fS l0 l1
       (&(p521_comb_ent_x n 0 0)) (&(p521_comb_ent_y n 0 0))
       (&(p521_comb_ent_x n 0 1)) (&(p521_comb_ent_y n 0 1))
       (&(p521_comb_ent_x n 0 2)) (&(p521_comb_ent_y n 0 2))
       (&(p521_comb_ent_x n 0 3)) (&(p521_comb_ent_y n 0 3)) = (X,N,Z)` THEN
    REWRITE_TAC[p521_comb_last] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[p521_comb_sub; p521_comb_quad] THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun m -> MP_TAC(SPECL [`n:num`; `0`; m] P521_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p521_group G_521 (p521_comb_R n 1)`;
    `group_zpow p521_group G_521 (p521_comb_T n 0 0)`;
    `group_zpow p521_group G_521 (p521_comb_T n 0 1)`;
    `group_zpow p521_group G_521 (p521_comb_T n 0 2)`;
    `group_zpow p521_group G_521 (p521_comb_T n 0 3)`;
    `xS:int`; `nS:int`; `fS:int`; `l0:int`; `l1:int`;
    `&(p521_comb_ent_x n 0 0):int`; `&(p521_comb_ent_y n 0 0):int`;
    `&(p521_comb_ent_x n 0 1):int`; `&(p521_comb_ent_y n 0 1):int`;
    `&(p521_comb_ent_x n 0 2):int`; `&(p521_comb_ent_y n 0 2):int`;
    `&(p521_comb_ent_x n 0 3):int`; `&(p521_comb_ent_y n 0 3):int`;
    `X:int`; `N:int`; `Z:int`] P521_COMB_LAST) THEN
  ASM_REWRITE_TAC[P521_COMB_ZPOW_IN] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_ZPOW_NEG]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `0`] P521_COMB_NONDEG_RT) THEN
    REWRITE_TAC[ARITH; ADD_CLAUSES] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM P521_HMB_ZPOW_NEG; P521_HMB_ZPOW_ADD] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC P521_COMB_ZPOW_NE THEN
    MATCH_MP_TAC P521_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p521_comb_T n 0 0 - p521_comb_T n 0 1`;
      EXISTS_TAC `p521_comb_T n 0 0 + p521_comb_T n 0 1`;
      EXISTS_TAC `p521_comb_T n 0 2 - p521_comb_T n 0 3`;
      EXISTS_TAC `p521_comb_T n 0 2 + p521_comb_T n 0 3`;
      EXISTS_TAC `p521_comb_R n 1 - (p521_comb_T n 0 0 + p521_comb_T n 0 1)`;
      EXISTS_TAC `p521_comb_R n 1 + (p521_comb_T n 0 0 + p521_comb_T n 0 1)`;
      EXISTS_TAC `p521_comb_R n 1 - (p521_comb_T n 0 2 + p521_comb_T n 0 3)`;
      EXISTS_TAC `p521_comb_R n 1 + (p521_comb_T n 0 2 + p521_comb_T n 0 3)`;
      EXISTS_TAC `p521_comb_T n 0 0 + p521_comb_T n 0 1 -
                  p521_comb_T n 0 2 - p521_comb_T n 0 3`] THEN
    ASM_REWRITE_TAC[P521_COMB_NONDEG_T01; P521_COMB_NONDEG_T23;
                    P521_COMB_NONDEG_UV] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P521_HMB_ZPOW_ADD; GSYM P521_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN
   `(p521_comb_R n 1 + p521_comb_T n 0 0 + p521_comb_T n 0 1) +
    (p521_comb_R n 1 + p521_comb_T n 0 2 + p521_comb_T n 0 3) =
    &(p521_comb_kodd n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM P521_COMB_R_0] THEN
    MP_TAC(SPECL [`n:num`; `0`] P521_COMB_R_STEP) THEN
    REWRITE_TAC[ARITH; ADD_CLAUSES; p521_comb_C] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN
   `group_pow p521_group G_521 n =
    if p521_comb_flip n
    then group_inv p521_group
          (group_zpow p521_group G_521 (&(p521_comb_kodd n)))
    else group_zpow p521_group G_521 (&(p521_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM P521_HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` P521_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[P521_HMB_ZPOW_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `S = group_zpow p521_group G_521 (&(p521_comb_kodd n))` THEN
  SUBGOAL_THEN `S IN group_carrier p521_group` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[P521_COMB_ZPOW_IN]; ALL_TAC] THEN
  REWRITE_TAC[p521_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC `N:int` P521_COMB_HALF_CONG) THEN
  SPEC_TAC(`p521_comb_half N`,`h:int`) THEN GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Y = if p521_comb_flip n then h
                  else if h = &0 then &0 else &p_521 - h` THEN
  SUBGOAL_THEN `&0 <= Y /\ Y < &p_521` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY EXISTS_TAC [`num_of_int X`; `num_of_int Y`; `num_of_int Z`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT] THEN MP_TAC th) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; COND_ID; P521_GROUP];
    ALL_TAC] THEN
  EXPAND_TAC "Y" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC P521_COMB_JAC_WEIER THEN EXISTS_TAC `N:int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P521_COMB_JAC_WEIER THEN EXISTS_TAC `--N:int` THEN
  ASM_SIMP_TAC[P521_COMB_JAC_NEG] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_RZERO; INT_LE_REFL] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(&2 * h == N) (mod &p_521)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INTEGER_RULE;
      ASM_INT_ARITH_TAC];
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(&2 * h == N) (mod &p_521)` THEN CONV_TAC INTEGER_RULE;
      ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Unfolding lemmas for the composition.                                     *)
(* ------------------------------------------------------------------------- *)

let P521_COMB_ST_0_EQ = prove
 (`!n. p521_comb_st n 0 =
       p521_comb_begin
        (&(p521_comb_ent_x n 15 0)) (&(p521_comb_ent_y n 15 0))
        (&(p521_comb_ent_x n 15 1)) (&(p521_comb_ent_y n 15 1))
        (&(p521_comb_ent_x n 15 2)) (&(p521_comb_ent_y n 15 2))
        (&(p521_comb_ent_x n 15 3)) (&(p521_comb_ent_y n 15 3))
        (&(p521_comb_ent_x n 14 0)) (&(p521_comb_ent_x n 14 1))
        (&(p521_comb_ent_x n 14 2)) (&(p521_comb_ent_x n 14 3))`,
  REWRITE_TAC[p521_comb_st]);;

let P521_COMB_ST_SUC_EQ = prove
 (`!n i xS nS fS l0 l1.
     p521_comb_st n i = (xS,nS,fS,l0,l1)
     ==> p521_comb_st n (SUC i) =
         p521_comb_col xS nS fS l0 l1
          (&(p521_comb_ent_x n (14 - i) 0)) (&(p521_comb_ent_y n (14 - i) 0))
          (&(p521_comb_ent_x n (14 - i) 1)) (&(p521_comb_ent_y n (14 - i) 1))
          (&(p521_comb_ent_x n (14 - i) 2)) (&(p521_comb_ent_y n (14 - i) 2))
          (&(p521_comb_ent_x n (14 - i) 3)) (&(p521_comb_ent_y n (14 - i) 3))
          (&(p521_comb_ent_x n (13 - i) 0)) (&(p521_comb_ent_x n (13 - i) 1))
          (&(p521_comb_ent_x n (13 - i) 2)) (&(p521_comb_ent_x n (13 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[p521_comb_st] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Num forms with bounds.                                                    *)
(* ------------------------------------------------------------------------- *)

let P521_COMB_OP_RANGE = prove
 (`(!a b. &0 <= p521_comb_add a b /\ p521_comb_add a b < &p_521) /\
   (!a b. &0 <= p521_comb_sub a b /\ p521_comb_sub a b < &p_521) /\
   (!a b. &0 <= p521_comb_mul a b /\ p521_comb_mul a b < &p_521) /\
   (!a. &0 <= p521_comb_sqr a /\ p521_comb_sqr a < &p_521) /\
   (!a. &0 <= p521_comb_dbl a /\ p521_comb_dbl a < &p_521) /\
   (!a b. &0 <= p521_comb_dsub a b /\ p521_comb_dsub a b < &p_521) /\
   (!a. &0 <= p521_comb_quad a /\ p521_comb_quad a < &p_521)`,
  REWRITE_TAC[p521_comb_add; p521_comb_sub; p521_comb_mul; p521_comb_sqr;
              p521_comb_dbl; p521_comb_dsub; p521_comb_quad] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_521] THEN ARITH_TAC);;

let p521_comb_dest_tuple =
  let rec go t =
    try let a, b = dest_pair t in a :: go b with Failure _ -> [t] in
  go;;

let P521_COMB_NUM_WITNESS =
  let pth = prove
   (`!t:int. &0 <= t /\ t < &p_521
             ==> &(num_of_int t) = t /\ num_of_int t < p_521`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT])
  and ranges =
    map (fun th ->
           let t = rand(lhand(snd(strip_forall(concl th)))) in
           fst(dest_const(repeat rator t)), th)
        (CONJUNCTS P521_COMB_OP_RANGE)
  and noi_tm = mk_const("num_of_int",[])
  and lt_tm = `(<):num->num->bool` and p_tm = `p_521` in
  fun extra th ->
    let one t =
      match t with
        Comb(Const("int_of_num",_),c) ->
          let bnd = mk_binop lt_tm c p_tm in
          let b = try find (fun b -> concl b = bnd) extra with Failure _ ->
            failwith ("P521_COMB_NUM_WITNESS: no bound for " ^
                      string_of_term c) in
          c, REFL t, b
      | _ ->
          let f, xs = strip_comb t in
          let rth = try SPECL xs (assoc (fst(dest_const f)) ranges)
                    with Failure _ ->
            failwith ("P521_COMB_NUM_WITNESS: no range for " ^
                      string_of_term t) in
          let m = MP (SPEC t pth) rth in
          mk_comb(noi_tm, t), CONJUNCT1 m, CONJUNCT2 m in
    let wes = map one (p521_comb_dest_tuple(rand(concl th))) in
    let rec tup eqs =
      match eqs with
        [e] -> e
      | e :: es ->
          let r = tup es in
          MK_COMB(AP_TERM (rator(rator(mk_pair(lhs(concl e),lhs(concl r)))))
                          e, r)
      | [] -> failwith "P521_COMB_NUM_WITNESS" in
    let teq = tup (map (fun (_, e, _) -> e) wes) in
    map (fun (w, _, _) -> w) wes,
    end_itlist CONJ (TRANS th (SYM teq) :: map (fun (_, _, b) -> b) wes);;

let P521_COMB_NUM_CONV_TAC extra conv : tactic = fun (asl, w as gl) ->
  let l = lhs(hd(conjuncts(snd(strip_exists w)))) in
  let ws, cth = P521_COMB_NUM_WITNESS extra (conv l) in
  (MAP_EVERY EXISTS_TAC ws THEN ACCEPT_TAC cth) gl;;

let P521_COMB_BEGIN_NUM = prove
 (`!x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3.
     ?c_0 c_1 c_2 c_3 c_4.
       p521_comb_begin x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_521 /\ c_1 < p_521 /\ c_2 < p_521 /\ c_3 < p_521 /\
       c_4 < p_521`,
  REPEAT GEN_TAC THEN
  P521_COMB_NUM_CONV_TAC []
   (REWR_CONV p521_comb_begin THENC TOP_DEPTH_CONV let_CONV));;

let P521_COMB_COL_NUM = prove
 (`!xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3.
     ?c_0 c_1 c_2 c_3 c_4.
       p521_comb_col xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 nx0 nx1 nx2 nx3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_521 /\ c_1 < p_521 /\ c_2 < p_521 /\ c_3 < p_521 /\
       c_4 < p_521`,
  REPEAT GEN_TAC THEN
  P521_COMB_NUM_CONV_TAC []
   (REWR_CONV p521_comb_col THENC TOP_DEPTH_CONV let_CONV));;

let P521_COMB_LAST_NUM = prove
 (`!xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3.
     ?c_0 c_1 c_2.
       p521_comb_last xS nS fS l0 l1 x0 y0 x1 y1 x2 y2 x3 y3 =
       (&c_0,&c_1,&c_2) /\
       c_0 < p_521 /\ c_1 < p_521 /\ c_2 < p_521`,
  REPEAT GEN_TAC THEN
  P521_COMB_NUM_CONV_TAC []
   (REWR_CONV p521_comb_last THENC TOP_DEPTH_CONV let_CONV));;

let P521_COMB_ST_NUM = prove
 (`!n i.
     ?c_0 c_1 c_2 c_3 c_4.
       p521_comb_st n i = (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_521 /\ c_1 < p_521 /\ c_2 < p_521 /\ c_3 < p_521 /\
       c_4 < p_521`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[P521_COMB_ST_0_EQ; P521_COMB_BEGIN_NUM];
    FIRST_X_ASSUM(X_CHOOSE_THEN `a_0:num` (X_CHOOSE_THEN `a_1:num`
     (X_CHOOSE_THEN `a_2:num` (X_CHOOSE_THEN `a_3:num`
     (X_CHOOSE_THEN `a_4:num` (CONJUNCTS_THEN2
      (SUBST1_TAC o MATCH_MP P521_COMB_ST_SUC_EQ) ASSUME_TAC)))))) THEN
    REWRITE_TAC[P521_COMB_COL_NUM]]);;

(* The result in num form: from the state after column 1, the last column    *)
(* and the final halving and optional negation of the code.                  *)

let P521_COMB_RESULT_NUM = prove
 (`!n xS nS fS l0 l1 x N z h.
     p521_comb_st n 14 = (xS,nS,fS,l0,l1) /\
     p521_comb_last xS nS fS l0 l1
       (&(p521_comb_ent_x n 0 0)) (&(p521_comb_ent_y n 0 0))
       (&(p521_comb_ent_x n 0 1)) (&(p521_comb_ent_y n 0 1))
       (&(p521_comb_ent_x n 0 2)) (&(p521_comb_ent_y n 0 2))
       (&(p521_comb_ent_x n 0 3)) (&(p521_comb_ent_y n 0 3)) =
     (&x,&N,&z) /\
     &h = p521_comb_half (&N)
     ==> x < p_521 /\ z < p_521 /\
         (if p521_comb_flip n then h else if h = 0 then 0 else p_521 - h)
         < p_521 /\
         weierstrass_of_jacobian (integer_mod_ring p_521)
          (&x,&(if p521_comb_flip n then h else if h = 0 then 0
                else p_521 - h),&z) =
         group_pow p521_group G_521 n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` P521_COMB_RESULT) THEN
  REWRITE_TAC[p521_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rand(concl th)) &&
    fst(dest_const(rator(rand(concl th)))) = "p521_comb_half")) THEN
  REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':num`; `y':num`; `z':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if p521_comb_flip n then h else if h = 0 then 0 else p_521 - h) = y'`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_cond(lhand(concl th)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_ARITH `&p - &y:int = &z <=> &z + &y = &p`;
                INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) && is_var(rhs(concl th))))) THEN
  ASM_REWRITE_TAC[]);;

prioritize_num();;

prioritize_num();;

prioritize_int();;
prioritize_real();;
prioritize_num();;
