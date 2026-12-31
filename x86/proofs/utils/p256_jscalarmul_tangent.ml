(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of x86 p256_montjscalarmul (machine-independent): the     *)
(* field operations of its local routines as exact functions on integers in  *)
(* the Montgomery domain and the let-chains of its point routines (generated *)
(* by the code generator from the same field programs as the code), the same *)
(* chains over the plain operations, the points at a scale and the tangent-  *)
(* coordinate chain state, the table of the odd multiples P, 3P, ..., 63P at  *)
(* one common scale, the windows, the decoding of the Montgomery chains into *)
(* the plain ones, the recoding of the scalar into 43 signed odd 6-bit       *)
(* digits and the composition: the result of the main code represents [n]P   *)
(* (JSM_MAIN_MATH). After the P-384 mathematics of p384_jscalarmul           *)
(* (x86/proofs/utils/p384_jscalarmul_tangent.ml).                            *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p256_signed_comb.ml";;

(* ------------------------------------------------------------------------- *)
(* The field operations of p256_montjscalarmul in the Montgomery domain, as  *)
(* exact functions on integers: each p256_jsm_<op> is the value the          *)
(* corresponding local routine stores, for inputs in its range (the bounds   *)
(* are those of the routine's specification). A product is a Montgomery      *)
(* product, a * b * 2^-256 mod p_256.                                        *)
(* ------------------------------------------------------------------------- *)

(* (a + b) mod p, a, b < p_256 (bignum_add_p256) *)
let p256_jsm_add = new_definition
 `p256_jsm_add (a:int) (b:int) = (a + b) rem &p_256`;;

(* (a - b) mod p, a, b < p_256 (bignum_sub_p256) *)
let p256_jsm_sub = new_definition
 `p256_jsm_sub (a:int) (b:int) = (a - b) rem &p_256`;;

(* (p - a) mod p, a <= p_256 (bignum_neg_p256) *)
let p256_jsm_neg = new_definition
 `p256_jsm_neg (a:int) = (&p_256 - a) rem &p_256`;;

(* a * b / 2^256 mod p, a * b <= 2^256 * p_256 (bignum_montmul_p256) *)
let p256_jsm_mul = new_definition
 `p256_jsm_mul (a:int) (b:int) = (&(inverse_mod p_256 (2 EXP 256)) * a * b) rem &p_256`;;

(* a^2 / 2^256 mod p, a^2 <= 2^256 * p_256 (bignum_montsqr_p256) *)
let p256_jsm_sqr = new_definition
 `p256_jsm_sqr (a:int) = (&(inverse_mod p_256 (2 EXP 256)) * a pow 2) rem &p_256`;;

(* a / 2 mod p, a < p_256 (bignum_half_p256) *)
let p256_jsm_half = new_definition
 `p256_jsm_half (a:int) = (a * &((p_256 + 1) DIV 2)) rem &p_256`;;

(* 3 * a mod p, a < 2^256 (bignum_triple_p256) *)
let p256_jsm_triple = new_definition
 `p256_jsm_triple (a:int) = (&3 * a) rem &p_256`;;

(* (a * b + c * d) / 2^256 mod p, inputs < 2^256 (the local routine dot) *)
let p256_jsm_dot = new_definition
 `p256_jsm_dot (a:int) (b:int) (c:int) (d:int) = (&(inverse_mod p_256 (2 EXP 256)) * (a * b + c * d)) rem &p_256`;;

(* (a * b + c^2) / 2^256 mod p, inputs < 2^256 (the local routine dotsq) *)
let p256_jsm_dotsq = new_definition
 `p256_jsm_dotsq (a:int) (b:int) (c:int) = (&(inverse_mod p_256 (2 EXP 256)) * (a * b + c pow 2)) rem &p_256`;;

(* (a^2 + 2 * b * c) / 2^256 mod p, inputs < 2^256 (the local routine sqr2dot) *)
let p256_jsm_sqr2dot = new_definition
 `p256_jsm_sqr2dot (a:int) (b:int) (c:int) =
    (&(inverse_mod p_256 (2 EXP 256)) * (a pow 2 + &2 * (b * c))) rem &p_256`;;

(* (a^2 / 2^256 + 2 * b) mod p, inputs < 2^256 (the local routine sqrplus) *)
let p256_jsm_sqrplus = new_definition
 `p256_jsm_sqrplus (a:int) (b:int) = (&(inverse_mod p_256 (2 EXP 256)) * a pow 2 + &2 * b) rem &p_256`;;

(* p - (a^2 / 2^256 mod p), in (0,p], a < 2^256 (the local routine negsqr) *)
let p256_jsm_negsqr = new_definition
 `p256_jsm_negsqr (a:int) = &p_256 - (&(inverse_mod p_256 (2 EXP 256)) * a pow 2) rem &p_256`;;

(* a + b, less p if that reaches 2^256, for a <= p_256 and b < 2^256 (the local
   routine lazyadd): below 2^256 and congruent to a + b *)
let p256_jsm_lazyadd = new_definition
 `p256_jsm_lazyadd (a:int) (b:int) =
    if a + b < &2 pow 256 then a + b else a + b - &p_256`;;

(* ------------------------------------------------------------------------- *)
(* The plain field operations (for the mathematics): each reduced mod p_256, *)
(* and the Montgomery decoding, which maps each operation above to the       *)
(* corresponding one below.                                                  *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_dec = new_definition
 `p256_jsm_dec (x:int) = (&(inverse_mod p_256 (2 EXP 256)) * x) rem &p_256`;;

let p256_jsmp_add = new_definition
 `p256_jsmp_add (a:int) (b:int) = (a + b) rem &p_256`;;

let p256_jsmp_sub = new_definition
 `p256_jsmp_sub (a:int) (b:int) = (a - b) rem &p_256`;;

let p256_jsmp_neg = new_definition
 `p256_jsmp_neg (a:int) = (&p_256 - a) rem &p_256`;;

let p256_jsmp_mul = new_definition
 `p256_jsmp_mul (a:int) (b:int) = (a * b) rem &p_256`;;

let p256_jsmp_sqr = new_definition
 `p256_jsmp_sqr (a:int) = (a pow 2) rem &p_256`;;

let p256_jsmp_half = new_definition
 `p256_jsmp_half (a:int) = (a * &((p_256 + 1) DIV 2)) rem &p_256`;;

let p256_jsmp_triple = new_definition
 `p256_jsmp_triple (a:int) = (&3 * a) rem &p_256`;;

let p256_jsmp_dot = new_definition
 `p256_jsmp_dot (a:int) (b:int) (c:int) (d:int) = (a * b + c * d) rem &p_256`;;

let p256_jsmp_dotsq = new_definition
 `p256_jsmp_dotsq (a:int) (b:int) (c:int) = (a * b + c pow 2) rem &p_256`;;

let p256_jsmp_sqr2dot = new_definition
 `p256_jsmp_sqr2dot (a:int) (b:int) (c:int) = (a pow 2 + &2 * (b * c)) rem &p_256`;;

let p256_jsmp_sqrplus = new_definition
 `p256_jsmp_sqrplus (a:int) (b:int) = (a pow 2 + &2 * b) rem &p_256`;;

let p256_jsmp_negsqr = new_definition
 `p256_jsmp_negsqr (a:int) = (&p_256 - a pow 2) rem &p_256`;;

let p256_jsmp_lazyadd = new_definition
 `p256_jsmp_lazyadd (a:int) (b:int) = (a + b) rem &p_256`;;

(* ------------------------------------------------------------------------- *)
(* The let-chains of the local routines in the Montgomery domain.            *)
(* ------------------------------------------------------------------------- *)

(* The conjugate pair (the local routine conj): from u, v (2y of C and Q at
   the old scale), l, xc, xq, nq (x of C, Q and 2y of Q at the new scale),
   the points C + Q and C - Q at the new scale as (x, 2y) *)

let p256_jsm_conj = new_definition
 `p256_jsm_conj (cu:int) (cv:int) (ck:int) (cxc:int) (cxq:int) (cnq:int) =
    let ct = p256_jsm_add cxc cxq in
    let cs0 = p256_jsm_sub cu cv in
    let cs1 = p256_jsm_mul cs0 ck in
    let cq1 = p256_jsm_sqr cs1 in
    let cx1 = p256_jsm_sub cq1 ct in
    let cd1 = p256_jsm_sub cxq cx1 in
    let ce1 = p256_jsm_add cs1 cs1 in
    let cm1 = p256_jsm_mul ce1 cd1 in
    let cn1 = p256_jsm_sub cm1 cnq in
    let cw0 = p256_jsm_add cu cv in
    let cs2 = p256_jsm_mul cw0 ck in
    let cq2 = p256_jsm_sqr cs2 in
    let cx2 = p256_jsm_sub cq2 ct in
    let cd2 = p256_jsm_sub cxq cx2 in
    let ce2 = p256_jsm_add cs2 cs2 in
    let cm2 = p256_jsm_mul ce2 cd2 in
    let cn2 = p256_jsm_add cm2 cnq in
    (cx1,cn1,cx2,cn2)`;;

let p256_jsm_conjxp = new_definition
 `p256_jsm_conjxp (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST) (p256_jsm_conj u v l xc xq nq)`;;

let p256_jsm_conjnp = new_definition
 `p256_jsm_conjnp (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST o SND) (p256_jsm_conj u v l xc xq nq)`;;

let p256_jsm_conjxm = new_definition
 `p256_jsm_conjxm (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST o SND o SND) (p256_jsm_conj u v l xc xq nq)`;;

let p256_jsm_conjnm = new_definition
 `p256_jsm_conjnm (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (SND o SND o SND) (p256_jsm_conj u v l xc xq nq)`;;

(* The table (the local routine table): from the input (x, y, z), the 32
   entries (x, 2y) of P, 3P, ..., 63P at the common scale F, and F *)

let p256_jsm_table = new_definition
 `p256_jsm_table (x:int) (y:int) (z:int) =
    let tz2 = p256_jsm_sqr z in
    let tz4 = p256_jsm_sqr tz2 in
    let tu = p256_jsm_add y y in
    let txx = p256_jsm_sqr x in
    let tl0 = p256_jsm_sub txx tz4 in
    let tl = p256_jsm_triple tl0 in
    let tg = p256_jsm_sqr tu in
    let tb = p256_jsm_mul tg x in
    let tgg = p256_jsm_sqr tg in
    let tll = p256_jsm_sqr tl in
    let tX0 = p256_jsm_sub tll tb in
    let tX = p256_jsm_sub tX0 tb in
    let th = p256_jsm_sub tX tb in
    let tm = p256_jsm_sub tb tX in
    let tlm = p256_jsm_mul tl tm in
    let ts = p256_jsm_sub tlm tgg in
    let th2 = p256_jsm_sqr th in
    let th3 = p256_jsm_mul th th2 in
    let tF1 = p256_jsm_mul tu th in
    let tx1a = p256_jsm_mul tb th2 in
    let tn1a = p256_jsm_mul tgg th3 in
    let tss = p256_jsm_sqr ts in
    let tA0 = p256_jsm_sub tss tx1a in
    let tA1 = p256_jsm_sub tA0 tx1a in
    let tXa = p256_jsm_sub tA1 th3 in
    let tda = p256_jsm_sub tXa tx1a in
    let tea = p256_jsm_sub tda th3 in
    let ts2 = p256_jsm_add ts ts in
    let tsd = p256_jsm_mul ts2 tda in
    let tNa = p256_jsm_add tsd tn1a in
    let tLa = p256_jsm_dot tda tea ts tNa in
    let tg0 = p256_jsm_sqr tNa in
    let tb0 = p256_jsm_mul tXa tg0 in
    let tq0 = p256_jsm_sqr tLa in
    let tXb0 = p256_jsm_sub tq0 tb0 in
    let tX1 = p256_jsm_sub tXb0 tb0 in
    let tD0 = p256_jsm_sub tX1 tb0 in
    let tN1 = p256_jsm_sqr2dot tg0 tLa tD0 in
    let tL1 = p256_jsm_dotsq tLa tN1 tD0 in
    let tg1 = p256_jsm_sqr tN1 in
    let tb1 = p256_jsm_mul tX1 tg1 in
    let tq1 = p256_jsm_sqr tL1 in
    let tXb1 = p256_jsm_sub tq1 tb1 in
    let tX2 = p256_jsm_sub tXb1 tb1 in
    let tD1 = p256_jsm_sub tX2 tb1 in
    let tgg1 = p256_jsm_sqr tg1 in
    let tLL1 = p256_jsm_add tL1 tL1 in
    let tLD1 = p256_jsm_mul tLL1 tD1 in
    let tN2 = p256_jsm_add tLD1 tgg1 in
    let tL2 = p256_jsm_dotsq tL1 tN2 tD1 in
    let tg2 = p256_jsm_sqr tN2 in
    let tb2 = p256_jsm_mul tX2 tg2 in
    let tq2 = p256_jsm_sqr tL2 in
    let tXb2 = p256_jsm_sub tq2 tb2 in
    let tX3 = p256_jsm_sub tXb2 tb2 in
    let tD2 = p256_jsm_sub tX3 tb2 in
    let tN3 = p256_jsm_sqr2dot tg2 tL2 tD2 in
    let tL3 = p256_jsm_dotsq tL2 tN3 tD2 in
    let tg3 = p256_jsm_sqr tN3 in
    let tb3 = p256_jsm_mul tX3 tg3 in
    let tq3 = p256_jsm_sqr tL3 in
    let tXb3 = p256_jsm_sub tq3 tb3 in
    let tX4 = p256_jsm_sub tXb3 tb3 in
    let tD3 = p256_jsm_sub tX4 tb3 in
    let tgg3 = p256_jsm_sqr tg3 in
    let tLL3 = p256_jsm_add tL3 tL3 in
    let tLD3 = p256_jsm_mul tLL3 tD3 in
    let tN4 = p256_jsm_add tLD3 tgg3 in
    let tq = p256_jsm_mul tNa tN1 in
    let tqq = p256_jsm_sqr tq in
    let tqqq = p256_jsm_mul tq tqq in
    let te1 = p256_jsm_mul tx1a tqq in
    let tu1 = p256_jsm_mul tn1a tqqq in
    let te3 = p256_jsm_mul tXa tqq in
    let tu3a = p256_jsm_mul tNa tqqq in
    let tu3 = p256_jsm_neg tu3a in
    let tH1 = p256_jsm_sub tb1 te1 in
    let tH2 = p256_jsm_sub tX2 te1 in
    let tH3 = p256_jsm_sub tX2 te3 in
    let tmm = p256_jsm_mul tN2 tN3 in
    let taa = p256_jsm_mul tH1 tH3 in
    let tvv = p256_jsm_mul tH2 tmm in
    let tf0 = p256_jsm_mul taa tvv in
    let tf = p256_jsm_add tf0 tf0 in
    let tr0 = p256_jsm_mul tH2 taa in
    let tr = p256_jsm_add tr0 tr0 in
    let tff = p256_jsm_sqr tf in
    let tfff = p256_jsm_mul tf tff in
    let trr = p256_jsm_sqr tr in
    let trrr = p256_jsm_mul tr trr in
    let tF2 = p256_jsm_mul tF1 tq in
    let tF3 = p256_jsm_mul tF2 tf in
    let tx1b = p256_jsm_mul te1 tff in
    let tn1b = p256_jsm_mul tu1 tfff in
    let tx3b = p256_jsm_mul te3 tff in
    let tn3b = p256_jsm_mul tu3 tfff in
    let tc6 = p256_jsm_mul tb1 tff in
    let tc12 = p256_jsm_mul tX2 tff in
    let tl1 = p256_jsm_mul tH3 tvv in
    let tl2 = p256_jsm_mul tmm taa in
    let tl3 = p256_jsm_mul tH1 tvv in
    let tu12 = p256_jsm_neg tN2 in
    let tx7b = p256_jsm_conjxp tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tn7b = p256_jsm_conjnp tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tx5b = p256_jsm_conjxm tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tn5b = p256_jsm_conjnm tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tx13b = p256_jsm_conjxp tu12 tu1 tl2 tc12 tx1b tn1b in
    let tn13b = p256_jsm_conjnp tu12 tu1 tl2 tc12 tx1b tn1b in
    let tx11b = p256_jsm_conjxm tu12 tu1 tl2 tc12 tx1b tn1b in
    let tn11b = p256_jsm_conjnm tu12 tu1 tl2 tc12 tx1b tn1b in
    let tx15b = p256_jsm_conjxp tu12 tu3 tl3 tc12 tx3b tn3b in
    let tn15b = p256_jsm_conjnp tu12 tu3 tl3 tc12 tx3b tn3b in
    let tx9b = p256_jsm_conjxm tu12 tu3 tl3 tc12 tx3b tn3b in
    let tn9b = p256_jsm_conjnm tu12 tu3 tl3 tc12 tx3b tn3b in
    let te24 = p256_jsm_mul tb3 trr in
    let tu24 = p256_jsm_mul tgg3 trrr in
    let te48 = p256_jsm_mul tX4 trr in
    let tu48a = p256_jsm_mul tN4 trrr in
    let tu48 = p256_jsm_neg tu48a in
    let td0 = p256_jsm_sub te24 tx1b in
    let td1 = p256_jsm_sub te24 tx3b in
    let ta1 = p256_jsm_mul td0 td1 in
    let td2 = p256_jsm_sub te24 tx5b in
    let ta2 = p256_jsm_mul ta1 td2 in
    let td3 = p256_jsm_sub te24 tx7b in
    let ta3 = p256_jsm_mul ta2 td3 in
    let td4 = p256_jsm_sub te48 tx1b in
    let ta4 = p256_jsm_mul ta3 td4 in
    let td5 = p256_jsm_sub te48 tx3b in
    let ta5 = p256_jsm_mul ta4 td5 in
    let td6 = p256_jsm_sub te48 tx5b in
    let ta6 = p256_jsm_mul ta5 td6 in
    let td7 = p256_jsm_sub te48 tx7b in
    let ta7 = p256_jsm_mul ta6 td7 in
    let td8 = p256_jsm_sub te48 tx9b in
    let ta8 = p256_jsm_mul ta7 td8 in
    let td9 = p256_jsm_sub te48 tx11b in
    let ta9 = p256_jsm_mul ta8 td9 in
    let td10 = p256_jsm_sub te48 tx13b in
    let ta10 = p256_jsm_mul ta9 td10 in
    let td11 = p256_jsm_sub te48 tx15b in
    let ta11 = p256_jsm_mul ta10 td11 in
    let tg3f = p256_jsm_add ta11 ta11 in
    let tg3ff = p256_jsm_sqr tg3f in
    let tg3fff = p256_jsm_mul tg3f tg3ff in
    let tF4 = p256_jsm_mul tF3 tg3f in
    let tF = p256_jsm_mul tF4 z in
    let tc24 = p256_jsm_mul te24 tg3ff in
    let tc48 = p256_jsm_mul te48 tg3ff in
    let tx1 = p256_jsm_mul tx1b tg3ff in
    let tn1 = p256_jsm_mul tn1b tg3fff in
    let tx3 = p256_jsm_mul tx3b tg3ff in
    let tn3 = p256_jsm_mul tn3b tg3fff in
    let tx5 = p256_jsm_mul tx5b tg3ff in
    let tn5 = p256_jsm_mul tn5b tg3fff in
    let tx7 = p256_jsm_mul tx7b tg3ff in
    let tn7 = p256_jsm_mul tn7b tg3fff in
    let tx9 = p256_jsm_mul tx9b tg3ff in
    let tn9 = p256_jsm_mul tn9b tg3fff in
    let tx11 = p256_jsm_mul tx11b tg3ff in
    let tn11 = p256_jsm_mul tn11b tg3fff in
    let tx13 = p256_jsm_mul tx13b tg3ff in
    let tn13 = p256_jsm_mul tn13b tg3fff in
    let tx15 = p256_jsm_mul tx15b tg3ff in
    let tn15 = p256_jsm_mul tn15b tg3fff in
    let tx63 = p256_jsm_conjxp tu48 tn15b ta10 tc48 tx15 tn15 in
    let tn63 = p256_jsm_conjnp tu48 tn15b ta10 tc48 tx15 tn15 in
    let tx33 = p256_jsm_conjxm tu48 tn15b ta10 tc48 tx15 tn15 in
    let tn33 = p256_jsm_conjnm tu48 tn15b ta10 tc48 tx15 tn15 in
    let tk10 = p256_jsm_mul ta9 td11 in
    let tbs10 = p256_jsm_mul td11 td10 in
    let tx61 = p256_jsm_conjxp tu48 tn13b tk10 tc48 tx13 tn13 in
    let tn61 = p256_jsm_conjnp tu48 tn13b tk10 tc48 tx13 tn13 in
    let tx35 = p256_jsm_conjxm tu48 tn13b tk10 tc48 tx13 tn13 in
    let tn35 = p256_jsm_conjnm tu48 tn13b tk10 tc48 tx13 tn13 in
    let tk9 = p256_jsm_mul ta8 tbs10 in
    let tbs9 = p256_jsm_mul tbs10 td9 in
    let tx59 = p256_jsm_conjxp tu48 tn11b tk9 tc48 tx11 tn11 in
    let tn59 = p256_jsm_conjnp tu48 tn11b tk9 tc48 tx11 tn11 in
    let tx37 = p256_jsm_conjxm tu48 tn11b tk9 tc48 tx11 tn11 in
    let tn37 = p256_jsm_conjnm tu48 tn11b tk9 tc48 tx11 tn11 in
    let tk8 = p256_jsm_mul ta7 tbs9 in
    let tbs8 = p256_jsm_mul tbs9 td8 in
    let tx57 = p256_jsm_conjxp tu48 tn9b tk8 tc48 tx9 tn9 in
    let tn57 = p256_jsm_conjnp tu48 tn9b tk8 tc48 tx9 tn9 in
    let tx39 = p256_jsm_conjxm tu48 tn9b tk8 tc48 tx9 tn9 in
    let tn39 = p256_jsm_conjnm tu48 tn9b tk8 tc48 tx9 tn9 in
    let tk7 = p256_jsm_mul ta6 tbs8 in
    let tbs7 = p256_jsm_mul tbs8 td7 in
    let tx55 = p256_jsm_conjxp tu48 tn7b tk7 tc48 tx7 tn7 in
    let tn55 = p256_jsm_conjnp tu48 tn7b tk7 tc48 tx7 tn7 in
    let tx41 = p256_jsm_conjxm tu48 tn7b tk7 tc48 tx7 tn7 in
    let tn41 = p256_jsm_conjnm tu48 tn7b tk7 tc48 tx7 tn7 in
    let tk6 = p256_jsm_mul ta5 tbs7 in
    let tbs6 = p256_jsm_mul tbs7 td6 in
    let tx53 = p256_jsm_conjxp tu48 tn5b tk6 tc48 tx5 tn5 in
    let tn53 = p256_jsm_conjnp tu48 tn5b tk6 tc48 tx5 tn5 in
    let tx43 = p256_jsm_conjxm tu48 tn5b tk6 tc48 tx5 tn5 in
    let tn43 = p256_jsm_conjnm tu48 tn5b tk6 tc48 tx5 tn5 in
    let tk5 = p256_jsm_mul ta4 tbs6 in
    let tbs5 = p256_jsm_mul tbs6 td5 in
    let tx51 = p256_jsm_conjxp tu48 tn3b tk5 tc48 tx3 tn3 in
    let tn51 = p256_jsm_conjnp tu48 tn3b tk5 tc48 tx3 tn3 in
    let tx45 = p256_jsm_conjxm tu48 tn3b tk5 tc48 tx3 tn3 in
    let tn45 = p256_jsm_conjnm tu48 tn3b tk5 tc48 tx3 tn3 in
    let tk4 = p256_jsm_mul ta3 tbs5 in
    let tbs4 = p256_jsm_mul tbs5 td4 in
    let tx49 = p256_jsm_conjxp tu48 tn1b tk4 tc48 tx1 tn1 in
    let tn49 = p256_jsm_conjnp tu48 tn1b tk4 tc48 tx1 tn1 in
    let tx47 = p256_jsm_conjxm tu48 tn1b tk4 tc48 tx1 tn1 in
    let tn47 = p256_jsm_conjnm tu48 tn1b tk4 tc48 tx1 tn1 in
    let tk3 = p256_jsm_mul ta2 tbs4 in
    let tbs3 = p256_jsm_mul tbs4 td3 in
    let tx31 = p256_jsm_conjxp tu24 tn7b tk3 tc24 tx7 tn7 in
    let tn31 = p256_jsm_conjnp tu24 tn7b tk3 tc24 tx7 tn7 in
    let tx17 = p256_jsm_conjxm tu24 tn7b tk3 tc24 tx7 tn7 in
    let tn17 = p256_jsm_conjnm tu24 tn7b tk3 tc24 tx7 tn7 in
    let tk2 = p256_jsm_mul ta1 tbs3 in
    let tbs2 = p256_jsm_mul tbs3 td2 in
    let tx29 = p256_jsm_conjxp tu24 tn5b tk2 tc24 tx5 tn5 in
    let tn29 = p256_jsm_conjnp tu24 tn5b tk2 tc24 tx5 tn5 in
    let tx19 = p256_jsm_conjxm tu24 tn5b tk2 tc24 tx5 tn5 in
    let tn19 = p256_jsm_conjnm tu24 tn5b tk2 tc24 tx5 tn5 in
    let tk1 = p256_jsm_mul td0 tbs2 in
    let tbs1 = p256_jsm_mul tbs2 td1 in
    let tx27 = p256_jsm_conjxp tu24 tn3b tk1 tc24 tx3 tn3 in
    let tn27 = p256_jsm_conjnp tu24 tn3b tk1 tc24 tx3 tn3 in
    let tx21 = p256_jsm_conjxm tu24 tn3b tk1 tc24 tx3 tn3 in
    let tn21 = p256_jsm_conjnm tu24 tn3b tk1 tc24 tx3 tn3 in
    let tx25 = p256_jsm_conjxp tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tn25 = p256_jsm_conjnp tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tx23 = p256_jsm_conjxm tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tn23 = p256_jsm_conjnm tu24 tn1b tbs1 tc24 tx1 tn1 in
    (tx1,tn1,tx3,tn3,tx5,tn5,tx7,tn7,tx9,tn9,tx11,tn11,tx13,tn13,tx15,tn15,tx17,tn17,tx19,tn19,tx21,tn21,tx23,tn23,tx25,tn25,tx27,tn27,tx29,tn29,tx31,tn31,tx33,tn33,tx35,tn35,tx37,tn37,tx39,tn39,tx41,tn41,tx43,tn43,tx45,tn45,tx47,tn47,tx49,tn49,tx51,tn51,tx53,tn53,tx55,tn55,tx57,tn57,tx59,tn59,tx61,tn61,tx63,tn63,tF)`;;

(* The start (the local routine start): from the entry (xe, ne) and the scale,
   L and G of the state (xe, ne, 1, L, G) *)

let p256_jsm_start = new_definition
 `p256_jsm_start (xe:int) (ne:int) (fs:int) =
    let ssf = p256_jsm_sqr fs in
    let ssa = p256_jsm_sub xe ssf in
    let ssb = p256_jsm_add xe ssf in
    let sst = p256_jsm_mul ssa ssb in
    let ssL = p256_jsm_triple sst in
    let ssG = p256_jsm_negsqr ne in
    (ssL,ssG)`;;

(* A doubling with the tangent (the local routine dbltan): the state
   (X, N, Z, L, G) to the state of -2 times its point *)

let p256_jsm_dbltan = new_definition
 `p256_jsm_dbltan (xs:int) (ns:int) (zs:int) (ls:int) (gs:int) =
    let dv = p256_jsm_mul xs gs in
    let dX = p256_jsm_sqrplus ls dv in
    let dD = p256_jsm_lazyadd dX dv in
    let dZ = p256_jsm_mul zs ns in
    let dN = p256_jsm_sqr2dot gs ls dD in
    let dG = p256_jsm_negsqr dN in
    let dL = p256_jsm_dotsq ls dN dD in
    (dX,dN,dZ,dL,dG)`;;

(* A doubling without the tangent (the local routine dbl): (X, N, Z) of
   -2 times the point of the state (X, N, Z, L, G) *)

let p256_jsm_dbl = new_definition
 `p256_jsm_dbl (xs:int) (ns:int) (zs:int) (ls:int) (gs:int) =
    let dv = p256_jsm_mul xs gs in
    let dX = p256_jsm_sqrplus ls dv in
    let dD = p256_jsm_lazyadd dX dv in
    let dZ = p256_jsm_mul zs ns in
    let dN = p256_jsm_sqr2dot gs ls dD in
    (dX,dN,dZ)`;;

(* The mixed addition with the tangent (the local routine madd): (X, N, Z)
   and the entry (xe, ne) to the state of -(R + T) *)

let p256_jsm_madd = new_definition
 `p256_jsm_madd (xs:int) (ns:int) (zs:int) (xe:int) (ne:int) =
    let mzz = p256_jsm_sqr zs in
    let mt1 = p256_jsm_mul xe mzz in
    let mh = p256_jsm_sub mt1 xs in
    let mzzz = p256_jsm_mul zs mzz in
    let mhh = p256_jsm_sqr mh in
    let mt2 = p256_jsm_mul ne mzzz in
    let mr = p256_jsm_sub mt2 ns in
    let mR = p256_jsm_half mr in
    let mV = p256_jsm_mul xs mhh in
    let mJ = p256_jsm_mul mh mhh in
    let mt3 = p256_jsm_sqr mR in
    let mX1 = p256_jsm_sub mt3 mV in
    let mX2 = p256_jsm_sub mX1 mV in
    let mX = p256_jsm_sub mX2 mJ in
    let mw = p256_jsm_sub mX mV in
    let mvv = p256_jsm_sub mw mJ in
    let mZ = p256_jsm_mul zs mh in
    let mN = p256_jsm_dot mr mw ns mJ in
    let mL = p256_jsm_dot mw mvv mR mN in
    let mG = p256_jsm_negsqr mN in
    (mX,mN,mZ,mL,mG)`;;

(* ------------------------------------------------------------------------- *)
(* The same let-chains over the plain operations.                            *)
(* ------------------------------------------------------------------------- *)

(* The conjugate pair (the local routine conj): from u, v (2y of C and Q at
   the old scale), l, xc, xq, nq (x of C, Q and 2y of Q at the new scale),
   the points C + Q and C - Q at the new scale as (x, 2y) *)

let p256_jsmp_conj = new_definition
 `p256_jsmp_conj (cu:int) (cv:int) (ck:int) (cxc:int) (cxq:int) (cnq:int) =
    let ct = p256_jsmp_add cxc cxq in
    let cs0 = p256_jsmp_sub cu cv in
    let cs1 = p256_jsmp_mul cs0 ck in
    let cq1 = p256_jsmp_sqr cs1 in
    let cx1 = p256_jsmp_sub cq1 ct in
    let cd1 = p256_jsmp_sub cxq cx1 in
    let ce1 = p256_jsmp_add cs1 cs1 in
    let cm1 = p256_jsmp_mul ce1 cd1 in
    let cn1 = p256_jsmp_sub cm1 cnq in
    let cw0 = p256_jsmp_add cu cv in
    let cs2 = p256_jsmp_mul cw0 ck in
    let cq2 = p256_jsmp_sqr cs2 in
    let cx2 = p256_jsmp_sub cq2 ct in
    let cd2 = p256_jsmp_sub cxq cx2 in
    let ce2 = p256_jsmp_add cs2 cs2 in
    let cm2 = p256_jsmp_mul ce2 cd2 in
    let cn2 = p256_jsmp_add cm2 cnq in
    (cx1,cn1,cx2,cn2)`;;

let p256_jsmp_conjxp = new_definition
 `p256_jsmp_conjxp (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST) (p256_jsmp_conj u v l xc xq nq)`;;

let p256_jsmp_conjnp = new_definition
 `p256_jsmp_conjnp (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST o SND) (p256_jsmp_conj u v l xc xq nq)`;;

let p256_jsmp_conjxm = new_definition
 `p256_jsmp_conjxm (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (FST o SND o SND) (p256_jsmp_conj u v l xc xq nq)`;;

let p256_jsmp_conjnm = new_definition
 `p256_jsmp_conjnm (u:int) (v:int) (l:int) (xc:int) (xq:int) (nq:int) =
    (SND o SND o SND) (p256_jsmp_conj u v l xc xq nq)`;;

(* The table (the local routine table): from the input (x, y, z), the 32
   entries (x, 2y) of P, 3P, ..., 63P at the common scale F, and F *)

let p256_jsmp_table = new_definition
 `p256_jsmp_table (x:int) (y:int) (z:int) =
    let tz2 = p256_jsmp_sqr z in
    let tz4 = p256_jsmp_sqr tz2 in
    let tu = p256_jsmp_add y y in
    let txx = p256_jsmp_sqr x in
    let tl0 = p256_jsmp_sub txx tz4 in
    let tl = p256_jsmp_triple tl0 in
    let tg = p256_jsmp_sqr tu in
    let tb = p256_jsmp_mul tg x in
    let tgg = p256_jsmp_sqr tg in
    let tll = p256_jsmp_sqr tl in
    let tX0 = p256_jsmp_sub tll tb in
    let tX = p256_jsmp_sub tX0 tb in
    let th = p256_jsmp_sub tX tb in
    let tm = p256_jsmp_sub tb tX in
    let tlm = p256_jsmp_mul tl tm in
    let ts = p256_jsmp_sub tlm tgg in
    let th2 = p256_jsmp_sqr th in
    let th3 = p256_jsmp_mul th th2 in
    let tF1 = p256_jsmp_mul tu th in
    let tx1a = p256_jsmp_mul tb th2 in
    let tn1a = p256_jsmp_mul tgg th3 in
    let tss = p256_jsmp_sqr ts in
    let tA0 = p256_jsmp_sub tss tx1a in
    let tA1 = p256_jsmp_sub tA0 tx1a in
    let tXa = p256_jsmp_sub tA1 th3 in
    let tda = p256_jsmp_sub tXa tx1a in
    let tea = p256_jsmp_sub tda th3 in
    let ts2 = p256_jsmp_add ts ts in
    let tsd = p256_jsmp_mul ts2 tda in
    let tNa = p256_jsmp_add tsd tn1a in
    let tLa = p256_jsmp_dot tda tea ts tNa in
    let tg0 = p256_jsmp_sqr tNa in
    let tb0 = p256_jsmp_mul tXa tg0 in
    let tq0 = p256_jsmp_sqr tLa in
    let tXb0 = p256_jsmp_sub tq0 tb0 in
    let tX1 = p256_jsmp_sub tXb0 tb0 in
    let tD0 = p256_jsmp_sub tX1 tb0 in
    let tN1 = p256_jsmp_sqr2dot tg0 tLa tD0 in
    let tL1 = p256_jsmp_dotsq tLa tN1 tD0 in
    let tg1 = p256_jsmp_sqr tN1 in
    let tb1 = p256_jsmp_mul tX1 tg1 in
    let tq1 = p256_jsmp_sqr tL1 in
    let tXb1 = p256_jsmp_sub tq1 tb1 in
    let tX2 = p256_jsmp_sub tXb1 tb1 in
    let tD1 = p256_jsmp_sub tX2 tb1 in
    let tgg1 = p256_jsmp_sqr tg1 in
    let tLL1 = p256_jsmp_add tL1 tL1 in
    let tLD1 = p256_jsmp_mul tLL1 tD1 in
    let tN2 = p256_jsmp_add tLD1 tgg1 in
    let tL2 = p256_jsmp_dotsq tL1 tN2 tD1 in
    let tg2 = p256_jsmp_sqr tN2 in
    let tb2 = p256_jsmp_mul tX2 tg2 in
    let tq2 = p256_jsmp_sqr tL2 in
    let tXb2 = p256_jsmp_sub tq2 tb2 in
    let tX3 = p256_jsmp_sub tXb2 tb2 in
    let tD2 = p256_jsmp_sub tX3 tb2 in
    let tN3 = p256_jsmp_sqr2dot tg2 tL2 tD2 in
    let tL3 = p256_jsmp_dotsq tL2 tN3 tD2 in
    let tg3 = p256_jsmp_sqr tN3 in
    let tb3 = p256_jsmp_mul tX3 tg3 in
    let tq3 = p256_jsmp_sqr tL3 in
    let tXb3 = p256_jsmp_sub tq3 tb3 in
    let tX4 = p256_jsmp_sub tXb3 tb3 in
    let tD3 = p256_jsmp_sub tX4 tb3 in
    let tgg3 = p256_jsmp_sqr tg3 in
    let tLL3 = p256_jsmp_add tL3 tL3 in
    let tLD3 = p256_jsmp_mul tLL3 tD3 in
    let tN4 = p256_jsmp_add tLD3 tgg3 in
    let tq = p256_jsmp_mul tNa tN1 in
    let tqq = p256_jsmp_sqr tq in
    let tqqq = p256_jsmp_mul tq tqq in
    let te1 = p256_jsmp_mul tx1a tqq in
    let tu1 = p256_jsmp_mul tn1a tqqq in
    let te3 = p256_jsmp_mul tXa tqq in
    let tu3a = p256_jsmp_mul tNa tqqq in
    let tu3 = p256_jsmp_neg tu3a in
    let tH1 = p256_jsmp_sub tb1 te1 in
    let tH2 = p256_jsmp_sub tX2 te1 in
    let tH3 = p256_jsmp_sub tX2 te3 in
    let tmm = p256_jsmp_mul tN2 tN3 in
    let taa = p256_jsmp_mul tH1 tH3 in
    let tvv = p256_jsmp_mul tH2 tmm in
    let tf0 = p256_jsmp_mul taa tvv in
    let tf = p256_jsmp_add tf0 tf0 in
    let tr0 = p256_jsmp_mul tH2 taa in
    let tr = p256_jsmp_add tr0 tr0 in
    let tff = p256_jsmp_sqr tf in
    let tfff = p256_jsmp_mul tf tff in
    let trr = p256_jsmp_sqr tr in
    let trrr = p256_jsmp_mul tr trr in
    let tF2 = p256_jsmp_mul tF1 tq in
    let tF3 = p256_jsmp_mul tF2 tf in
    let tx1b = p256_jsmp_mul te1 tff in
    let tn1b = p256_jsmp_mul tu1 tfff in
    let tx3b = p256_jsmp_mul te3 tff in
    let tn3b = p256_jsmp_mul tu3 tfff in
    let tc6 = p256_jsmp_mul tb1 tff in
    let tc12 = p256_jsmp_mul tX2 tff in
    let tl1 = p256_jsmp_mul tH3 tvv in
    let tl2 = p256_jsmp_mul tmm taa in
    let tl3 = p256_jsmp_mul tH1 tvv in
    let tu12 = p256_jsmp_neg tN2 in
    let tx7b = p256_jsmp_conjxp tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tn7b = p256_jsmp_conjnp tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tx5b = p256_jsmp_conjxm tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tn5b = p256_jsmp_conjnm tgg1 tu1 tl1 tc6 tx1b tn1b in
    let tx13b = p256_jsmp_conjxp tu12 tu1 tl2 tc12 tx1b tn1b in
    let tn13b = p256_jsmp_conjnp tu12 tu1 tl2 tc12 tx1b tn1b in
    let tx11b = p256_jsmp_conjxm tu12 tu1 tl2 tc12 tx1b tn1b in
    let tn11b = p256_jsmp_conjnm tu12 tu1 tl2 tc12 tx1b tn1b in
    let tx15b = p256_jsmp_conjxp tu12 tu3 tl3 tc12 tx3b tn3b in
    let tn15b = p256_jsmp_conjnp tu12 tu3 tl3 tc12 tx3b tn3b in
    let tx9b = p256_jsmp_conjxm tu12 tu3 tl3 tc12 tx3b tn3b in
    let tn9b = p256_jsmp_conjnm tu12 tu3 tl3 tc12 tx3b tn3b in
    let te24 = p256_jsmp_mul tb3 trr in
    let tu24 = p256_jsmp_mul tgg3 trrr in
    let te48 = p256_jsmp_mul tX4 trr in
    let tu48a = p256_jsmp_mul tN4 trrr in
    let tu48 = p256_jsmp_neg tu48a in
    let td0 = p256_jsmp_sub te24 tx1b in
    let td1 = p256_jsmp_sub te24 tx3b in
    let ta1 = p256_jsmp_mul td0 td1 in
    let td2 = p256_jsmp_sub te24 tx5b in
    let ta2 = p256_jsmp_mul ta1 td2 in
    let td3 = p256_jsmp_sub te24 tx7b in
    let ta3 = p256_jsmp_mul ta2 td3 in
    let td4 = p256_jsmp_sub te48 tx1b in
    let ta4 = p256_jsmp_mul ta3 td4 in
    let td5 = p256_jsmp_sub te48 tx3b in
    let ta5 = p256_jsmp_mul ta4 td5 in
    let td6 = p256_jsmp_sub te48 tx5b in
    let ta6 = p256_jsmp_mul ta5 td6 in
    let td7 = p256_jsmp_sub te48 tx7b in
    let ta7 = p256_jsmp_mul ta6 td7 in
    let td8 = p256_jsmp_sub te48 tx9b in
    let ta8 = p256_jsmp_mul ta7 td8 in
    let td9 = p256_jsmp_sub te48 tx11b in
    let ta9 = p256_jsmp_mul ta8 td9 in
    let td10 = p256_jsmp_sub te48 tx13b in
    let ta10 = p256_jsmp_mul ta9 td10 in
    let td11 = p256_jsmp_sub te48 tx15b in
    let ta11 = p256_jsmp_mul ta10 td11 in
    let tg3f = p256_jsmp_add ta11 ta11 in
    let tg3ff = p256_jsmp_sqr tg3f in
    let tg3fff = p256_jsmp_mul tg3f tg3ff in
    let tF4 = p256_jsmp_mul tF3 tg3f in
    let tF = p256_jsmp_mul tF4 z in
    let tc24 = p256_jsmp_mul te24 tg3ff in
    let tc48 = p256_jsmp_mul te48 tg3ff in
    let tx1 = p256_jsmp_mul tx1b tg3ff in
    let tn1 = p256_jsmp_mul tn1b tg3fff in
    let tx3 = p256_jsmp_mul tx3b tg3ff in
    let tn3 = p256_jsmp_mul tn3b tg3fff in
    let tx5 = p256_jsmp_mul tx5b tg3ff in
    let tn5 = p256_jsmp_mul tn5b tg3fff in
    let tx7 = p256_jsmp_mul tx7b tg3ff in
    let tn7 = p256_jsmp_mul tn7b tg3fff in
    let tx9 = p256_jsmp_mul tx9b tg3ff in
    let tn9 = p256_jsmp_mul tn9b tg3fff in
    let tx11 = p256_jsmp_mul tx11b tg3ff in
    let tn11 = p256_jsmp_mul tn11b tg3fff in
    let tx13 = p256_jsmp_mul tx13b tg3ff in
    let tn13 = p256_jsmp_mul tn13b tg3fff in
    let tx15 = p256_jsmp_mul tx15b tg3ff in
    let tn15 = p256_jsmp_mul tn15b tg3fff in
    let tx63 = p256_jsmp_conjxp tu48 tn15b ta10 tc48 tx15 tn15 in
    let tn63 = p256_jsmp_conjnp tu48 tn15b ta10 tc48 tx15 tn15 in
    let tx33 = p256_jsmp_conjxm tu48 tn15b ta10 tc48 tx15 tn15 in
    let tn33 = p256_jsmp_conjnm tu48 tn15b ta10 tc48 tx15 tn15 in
    let tk10 = p256_jsmp_mul ta9 td11 in
    let tbs10 = p256_jsmp_mul td11 td10 in
    let tx61 = p256_jsmp_conjxp tu48 tn13b tk10 tc48 tx13 tn13 in
    let tn61 = p256_jsmp_conjnp tu48 tn13b tk10 tc48 tx13 tn13 in
    let tx35 = p256_jsmp_conjxm tu48 tn13b tk10 tc48 tx13 tn13 in
    let tn35 = p256_jsmp_conjnm tu48 tn13b tk10 tc48 tx13 tn13 in
    let tk9 = p256_jsmp_mul ta8 tbs10 in
    let tbs9 = p256_jsmp_mul tbs10 td9 in
    let tx59 = p256_jsmp_conjxp tu48 tn11b tk9 tc48 tx11 tn11 in
    let tn59 = p256_jsmp_conjnp tu48 tn11b tk9 tc48 tx11 tn11 in
    let tx37 = p256_jsmp_conjxm tu48 tn11b tk9 tc48 tx11 tn11 in
    let tn37 = p256_jsmp_conjnm tu48 tn11b tk9 tc48 tx11 tn11 in
    let tk8 = p256_jsmp_mul ta7 tbs9 in
    let tbs8 = p256_jsmp_mul tbs9 td8 in
    let tx57 = p256_jsmp_conjxp tu48 tn9b tk8 tc48 tx9 tn9 in
    let tn57 = p256_jsmp_conjnp tu48 tn9b tk8 tc48 tx9 tn9 in
    let tx39 = p256_jsmp_conjxm tu48 tn9b tk8 tc48 tx9 tn9 in
    let tn39 = p256_jsmp_conjnm tu48 tn9b tk8 tc48 tx9 tn9 in
    let tk7 = p256_jsmp_mul ta6 tbs8 in
    let tbs7 = p256_jsmp_mul tbs8 td7 in
    let tx55 = p256_jsmp_conjxp tu48 tn7b tk7 tc48 tx7 tn7 in
    let tn55 = p256_jsmp_conjnp tu48 tn7b tk7 tc48 tx7 tn7 in
    let tx41 = p256_jsmp_conjxm tu48 tn7b tk7 tc48 tx7 tn7 in
    let tn41 = p256_jsmp_conjnm tu48 tn7b tk7 tc48 tx7 tn7 in
    let tk6 = p256_jsmp_mul ta5 tbs7 in
    let tbs6 = p256_jsmp_mul tbs7 td6 in
    let tx53 = p256_jsmp_conjxp tu48 tn5b tk6 tc48 tx5 tn5 in
    let tn53 = p256_jsmp_conjnp tu48 tn5b tk6 tc48 tx5 tn5 in
    let tx43 = p256_jsmp_conjxm tu48 tn5b tk6 tc48 tx5 tn5 in
    let tn43 = p256_jsmp_conjnm tu48 tn5b tk6 tc48 tx5 tn5 in
    let tk5 = p256_jsmp_mul ta4 tbs6 in
    let tbs5 = p256_jsmp_mul tbs6 td5 in
    let tx51 = p256_jsmp_conjxp tu48 tn3b tk5 tc48 tx3 tn3 in
    let tn51 = p256_jsmp_conjnp tu48 tn3b tk5 tc48 tx3 tn3 in
    let tx45 = p256_jsmp_conjxm tu48 tn3b tk5 tc48 tx3 tn3 in
    let tn45 = p256_jsmp_conjnm tu48 tn3b tk5 tc48 tx3 tn3 in
    let tk4 = p256_jsmp_mul ta3 tbs5 in
    let tbs4 = p256_jsmp_mul tbs5 td4 in
    let tx49 = p256_jsmp_conjxp tu48 tn1b tk4 tc48 tx1 tn1 in
    let tn49 = p256_jsmp_conjnp tu48 tn1b tk4 tc48 tx1 tn1 in
    let tx47 = p256_jsmp_conjxm tu48 tn1b tk4 tc48 tx1 tn1 in
    let tn47 = p256_jsmp_conjnm tu48 tn1b tk4 tc48 tx1 tn1 in
    let tk3 = p256_jsmp_mul ta2 tbs4 in
    let tbs3 = p256_jsmp_mul tbs4 td3 in
    let tx31 = p256_jsmp_conjxp tu24 tn7b tk3 tc24 tx7 tn7 in
    let tn31 = p256_jsmp_conjnp tu24 tn7b tk3 tc24 tx7 tn7 in
    let tx17 = p256_jsmp_conjxm tu24 tn7b tk3 tc24 tx7 tn7 in
    let tn17 = p256_jsmp_conjnm tu24 tn7b tk3 tc24 tx7 tn7 in
    let tk2 = p256_jsmp_mul ta1 tbs3 in
    let tbs2 = p256_jsmp_mul tbs3 td2 in
    let tx29 = p256_jsmp_conjxp tu24 tn5b tk2 tc24 tx5 tn5 in
    let tn29 = p256_jsmp_conjnp tu24 tn5b tk2 tc24 tx5 tn5 in
    let tx19 = p256_jsmp_conjxm tu24 tn5b tk2 tc24 tx5 tn5 in
    let tn19 = p256_jsmp_conjnm tu24 tn5b tk2 tc24 tx5 tn5 in
    let tk1 = p256_jsmp_mul td0 tbs2 in
    let tbs1 = p256_jsmp_mul tbs2 td1 in
    let tx27 = p256_jsmp_conjxp tu24 tn3b tk1 tc24 tx3 tn3 in
    let tn27 = p256_jsmp_conjnp tu24 tn3b tk1 tc24 tx3 tn3 in
    let tx21 = p256_jsmp_conjxm tu24 tn3b tk1 tc24 tx3 tn3 in
    let tn21 = p256_jsmp_conjnm tu24 tn3b tk1 tc24 tx3 tn3 in
    let tx25 = p256_jsmp_conjxp tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tn25 = p256_jsmp_conjnp tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tx23 = p256_jsmp_conjxm tu24 tn1b tbs1 tc24 tx1 tn1 in
    let tn23 = p256_jsmp_conjnm tu24 tn1b tbs1 tc24 tx1 tn1 in
    (tx1,tn1,tx3,tn3,tx5,tn5,tx7,tn7,tx9,tn9,tx11,tn11,tx13,tn13,tx15,tn15,tx17,tn17,tx19,tn19,tx21,tn21,tx23,tn23,tx25,tn25,tx27,tn27,tx29,tn29,tx31,tn31,tx33,tn33,tx35,tn35,tx37,tn37,tx39,tn39,tx41,tn41,tx43,tn43,tx45,tn45,tx47,tn47,tx49,tn49,tx51,tn51,tx53,tn53,tx55,tn55,tx57,tn57,tx59,tn59,tx61,tn61,tx63,tn63,tF)`;;

(* The start (the local routine start): from the entry (xe, ne) and the scale,
   L and G of the state (xe, ne, 1, L, G) *)

let p256_jsmp_start = new_definition
 `p256_jsmp_start (xe:int) (ne:int) (fs:int) =
    let ssf = p256_jsmp_sqr fs in
    let ssa = p256_jsmp_sub xe ssf in
    let ssb = p256_jsmp_add xe ssf in
    let sst = p256_jsmp_mul ssa ssb in
    let ssL = p256_jsmp_triple sst in
    let ssG = p256_jsmp_negsqr ne in
    (ssL,ssG)`;;

(* A doubling with the tangent (the local routine dbltan): the state
   (X, N, Z, L, G) to the state of -2 times its point *)

let p256_jsmp_dbltan = new_definition
 `p256_jsmp_dbltan (xs:int) (ns:int) (zs:int) (ls:int) (gs:int) =
    let dv = p256_jsmp_mul xs gs in
    let dX = p256_jsmp_sqrplus ls dv in
    let dD = p256_jsmp_lazyadd dX dv in
    let dZ = p256_jsmp_mul zs ns in
    let dN = p256_jsmp_sqr2dot gs ls dD in
    let dG = p256_jsmp_negsqr dN in
    let dL = p256_jsmp_dotsq ls dN dD in
    (dX,dN,dZ,dL,dG)`;;

(* A doubling without the tangent (the local routine dbl): (X, N, Z) of
   -2 times the point of the state (X, N, Z, L, G) *)

let p256_jsmp_dbl = new_definition
 `p256_jsmp_dbl (xs:int) (ns:int) (zs:int) (ls:int) (gs:int) =
    let dv = p256_jsmp_mul xs gs in
    let dX = p256_jsmp_sqrplus ls dv in
    let dD = p256_jsmp_lazyadd dX dv in
    let dZ = p256_jsmp_mul zs ns in
    let dN = p256_jsmp_sqr2dot gs ls dD in
    (dX,dN,dZ)`;;

(* The mixed addition with the tangent (the local routine madd): (X, N, Z)
   and the entry (xe, ne) to the state of -(R + T) *)

let p256_jsmp_madd = new_definition
 `p256_jsmp_madd (xs:int) (ns:int) (zs:int) (xe:int) (ne:int) =
    let mzz = p256_jsmp_sqr zs in
    let mt1 = p256_jsmp_mul xe mzz in
    let mh = p256_jsmp_sub mt1 xs in
    let mzzz = p256_jsmp_mul zs mzz in
    let mhh = p256_jsmp_sqr mh in
    let mt2 = p256_jsmp_mul ne mzzz in
    let mr = p256_jsmp_sub mt2 ns in
    let mR = p256_jsmp_half mr in
    let mV = p256_jsmp_mul xs mhh in
    let mJ = p256_jsmp_mul mh mhh in
    let mt3 = p256_jsmp_sqr mR in
    let mX1 = p256_jsmp_sub mt3 mV in
    let mX2 = p256_jsmp_sub mX1 mV in
    let mX = p256_jsmp_sub mX2 mJ in
    let mw = p256_jsmp_sub mX mV in
    let mvv = p256_jsmp_sub mw mJ in
    let mZ = p256_jsmp_mul zs mh in
    let mN = p256_jsmp_dot mr mw ns mJ in
    let mL = p256_jsmp_dot mw mvv mR mN in
    let mG = p256_jsmp_negsqr mN in
    (mX,mN,mZ,mL,mG)`;;


(* ========================================================================= *)
(* The mathematics of p256_montjscalarmul (machine-independent), after V4B. *)
(*                                                                           *)
(* Points of P-256 are integer pairs SOME(x,y) of p256_group. A point Q is   *)
(* represented "at scale c" by (X,N) when X == x c^2 and N == 2 y c^3        *)
(* (mod p_256), c invertible: (X, N/2) is the image of Q on the curve        *)
(* isomorphic to P-256 by (x,y) -> (c^2 x,c^3 y). The chain state            *)
(* (X,N,Z,L,G) of the code represents Q at the scale F Z, with the tangent   *)
(* numerator L == 3 X^2 - 3 (F Z)^4 and G == -N^2; the table entries are the *)
(* odd multiples of the input point at one common scale F.                   *)
(* The algebra uses the tangent and chord formulas only (after ARM's         *)
(* arm/proofs/utils/p384_kp_math.ml, whose lemmas several of these copy).    *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic mod p_256: cancellation and nonzero products.                  *)
(* ------------------------------------------------------------------------- *)

let JSM_COPRIME = prove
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

let JSM_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_256))
           ==> ((a * c == b * c) (mod &p_256) <=> (a == b) (mod &p_256))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_COPRIME) THEN
  CONV_TAC INTEGER_RULE);;

let JSM_ZERO_MUL = prove
 (`!a b. (a * b == &0) (mod &p_256) <=>
         (a == &0) (mod &p_256) \/ (b == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_CASES_TAC `(a == &0) (mod &p_256)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_COPRIME) THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

let JSM_ZERO_POW = prove
 (`!a n. (a pow n == &0) (mod &p_256) <=> (a == &0) (mod &p_256) /\ ~(n = 0)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[INT_POW; JSM_ZERO_MUL; NOT_SUC] THENL
   [REWRITE_TAC[GSYM INT_REM_EQ; p_256] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_CASES_TAC `(a == &0) (mod &p_256)` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[INT_POW] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; p_256] THEN CONV_TAC INT_REDUCE_CONV]);;

let JSM_NUM_NZ_CONV tm =
  let th = (REWRITE_CONV[GSYM INT_REM_EQ; p_256] THENC INT_REDUCE_CONV) tm in
  if rand(concl th) = `F` then th else failwith "JSM_NUM_NZ_CONV";;

let jsm_numcong_pat = `(&n:int == &0) (mod &p_256)`;;

let JSM_NUMCONG_CONV tm =
  let i = term_match [] jsm_numcong_pat tm in
  let n = instantiate i `n:num` in
  if is_numeral n then JSM_NUM_NZ_CONV tm else failwith "JSM_NUMCONG_CONV";;

(* Proves ~(product == 0) from the factors' facts in the assumptions. *)

let JSM_NZ_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[JSM_ZERO_MUL; JSM_ZERO_POW; DE_MORGAN_THM]) THEN
  REWRITE_TAC[JSM_ZERO_MUL; JSM_ZERO_POW; DE_MORGAN_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV JSM_NUMCONG_CONV) THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[];;

let jsm_cong_pat = `(a:int == b) (mod &p_256)`;;

(* Goal (a == b) (mod p) to ~(c == 0) and (a * c == b * c) (mod p). *)

let JSM_CANCEL_TAC c (asl,w as gl) =
  let i = term_match [] jsm_cong_pat w in
  let a = instantiate i `a:int` and b = instantiate i `b:int` in
  let th = SPECL [a; b; c] JSM_CANCEL in
  (MATCH_MP_TAC(MATCH_MP (TAUT `(p ==> (q <=> r)) ==> p /\ q ==> r`) th) THEN
   CONJ_TAC) gl;;

(* INTEGER_RULE with, for each term v of vs, the most recent congruence      *)
(* assumption mod p_256 with left-hand side v (all congruence assumptions if *)
(* vs = []). INTEGER_RULE fails on chains of substitutions with nonlinear   *)
(* cofactors: keep the steps small.                                          *)

let JSM_ICONG_TAC vs =
  W(fun (asl,w) ->
    let iscong th = can (term_match [] jsm_cong_pat) (concl th) in
    let lhsof th = lhand(rator(concl th)) in
    let cs =
      if vs = [] then filter iscong (map snd asl)
      else map (fun v -> snd(find (fun (_,th) -> iscong th && lhsof th = v) asl))
               vs in
    (if cs = [] then ALL_TAC else MP_TAC(end_itlist CONJ cs)) THEN
    CONV_TAC INTEGER_RULE);;

let JSM_INT_TAC = JSM_ICONG_TAC [];;

(* Substitute all assumptions v = e (v a variable) everywhere. *)

let JSM_SUBST_VARS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))));;

let JSM_NZ_CONG = prove
 (`!a b. (a == b) (mod &p_256) /\ ~((b == &0) (mod &p_256))
         ==> ~((a == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ c ==> b) ==> a /\ ~b ==> ~c`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Group facts: affine points, the tangent and the chord, negation, equal x. *)
(* ------------------------------------------------------------------------- *)

let JSM_P256_SOME = prove
 (`!Q. Q IN group_carrier p256_group /\ ~(Q = group_id p256_group)
       ==> ?xa ya. Q = SOME(xa,ya)`,
  REWRITE_TAC[P256_GROUP; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  MESON_TAC[]);;

let JSM_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_256 /\ &0 <= b /\ b < &p_256
         ==> ((a == b) (mod &p_256) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_256:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let JSM_P256_Y_NZ = prove
 (`!xa ya. SOME(xa,ya) IN group_carrier p256_group
           ==> ~((ya == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_HMB_P256_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[P256_HMB_P256_CURVE]) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ya:int`; `&0:int`] JSM_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_LE_REFL] THEN
    REWRITE_TAC[INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let JSM_P256_INV = prove
 (`!x y. group_inv p256_group (SOME(x,y)) = SOME(x,(--y) rem &p_256)`,
  REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES]);;

let JSM_P256_SAME_X = prove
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
    ASM_SIMP_TAC[JSM_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_256) (mod &p_256)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC JSM_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC]);;

(* Q + Q for an affine point Q = (xa,ya) of the group, by the tangent. *)

let JSM_P256_DOUBLE = prove
 (`!xa ya. SOME(xa,ya) IN group_carrier p256_group
           ==> ?l. (l * (&2 * ya) == &3 * xa pow 2 - &3) (mod &p_256) /\
               ?xb yb.
                 group_mul p256_group (SOME(xa,ya)) (SOME(xa,ya)) =
                 SOME(xb,yb) /\
                 (xb == l pow 2 - &2 * xa) (mod &p_256) /\
                 (yb == l * (xa - xb) - ya) (mod &p_256)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_HMB_P256_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_HMB_P256_2Y_NONZERO) THEN
  SUBGOAL_THEN `coprime(&2 * ya:int,&p_256)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_COPRIME THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * ya:int`; `&3 * xa pow 2 - &3:int`; `&p_256:int`]
    INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  EXISTS_TAC `l:int` THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [P256_HMB_P256_CURVE]) THEN
  ASM_REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `xa:int`; `ya:int`; `l rem &p_256`]
   P256_HMB_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `((&2 * ya) * l == &3 * xa pow 2 - &3) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - &2 * xa) rem &p_256`;
    `(l * (xa - (l pow 2 - &2 * xa)) - ya) rem &p_256`] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_CONG_REFL];
    MP_TAC(SPECL [`l pow 2 - &2 * xa:int`; `&p_256:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE]);;

(* A + B for affine points with distinct x, by the chord (ARM's KP_P384_ADD). *)

let JSM_P256_ADD = prove
 (`!xa ya xb yb.
     SOME(xa,ya) IN group_carrier p256_group /\
     SOME(xb,yb) IN group_carrier p256_group /\ ~(xa = xb)
     ==> ?l. (l * (xb - xa) == yb - ya) (mod &p_256) /\
             ?xc yc.
               group_mul p256_group (SOME(xa, ya)) (SOME(xb, yb)) =
                 SOME(xc, yc) /\
               (xc == l pow 2 - xa - xb) (mod &p_256) /\
               (yc == l * (xa - xc) - ya) (mod &p_256)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_HMB_P256_CURVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_256)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_COPRIME THEN DISCH_TAC THEN
    UNDISCH_TAC `~(xa:int = xb)` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`xa:int`; `xb:int`] JSM_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(xb - xa == &0) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_256:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  EXISTS_TAC `l:int` THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `xa:int`; `ya:int`; `xb:int`; `yb:int`; `l rem &p_256`]
   P256_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - (xa + xb)) rem &p_256`;
    `(l * (xa - (l pow 2 - (xa + xb))) - ya) rem &p_256`] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE;
    MP_TAC(SPECL [`l pow 2 - (xa + xb):int`;
                  `&p_256:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE]);;

(* Integer multiples of a point of order n_256. *)

let JSM_ZPOW_EQ_N = prove
 (`!P a b. P IN group_carrier p256_group /\ ~(P = group_id p256_group)
           ==> (group_zpow p256_group P a = group_zpow p256_group P b <=>
                (a == b) (mod &n_256))`,
  SIMP_TAC[GROUP_ZPOW_EQ; P256_GROUP_ELEMENT_ORDER]);;

let JSM_ZPOW_SOME = prove
 (`!P a. P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
         ~((a == &0) (mod &n_256))
         ==> ?xa ya. group_zpow p256_group P a = SOME(xa,ya)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_P256_SOME THEN
  ASM_SIMP_TAC[GROUP_ZPOW] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `&0:int`] JSM_ZPOW_EQ_N) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_0]);;

let JSM_ZPOW_X_NE = prove
 (`!P a b xa ya xb yb.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     ~((a - b == &0) (mod &n_256)) /\ ~((a + b == &0) (mod &n_256)) /\
     group_zpow p256_group P a = SOME(xa,ya) /\
     group_zpow p256_group P b = SOME(xb,yb)
     ==> ~(xa = xb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`xb:int`; `ya:int`; `xb:int`; `yb:int`] JSM_P256_SAME_X) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(xb:int,yb:int)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(xb:int,ya:int)`)) THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; JSM_ZPOW_EQ_N] THEN
  SUBGOAL_THEN
   `((a:int == b) (mod &n_256) <=> (a - b == &0) (mod &n_256)) /\
    ((a:int == --b) (mod &n_256) <=> (a + b == &0) (mod &n_256))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Points at a scale.                                                        *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_pt = new_definition
 `p256_jsm_pt (c:int) (Q:(int#int)option) (X:int,N:int) <=>
    ~((c == &0) (mod &p_256)) /\
    ?xa ya. Q = SOME(xa,ya) /\ Q IN group_carrier p256_group /\
            (X == xa * c pow 2) (mod &p_256) /\
            (N == &2 * ya * c pow 3) (mod &p_256)`;;

let jsm_pt_const = fst(strip_comb(lhs(snd(strip_forall(concl p256_jsm_pt)))));;

let JSM_PT_CHOOSE_TAC q xa ya =
  FIRST_X_ASSUM(fun th ->
    let f,args = strip_comb(concl th) in
    if f = jsm_pt_const && el 1 args = q then
      let th1 = GEN_REWRITE_RULE I [p256_jsm_pt] th in
      CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN xa (X_CHOOSE_THEN ya STRIP_ASSUME_TAC)) th1
    else failwith "JSM_PT_CHOOSE_TAC");;

let JSM_PT_CONG = prove
 (`!c c' Q X N X' N'.
     p256_jsm_pt c Q (X,N) /\ (c == c') (mod &p_256) /\
     (X == X') (mod &p_256) /\ (N == N') (mod &p_256)
     ==> p256_jsm_pt c' Q (X',N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  REWRITE_TAC[p256_jsm_pt] THEN CONJ_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `c:int` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(c == c') (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN JSM_INT_TAC]);;

let JSM_PT_NEG = prove
 (`!c Q X N N'. p256_jsm_pt c Q (X,N) /\ (N' == --N) (mod &p_256)
                ==> p256_jsm_pt c (group_inv p256_group Q) (X,N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[p256_jsm_pt] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `(--ya) rem &p_256`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[JSM_P256_INV] THEN
  SUBGOAL_THEN `((--ya) rem &p_256 == --ya) (mod &p_256)` MP_TAC THENL
   [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(N == &2 * ya * c pow 3) (mod &p_256)`;
    `(N' == --N) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let JSM_PT_RESCALE = prove
 (`!c Q X N q X' N'.
     p256_jsm_pt c Q (X,N) /\ ~((q == &0) (mod &p_256)) /\
     (X' == X * q pow 2) (mod &p_256) /\ (N' == N * q pow 3) (mod &p_256)
     ==> p256_jsm_pt (c * q) Q (X',N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  REWRITE_TAC[p256_jsm_pt] THEN CONJ_TAC THENL
   [JSM_NZ_TAC;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN JSM_INT_TAC]);;

let JSM_PT_N_NZ = prove
 (`!c Q X N. p256_jsm_pt c Q (X,N) ==> ~((N == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP JSM_P256_Y_NZ) THEN
  MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `&2 * ya * c pow 3` THEN
  ASM_REWRITE_TAC[] THEN JSM_NZ_TAC);;

(* ------------------------------------------------------------------------- *)
(* The doubling (the table's doublings and the routine dbltan): from Q at    *)
(* scale c with the tangent numerator L, b = X N^2 (Q at the scale c N),     *)
(* X2 = L^2 - 2 b, D = X2 - b, N2 = N^4 + 2 L D give -2Q at the scale c N,   *)
(* and L2 = L N2 + D^2 its tangent numerator. No curve equation is needed.   *)
(* ------------------------------------------------------------------------- *)

let JSM_DOUBLE_CORE = prove
 (`!xa ya l xb yb c X N L b X2 D N2 L2.
     (l * (&2 * ya) == &3 * xa pow 2 - &3) (mod &p_256) /\
     (xb == l pow 2 - &2 * xa) (mod &p_256) /\
     (yb == l * (xa - xb) - ya) (mod &p_256) /\
     (X == xa * c pow 2) (mod &p_256) /\
     (N == &2 * ya * c pow 3) (mod &p_256) /\
     (L == &3 * X pow 2 - &3 * c pow 4) (mod &p_256) /\
     (b == X * N pow 2) (mod &p_256) /\
     (X2 == L pow 2 - &2 * b) (mod &p_256) /\
     (D == X2 - b) (mod &p_256) /\
     (N2 == N pow 4 + &2 * L * D) (mod &p_256) /\
     (L2 == L * N2 + D pow 2) (mod &p_256)
     ==> (X2 == xb * (c * N) pow 2) (mod &p_256) /\
         (N2 == &2 * --yb * (c * N) pow 3) (mod &p_256) /\
         (b == xa * (c * N) pow 2) (mod &p_256) /\
         (N pow 4 == &2 * ya * (c * N) pow 3) (mod &p_256) /\
         (L2 == &3 * X2 pow 2 - &3 * (c * N) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(X pow 2 == xa pow 2 * c pow 4) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`X:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(L == (&3 * xa pow 2 - &3) * c pow 4) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`L:int`; `X pow 2`]; ALL_TAC] THEN
  SUBGOAL_THEN `(L == l * N * c) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`L:int`; `N:int`; `l * (&2 * ya)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(b == xa * (c * N) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`X:int`; `b:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(L pow 2 == l pow 2 * (c * N) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`L:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(X2 == xb * (c * N) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`X2:int`; `L pow 2`; `b:int`; `xb:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(D == (xb - xa) * (c * N) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`D:int`; `X2:int`; `b:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(N pow 4 == &2 * ya * (c * N) pow 3) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`N:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(L * D == l * (xb - xa) * (c * N) pow 3) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`L:int`; `D:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(N2 == &2 * --yb * (c * N) pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`N2:int`; `N pow 4`; `L * D`; `yb:int`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(L * N2 == l * &2 * --yb * (c * N) pow 4) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`L:int`; `N2:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(D pow 2 == (xb - xa) pow 2 * (c * N) pow 4) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`D:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(X2 pow 2 == xb pow 2 * (c * N) pow 4) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`X2:int`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3 * xb pow 2 - &3 == l * &2 * --yb + (xb - xa) pow 2) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`l * (&2 * ya)`; `xb:int`; `yb:int`]; ALL_TAC] THEN
  JSM_ICONG_TAC [`L2:int`; `L * N2`; `D pow 2`; `X2 pow 2`;
                 `&3 * xb pow 2 - &3`]);;

(* The point level: from Q at scale c with its tangent numerator, -2Q and Q *)
(* at the scale c N (zpow form below).                                       *)

let JSM_PT_DOUBLE = prove
 (`!c Q X N L b X2 D N2 L2.
     p256_jsm_pt c Q (X,N) /\ (L == &3 * X pow 2 - &3 * c pow 4) (mod &p_256) /\
     (b == X * N pow 2) (mod &p_256) /\
     (X2 == L pow 2 - &2 * b) (mod &p_256) /\
     (D == X2 - b) (mod &p_256) /\
     (N2 == N pow 4 + &2 * L * D) (mod &p_256) /\
     (L2 == L * N2 + D pow 2) (mod &p_256)
     ==> p256_jsm_pt (c * N) (group_inv p256_group (group_mul p256_group Q Q))
                (X2,N2) /\
         p256_jsm_pt (c * N) Q (b,N pow 4) /\
         (L2 == &3 * X2 pow 2 - &3 * (c * N) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP JSM_PT_N_NZ) THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JSM_P256_DOUBLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `l:int`; `xb:int`; `yb:int`; `c:int`;
                `X:int`; `N:int`; `L:int`; `b:int`; `X2:int`; `D:int`;
                `N2:int`; `L2:int`] JSM_DOUBLE_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SOME(xb:int,yb) IN group_carrier p256_group` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(xb:int,yb:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p256_jsm_pt; JSM_P256_INV] THEN
  SUBGOAL_THEN `~((c * N == &0) (mod &p_256))` ASSUME_TAC THENL
   [JSM_NZ_TAC; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `xb:int` THEN EXISTS_TAC `(--yb) rem &p_256` THEN
    ASM_REWRITE_TAC[GSYM JSM_P256_INV] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN `((--yb) rem &p_256 == --yb) (mod &p_256)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(N2 == &2 * --yb * (c * N) pow 3) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[]]);;

let JSM_PT_DOUBLE_ZPOW = prove
 (`!P a c X N L b X2 D N2 L2.
     P IN group_carrier p256_group /\
     p256_jsm_pt c (group_zpow p256_group P a) (X,N) /\
     (L == &3 * X pow 2 - &3 * c pow 4) (mod &p_256) /\
     (b == X * N pow 2) (mod &p_256) /\
     (X2 == L pow 2 - &2 * b) (mod &p_256) /\
     (D == X2 - b) (mod &p_256) /\
     (N2 == N pow 4 + &2 * L * D) (mod &p_256) /\
     (L2 == L * N2 + D pow 2) (mod &p_256)
     ==> p256_jsm_pt (c * N) (group_zpow p256_group P (-- &2 * a)) (X2,N2) /\
         p256_jsm_pt (c * N) (group_zpow p256_group P a) (b,N pow 4) /\
         (L2 == &3 * X2 pow 2 - &3 * (c * N) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow p256_group P (-- &2 * a) =
    group_inv p256_group
     (group_mul p256_group (group_zpow p256_group P a)
                           (group_zpow p256_group P a))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD; GSYM GROUP_ZPOW_NEG;
                 INT_ARITH `-- &2 * a:int = --(a + a)`];
    MATCH_MP_TAC JSM_PT_DOUBLE THEN
    MAP_EVERY EXISTS_TAC [`X:int`; `L:int`; `D:int`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The chord: one side of the conjugate pair (the routine conj): from C, Q   *)
(* at scale s (x and 2y; their x at the new scale s f also given) and k with *)
(* 2 k (x_C - x_Q) s^2 == f, the sum C + Q at the scale s f.                 *)
(* ------------------------------------------------------------------------- *)

let JSM_CHORD_CORE = prove
 (`!xc yc xq yq lam x3 y3 s f k u v xcs xqs xcn xqn nqn
    ct cs0 cs1 cq1 cx1 cd1 ce1 cm1 cn1.
     (lam * (xq - xc) == yq - yc) (mod &p_256) /\
     (x3 == lam pow 2 - xc - xq) (mod &p_256) /\
     (y3 == lam * (xc - x3) - yc) (mod &p_256) /\
     (xcs == xc * s pow 2) (mod &p_256) /\
     (xqs == xq * s pow 2) (mod &p_256) /\
     (u == &2 * yc * s pow 3) (mod &p_256) /\
     (v == &2 * yq * s pow 3) (mod &p_256) /\
     (k * &2 * (xcs - xqs) == f) (mod &p_256) /\
     (xcn == xcs * f pow 2) (mod &p_256) /\
     (xqn == xqs * f pow 2) (mod &p_256) /\
     (nqn == v * f pow 3) (mod &p_256) /\
     (ct == xcn + xqn) (mod &p_256) /\
     (cs0 == u - v) (mod &p_256) /\
     (cs1 == cs0 * k) (mod &p_256) /\
     (cq1 == cs1 pow 2) (mod &p_256) /\
     (cx1 == cq1 - ct) (mod &p_256) /\
     (cd1 == xqn - cx1) (mod &p_256) /\
     (ce1 == cs1 + cs1) (mod &p_256) /\
     (cm1 == ce1 * cd1) (mod &p_256) /\
     (cn1 == cm1 - nqn) (mod &p_256)
     ==> (cx1 == x3 * (s * f) pow 2) (mod &p_256) /\
         (cn1 == &2 * y3 * (s * f) pow 3) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xcn == xc * (s * f) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`xcn:int`; `xcs:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(xqn == xq * (s * f) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`xqn:int`; `xqs:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(nqn == &2 * yq * (s * f) pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`nqn:int`; `v:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cs0 == &2 * (yc - yq) * s pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cs0:int`; `u:int`; `v:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(f == k * &2 * (xc - xq) * s pow 2) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`k * &2 * (xcs - xqs)`; `xcs:int`; `xqs:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(lam * (s * f) == k * &2 * (yc - yq) * s pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`f:int`; `lam * (xq - xc)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cs1 == lam * (s * f)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cs1:int`; `cs0:int`; `lam * (s * f)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cq1 == lam pow 2 * (s * f) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`cq1:int`; `cs1:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cx1 == x3 * (s * f) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cx1:int`; `cq1:int`; `ct:int`; `xcn:int`; `xqn:int`;
                   `x3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cd1 == (xq - x3) * (s * f) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`cd1:int`; `xqn:int`; `cx1:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cm1 == &2 * lam * (xq - x3) * (s * f) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cm1:int`; `ce1:int`; `cs1:int`; `cd1:int`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  JSM_ICONG_TAC [`cn1:int`; `cm1:int`; `nqn:int`; `y3:int`;
                 `lam * (xq - xc)`]);;

(* ------------------------------------------------------------------------- *)
(* Let-chain tools (after ARM's KP_ABBREV_TAC, KP_LET_WALK, KP_UNFOLD_TAC):  *)
(* JSM_UNFOLD_TAC def pre tm, for tm = f args with f a let-chain definition, *)
(* adds the abbreviations v = e of the bindings (v named pre ^ the binding)  *)
(* and the equation f args = (the outputs) as assumptions.                   *)
(* ------------------------------------------------------------------------- *)

let JSM_ABBREV_TAC eq ((asl,w) as gl) =
  let v,t = dest_eq eq in
  if mem v (itlist (union o thm_frees o snd) asl (frees w))
  then failwith "JSM_ABBREV_TAC: variable already used" else
  (null_meta,[("",ASSUME eq)::asl,w],
   fun i ths -> match ths with
     [th] -> let t' = instantiate i t in
             PROVE_HYP (REFL t') (INST [t',v] th)
   | _ -> failwith "JSM_ABBREV_TAC");;

let JSM_LET_WALK =
  let is_LET t = try fst(dest_const(fst(strip_comb t))) = "LET" &&
                     length(snd(strip_comb t)) = 2
                 with Failure _ -> false in
  fun def pre tm ->
    let th0 = PART_MATCH lhs def tm in
    let rec walk th eqs =
      let r = rand(concl th) in
      if not(is_LET r) then rev eqs,th else
      let f,e = dest_comb r in
      let ab = rand f in
      let x,body = dest_abs ab in
      let v = mk_var(pre ^ fst(dest_var x),type_of x) in
      let eq = mk_eq(v,e) in
      let th1 = REWR_CONV LET_DEF r in
      let th2 = AP_TERM ab (SYM(ASSUME eq)) in
      let th3 = BETA_CONV (rand(concl th2)) in
      let r3 = rand(concl th3) in
      let th4 = try REWR_CONV LET_END_DEF r3 with Failure _ -> REFL r3 in
      let th' = TRANS th (TRANS th1 (TRANS th2 (TRANS th3 th4))) in
      walk th' (eq::eqs) in
    walk th0 [];;

let JSM_UNFOLD_TAC def pre tm =
  let eqs,th = JSM_LET_WALK def pre tm in
  MAP_EVERY JSM_ABBREV_TAC eqs THEN ASSUME_TAC th;;

(* The field operations as congruences mod p_256. *)

let JSM_CONG_REM = prove
 (`!x. (x rem &p_256 == x) (mod &p_256)`,
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let JSM_HALF_NUM = prove
 (`&2 * &((p_256 + 1) DIV 2):int = &p_256 + &1`,
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let JSM_OP_CONGS = prove
 (`(!a b. (p256_jsmp_add a b == a + b) (mod &p_256)) /\
   (!a b. (p256_jsmp_sub a b == a - b) (mod &p_256)) /\
   (!a. (p256_jsmp_neg a == --a) (mod &p_256)) /\
   (!a b. (p256_jsmp_mul a b == a * b) (mod &p_256)) /\
   (!a. (p256_jsmp_sqr a == a pow 2) (mod &p_256)) /\
   (!a. (&2 * p256_jsmp_half a == a) (mod &p_256)) /\
   (!a. (p256_jsmp_triple a == &3 * a) (mod &p_256)) /\
   (!a b c d. (p256_jsmp_dot a b c d == a * b + c * d) (mod &p_256)) /\
   (!a b c. (p256_jsmp_dotsq a b c == a * b + c pow 2) (mod &p_256)) /\
   (!a b c. (p256_jsmp_sqr2dot a b c == a pow 2 + &2 * b * c) (mod &p_256)) /\
   (!a b. (p256_jsmp_sqrplus a b == a pow 2 + &2 * b) (mod &p_256)) /\
   (!a. (p256_jsmp_negsqr a == --(a pow 2)) (mod &p_256)) /\
   (!a b. (p256_jsmp_lazyadd a b == a + b) (mod &p_256))`,
  REWRITE_TAC[p256_jsmp_add; p256_jsmp_sub; p256_jsmp_neg; p256_jsmp_mul;
              p256_jsmp_sqr; p256_jsmp_triple; p256_jsmp_dot; p256_jsmp_dotsq;
              p256_jsmp_sqr2dot; p256_jsmp_sqrplus; p256_jsmp_half;
              p256_jsmp_negsqr; p256_jsmp_lazyadd; JSM_CONG_REM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MP_TAC(SPEC `&p_256 - a:int` JSM_CONG_REM) THEN CONV_TAC INTEGER_RULE;
    MP_TAC(SPEC `(a * &((p_256 + 1) DIV 2)):int` JSM_CONG_REM) THEN
    MP_TAC JSM_HALF_NUM THEN CONV_TAC INTEGER_RULE;
    MP_TAC(SPEC `(&p_256 - a pow 2):int` JSM_CONG_REM) THEN CONV_TAC INTEGER_RULE]);;

let jsm_op_cong_table =
  let ths = CONJUNCTS JSM_OP_CONGS in
  let name th =
    let c = snd(strip_forall(concl th)) in
    let l = lhand(rator c) in
    let f = fst(strip_comb(if is_comb l && fst(strip_comb l) = `( * ):int->int->int`
                           then rand l else l)) in
    fst(dest_const f) in
  map (fun th -> name th,th) ths;;

(* From v = p256_jsmp_<op> args, the congruence (v == the exact value);
   JSM_OPCONGS_TAC adds them for all such assumptions and then discards the
   assumptions v = p256_jsmp_<op> args (so that ASM_REWRITE_TAC keeps v). *)

let JSM_OPCONG_RULE th =
  let l,r = dest_eq(concl th) in
  let f,args = strip_comb r in
  let lem = assoc (fst(dest_const f)) jsm_op_cong_table in
  PURE_REWRITE_RULE[SYM th] (SPECL args lem);;

let JSM_OPCONGS_TAC =
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      try let th' = JSM_OPCONG_RULE th in ASSUME_TAC th'
      with Failure _ -> ALL_TAC) ths) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c && is_var(lhs c) &&
    (try let f = fst(strip_comb(rhs c)) in
         is_const f && String.length(fst(dest_const f)) > 10 &&
         String.sub (fst(dest_const f)) 0 10 = "p256_jsmp_"
     with Failure _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* The conjugate pair (the let-chain p256_jsmp_conj): C, Q at scale s, their  *)
(* x at the scale s f (xcn, xqn) and 2y of Q (nqn), k with                   *)
(* 2 k (xcs - xqs) == f invertible: C + Q and C - Q at the scale s f.        *)
(* ------------------------------------------------------------------------- *)

let JSM_PT_CONJ = prove
 (`!s f k C Q xcs u xqs v xcn xqn nqn x1 n1 x2 n2.
     p256_jsm_pt s C (xcs,u) /\ p256_jsm_pt s Q (xqs,v) /\
     ~((f == &0) (mod &p_256)) /\
     (k * &2 * (xcs - xqs) == f) (mod &p_256) /\
     (xcn == xcs * f pow 2) (mod &p_256) /\
     (xqn == xqs * f pow 2) (mod &p_256) /\
     (nqn == v * f pow 3) (mod &p_256) /\
     p256_jsmp_conj u v k xcn xqn nqn = (x1,n1,x2,n2)
     ==> p256_jsm_pt (s * f) (group_mul p256_group C Q) (x1,n1) /\
         p256_jsm_pt (s * f)
           (group_mul p256_group C (group_inv p256_group Q)) (x2,n2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_conj "" `p256_jsmp_conj u v k xcn xqn nqn` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(MP_TAC o TRANS (SYM th) o check (fun th' ->
      is_eq(concl th') && lhs(concl th') = lhs(concl th)))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  JSM_OPCONGS_TAC THEN
  JSM_PT_CHOOSE_TAC `C:(int#int)option` `xc:int` `yc:int` THEN
  JSM_PT_CHOOSE_TAC `Q:(int#int)option` `xq:int` `yq:int` THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(int#int)option`))) THEN
  SUBGOAL_THEN `~(xc:int = xq)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((f == &0) (mod &p_256))` THEN REWRITE_TAC[] THEN
    JSM_ICONG_TAC [`k * &2 * (xcs - xqs)`; `xcs:int`; `xqs:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s * f == &0) (mod &p_256))` ASSUME_TAC THENL
   [JSM_NZ_TAC; ALL_TAC] THEN
  (* C + Q *)
  MP_TAC(SPECL [`xc:int`; `yc:int`; `xq:int`; `yq:int`] JSM_P256_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x3:int` (X_CHOOSE_THEN `y3:int` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL
   [`xc:int`; `yc:int`; `xq:int`; `yq:int`; `lam:int`; `x3:int`; `y3:int`;
    `s:int`; `f:int`; `k:int`; `u:int`; `v:int`; `xcs:int`; `xqs:int`;
    `xcn:int`; `xqn:int`; `nqn:int`; `ct:int`; `cs0:int`; `cs1:int`;
    `cq1:int`; `cx1:int`; `cd1:int`; `ce1:int`; `cm1:int`; `cn1:int`]
   JSM_CHORD_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* C - Q, as C + (-Q) with v, nq negated *)
  MP_TAC(SPECL [`xc:int`; `yc:int`; `xq:int`; `(--yq) rem &p_256`]
    JSM_P256_ADD) THEN
  ASM_SIMP_TAC[GSYM JSM_P256_INV; GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam':int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x3':int` (X_CHOOSE_THEN `y3':int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `((--yq) rem &p_256 == --yq) (mod &p_256)` ASSUME_TAC THENL
   [REWRITE_TAC[JSM_CONG_REM]; ALL_TAC] THEN
  SUBGOAL_THEN `(--v == &2 * ((--yq) rem &p_256) * s pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v:int`; `(--yq) rem &p_256`]; ALL_TAC] THEN
  SUBGOAL_THEN `(--nqn == --v * f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`nqn:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cw0 == u - --v) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cw0:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(cn2 == cm2 - --nqn) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`cn2:int`]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`xc:int`; `yc:int`; `xq:int`; `(--yq) rem &p_256`; `lam':int`; `x3':int`;
    `y3':int`; `s:int`; `f:int`; `k:int`; `u:int`; `--v:int`; `xcs:int`;
    `xqs:int`; `xcn:int`; `xqn:int`; `--nqn:int`; `ct:int`; `cw0:int`;
    `cs2:int`; `cq2:int`; `cx2:int`; `cd2:int`; `ce2:int`; `cm2:int`;
    `cn2:int`] JSM_CHORD_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p256_jsm_pt] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x3:int`; `y3:int`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x3:int,y3:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`x3':int`; `y3':int`] THEN
    REWRITE_TAC[JSM_P256_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x3':int,y3':int)`)) THEN
    REWRITE_TAC[GSYM JSM_P256_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The mixed addition (the let-chain p256_jsmp_madd).                          *)
(* ------------------------------------------------------------------------- *)

(* The tangent numerator at the third point of a chord (needs the curve).   *)

let JSM_CHORD_TAN = prove
 (`!xr yr xt yt lam x3 y3.
     (yr pow 2 == xr pow 3 - &3 * xr + &b_256) (mod &p_256) /\
     (yt pow 2 == xt pow 3 - &3 * xt + &b_256) (mod &p_256) /\
     ~((xt - xr == &0) (mod &p_256)) /\
     (lam * (xt - xr) == yt - yr) (mod &p_256) /\
     (x3 == lam pow 2 - xr - xt) (mod &p_256) /\
     (y3 == lam * (xr - x3) - yr) (mod &p_256)
     ==> (&3 * x3 pow 2 - &3 == &2 * lam * --y3 + (x3 - xr) * (x3 - xt))
         (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * lam * --y3 == &2 * lam pow 2 * (x3 - xr) + &2 * lam * yr)
    (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`y3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3 * x3 pow 2 - &3 - (&2 * lam pow 2 * (x3 - xr) + &2 * lam * yr) -
     (x3 - xr) * (x3 - xt) ==
     lam pow 2 * (xr - xt) + xr pow 2 + xr * xt + xt pow 2 - &3 -
     &2 * lam * yr) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`x3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((xt - xr) * (lam pow 2 * (xr - xt) + xr pow 2 + xr * xt + xt pow 2 -
                  &3 - &2 * lam * yr) == &0) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`lam * (xt - xr)`; `yr pow 2`; `yt pow 2`]; ALL_TAC] THEN
  JSM_CANCEL_TAC `xt - xr:int` THEN ASM_REWRITE_TAC[] THEN
  JSM_ICONG_TAC
   [`&2 * lam * --y3`;
    `&3 * x3 pow 2 - &3 - (&2 * lam pow 2 * (x3 - xr) + &2 * lam * yr) -
     (x3 - xr) * (x3 - xt)`;
    `(xt - xr) * (lam pow 2 * (xr - xt) + xr pow 2 + xr * xt + xt pow 2 -
                  &3 - &2 * lam * yr)`]);;

let JSM_MADD_CORE = prove
 (`!xr yr xt yt lam x3 y3 fs Z X N xe ne mzz mt1 mh mzzz mhh mt2 mr mR mV mJ
    mt3 mX1 mX2 mX mw mvv mZ mN mL.
     (lam * (xt - xr) == yt - yr) (mod &p_256) /\
     (x3 == lam pow 2 - xr - xt) (mod &p_256) /\
     (y3 == lam * (xr - x3) - yr) (mod &p_256) /\
     (&3 * x3 pow 2 - &3 == &2 * lam * --y3 + (x3 - xr) * (x3 - xt))
     (mod &p_256) /\
     (X == xr * (fs * Z) pow 2) (mod &p_256) /\
     (N == &2 * yr * (fs * Z) pow 3) (mod &p_256) /\
     (xe == xt * fs pow 2) (mod &p_256) /\
     (ne == &2 * yt * fs pow 3) (mod &p_256) /\
     (mzz == Z pow 2) (mod &p_256) /\
     (mt1 == xe * mzz) (mod &p_256) /\
     (mh == mt1 - X) (mod &p_256) /\
     (mzzz == Z * mzz) (mod &p_256) /\
     (mhh == mh pow 2) (mod &p_256) /\
     (mt2 == ne * mzzz) (mod &p_256) /\
     (mr == mt2 - N) (mod &p_256) /\
     (mR == (yt - yr) * (fs * Z) pow 3) (mod &p_256) /\
     (mV == X * mhh) (mod &p_256) /\
     (mJ == mh * mhh) (mod &p_256) /\
     (mt3 == mR pow 2) (mod &p_256) /\
     (mX1 == mt3 - mV) (mod &p_256) /\
     (mX2 == mX1 - mV) (mod &p_256) /\
     (mX == mX2 - mJ) (mod &p_256) /\
     (mw == mX - mV) (mod &p_256) /\
     (mvv == mw - mJ) (mod &p_256) /\
     (mZ == Z * mh) (mod &p_256) /\
     (mN == mr * mw + N * mJ) (mod &p_256) /\
     (mL == mw * mvv + mR * mN) (mod &p_256)
     ==> (mh == (xt - xr) * (fs * Z) pow 2) (mod &p_256) /\
         (mX == x3 * (fs * mZ) pow 2) (mod &p_256) /\
         (mN == &2 * --y3 * (fs * mZ) pow 3) (mod &p_256) /\
         (mL == &3 * mX pow 2 - &3 * (fs * mZ) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(mt1 == xt * (fs * Z) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mt1:int`; `xe:int`; `mzz:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mh == (xt - xr) * (fs * Z) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mh:int`; `mt1:int`; `X:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mt2 == &2 * yt * (fs * Z) pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mt2:int`; `ne:int`; `mzzz:int`; `mzz:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mr == &2 * (yt - yr) * (fs * Z) pow 3) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`mr:int`; `mt2:int`; `N:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mR == lam * (fs * Z) * mh) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mR:int`; `lam * (xt - xr)`; `mh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mr == &2 * lam * (fs * Z) * mh) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mr:int`; `lam * (xt - xr)`; `mh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mV == xr * ((fs * Z) * mh) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mV:int`; `X:int`; `mhh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mJ == mh pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mJ:int`; `mhh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mJ == (xt - xr) * ((fs * Z) * mh) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`mJ:int`; `mh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mt3 == lam pow 2 * ((fs * Z) * mh) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`mt3:int`; `mR:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mX == x3 * ((fs * Z) * mh) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mX:int`; `mX2:int`; `mX1:int`; `mt3:int`; `mV:int`;
                   `mJ:int`; `x3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mw == (x3 - xr) * ((fs * Z) * mh) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`mw:int`; `mX:int`; `mV:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mvv == (x3 - xt) * ((fs * Z) * mh) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`mvv:int`; `mw:int`; `mJ:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(N * mJ == &2 * yr * ((fs * Z) * mh) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `(mJ == mh pow 3) (mod &p_256)`) THEN
    MP_TAC(ASSUME `(N == &2 * yr * (fs * Z) pow 3) (mod &p_256)`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(mN == &2 * --y3 * ((fs * Z) * mh) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mN:int`; `mr:int`; `mw:int`; `N * mJ`; `y3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(mL == (&2 * lam * --y3 + (x3 - xr) * (x3 - xt)) * ((fs * Z) * mh) pow 4)
    (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mL:int`; `mw:int`; `mvv:int`; `mR:int`; `mN:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fs * mZ == (fs * Z) * mh) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mZ:int`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [JSM_ICONG_TAC [`mX:int`; `fs * mZ`];
    JSM_ICONG_TAC [`mN:int`; `fs * mZ`];
    JSM_ICONG_TAC [`mL:int`; `mX:int`; `fs * mZ`;
                   `&3 * x3 pow 2 - &3`]]);;

(* ------------------------------------------------------------------------- *)
(* The first level of the table: from P at scale c (x, u = 2y) and its       *)
(* tangent numerator, 2P (its x) and the chord of P and 2P give P and -3P at *)
(* the scale c u h (h = x(2P) - x(P) at the scale c u) and the tangent       *)
(* numerator of -3P.                                                         *)
(* ------------------------------------------------------------------------- *)

let JSM_LEVEL1_CORE = prove
 (`!xa ya l xb yb m x3 y3 c x u tl tg tb tgg tll tX0 tX th tm tlm ts th2 th3
    tF1 tx1a tn1a tss tA0 tA1 tXa tda tea ts2 tsd tNa tLa.
     (l * (&2 * ya) == &3 * xa pow 2 - &3) (mod &p_256) /\
     (xb == l pow 2 - &2 * xa) (mod &p_256) /\
     (yb == l * (xa - xb) - ya) (mod &p_256) /\
     (m * (xb - xa) == yb - ya) (mod &p_256) /\
     (x3 == m pow 2 - xa - xb) (mod &p_256) /\
     (y3 == m * (xa - x3) - ya) (mod &p_256) /\
     (&3 * x3 pow 2 - &3 == &2 * m * --y3 + (x3 - xa) * (x3 - xb))
     (mod &p_256) /\
     (x == xa * c pow 2) (mod &p_256) /\
     (u == &2 * ya * c pow 3) (mod &p_256) /\
     (tl == &3 * x pow 2 - &3 * c pow 4) (mod &p_256) /\
     (tg == u pow 2) (mod &p_256) /\
     (tb == tg * x) (mod &p_256) /\
     (tgg == tg pow 2) (mod &p_256) /\
     (tll == tl pow 2) (mod &p_256) /\
     (tX0 == tll - tb) (mod &p_256) /\
     (tX == tX0 - tb) (mod &p_256) /\
     (th == tX - tb) (mod &p_256) /\
     (tm == tb - tX) (mod &p_256) /\
     (tlm == tl * tm) (mod &p_256) /\
     (ts == tlm - tgg) (mod &p_256) /\
     (th2 == th pow 2) (mod &p_256) /\
     (th3 == th * th2) (mod &p_256) /\
     (tF1 == u * th) (mod &p_256) /\
     (tx1a == tb * th2) (mod &p_256) /\
     (tn1a == tgg * th3) (mod &p_256) /\
     (tss == ts pow 2) (mod &p_256) /\
     (tA0 == tss - tx1a) (mod &p_256) /\
     (tA1 == tA0 - tx1a) (mod &p_256) /\
     (tXa == tA1 - th3) (mod &p_256) /\
     (tda == tXa - tx1a) (mod &p_256) /\
     (tea == tda - th3) (mod &p_256) /\
     (ts2 == ts + ts) (mod &p_256) /\
     (tsd == ts2 * tda) (mod &p_256) /\
     (tNa == tsd + tn1a) (mod &p_256) /\
     (tLa == tda * tea + ts * tNa) (mod &p_256)
     ==> (th == (xb - xa) * (c * u) pow 2) (mod &p_256) /\
         (tx1a == xa * (c * tF1) pow 2) (mod &p_256) /\
         (tn1a == &2 * ya * (c * tF1) pow 3) (mod &p_256) /\
         (tXa == x3 * (c * tF1) pow 2) (mod &p_256) /\
         (tNa == &2 * --y3 * (c * tF1) pow 3) (mod &p_256) /\
         (tLa == &3 * tXa pow 2 - &3 * (c * tF1) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x pow 2 == xa pow 2 * c pow 4) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`x:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tl == (&3 * xa pow 2 - &3) * c pow 4) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`tl:int`; `x pow 2`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tl == l * u * c) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tl:int`; `u:int`; `l * (&2 * ya)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tb == xa * (c * u) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tb:int`; `tg:int`; `x:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tgg == &2 * ya * (c * u) pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tgg:int`; `tg:int`; `u:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tll == l pow 2 * (c * u) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tll:int`; `tl:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tX == xb * (c * u) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tX:int`; `tX0:int`; `tll:int`; `tb:int`; `xb:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(th == (xb - xa) * (c * u) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`th:int`; `tX:int`; `tb:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tm == (xa - xb) * (c * u) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tm:int`; `tX:int`; `tb:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tlm == l * (xa - xb) * (c * u) pow 3) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`tlm:int`; `tl:int`; `tm:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(ts == (yb - ya) * (c * u) pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`ts:int`; `tlm:int`; `tgg:int`; `yb:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(ts == m * ((c * u) * th)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`ts:int`; `th:int`; `m * (xb - xa)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(c * tF1 == (c * u) * th) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tF1:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tx1a == xa * ((c * u) * th) pow 2) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tx1a:int`; `tb:int`; `th2:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(th3 == th pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`th3:int`; `th2:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tn1a == &2 * ya * ((c * u) * th) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tn1a:int`; `tgg:int`; `th3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(th3 == (xb - xa) * ((c * u) * th) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`th3:int`; `th:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tss == m pow 2 * ((c * u) * th) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`tss:int`; `ts:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tXa == x3 * ((c * u) * th) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tXa:int`; `tA1:int`; `tA0:int`; `tss:int`; `tx1a:int`;
                   `th3:int`; `x3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tda == (x3 - xa) * ((c * u) * th) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`tda:int`; `tXa:int`; `tx1a:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tea == (x3 - xb) * ((c * u) * th) pow 2) (mod &p_256)`
  ASSUME_TAC THENL [JSM_ICONG_TAC [`tea:int`; `tda:int`; `th3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(tNa == &2 * --y3 * ((c * u) * th) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tNa:int`; `tsd:int`; `ts2:int`; `ts:int`; `tda:int`;
                   `tn1a:int`; `y3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tLa == (&2 * m * --y3 + (x3 - xa) * (x3 - xb)) * ((c * u) * th) pow 4)
    (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_ICONG_TAC [`tLa:int`; `tda:int`; `tea:int`; `ts:int`; `tNa:int`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [JSM_ICONG_TAC [`tx1a:int`; `c * tF1`];
    JSM_ICONG_TAC [`tn1a:int`; `c * tF1`];
    JSM_ICONG_TAC [`tXa:int`; `c * tF1`];
    JSM_ICONG_TAC [`tNa:int`; `c * tF1`];
    JSM_ICONG_TAC [`tLa:int`; `tXa:int`; `c * tF1`; `&3 * x3 pow 2 - &3`]]);;

let JSM_PT_LEVEL1 = prove
 (`!P xa ya c x u tl tg tb tgg tll tX0 tX th tm tlm ts th2 th3
    tF1 tx1a tn1a tss tA0 tA1 tXa tda tea ts2 tsd tNa tLa.
     P = SOME(xa,ya) /\ P IN group_carrier p256_group /\
     ~((c == &0) (mod &p_256)) /\
     (x == xa * c pow 2) (mod &p_256) /\
     (u == &2 * ya * c pow 3) (mod &p_256) /\
     (tl == &3 * x pow 2 - &3 * c pow 4) (mod &p_256) /\
     (tg == u pow 2) (mod &p_256) /\
     (tb == tg * x) (mod &p_256) /\
     (tgg == tg pow 2) (mod &p_256) /\
     (tll == tl pow 2) (mod &p_256) /\
     (tX0 == tll - tb) (mod &p_256) /\
     (tX == tX0 - tb) (mod &p_256) /\
     (th == tX - tb) (mod &p_256) /\
     (tm == tb - tX) (mod &p_256) /\
     (tlm == tl * tm) (mod &p_256) /\
     (ts == tlm - tgg) (mod &p_256) /\
     (th2 == th pow 2) (mod &p_256) /\
     (th3 == th * th2) (mod &p_256) /\
     (tF1 == u * th) (mod &p_256) /\
     (tx1a == tb * th2) (mod &p_256) /\
     (tn1a == tgg * th3) (mod &p_256) /\
     (tss == ts pow 2) (mod &p_256) /\
     (tA0 == tss - tx1a) (mod &p_256) /\
     (tA1 == tA0 - tx1a) (mod &p_256) /\
     (tXa == tA1 - th3) (mod &p_256) /\
     (tda == tXa - tx1a) (mod &p_256) /\
     (tea == tda - th3) (mod &p_256) /\
     (ts2 == ts + ts) (mod &p_256) /\
     (tsd == ts2 * tda) (mod &p_256) /\
     (tNa == tsd + tn1a) (mod &p_256) /\
     (tLa == tda * tea + ts * tNa) (mod &p_256)
     ==> p256_jsm_pt (c * tF1) (group_zpow p256_group P (&1)) (tx1a,tn1a) /\
         p256_jsm_pt (c * tF1) (group_zpow p256_group P (-- &3)) (tXa,tNa) /\
         (tLa == &3 * tXa pow 2 - &3 * (c * tF1) pow 4) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `P:(int#int)option`)) THEN
  SUBGOAL_THEN `~(SOME(xa:int,ya) = group_id p256_group)` ASSUME_TAC THENL
   [REWRITE_TAC[P256_GROUP; option_DISTINCT]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP JSM_P256_Y_NZ) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JSM_P256_DOUBLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `group_zpow p256_group (SOME(xa,ya)) (&1) = SOME(xa,ya) /\
                group_zpow p256_group (SOME(xa,ya)) (&2) = SOME(xb,yb) /\
                group_zpow p256_group (SOME(xa,ya)) (&3) =
                group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `&2:int = &1 + &1`;
                INT_ARITH `&3:int = &1 + &1 + &1`] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(xb:int,yb:int)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(xb:int,yb) IN group_carrier p256_group` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(xb:int,yb:int)` &&
      can (term_match [] `group_zpow G P a = b`) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `&1:int`; `&2:int`; `xa:int`; `ya:int`;
                `xb:int`; `yb:int`] JSM_ZPOW_X_NE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`] JSM_P256_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x3:int` (X_CHOOSE_THEN `y3:int` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
    lhs(concl th) = `group_mul p256_group (SOME(xa:int,ya)) (SOME(xb,yb))`
    then ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `~((xb - xa == &0) (mod &p_256))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(xa:int = xb)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= xa /\ xa < &p_256 /\ &0 <= xb /\ xb < &p_256`
    MP_TAC THENL
     [UNDISCH_TAC `SOME(xa:int,ya) IN group_carrier p256_group` THEN
      UNDISCH_TAC `SOME(xb:int,yb) IN group_carrier p256_group` THEN
      REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_REDUCED_CONG th)]) THEN
    UNDISCH_TAC `(xb - xa == &0) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3 * x3 pow 2 - &3 == &2 * m * --y3 + (x3 - xa) * (x3 - xb)) (mod &p_256)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_CHORD_TAN THEN EXISTS_TAC `ya:int` THEN
    EXISTS_TAC `yb:int` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o
      check (fun th -> can (term_match [] `SOME(a:int,b) IN s`) (concl th)))) THEN
    SIMP_TAC[P256_HMB_P256_CURVE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`xa:int`; `ya:int`; `l:int`; `xb:int`; `yb:int`; `m:int`; `x3:int`;
    `y3:int`; `c:int`; `x:int`; `u:int`; `tl:int`; `tg:int`; `tb:int`;
    `tgg:int`; `tll:int`; `tX0:int`; `tX:int`; `th:int`; `tm:int`; `tlm:int`;
    `ts:int`; `th2:int`; `th3:int`; `tF1:int`; `tx1a:int`; `tn1a:int`;
    `tss:int`; `tA0:int`; `tA1:int`; `tXa:int`; `tda:int`; `tea:int`;
    `ts2:int`; `tsd:int`; `tNa:int`; `tLa:int`] JSM_LEVEL1_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((c * tF1 == &0) (mod &p_256))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c * tF1 == c * u * (xb - xa) * (c * u) pow 2) (mod &p_256)`
    (fun th -> MATCH_MP_TAC JSM_NZ_CONG THEN
               EXISTS_TAC (lhand(concl th)) THEN
               CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THENL
     [JSM_ICONG_TAC [`tF1:int`; `th:int`]; ALL_TAC] THEN
    SUBGOAL_THEN `~((u == &0) (mod &p_256))` ASSUME_TAC THENL
     [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `&2 * ya * c pow 3` THEN
      ASM_REWRITE_TAC[] THEN JSM_NZ_TAC;
      JSM_NZ_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p256_jsm_pt] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_NEG] THEN
  SUBGOAL_THEN `SOME(x3:int,y3) IN group_carrier p256_group` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x3:int,y3:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[JSM_P256_INV] THEN
  MAP_EVERY EXISTS_TAC [`x3:int`; `(--y3) rem &p_256`] THEN
  REWRITE_TAC[GSYM JSM_P256_INV] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MP_TAC(SPEC `--y3:int` JSM_CONG_REM) THEN
  UNDISCH_TAC `(tNa == &2 * --y3 * (c * tF1) pow 3) (mod &p_256)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The chain states: (X,N,Z,L,G) represents Q at the scale fs Z with its     *)
(* tangent numerator, and the routines start, dbltan, dbl, madd on states.   *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_state = new_definition
 `p256_jsm_state (fs:int) (Q:(int#int)option) (X:int,N:int,Z:int,L:int,G:int) <=>
    p256_jsm_pt (fs * Z) Q (X,N) /\
    (L == &3 * X pow 2 - &3 * (fs * Z) pow 4) (mod &p_256) /\
    (G == --(N pow 2)) (mod &p_256)`;;

(* The outputs of an unfolded let-chain f args = (v1,...,vk) (the last
   assumption of JSM_UNFOLD_TAC) against a hypothesis f args = (o1,...,ok)
   with variables o_i: substitute the o_i by the v_i. *)

let JSM_OUTPUTS_TAC =
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(MP_TAC o TRANS (SYM th) o check (fun th' ->
      is_eq(concl th') && lhs(concl th') = lhs(concl th)))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM));;

let JSM_STATE_DBLTAN = prove
 (`!fs P a x n z l g x' n' z' l' g'.
     P IN group_carrier p256_group /\
     p256_jsm_state fs (group_zpow p256_group P a) (x,n,z,l,g) /\
     p256_jsmp_dbltan x n z l g = (x',n',z',l',g')
     ==> p256_jsm_state fs (group_zpow p256_group P (-- &2 * a)) (x',n',z',l',g')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_state] THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_dbltan "" `p256_jsmp_dbltan x n z l g` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  SUBGOAL_THEN `(--dv == x * n pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dv:int`; `g:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dX == l pow 2 - &2 * --dv) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dX:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dD == dX - --dv) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dD:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dN == n pow 4 + &2 * l * dD) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dN:int`; `g:int`]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `fs * z:int`; `x:int`; `n:int`;
                `l:int`; `--dv:int`; `dX:int`; `dD:int`; `dN:int`; `dL:int`]
    JSM_PT_DOUBLE_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fs * dZ == (fs * z) * n) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dZ:int`]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`(fs * z) * n:int`; `dX:int`; `dN:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    UNDISCH_TAC `(fs * dZ == (fs * z) * n) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    JSM_ICONG_TAC [`dL:int`; `fs * dZ`]]);;

let JSM_STATE_DBL = prove
 (`!fs P a x n z l g x' n' z'.
     P IN group_carrier p256_group /\
     p256_jsm_state fs (group_zpow p256_group P a) (x,n,z,l,g) /\
     p256_jsmp_dbl x n z l g = (x',n',z')
     ==> p256_jsm_pt (fs * z') (group_zpow p256_group P (-- &2 * a)) (x',n')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_state] THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_dbl "" `p256_jsmp_dbl x n z l g` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  SUBGOAL_THEN `(--dv == x * n pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dv:int`; `g:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dX == l pow 2 - &2 * --dv) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dX:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dD == dX - --dv) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dD:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(dN == n pow 4 + &2 * l * dD) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`dN:int`; `g:int`]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `fs * z:int`; `x:int`; `n:int`;
                `l:int`; `--dv:int`; `dX:int`; `dD:int`; `dN:int`;
                `(l * dN + dD pow 2):int`]
    JSM_PT_DOUBLE_ZPOW) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN STRIP_TAC THEN
  MATCH_MP_TAC JSM_PT_CONG THEN
  MAP_EVERY EXISTS_TAC [`(fs * z) * n:int`; `dX:int`; `dN:int`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN JSM_ICONG_TAC [`dZ:int`]);;

let JSM_STATE_START = prove
 (`!fs Q xe ne l g.
     p256_jsm_pt fs Q (xe,ne) /\ p256_jsmp_start xe ne fs = (l,g)
     ==> p256_jsm_state fs Q (xe,ne,&1,l,g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_jsm_state] THEN
  JSM_UNFOLD_TAC p256_jsmp_start "" `p256_jsmp_start xe ne fs` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`fs:int`; `xe:int`; `ne:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL; INT_MUL_RID];
    SUBGOAL_THEN `(sst == xe pow 2 - fs pow 4) (mod &p_256)` ASSUME_TAC THENL
     [JSM_ICONG_TAC [`sst:int`; `ssa:int`; `ssb:int`; `ssf:int`]; ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_RID] THEN JSM_ICONG_TAC [`ssL:int`; `sst:int`];
    JSM_ICONG_TAC [`ssG:int`]]);;

let JSM_STATE_MADD = prove
 (`!fs P a b x n z xe ne X' N' Z' L' G'.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     p256_jsm_pt (fs * z) (group_zpow p256_group P a) (x,n) /\
     p256_jsm_pt fs (group_zpow p256_group P b) (xe,ne) /\
     ~((a - b == &0) (mod &n_256)) /\ ~((a + b == &0) (mod &n_256)) /\
     p256_jsmp_madd x n z xe ne = (X',N',Z',L',G')
     ==> p256_jsm_state fs (group_zpow p256_group P (--(a + b))) (X',N',Z',L',G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_jsm_state] THEN
  JSM_UNFOLD_TAC p256_jsmp_madd "" `p256_jsmp_madd x n z xe ne` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P a` `xr:int` `yr:int` THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P b` `xt:int` `yt:int` THEN
  SUBGOAL_THEN `SOME(xr:int,yr:int) IN group_carrier p256_group /\
                SOME(xt:int,yt:int) IN group_carrier p256_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `b:int`; `xr:int`; `yr:int`;
                `xt:int`; `yt:int`] JSM_ZPOW_X_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`xr:int`; `yr:int`; `xt:int`; `yt:int`] JSM_P256_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x3:int` (X_CHOOSE_THEN `y3:int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~((xt - xr == &0) (mod &p_256))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(xr:int = xt)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= xr /\ xr < &p_256 /\ &0 <= xt /\ xt < &p_256`
    MP_TAC THENL
     [UNDISCH_TAC `SOME(xr:int,yr:int) IN group_carrier p256_group` THEN
      UNDISCH_TAC `SOME(xt:int,yt:int) IN group_carrier p256_group` THEN
      REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_REDUCED_CONG th)]) THEN
    UNDISCH_TAC `(xt - xr == &0) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3 * x3 pow 2 - &3 == &2 * lam * --y3 + (x3 - xr) * (x3 - xt))
    (mod &p_256)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_CHORD_TAN THEN EXISTS_TAC `yr:int` THEN
    EXISTS_TAC `yt:int` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SOME(xr:int,yr:int) IN group_carrier p256_group` THEN
    UNDISCH_TAC `SOME(xt:int,yt:int) IN group_carrier p256_group` THEN
    SIMP_TAC[P256_HMB_P256_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mr == &2 * (yt - yr) * (fs * z) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(mzzz == z pow 3) (mod &p_256)` ASSUME_TAC THENL
     [JSM_ICONG_TAC [`mzzz:int`; `mzz:int`]; ALL_TAC] THEN
    SUBGOAL_THEN `(mt2 == &2 * yt * (fs * z) pow 3) (mod &p_256)`
    ASSUME_TAC THENL [JSM_ICONG_TAC [`mt2:int`; `ne:int`; `mzzz:int`];
                      ALL_TAC] THEN
    JSM_ICONG_TAC [`mr:int`; `mt2:int`; `n:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mR == (yt - yr) * (fs * z) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [JSM_CANCEL_TAC `&2:int` THENL
     [CONV_TAC(ONCE_DEPTH_CONV JSM_NUMCONG_CONV) THEN REWRITE_TAC[];
      JSM_ICONG_TAC [`&2 * mR`; `mr:int`]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`xr:int`; `yr:int`; `xt:int`; `yt:int`; `lam:int`; `x3:int`; `y3:int`;
    `fs:int`; `z:int`; `x:int`; `n:int`; `xe:int`; `ne:int`; `mzz:int`;
    `mt1:int`; `mh:int`; `mzzz:int`; `mhh:int`; `mt2:int`; `mr:int`;
    `mR:int`; `mV:int`; `mJ:int`; `mt3:int`; `mX1:int`; `mX2:int`; `mX:int`;
    `mw:int`; `mvv:int`; `mZ:int`; `mN:int`; `mL:int`] JSM_MADD_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((fs * mZ == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN
    EXISTS_TAC `(fs * z) * (xt - xr) * (fs * z) pow 2` THEN
    CONJ_TAC THENL [JSM_ICONG_TAC [`mZ:int`; `mh:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow p256_group P (--(a + b)) = SOME(x3,(--y3) rem &p_256) /\
    SOME(x3,(--y3) rem &p_256) IN group_carrier p256_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_ADD] THEN
    REWRITE_TAC[GSYM JSM_P256_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x3:int,y3:int)`)) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p256_jsm_pt] THEN
  MAP_EVERY EXISTS_TAC [`x3:int`; `(--y3) rem &p_256`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--y3:int` JSM_CONG_REM) THEN
  UNDISCH_TAC `(mN == &2 * --y3 * (fs * mZ) pow 3) (mod &p_256)` THEN
  CONV_TAC INTEGER_RULE);;

let JSM_MADD_ZERO = prove
 (`!fs P a b x n z xe ne X' N' Z' L' G'.
     P IN group_carrier p256_group /\
     p256_jsm_pt (fs * z) (group_zpow p256_group P a) (x,n) /\
     p256_jsm_pt fs (group_zpow p256_group P b) (xe,ne) /\
     group_zpow p256_group P a = group_inv p256_group (group_zpow p256_group P b) /\
     p256_jsmp_madd x n z xe ne = (X',N',Z',L',G')
     ==> (Z' == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_madd "" `p256_jsmp_madd x n z xe ne` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P a` `xr:int` `yr:int` THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P b` `xt:int` `yt:int` THEN
  SUBGOAL_THEN `xr:int = xt` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `group_zpow p256_group P a =
                 group_inv p256_group (group_zpow p256_group P b)` THEN
    ASM_REWRITE_TAC[JSM_P256_INV; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mt1 == xt * (fs * z) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mt1:int`; `xe:int`; `mzz:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mh == &0) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mh:int`; `mt1:int`; `x:int`]; ALL_TAC] THEN
  JSM_ICONG_TAC [`mZ:int`; `mh:int`]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for the table: distinct x at one scale, the conj tuple.           *)
(* ------------------------------------------------------------------------- *)

let JSM_PT_XDIFF_NZ = prove
 (`!P a b c X1 N1 X2 N2.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     ~((a - b == &0) (mod &n_256)) /\ ~((a + b == &0) (mod &n_256)) /\
     p256_jsm_pt c (group_zpow p256_group P a) (X1,N1) /\
     p256_jsm_pt c (group_zpow p256_group P b) (X2,N2)
     ==> ~((X1 - X2 == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P a` `x1:int` `y1:int` THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P b` `x2:int` `y2:int` THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `b:int`; `x1:int`; `y1:int`;
                `x2:int`; `y2:int`] JSM_ZPOW_X_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((x1 - x2 == &0) (mod &p_256))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x1:int = x2)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= x1 /\ x1 < &p_256 /\ &0 <= x2 /\ x2 < &p_256`
    MP_TAC THENL
     [SUBGOAL_THEN `SOME(x1:int,y1:int) IN group_carrier p256_group /\
                    SOME(x2:int,y2:int) IN group_carrier p256_group`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_REDUCED_CONG th)]) THEN
    UNDISCH_TAC `(x1 - x2 == &0) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `(x1 - x2) * c pow 2` THEN
  CONJ_TAC THENL [JSM_ICONG_TAC [`X1:int`; `X2:int`]; JSM_NZ_TAC]);;

let JSM_CONJ_TUPLE = prove
 (`!u v k xc xq nq.
     p256_jsmp_conj u v k xc xq nq =
     (p256_jsmp_conjxp u v k xc xq nq,p256_jsmp_conjnp u v k xc xq nq,
      p256_jsmp_conjxm u v k xc xq nq,p256_jsmp_conjnm u v k xc xq nq)`,
  REWRITE_TAC[p256_jsmp_conjxp; p256_jsmp_conjnp; p256_jsmp_conjxm;
              p256_jsmp_conjnm; o_THM; PAIR]);;

(* For the bindings v = p256_jsmp_conjxp args (and the three others with the
   same args) among the assumptions, the fact conj args = (v1,v2,v3,v4). *)

let JSM_CONJ_FACTS_TAC (asl,w) =
  let binds = filter (fun (_,th) ->
    let c = concl th in
    is_eq c && is_var(lhs c) &&
    (try fst(dest_const(fst(strip_comb(rhs c)))) = "p256_jsmp_conjxp"
     with Failure _ -> false)) asl in
  let find_bind f args =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && is_var(lhs c) &&
      (try let g,a = strip_comb(rhs c) in
           fst(dest_const g) = f && a = args
       with Failure _ -> false)) asl) in
  let facts = map (fun (_,th) ->
    let args = snd(strip_comb(rhs(concl th))) in
    let ths = map (fun f -> find_bind f args)
      ["p256_jsmp_conjxp"; "p256_jsmp_conjnp"; "p256_jsmp_conjxm";
       "p256_jsmp_conjnm"] in
    PURE_REWRITE_RULE (map SYM ths) (SPECL args JSM_CONJ_TUPLE)) binds in
  MAP_EVERY ASSUME_TAC facts (asl,w);;

let JSM_PT_SCALE = prove
 (`!c c' Q XN. p256_jsm_pt c Q XN /\ (c == c') (mod &p_256) ==> p256_jsm_pt c' Q XN`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC JSM_PT_CONG THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `p1:int`; `p2:int`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

(* ~(N == 0) and ~(c == 0) for every p256_jsm_pt c Q (X,N) among the assumptions. *)

let jsm_setify_thms ths =
  itlist (fun th acc -> if exists (fun t -> aconv (concl t) (concl th)) acc
                        then acc else th::acc) ths [];;

let JSM_PT_C_NZ = prove
 (`!c Q X N. p256_jsm_pt c Q (X,N) ==> ~((c == &0) (mod &p_256))`,
  SIMP_TAC[p256_jsm_pt]);;

let JSM_NZ_PTS_TAC (asl,w) =
  let pts = filter (fun (_,th) ->
    try fst(strip_comb(concl th)) = jsm_pt_const with Failure _ -> false) asl in
  let nzs = map (fun (_,th) -> MATCH_MP JSM_PT_N_NZ th) pts @
            map (fun (_,th) -> MATCH_MP JSM_PT_C_NZ th) pts in
  let new_ = filter (fun th ->
    not(exists (fun (_,a) -> aconv (concl a) (concl th)) asl)) nzs in
  MAP_EVERY ASSUME_TAC (jsm_setify_thms new_) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The table: from the input (x, y, z) of P = (xa, ya) with z invertible,    *)
(* the 32 entries (tx_j, tn_j) of the let-chain p256_jsmp_table are jP at the *)
(* common scale tF (generated by gen/mktablemath.py from gen/tprog.py).      *)
(* ------------------------------------------------------------------------- *)

let JSM_ZPOW_MUL_ADD = prove
 (`!P a b. P IN group_carrier p256_group
           ==> group_mul p256_group (group_zpow p256_group P a)
                 (group_zpow p256_group P b) = group_zpow p256_group P (a + b) /\
               group_mul p256_group (group_zpow p256_group P a)
                 (group_inv p256_group (group_zpow p256_group P b)) =
               group_zpow p256_group P (a - b) /\
               group_inv p256_group (group_zpow p256_group P a) =
               group_zpow p256_group P (--a)`,
  SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_NEG; INT_SUB] THEN
  SIMP_TAC[GSYM GROUP_ZPOW_NEG]);;

let JSM_TABLE_PT = time prove
 (`!P xa ya x y z tx1 tn1 tx3 tn3 tx5 tn5 tx7 tn7 tx9 tn9 tx11 tn11 tx13 tn13 tx15 tn15 tx17 tn17 tx19 tn19 tx21 tn21 tx23 tn23 tx25 tn25 tx27 tn27 tx29 tn29 tx31 tn31 tx33 tn33 tx35 tn35 tx37 tn37 tx39 tn39 tx41 tn41 tx43 tn43 tx45 tn45 tx47 tn47 tx49 tn49 tx51 tn51 tx53 tn53 tx55 tn55 tx57 tn57 tx59 tn59 tx61 tn61 tx63 tn63 tF.
     P = SOME(xa,ya) /\ P IN group_carrier p256_group /\
     ~((z == &0) (mod &p_256)) /\
     (x == xa * z pow 2) (mod &p_256) /\ (y == ya * z pow 3) (mod &p_256) /\
     p256_jsmp_table x y z = (tx1,tn1,tx3,tn3,tx5,tn5,tx7,tn7,tx9,tn9,tx11,tn11,tx13,tn13,tx15,tn15,tx17,tn17,tx19,tn19,tx21,tn21,tx23,tn23,tx25,tn25,tx27,tn27,tx29,tn29,tx31,tn31,tx33,tn33,tx35,tn35,tx37,tn37,tx39,tn39,tx41,tn41,tx43,tn43,tx45,tn45,tx47,tn47,tx49,tn49,tx51,tn51,tx53,tn53,tx55,tn55,tx57,tn57,tx59,tn59,tx61,tn61,tx63,tn63,tF)
     ==> ~((tF == &0) (mod &p_256)) /\
         p256_jsm_pt tF (group_zpow p256_group P (&1)) (tx1,tn1) /\
         p256_jsm_pt tF (group_zpow p256_group P (&3)) (tx3,tn3) /\
         p256_jsm_pt tF (group_zpow p256_group P (&5)) (tx5,tn5) /\
         p256_jsm_pt tF (group_zpow p256_group P (&7)) (tx7,tn7) /\
         p256_jsm_pt tF (group_zpow p256_group P (&9)) (tx9,tn9) /\
         p256_jsm_pt tF (group_zpow p256_group P (&11)) (tx11,tn11) /\
         p256_jsm_pt tF (group_zpow p256_group P (&13)) (tx13,tn13) /\
         p256_jsm_pt tF (group_zpow p256_group P (&15)) (tx15,tn15) /\
         p256_jsm_pt tF (group_zpow p256_group P (&17)) (tx17,tn17) /\
         p256_jsm_pt tF (group_zpow p256_group P (&19)) (tx19,tn19) /\
         p256_jsm_pt tF (group_zpow p256_group P (&21)) (tx21,tn21) /\
         p256_jsm_pt tF (group_zpow p256_group P (&23)) (tx23,tn23) /\
         p256_jsm_pt tF (group_zpow p256_group P (&25)) (tx25,tn25) /\
         p256_jsm_pt tF (group_zpow p256_group P (&27)) (tx27,tn27) /\
         p256_jsm_pt tF (group_zpow p256_group P (&29)) (tx29,tn29) /\
         p256_jsm_pt tF (group_zpow p256_group P (&31)) (tx31,tn31) /\
         p256_jsm_pt tF (group_zpow p256_group P (&33)) (tx33,tn33) /\
         p256_jsm_pt tF (group_zpow p256_group P (&35)) (tx35,tn35) /\
         p256_jsm_pt tF (group_zpow p256_group P (&37)) (tx37,tn37) /\
         p256_jsm_pt tF (group_zpow p256_group P (&39)) (tx39,tn39) /\
         p256_jsm_pt tF (group_zpow p256_group P (&41)) (tx41,tn41) /\
         p256_jsm_pt tF (group_zpow p256_group P (&43)) (tx43,tn43) /\
         p256_jsm_pt tF (group_zpow p256_group P (&45)) (tx45,tn45) /\
         p256_jsm_pt tF (group_zpow p256_group P (&47)) (tx47,tn47) /\
         p256_jsm_pt tF (group_zpow p256_group P (&49)) (tx49,tn49) /\
         p256_jsm_pt tF (group_zpow p256_group P (&51)) (tx51,tn51) /\
         p256_jsm_pt tF (group_zpow p256_group P (&53)) (tx53,tn53) /\
         p256_jsm_pt tF (group_zpow p256_group P (&55)) (tx55,tn55) /\
         p256_jsm_pt tF (group_zpow p256_group P (&57)) (tx57,tn57) /\
         p256_jsm_pt tF (group_zpow p256_group P (&59)) (tx59,tn59) /\
         p256_jsm_pt tF (group_zpow p256_group P (&61)) (tx61,tn61) /\
         p256_jsm_pt tF (group_zpow p256_group P (&63)) (tx63,tn63)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_table "v_" `p256_jsmp_table x y z` THEN
  JSM_OUTPUTS_TAC THEN
  JSM_CONJ_FACTS_TAC THEN
  JSM_OPCONGS_TAC THEN
  SUBGOAL_THEN `~(P = group_id p256_group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[P256_GROUP; option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tu == &2 * ya * z pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tu:int`; `y:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tz4 == z pow 4) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tz4:int`; `v_tz2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tl == &3 * x pow 2 - &3 * z pow 4) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tl:int`; `v_tl0:int`; `v_txx:int`; `v_tz4:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `xa:int`; `ya:int`; `z:int`; `x:int`;
    `v_tu:int`;
    `v_tl:int`;
    `v_tg:int`;
    `v_tb:int`;
    `v_tgg:int`;
    `v_tll:int`;
    `v_tX0:int`;
    `v_tX:int`;
    `v_th:int`;
    `v_tm:int`;
    `v_tlm:int`;
    `v_ts:int`;
    `v_th2:int`;
    `v_th3:int`;
    `v_tF1:int`;
    `v_tx1a:int`;
    `v_tn1a:int`;
    `v_tss:int`;
    `v_tA0:int`;
    `v_tA1:int`;
    `v_tXa:int`;
    `v_tda:int`;
    `v_tea:int`;
    `v_ts2:int`;
    `v_tsd:int`;
    `v_tNa:int`;
    `v_tLa:int`] JSM_PT_LEVEL1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `P = SOME(xa:int,ya:int)`)) THEN
  SUBGOAL_THEN `(v_tb0 == v_tXa * v_tNa pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tb0:int`; `v_tg0:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tX1 == v_tLa pow 2 - &2 * v_tb0) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tX1:int`; `v_tXb0:int`; `v_tq0:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tN1 == v_tNa pow 4 + &2 * v_tLa * v_tD0) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tN1:int`; `v_tg0:int`];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
   (SPECL [`P:(int#int)option`; `-- &3:int`; `z * v_tF1`; `v_tXa:int`; `v_tNa:int`; `v_tLa:int`; `v_tb0:int`; `v_tX1:int`; `v_tD0:int`;
           `v_tN1:int`; `v_tL1:int`] JSM_PT_DOUBLE_ZPOW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_CONG_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN `(v_tb1 == v_tX1 * v_tN1 pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tb1:int`; `v_tg1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tX2 == v_tL1 pow 2 - &2 * v_tb1) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tX2:int`; `v_tXb1:int`; `v_tq1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tN2 == v_tN1 pow 4 + &2 * v_tL1 * v_tD1) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tN2:int`; `v_tLD1:int`; `v_tLL1:int`; `v_tgg1:int`; `v_tg1:int`];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
   (SPECL [`P:(int#int)option`; `&6:int`; `(z * v_tF1) * v_tNa`; `v_tX1:int`; `v_tN1:int`; `v_tL1:int`; `v_tb1:int`; `v_tX2:int`; `v_tD1:int`;
           `v_tN2:int`; `v_tL2:int`] JSM_PT_DOUBLE_ZPOW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_CONG_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN `(v_tN1 pow 4 == v_tgg1) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tgg1:int`; `v_tg1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tNa) * v_tN1) (group_zpow p256_group P (&6)) (v_tb1,v_tgg1)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`((z * v_tF1) * v_tNa) * v_tN1`; `v_tb1:int`; `v_tN1 pow 4`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tb2 == v_tX2 * v_tN2 pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tb2:int`; `v_tg2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tX3 == v_tL2 pow 2 - &2 * v_tb2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tX3:int`; `v_tXb2:int`; `v_tq2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tN3 == v_tN2 pow 4 + &2 * v_tL2 * v_tD2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tN3:int`; `v_tg2:int`];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
   (SPECL [`P:(int#int)option`; `-- &12:int`; `((z * v_tF1) * v_tNa) * v_tN1`; `v_tX2:int`; `v_tN2:int`; `v_tL2:int`; `v_tb2:int`; `v_tX3:int`; `v_tD2:int`;
           `v_tN3:int`; `v_tL3:int`] JSM_PT_DOUBLE_ZPOW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_CONG_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN `(v_tb3 == v_tX3 * v_tN3 pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tb3:int`; `v_tg3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tX4 == v_tL3 pow 2 - &2 * v_tb3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tX4:int`; `v_tXb3:int`; `v_tq3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tN4 == v_tN3 pow 4 + &2 * v_tL3 * v_tD3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tN4:int`; `v_tLD3:int`; `v_tLL3:int`; `v_tgg3:int`; `v_tg3:int`];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)
   (SPECL [`P:(int#int)option`; `&24:int`; `(((z * v_tF1) * v_tNa) * v_tN1) * v_tN2`; `v_tX3:int`; `v_tN3:int`; `v_tL3:int`; `v_tb3:int`; `v_tX4:int`; `v_tD3:int`;
           `v_tN4:int`; `v_tL3 * v_tN4 + v_tD3 pow 2`] JSM_PT_DOUBLE_ZPOW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INT_CONG_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN `(v_tN3 pow 4 == v_tgg3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tgg3:int`; `v_tg3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) (group_zpow p256_group P (&24)) (v_tb3,v_tgg3)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3`; `v_tb3:int`; `v_tN3 pow 4`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  JSM_NZ_PTS_TAC THEN
  SUBGOAL_THEN `~((v_tq == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_tNa * v_tN1` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tq:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_te1 == v_tx1a * v_tq pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_te1:int`; `v_tqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tqqq == v_tq pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tqqq:int`; `v_tqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tu1 == v_tn1a * v_tq pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tu1:int`; `v_tqqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (&1)) (v_te1,v_tu1)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx1a:int`; `v_tn1a:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_te3 == v_tXa * v_tq pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_te3:int`; `v_tqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tqqq == v_tq pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tqqq:int`; `v_tqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tu3a == v_tNa * v_tq pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tu3a:int`; `v_tqqq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (-- &3)) (v_te3,v_tu3a)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tXa:int`; `v_tNa:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (&3)) (v_te3,v_tu3)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(z * v_tF1) * v_tq`; `group_zpow p256_group P (-- &3)`; `v_te3:int`; `v_tu3a:int`; `v_tu3:int`] JSM_PT_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(((z * v_tF1) * v_tNa) * v_tN1 == (z * v_tF1) * v_tq) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tq:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (&6)) (v_tb1,v_tgg1)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`((z * v_tF1) * v_tNa) * v_tN1`; `v_tb1:int`; `v_tgg1:int`] THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (-- &12)) (v_tX2,v_tN2)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`((z * v_tF1) * v_tNa) * v_tN1`; `v_tX2:int`; `v_tN2:int`] THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((z * v_tF1) * v_tq) (group_zpow p256_group P (&12)) (v_tX2,v_tu12)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(z * v_tF1) * v_tq`; `group_zpow p256_group P (-- &12)`; `v_tX2:int`; `v_tN2:int`; `v_tu12:int`] JSM_PT_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tb1 - v_te1 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&6:int`; `&1:int`; `(z * v_tF1) * v_tq`; `v_tgg1:int`; `v_tu1:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tH1 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_tb1 - v_te1` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tH1:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tX2 - v_te1 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&12:int`; `&1:int`; `(z * v_tF1) * v_tq`; `v_tu12:int`; `v_tu1:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tH2 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_tX2 - v_te1` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tH2:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tX2 - v_te3 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&12:int`; `&3:int`; `(z * v_tF1) * v_tq`; `v_tu12:int`; `v_tu3:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tH3 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_tX2 - v_te3` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tH3:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tvv == v_tH2 * (v_tN2 * v_tN3)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tvv:int`; `v_tmm:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tf0 == (v_tH1 * v_tH3) * (v_tH2 * (v_tN2 * v_tN3))) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tf0:int`; `v_taa:int`; `v_tvv:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tf == &2 * (v_tH1 * v_tH3) * (v_tH2 * v_tN2 * v_tN3)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tf:int`; `v_tf0:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tf == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `&2 * (v_tH1 * v_tH3) * (v_tH2 * v_tN2 * v_tN3)` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tf:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tr0 == v_tH2 * (v_tH1 * v_tH3)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tr0:int`; `v_taa:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tr == &2 * (v_tH2 * (v_tH1 * v_tH3))) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tr:int`; `v_tr0:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tr == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `&2 * (v_tH2 * (v_tH1 * v_tH3))` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tr:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tfff == v_tf pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tfff:int`; `v_tff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx1b == v_te1 * v_tf pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx1b:int`; `v_tff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn1b == v_tu1 * v_tf pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn1b:int`; `v_tfff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tq) * v_tf) (group_zpow p256_group P (&1)) (v_tx1b,v_tn1b)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_te1:int`; `v_tu1:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx3b == v_te3 * v_tf pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx3b:int`; `v_tff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn3b == v_tu3 * v_tf pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn3b:int`; `v_tfff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tq) * v_tf) (group_zpow p256_group P (&3)) (v_tx3b,v_tn3b)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_te3:int`; `v_tu3:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tc6 == v_tb1 * v_tf pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tc6:int`; `v_tff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tc12 == v_tX2 * v_tf pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tc12:int`; `v_tff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tl1 * &2 * (v_tb1 - v_te1) == v_tf) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tl1:int`; `v_tvv:int`; `v_tf:int`; `v_taa:int`; `v_tH1:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(z * v_tF1) * v_tq`; `v_tf:int`; `v_tl1:int`; `group_zpow p256_group P (&6)`; `group_zpow p256_group P (&1)`; `v_tb1:int`; `v_tgg1:int`; `v_te1:int`; `v_tu1:int`; `v_tc6:int`; `v_tx1b:int`; `v_tn1b:int`;
               `v_tx7b:int`; `v_tn7b:int`; `v_tx5b:int`; `v_tn5b:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tl2 * &2 * (v_tX2 - v_te1) == v_tf) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tl2:int`; `v_tmm:int`; `v_tf:int`; `v_taa:int`; `v_tH2:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(z * v_tF1) * v_tq`; `v_tf:int`; `v_tl2:int`; `group_zpow p256_group P (&12)`; `group_zpow p256_group P (&1)`; `v_tX2:int`; `v_tu12:int`; `v_te1:int`; `v_tu1:int`; `v_tc12:int`; `v_tx1b:int`; `v_tn1b:int`;
               `v_tx13b:int`; `v_tn13b:int`; `v_tx11b:int`; `v_tn11b:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tl3 * &2 * (v_tX2 - v_te3) == v_tf) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tl3:int`; `v_tvv:int`; `v_tf:int`; `v_taa:int`; `v_tH3:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(z * v_tF1) * v_tq`; `v_tf:int`; `v_tl3:int`; `group_zpow p256_group P (&12)`; `group_zpow p256_group P (&3)`; `v_tX2:int`; `v_tu12:int`; `v_te3:int`; `v_tu3:int`; `v_tc12:int`; `v_tx3b:int`; `v_tn3b:int`;
               `v_tx15b:int`; `v_tn15b:int`; `v_tx9b:int`; `v_tn9b:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `((((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) * v_tr == ((z * v_tF1) * v_tq) * v_tf) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tq:int`; `v_tr:int`; `v_tf:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_trrr == v_tr pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_trrr:int`; `v_trr:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_te24 == v_tb3 * v_tr pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_te24:int`; `v_trr:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tu24 == v_tgg3 * v_tr pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tu24:int`; `v_trrr:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) * v_tr) (group_zpow p256_group P (&24)) (v_te24,v_tu24)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tb3:int`; `v_tgg3:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tq) * v_tf) (group_zpow p256_group P (&24)) (v_te24,v_tu24)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`(((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) * v_tr`; `v_te24:int`; `v_tu24:int`] THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_te48 == v_tX4 * v_tr pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_te48:int`; `v_trr:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tu48a == v_tN4 * v_tr pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tu48a:int`; `v_trrr:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) * v_tr) (group_zpow p256_group P (-- &48)) (v_te48,v_tu48a)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tX4:int`; `v_tN4:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tq) * v_tf) (group_zpow p256_group P (-- &48)) (v_te48,v_tu48a)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`(((((z * v_tF1) * v_tNa) * v_tN1) * v_tN2) * v_tN3) * v_tr`; `v_te48:int`; `v_tu48a:int`] THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt (((z * v_tF1) * v_tq) * v_tf) (group_zpow p256_group P (&48)) (v_te48,v_tu48)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `group_zpow p256_group P (-- &48)`; `v_te48:int`; `v_tu48a:int`; `v_tu48:int`] JSM_PT_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  JSM_NZ_PTS_TAC THEN
  SUBGOAL_THEN `~((v_te24 - v_tx1b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&24:int`; `&1:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu24:int`; `v_tn1b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td0 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te24 - v_tx1b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td0:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te24 - v_tx3b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&24:int`; `&3:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu24:int`; `v_tn3b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td1 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te24 - v_tx3b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td1:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te24 - v_tx5b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&24:int`; `&5:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu24:int`; `v_tn5b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td2 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te24 - v_tx5b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td2:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te24 - v_tx7b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&24:int`; `&7:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu24:int`; `v_tn7b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td3 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te24 - v_tx7b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td3:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx1b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&1:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn1b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td4 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx1b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td4:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx3b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&3:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn3b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td5 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx3b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td5:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx5b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&5:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn5b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td6 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx5b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td6:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx7b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&7:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn7b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td7 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx7b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td7:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx9b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&9:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn9b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td8 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx9b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td8:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx11b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&11:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn11b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td9 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx11b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td9:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx13b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&13:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn13b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td10 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx13b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td10:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_te48 - v_tx15b == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `&48:int`; `&15:int`; `((z * v_tF1) * v_tq) * v_tf`; `v_tu48:int`; `v_tn15b:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; n_256] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_td11 == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `v_te48 - v_tx15b` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_td11:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta1 == v_td0 * v_td1) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta1:int`; `v_td0:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta2 == v_td0 * v_td1 * v_td2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta2:int`; `v_ta1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta3 == v_td0 * v_td1 * v_td2 * v_td3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta3:int`; `v_ta2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta4 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta4:int`; `v_ta3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta5 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta5:int`; `v_ta4:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta6 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta6:int`; `v_ta5:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta7 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta7:int`; `v_ta6:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta8 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta8:int`; `v_ta7:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta9 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta9:int`; `v_ta8:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta10 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta10:int`; `v_ta9:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta11 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta11:int`; `v_ta10:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tg3f == &2 * (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tg3f:int`; `v_ta11:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tg3f == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `&2 * (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tg3f:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs10 == v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs10:int`; `v_td11:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs9 == v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs9:int`; `v_tbs10:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs8 == v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs8:int`; `v_tbs9:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs7 == v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs7:int`; `v_tbs8:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs6 == v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs6:int`; `v_tbs7:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs5 == v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs5:int`; `v_tbs6:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs4 == v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs4:int`; `v_tbs5:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs3 == v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs3:int`; `v_tbs4:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs2 == v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs2:int`; `v_tbs3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs1 == v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs1:int`; `v_tbs2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tg3fff == v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tg3fff:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tc24 == v_te24 * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tc24:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tc48 == v_te48 * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tc48:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx1 == v_tx1b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx1:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn1 == v_tn1b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn1:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&1)) (v_tx1,v_tn1)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx1b:int`; `v_tn1b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx3 == v_tx3b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx3:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn3 == v_tn3b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn3:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&3)) (v_tx3,v_tn3)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx3b:int`; `v_tn3b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx5 == v_tx5b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx5:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn5 == v_tn5b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn5:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&5)) (v_tx5,v_tn5)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx5b:int`; `v_tn5b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx7 == v_tx7b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx7:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn7 == v_tn7b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn7:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&7)) (v_tx7,v_tn7)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx7b:int`; `v_tn7b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx9 == v_tx9b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx9:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn9 == v_tn9b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn9:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&9)) (v_tx9,v_tn9)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx9b:int`; `v_tn9b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx11 == v_tx11b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx11:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn11 == v_tn11b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn11:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&11)) (v_tx11,v_tn11)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx11b:int`; `v_tn11b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx13 == v_tx13b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx13:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn13 == v_tn13b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn13:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&13)) (v_tx13,v_tn13)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx13b:int`; `v_tn13b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tx15 == v_tx15b * v_tg3f pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tx15:int`; `v_tg3ff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tn15 == v_tn15b * v_tg3f pow 3) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tn15:int`; `v_tg3fff:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_jsm_pt ((((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (group_zpow p256_group P (&15)) (v_tx15,v_tn15)` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_PT_RESCALE THEN
    MAP_EVERY EXISTS_TAC [`v_tx15b:int`; `v_tn15b:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs1 == v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs1:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tbs1 * &2 * (v_te24 - v_tx1b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tbs1:int`; `v_td0:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tbs1:int`; `group_zpow p256_group P (&24)`; `group_zpow p256_group P (&1)`; `v_te24:int`; `v_tu24:int`; `v_tx1b:int`; `v_tn1b:int`; `v_tc24:int`; `v_tx1:int`; `v_tn1:int`;
               `v_tx25:int`; `v_tn25:int`; `v_tx23:int`; `v_tn23:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk1 == (v_td0) * (v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk1:int`; `v_td0:int`; `v_tbs2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk1 * &2 * (v_te24 - v_tx3b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk1:int`; `v_td1:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk1:int`; `group_zpow p256_group P (&24)`; `group_zpow p256_group P (&3)`; `v_te24:int`; `v_tu24:int`; `v_tx3b:int`; `v_tn3b:int`; `v_tc24:int`; `v_tx3:int`; `v_tn3:int`;
               `v_tx27:int`; `v_tn27:int`; `v_tx21:int`; `v_tn21:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk2 == (v_td0 * v_td1) * (v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk2:int`; `v_ta1:int`; `v_tbs3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk2 * &2 * (v_te24 - v_tx5b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk2:int`; `v_td2:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk2:int`; `group_zpow p256_group P (&24)`; `group_zpow p256_group P (&5)`; `v_te24:int`; `v_tu24:int`; `v_tx5b:int`; `v_tn5b:int`; `v_tc24:int`; `v_tx5:int`; `v_tn5:int`;
               `v_tx29:int`; `v_tn29:int`; `v_tx19:int`; `v_tn19:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk3 == (v_td0 * v_td1 * v_td2) * (v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk3:int`; `v_ta2:int`; `v_tbs4:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk3 * &2 * (v_te24 - v_tx7b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk3:int`; `v_td3:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk3:int`; `group_zpow p256_group P (&24)`; `group_zpow p256_group P (&7)`; `v_te24:int`; `v_tu24:int`; `v_tx7b:int`; `v_tn7b:int`; `v_tc24:int`; `v_tx7:int`; `v_tn7:int`;
               `v_tx31:int`; `v_tn31:int`; `v_tx17:int`; `v_tn17:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk4 == (v_td0 * v_td1 * v_td2 * v_td3) * (v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk4:int`; `v_ta3:int`; `v_tbs5:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk4 * &2 * (v_te48 - v_tx1b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk4:int`; `v_td4:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk4:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&1)`; `v_te48:int`; `v_tu48:int`; `v_tx1b:int`; `v_tn1b:int`; `v_tc48:int`; `v_tx1:int`; `v_tn1:int`;
               `v_tx49:int`; `v_tn49:int`; `v_tx47:int`; `v_tn47:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk5 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4) * (v_td6 * v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk5:int`; `v_ta4:int`; `v_tbs6:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk5 * &2 * (v_te48 - v_tx3b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk5:int`; `v_td5:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk5:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&3)`; `v_te48:int`; `v_tu48:int`; `v_tx3b:int`; `v_tn3b:int`; `v_tc48:int`; `v_tx3:int`; `v_tn3:int`;
               `v_tx51:int`; `v_tn51:int`; `v_tx45:int`; `v_tn45:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk6 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5) * (v_td7 * v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk6:int`; `v_ta5:int`; `v_tbs7:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk6 * &2 * (v_te48 - v_tx5b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk6:int`; `v_td6:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk6:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&5)`; `v_te48:int`; `v_tu48:int`; `v_tx5b:int`; `v_tn5b:int`; `v_tc48:int`; `v_tx5:int`; `v_tn5:int`;
               `v_tx53:int`; `v_tn53:int`; `v_tx43:int`; `v_tn43:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk7 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6) * (v_td8 * v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk7:int`; `v_ta6:int`; `v_tbs8:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk7 * &2 * (v_te48 - v_tx7b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk7:int`; `v_td7:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk7:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&7)`; `v_te48:int`; `v_tu48:int`; `v_tx7b:int`; `v_tn7b:int`; `v_tc48:int`; `v_tx7:int`; `v_tn7:int`;
               `v_tx55:int`; `v_tn55:int`; `v_tx41:int`; `v_tn41:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk8 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7) * (v_td9 * v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk8:int`; `v_ta7:int`; `v_tbs9:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk8 * &2 * (v_te48 - v_tx9b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk8:int`; `v_td8:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk8:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&9)`; `v_te48:int`; `v_tu48:int`; `v_tx9b:int`; `v_tn9b:int`; `v_tc48:int`; `v_tx9:int`; `v_tn9:int`;
               `v_tx57:int`; `v_tn57:int`; `v_tx39:int`; `v_tn39:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk9 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8) * (v_td10 * v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk9:int`; `v_ta8:int`; `v_tbs10:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk9 * &2 * (v_te48 - v_tx11b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk9:int`; `v_td9:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk9:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&11)`; `v_te48:int`; `v_tu48:int`; `v_tx11b:int`; `v_tn11b:int`; `v_tc48:int`; `v_tx11:int`; `v_tn11:int`;
               `v_tx59:int`; `v_tn59:int`; `v_tx37:int`; `v_tn37:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tk10 == (v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9) * (v_td11)) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk10:int`; `v_ta9:int`; `v_td11:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_tk10 * &2 * (v_te48 - v_tx13b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tk10:int`; `v_td10:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_tk10:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&13)`; `v_te48:int`; `v_tu48:int`; `v_tx13b:int`; `v_tn13b:int`; `v_tc48:int`; `v_tx13:int`; `v_tn13:int`;
               `v_tx61:int`; `v_tn61:int`; `v_tx35:int`; `v_tn35:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_ta10 == v_td0 * v_td1 * v_td2 * v_td3 * v_td4 * v_td5 * v_td6 * v_td7 * v_td8 * v_td9 * v_td10) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta10:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v_ta10 * &2 * (v_te48 - v_tx15b) == v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_ta10:int`; `v_td11:int`; `v_tg3f:int`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`((z * v_tF1) * v_tq) * v_tf`; `v_tg3f:int`; `v_ta10:int`; `group_zpow p256_group P (&48)`; `group_zpow p256_group P (&15)`; `v_te48:int`; `v_tu48:int`; `v_tx15b:int`; `v_tn15b:int`; `v_tc48:int`; `v_tx15:int`; `v_tn15:int`;
               `v_tx63:int`; `v_tn63:int`; `v_tx33:int`; `v_tn33:int`] JSM_PT_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `P IN group_carrier p256_group`
    then REWRITE_TAC[MATCH_MP JSM_ZPOW_MUL_ADD th] else NO_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v_tF == (((z * v_tF1) * v_tq) * v_tf) * v_tg3f) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tF:int`; `v_tF4:int`; `v_tF3:int`; `v_tF2:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v_tF == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_NZ_CONG THEN EXISTS_TAC `(((z * v_tF1) * v_tq) * v_tf) * v_tg3f` THEN CONJ_TAC THENL
     [JSM_ICONG_TAC [`v_tF:int`]; JSM_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((((z * v_tF1) * v_tq) * v_tf) * v_tg3f == v_tF) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`v_tF:int`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC JSM_PT_SCALE THEN EXISTS_TAC `(((z * v_tF1) * v_tq) * v_tf) * v_tg3f` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Machine-independent definitions of the windows, entries and digit bytes.  *)
(* ------------------------------------------------------------------------- *)


let p256_jsm_dbltan_t = define
 `p256_jsm_dbltan_t (x:int,n:int,z:int,l:int,g:int) = p256_jsm_dbltan x n z l g`;;

let p256_jsm_dbl_t = define
 `p256_jsm_dbl_t (x:int,n:int,z:int,l:int,g:int) = p256_jsm_dbl x n z l g`;;

let p256_jsm_madd_t = define
 `p256_jsm_madd_t (x:int,n:int,z:int) (xe:int,ne:int) = p256_jsm_madd x n z xe ne`;;

let p256_jsm_window = new_definition
 `p256_jsm_window (s:int#int#int#int#int) (e:int#int) =
    p256_jsm_madd_t (p256_jsm_dbl_t (p256_jsm_dbltan_t (p256_jsm_dbltan_t (p256_jsm_dbltan_t
      (p256_jsm_dbltan_t (p256_jsm_dbltan_t s)))))) e`;;

let p256_jsm_ent_x = new_definition
 `p256_jsm_ent_x E j = (E DIV 2 EXP (512 * j)) MOD 2 EXP 256`;;

let p256_jsm_ent_n = new_definition
 `p256_jsm_ent_n E j = (E DIV 2 EXP (512 * j + 256)) MOD 2 EXP 256`;;

let p256_jsm_byte = new_definition
 `p256_jsm_byte D j = (D DIV 2 EXP (8 * j)) MOD 256`;;

let p256_jsm_wentry = new_definition
 `p256_jsm_wentry E D j =
    (&(p256_jsm_ent_x E j):int,
     if 128 <= p256_jsm_byte D j
     then p256_jsm_neg (&(p256_jsm_ent_n E j)) else &(p256_jsm_ent_n E j))`;;

let p256_jsm_wst = define
 `p256_jsm_wst (s:int#int#int#int#int) E D k 0 = s /\
  p256_jsm_wst s E D k (SUC i) = p256_jsm_window (p256_jsm_wst s E D k i) (p256_jsm_wentry E D (k - 1 - i))`;;

let p256_jsm_digit_byte = new_definition
 `p256_jsm_digit_byte i h =
    (if h < 32 then 31 - h else h - 32) + (if ~((h < 32) <=> EVEN i) then 128 else 0)`;;

let p256_jsm_dpre = define
 `p256_jsm_dpre u 0 = 0 /\
  p256_jsm_dpre u (SUC i) =
    p256_jsm_dpre u i + 2 EXP (8 * i) * p256_jsm_digit_byte i ((u DIV 2 EXP (6 * i)) MOD 64)`;;

let JSM_DIGIT_STEP = prove
 (`!u i. p256_jsm_dpre u (i + 1) =
         p256_jsm_dpre u i + 2 EXP (8 * i) * p256_jsm_digit_byte i ((u DIV 2 EXP (6 * i)) MOD 64)`,
  REWRITE_TAC[GSYM ADD1; p256_jsm_dpre]);;

let JSM_DIGIT_BYTE_LT = prove
 (`!i x. p256_jsm_digit_byte i (x MOD 64) < 256`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`x:num`; `64`] MOD_LT_EQ) THEN
  REWRITE_TAC[p256_jsm_digit_byte] THEN ARITH_TAC);;

let JSM_BYTE_LT = prove
 (`!D j. p256_jsm_byte D j < 256`,
  REWRITE_TAC[p256_jsm_byte] THEN ARITH_TAC);;

let JSM_DIGITSUM_BOUND = prove
 (`!w k d. (!i. i < k ==> d i < 2 EXP w)
           ==> nsum {i | i < k} (\i. 2 EXP (w * i) * d i) < 2 EXP (w * k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_MULT] THEN
  MATCH_ACCEPT_TAC DIGITSUM_BOUND);;

let JSM_LIMB_DIGITSUM = prove
 (`!w k d n. (!i. i < k ==> d i < 2 EXP w) /\ n < k
             ==> limb w (nsum {i | i < k} (\i. 2 EXP (w * i) * d i)) n = d n`,
  SIMP_TAC[LIMB_DIGITSUM]);;

let JSM_LIMB8_SLICE = prove
 (`!X a m t.
     t < m
     ==> limb 8 ((X DIV 2 EXP (8 * a)) MOD 2 EXP (8 * m)) t = limb 8 X (a + t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[limb] THEN
  SUBGOAL_THEN `2 EXP (8 * m) = 2 EXP (8 * t) * 2 EXP (8 * (m - t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `MIN (8 * (m - t)) 8 = 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB]);;

let JSM_NUM_LIMB8_EQ = prove
 (`!X Y n. X < 2 EXP (8 * n) /\ Y < 2 EXP (8 * n) /\
           (!i. i < n ==> limb 8 X i = limb 8 Y i)
           ==> X = Y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`8`; `X:num`; `n:num`] DIGITSUM_WORKS_LIMB) THEN
  MP_TAC(SPECL [`8`; `Y:num`; `n:num`] DIGITSUM_WORKS_LIMB) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let p256_jsm_plane = new_definition
 `p256_jsm_plane TA b = nsum {e | e < 32} (\e. 2 EXP (8 * e) * limb 8 TA (64 * e + b))`;;

let p256_jsm_planes = new_definition
 `p256_jsm_planes TA = nsum {b | b < 64} (\b. 2 EXP (256 * b) * p256_jsm_plane TA b)`;;

let p256_jsm_idx = new_definition
 `p256_jsm_idx D j = limb 8 D j MOD 32`;;

let p256_jsm_selected = new_definition
 `p256_jsm_selected TA D =
    nsum {i | i < 2048}
     (\i. 2 EXP (8 * i) * limb 8 TA (64 * p256_jsm_idx D (i DIV 64) + i MOD 64))`;;

let JSM_PLANE_BOUND = prove
 (`!TA b. p256_jsm_plane TA b < 2 EXP 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_plane] THEN
  SUBST1_TAC(ARITH_RULE `256 = 8 * 32`) THEN
  MATCH_MP_TAC JSM_DIGITSUM_BOUND THEN REWRITE_TAC[LIMB_BOUND]);;

let JSM_PLANES_LIMB = prove
 (`!TA b. b < 64 ==> limb 256 (p256_jsm_planes TA) b = p256_jsm_plane TA b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_planes] THEN
  MATCH_MP_TAC JSM_LIMB_DIGITSUM THEN ASM_REWRITE_TAC[JSM_PLANE_BOUND]);;

let JSM_PLANE_LIMB = prove
 (`!TA b e. e < 32 ==> limb 8 (p256_jsm_plane TA b) e = limb 8 TA (64 * e + b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_plane] THEN
  MATCH_MP_TAC JSM_LIMB_DIGITSUM THEN ASM_REWRITE_TAC[LIMB_BOUND]);;

let JSM_SELECTED_BOUND = prove
 (`!TA D. p256_jsm_selected TA D < 2 EXP (8 * 2048)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_selected] THEN
  MATCH_MP_TAC JSM_DIGITSUM_BOUND THEN REWRITE_TAC[LIMB_BOUND]);;

let JSM_SELECTED_LIMB = prove
 (`!TA D i. i < 2048
            ==> limb 8 (p256_jsm_selected TA D) i =
                limb 8 TA (64 * p256_jsm_idx D (i DIV 64) + i MOD 64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_selected] THEN
  MATCH_MP_TAC JSM_LIMB_DIGITSUM THEN ASM_REWRITE_TAC[LIMB_BOUND]);;

let JSM_IDX_LT = prove
 (`!D j. p256_jsm_idx D j < 32`,
  REWRITE_TAC[p256_jsm_idx] THEN ARITH_TAC);;

let JSM_LIMB8_LT = prove
 (`!n i. limb 8 n i < 256`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`8`; `n:num`; `i:num`] LIMB_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let JSM_LIMB8_LIMB = prove
 (`!X m b t. t < m ==> limb 8 (limb (8 * m) X b) t = limb 8 X (m * b + t)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [limb] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  ASM_SIMP_TAC[JSM_LIMB8_SLICE]);;

(* ------------------------------------------------------------------------- *)
(* The let-chain matching engine JSM_LET_MATCH (a copy of COMB_LET_MATCH of  *)
(* x86/proofs/utils/p384_comb4_common.ml for the operations p256_jsm_<op>   *)
(* and p256_jsmp_<op>).                                                      *)
(* JSM_LET_MATCH def args facts, for def a let-chain definition (|- !... .   *)
(* f x1 .. xn = let ... in (...)), args the n actual int arguments in the    *)
(* order of x1 .. xn and facts a list of theorems among which the node facts *)
(* |- t = p256_jsm_<op> a1 .. (other theorems are ignored), proves           *)
(*   facts' |- f args = (t_1, ..., t_m)                                      *)
(* where t_i are the value terms of the outputs. One pass over the chain: a  *)
(* fact for each binding x = e is found by a keyed lookup (operator and      *)
(* operand names), retried modulo the equalities the facts imply.            *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_glue_ops =
  ["p256_jsm_add"; "p256_jsm_sub"; "p256_jsm_neg"; "p256_jsm_mul";
   "p256_jsm_sqr"; "p256_jsm_half"; "p256_jsm_triple"; "p256_jsm_dot";
   "p256_jsm_dotsq"; "p256_jsm_sqr2dot"; "p256_jsm_sqrplus";
   "p256_jsm_negsqr"; "p256_jsm_lazyadd"; "p256_jsm_conjxp";
   "p256_jsm_conjnp"; "p256_jsm_conjxm"; "p256_jsm_conjnm";
   "p256_jsmp_add"; "p256_jsmp_sub"; "p256_jsmp_neg"; "p256_jsmp_mul";
   "p256_jsmp_sqr"; "p256_jsmp_half"; "p256_jsmp_triple"; "p256_jsmp_dot";
   "p256_jsmp_dotsq"; "p256_jsmp_sqr2dot"; "p256_jsmp_sqrplus";
   "p256_jsmp_negsqr"; "p256_jsmp_lazyadd"; "p256_jsmp_conjxp";
   "p256_jsmp_conjnp"; "p256_jsmp_conjxm"; "p256_jsmp_conjnm"];;

let p256_jsm_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p256_jsm_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p256_jsm_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p256_jsm_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p256_jsm_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p256_jsm_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p256_jsm_is_opapp r && not (p256_jsm_is_opapp l) then th :: acc
    else if p256_jsm_is_opapp l && not (p256_jsm_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p256_jsm_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p256_jsm_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p256_jsm_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p256_jsm_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p256_jsm_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p256_jsm_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p256_jsm_op_congr find e e0 in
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

let p256_jsm_glue_fallbacks = ref 0;;

let JSM_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    (* the quantifier order of a definition is not its argument order *)
    let dth = SPEC_ALL def in
    let vs = snd(strip_comb(lhs(concl dth))) in
    if length vs <> length args then
      failwith ("JSM_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "JSM_LET_MATCH: arguments do not fit the definition" in
    let facts = p256_jsm_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p256_jsm_op_key e) (e, th)) (rev facts);
    let cl = lazy (p256_jsm_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p256_jsm_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p256_jsm_canon find e) in
          let th = TRANS th0 (p256_jsm_op_congr find e0 e) in
          (incr p256_jsm_glue_fallbacks; th)
      with Failure _ | Not_found ->
        failwith ("JSM_LET_MATCH: no node fact for binding " ^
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
(* From the Montgomery domain to the plain one: the decoding p256_jsm_dec    *)
(* (x to x / 2^256 mod p_256) maps each operation p256_jsm_<op> to           *)
(* p256_jsmp_<op> of the decoded operands (exactly: both sides are reduced), *)
(* and so each let-chain of the code to the plain chain of the decoded       *)
(* inputs (JSM_TRANSFER_TAC: the Montgomery chain is unfolded with its nodes *)
(* named, each node is decoded, and the plain chain is matched against the   *)
(* decoded nodes by JSM_LET_MATCH).                                          *)
(* ------------------------------------------------------------------------- *)

let JSM_DEC_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_jsm_dec; p256_jsm_add; p256_jsm_sub; p256_jsm_neg;
              p256_jsm_mul; p256_jsm_sqr; p256_jsm_half; p256_jsm_triple;
              p256_jsm_dot; p256_jsm_dotsq; p256_jsm_sqr2dot; p256_jsm_sqrplus;
              p256_jsm_negsqr; p256_jsm_lazyadd;
              p256_jsmp_add; p256_jsmp_sub; p256_jsmp_neg;
              p256_jsmp_mul; p256_jsmp_sqr; p256_jsmp_half; p256_jsmp_triple;
              p256_jsmp_dot; p256_jsmp_dotsq; p256_jsmp_sqr2dot; p256_jsmp_sqrplus;
              p256_jsmp_negsqr; p256_jsmp_lazyadd] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT COND_CASES_TAC THEN
  W(fun (asl,w) ->
    let rems = setify(find_terms (fun t ->
      is_comb t && is_comb(rator t) &&
      (try fst(dest_const(rator(rator t))) = "rem" with Failure _ -> false)) w) in
    MAP_EVERY (fun t -> MP_TAC(SPECL [lhand t; rand t] INT_REM_MOD_SELF)) rems) THEN
  CONV_TAC INTEGER_RULE;;

let JSM_DEC_OPS = prove
 (`(!a b. p256_jsm_dec (p256_jsm_add a b) =
          p256_jsmp_add (p256_jsm_dec a) (p256_jsm_dec b)) /\
   (!a b. p256_jsm_dec (p256_jsm_sub a b) =
          p256_jsmp_sub (p256_jsm_dec a) (p256_jsm_dec b)) /\
   (!a. p256_jsm_dec (p256_jsm_neg a) = p256_jsmp_neg (p256_jsm_dec a)) /\
   (!a b. p256_jsm_dec (p256_jsm_mul a b) =
          p256_jsmp_mul (p256_jsm_dec a) (p256_jsm_dec b)) /\
   (!a. p256_jsm_dec (p256_jsm_sqr a) = p256_jsmp_sqr (p256_jsm_dec a)) /\
   (!a. p256_jsm_dec (p256_jsm_half a) = p256_jsmp_half (p256_jsm_dec a)) /\
   (!a. p256_jsm_dec (p256_jsm_triple a) = p256_jsmp_triple (p256_jsm_dec a)) /\
   (!a b c d. p256_jsm_dec (p256_jsm_dot a b c d) =
              p256_jsmp_dot (p256_jsm_dec a) (p256_jsm_dec b)
                            (p256_jsm_dec c) (p256_jsm_dec d)) /\
   (!a b c. p256_jsm_dec (p256_jsm_dotsq a b c) =
            p256_jsmp_dotsq (p256_jsm_dec a) (p256_jsm_dec b) (p256_jsm_dec c)) /\
   (!a b c. p256_jsm_dec (p256_jsm_sqr2dot a b c) =
            p256_jsmp_sqr2dot (p256_jsm_dec a) (p256_jsm_dec b) (p256_jsm_dec c)) /\
   (!a b. p256_jsm_dec (p256_jsm_sqrplus a b) =
          p256_jsmp_sqrplus (p256_jsm_dec a) (p256_jsm_dec b)) /\
   (!a. p256_jsm_dec (p256_jsm_negsqr a) = p256_jsmp_negsqr (p256_jsm_dec a)) /\
   (!a b. p256_jsm_dec (p256_jsm_lazyadd a b) =
          p256_jsmp_lazyadd (p256_jsm_dec a) (p256_jsm_dec b))`,
  REPEAT CONJ_TAC THEN JSM_DEC_TAC);;

(* The decoded node facts: from |- v = p256_jsm_<op> args (an abbreviation
   of the unfolded Montgomery chain), |- p256_jsmp_<op> (dec args) = dec v. *)

let jsm_dec_ops = ref (CONJUNCTS JSM_DEC_OPS);;

let JSM_DEC_NODE_RULE th =
  let th1 = AP_TERM `p256_jsm_dec` th in
  SYM(CONV_RULE(RAND_CONV(GEN_REWRITE_CONV I (!jsm_dec_ops))) th1);;

(* Goal: !args outs. M args = (o1,...,ok) ==> P (dec args) = (dec o1,...),
   for M a Montgomery chain and P the plain chain of the same program. *)

let JSM_TRANSFER_TAC mdef pdef =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ath ->
    let mtm = lhs(concl ath) in
    let margs = snd(strip_comb mtm) in
    JSM_UNFOLD_TAC mdef "m_" mtm THEN
    FIRST_X_ASSUM(fun th ->
      if not(is_eq(concl th)) || lhs(concl th) <> mtm then failwith "" else
      let eqs = CONJUNCTS(REWRITE_RULE[PAIR_EQ] (TRANS (SYM th) ath)) in
      REWRITE_TAC(map SYM eqs)) THEN
    ASSUM_LIST(fun ths ->
      let nfs = mapfilter JSM_DEC_NODE_RULE ths in
      ACCEPT_TAC(JSM_LET_MATCH pdef
        (map (fun a -> mk_comb(`p256_jsm_dec`,a)) margs) nfs)));;

(* conj, and its projections (the table's nodes) *)

let JSM_TRANSFER_CONJ = prove
 (`!u v k xc xq nq x1 n1 x2 n2.
     p256_jsm_conj u v k xc xq nq = (x1,n1,x2,n2)
     ==> p256_jsmp_conj (p256_jsm_dec u) (p256_jsm_dec v) (p256_jsm_dec k)
                        (p256_jsm_dec xc) (p256_jsm_dec xq) (p256_jsm_dec nq) =
         (p256_jsm_dec x1,p256_jsm_dec n1,p256_jsm_dec x2,p256_jsm_dec n2)`,
  JSM_TRANSFER_TAC p256_jsm_conj p256_jsmp_conj);;

let JSM_DEC_CONJS = prove
 (`(!u v k xc xq nq.
      p256_jsm_dec (p256_jsm_conjxp u v k xc xq nq) =
      p256_jsmp_conjxp (p256_jsm_dec u) (p256_jsm_dec v) (p256_jsm_dec k)
                       (p256_jsm_dec xc) (p256_jsm_dec xq) (p256_jsm_dec nq)) /\
   (!u v k xc xq nq.
      p256_jsm_dec (p256_jsm_conjnp u v k xc xq nq) =
      p256_jsmp_conjnp (p256_jsm_dec u) (p256_jsm_dec v) (p256_jsm_dec k)
                       (p256_jsm_dec xc) (p256_jsm_dec xq) (p256_jsm_dec nq)) /\
   (!u v k xc xq nq.
      p256_jsm_dec (p256_jsm_conjxm u v k xc xq nq) =
      p256_jsmp_conjxm (p256_jsm_dec u) (p256_jsm_dec v) (p256_jsm_dec k)
                       (p256_jsm_dec xc) (p256_jsm_dec xq) (p256_jsm_dec nq)) /\
   (!u v k xc xq nq.
      p256_jsm_dec (p256_jsm_conjnm u v k xc xq nq) =
      p256_jsmp_conjnm (p256_jsm_dec u) (p256_jsm_dec v) (p256_jsm_dec k)
                       (p256_jsm_dec xc) (p256_jsm_dec xq) (p256_jsm_dec nq))`,
  REWRITE_TAC[p256_jsm_conjxp; p256_jsm_conjnp; p256_jsm_conjxm; p256_jsm_conjnm;
              p256_jsmp_conjxp; p256_jsmp_conjnp; p256_jsmp_conjxm;
              p256_jsmp_conjnm; o_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(fun (asl,w) ->
    let c = find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
                                    "p256_jsm_conj" with Failure _ -> false) w in
    let args = snd(strip_comb c) in
    MP_TAC(SPECL (args @ [mk_comb(`FST:int#int#int#int->int`,c);
                          mk_comb(`FST:int#int#int->int`,
                                  mk_comb(`SND:int#int#int#int->int#int#int`,c));
                          mk_comb(`FST:int#int->int`,
                                  mk_comb(`SND:int#int#int->int#int`,
                                          mk_comb(`SND:int#int#int#int->int#int#int`,c)));
                          mk_comb(`SND:int#int->int`,
                                  mk_comb(`SND:int#int#int->int#int`,
                                          mk_comb(`SND:int#int#int#int->int#int#int`,c)))])
                 JSM_TRANSFER_CONJ)) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

jsm_dec_ops := !jsm_dec_ops @ CONJUNCTS JSM_DEC_CONJS;;

(* The other let-chains of the code. *)

let JSM_TRANSFER_START = prove
 (`!xe ne fs l g.
     p256_jsm_start xe ne fs = (l,g)
     ==> p256_jsmp_start (p256_jsm_dec xe) (p256_jsm_dec ne) (p256_jsm_dec fs) =
         (p256_jsm_dec l,p256_jsm_dec g)`,
  JSM_TRANSFER_TAC p256_jsm_start p256_jsmp_start);;

let JSM_TRANSFER_DBLTAN = prove
 (`!x n z l g X N Z L G.
     p256_jsm_dbltan x n z l g = (X,N,Z,L,G)
     ==> p256_jsmp_dbltan (p256_jsm_dec x) (p256_jsm_dec n) (p256_jsm_dec z)
                          (p256_jsm_dec l) (p256_jsm_dec g) =
         (p256_jsm_dec X,p256_jsm_dec N,p256_jsm_dec Z,p256_jsm_dec L,
          p256_jsm_dec G)`,
  JSM_TRANSFER_TAC p256_jsm_dbltan p256_jsmp_dbltan);;

let JSM_TRANSFER_DBL = prove
 (`!x n z l g X N Z.
     p256_jsm_dbl x n z l g = (X,N,Z)
     ==> p256_jsmp_dbl (p256_jsm_dec x) (p256_jsm_dec n) (p256_jsm_dec z)
                       (p256_jsm_dec l) (p256_jsm_dec g) =
         (p256_jsm_dec X,p256_jsm_dec N,p256_jsm_dec Z)`,
  JSM_TRANSFER_TAC p256_jsm_dbl p256_jsmp_dbl);;

let JSM_TRANSFER_MADD = prove
 (`!x n z xe ne X N Z L G.
     p256_jsm_madd x n z xe ne = (X,N,Z,L,G)
     ==> p256_jsmp_madd (p256_jsm_dec x) (p256_jsm_dec n) (p256_jsm_dec z)
                        (p256_jsm_dec xe) (p256_jsm_dec ne) =
         (p256_jsm_dec X,p256_jsm_dec N,p256_jsm_dec Z,p256_jsm_dec L,
          p256_jsm_dec G)`,
  JSM_TRANSFER_TAC p256_jsm_madd p256_jsmp_madd);;

let JSM_TRANSFER_TABLE = time prove
 (let outs = flat(map (fun j -> ["tx" ^ string_of_int j; "tn" ^ string_of_int j])
                      (1--32 |> map (fun i -> 2 * i - 1))) @ ["tF"] in
  let dec v = "p256_jsm_dec " ^ v in
  parse_term
   ("!x y z " ^ String.concat " " outs ^ ".\n" ^
    "  p256_jsm_table x y z = (" ^ String.concat "," outs ^ ")\n" ^
    "  ==> p256_jsmp_table (p256_jsm_dec x) (p256_jsm_dec y) (p256_jsm_dec z) =\n" ^
    "      (" ^ String.concat "," (map dec outs) ^ ")"),
  JSM_TRANSFER_TAC p256_jsm_table p256_jsmp_table);;

(* The tuple forms of the routines dbltan, dbl and madd, the windows and the
   entries over the plain operations, and the decoding of tuples. *)

let p256_jsm_dec5 = define
 `p256_jsm_dec5 (x:int,n:int,z:int,l:int,g:int) =
    (p256_jsm_dec x,p256_jsm_dec n,p256_jsm_dec z,p256_jsm_dec l,p256_jsm_dec g)`;;

let p256_jsm_dec3 = define
 `p256_jsm_dec3 (x:int,n:int,z:int) = (p256_jsm_dec x,p256_jsm_dec n,p256_jsm_dec z)`;;

let p256_jsm_dec2 = define
 `p256_jsm_dec2 (x:int,n:int) = (p256_jsm_dec x,p256_jsm_dec n)`;;

let p256_jsmp_dbltan_t = define
 `p256_jsmp_dbltan_t (x:int,n:int,z:int,l:int,g:int) = p256_jsmp_dbltan x n z l g`;;

let p256_jsmp_dbl_t = define
 `p256_jsmp_dbl_t (x:int,n:int,z:int,l:int,g:int) = p256_jsmp_dbl x n z l g`;;

let p256_jsmp_madd_t = define
 `p256_jsmp_madd_t (x:int,n:int,z:int) (xe:int,ne:int) = p256_jsmp_madd x n z xe ne`;;

let p256_jsmp_window = new_definition
 `p256_jsmp_window (s:int#int#int#int#int) (e:int#int) =
    p256_jsmp_madd_t (p256_jsmp_dbl_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t
      (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t s)))))) e`;;

let p256_jsmp_wentry = new_definition
 `p256_jsmp_wentry E D j =
    (p256_jsm_dec(&(p256_jsm_ent_x E j)),
     if 128 <= p256_jsm_byte D j
     then p256_jsmp_neg (p256_jsm_dec(&(p256_jsm_ent_n E j)))
     else p256_jsm_dec(&(p256_jsm_ent_n E j)))`;;

let p256_jsmp_wst = define
 `p256_jsmp_wst (s:int#int#int#int#int) E D k 0 = s /\
  p256_jsmp_wst s E D k (SUC i) =
    p256_jsmp_window (p256_jsmp_wst s E D k i) (p256_jsmp_wentry E D (k - 1 - i))`;;

let JSM_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let JSM_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let JSM_DEC5_DBLTAN = prove
 (`!s. p256_jsm_dec5 (p256_jsm_dbltan_t s) = p256_jsmp_dbltan_t (p256_jsm_dec5 s)`,
  REWRITE_TAC[FORALL_PAIR_THM; p256_jsm_dbltan_t; p256_jsmp_dbltan_t; p256_jsm_dec5] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `n:int`; `z:int`; `l:int`; `g:int`] THEN
  MP_TAC(SPEC `p256_jsm_dbltan x n z l g` JSM_TUPLE5) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p256_jsm_dec5] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC JSM_TRANSFER_DBLTAN THEN ASM_REWRITE_TAC[]);;

let JSM_DEC3_DBL = prove
 (`!s. p256_jsm_dec3 (p256_jsm_dbl_t s) = p256_jsmp_dbl_t (p256_jsm_dec5 s)`,
  REWRITE_TAC[FORALL_PAIR_THM; p256_jsm_dbl_t; p256_jsmp_dbl_t; p256_jsm_dec5] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `n:int`; `z:int`; `l:int`; `g:int`] THEN
  MP_TAC(SPEC `p256_jsm_dbl x n z l g` JSM_TUPLE3) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p256_jsm_dec3] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC JSM_TRANSFER_DBL THEN ASM_REWRITE_TAC[]);;

let JSM_DEC5_MADD = prove
 (`!t e. p256_jsm_dec5 (p256_jsm_madd_t t e) =
         p256_jsmp_madd_t (p256_jsm_dec3 t) (p256_jsm_dec2 e)`,
  REWRITE_TAC[FORALL_PAIR_THM; p256_jsm_madd_t; p256_jsmp_madd_t; p256_jsm_dec3;
              p256_jsm_dec2] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`] THEN
  MP_TAC(SPEC `p256_jsm_madd x n z xe ne` JSM_TUPLE5) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p256_jsm_dec5] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC JSM_TRANSFER_MADD THEN ASM_REWRITE_TAC[]);;

let JSM_DEC5_WINDOW = prove
 (`!s e. p256_jsm_dec5 (p256_jsm_window s e) =
         p256_jsmp_window (p256_jsm_dec5 s) (p256_jsm_dec2 e)`,
  REWRITE_TAC[p256_jsm_window; p256_jsmp_window; JSM_DEC5_MADD; JSM_DEC3_DBL;
              JSM_DEC5_DBLTAN]);;

let JSM_DEC2_WENTRY = prove
 (`!E D j. p256_jsm_dec2 (p256_jsm_wentry E D j) = p256_jsmp_wentry E D j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_wentry; p256_jsmp_wentry] THEN
  COND_CASES_TAC THEN REWRITE_TAC[p256_jsm_dec2; JSM_DEC_OPS]);;

let JSM_DEC5_WST = prove
 (`!s E D k i. p256_jsm_dec5 (p256_jsm_wst s E D k i) =
               p256_jsmp_wst (p256_jsm_dec5 s) E D k i`,
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[p256_jsm_wst; p256_jsmp_wst; JSM_DEC5_WINDOW; JSM_DEC2_WENTRY]);;

(* The representation of the specification (Montgomery-Jacobian). *)

let represents_p256 = new_definition
 `represents_p256 P (x,y,z) <=>
        x < p_256 /\ y < p_256 /\ z < p_256 /\
        weierstrass_of_jacobian (integer_mod_ring p_256)
         (tripled (montgomery_decode (256,p_256)) (x,y,z)) = P`;;

(* ------------------------------------------------------------------------- *)
(* represents_p256 (Montgomery-Jacobian) from and to congruences of the      *)
(* decoded coordinates (after V4B's lemmas for the plain representation).    *)
(* ------------------------------------------------------------------------- *)

let JSM_FDIV = prove
 (`!f a b c:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(b = ring_0 f) /\ ring_mul f b c = a
        ==> ring_div f a b = c`,
  FIELD_TAC);;

let JSM_FDIV_MUL = prove
 (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
             ~(b = ring_0 f)
             ==> ring_mul f b (ring_div f a b) = a`,
  FIELD_TAC);;

let JSM_P256_NZ = prove
 (`~(p_256 = 0) /\ 0 < p_256`,
  REWRITE_TAC[p_256] THEN ARITH_TAC);;

let JSM_DEC_RANGE = prove
 (`!x. &0 <= p256_jsm_dec x /\ p256_jsm_dec x < &p_256`,
  GEN_TAC THEN REWRITE_TAC[p256_jsm_dec] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ; INT_OF_NUM_LT;
              JSM_P256_NZ]);;

let JSM_DEC_CONG = prove
 (`!x. (p256_jsm_dec x == &(inverse_mod p_256 (2 EXP 256)) * x) (mod &p_256)`,
  REWRITE_TAC[p256_jsm_dec; INT_REM_MOD_SELF]);;

let JSM_MONTDEC = prove
 (`!x. montgomery_decode (256,p_256) x = p256_jsm_dec(&x)`,
  REWRITE_TAC[montgomery_decode; p256_jsm_dec; INT_OF_NUM_MUL]);;

let JSM_REM_ZERO_CONG = prove
 (`!a. a rem &p_256 = &0 <=> (a == &0) (mod &p_256)`,
  GEN_TAC THEN MP_TAC(SPECL [`a:int`; `&0:int`; `&p_256:int`] INT_REM_EQ) THEN
  REWRITE_TAC[INT_REM_ZERO]);;

let JSM_REDUCED_EQ = prove
 (`!a b. &0 <= a /\ a < &p_256 /\ &0 <= b /\ b < &p_256 /\
         (a == b) (mod &p_256) ==> a = b`,
  MESON_TAC[JSM_REDUCED_CONG]);;

let JSM_REM_EQ_INT = prove
 (`!a w. &0 <= w /\ w < &p_256 /\ (a == w) (mod &p_256) ==> a rem &p_256 = w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `w rem &p_256` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[INT_REM_EQ]; MATCH_MP_TAC INT_REM_LT] THEN
  ASM_REWRITE_TAC[]);;

let JSM_REM_CONG_EQ = prove
 (`!a b. a rem &p_256 = b ==> (b == a) (mod &p_256)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let JSM_NUM_CONG_ZERO = prove
 (`!z. z < p_256 ==> ((&z == &0) (mod &p_256) <=> z = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&z:int`; `&0:int`] JSM_REDUCED_CONG) THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_LE_REFL; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p_256] THEN ARITH_TAC);;

let JSM_MI_CONG = prove
 (`(&(inverse_mod p_256 (2 EXP 256)) * &2 pow 256 == &1:int) (mod &p_256)`,
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let JSM_DEC_ZERO = prove
 (`!z. z < p_256 ==> (p256_jsm_dec(&z) = &0 <=> z = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_dec; JSM_REM_ZERO_CONG] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&z:int == &0) (mod &p_256)` MP_TAC THENL
     [MP_TAC JSM_MI_CONG THEN
      UNDISCH_TAC `(&(inverse_mod p_256 (2 EXP 256)) * &z == &0) (mod &p_256)` THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[JSM_NUM_CONG_ZERO]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RZERO; INT_CONG_REFL]]);;

let JSM_REPRESENTS_OUT = prove
 (`!xa ya X Y Z xo yo zo.
     SOME(xa,ya) IN group_carrier p256_group /\
     X < p_256 /\ Y < p_256 /\ Z < p_256 /\
     (p256_jsm_dec(&X) == xo) (mod &p_256) /\
     (p256_jsm_dec(&Y) == yo) (mod &p_256) /\
     (p256_jsm_dec(&Z) == zo) (mod &p_256) /\ ~((zo == &0) (mod &p_256)) /\
     (xo == xa * zo pow 2) (mod &p_256) /\ (yo == ya * zo pow 3) (mod &p_256)
     ==> represents_p256 (SOME(xa,ya)) (X,Y,Z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_HMB_P256_CURVE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[represents_p256; tripled; JSM_MONTDEC] THEN
  MAP_EVERY (fun v -> MP_TAC(SPEC v JSM_DEC_RANGE))
   [`&X:int`; `&Y:int`; `&Z:int`] THEN
  MAP_EVERY ABBREV_TAC
   [`dX = p256_jsm_dec(&X)`; `dY = p256_jsm_dec(&Y)`; `dZ = p256_jsm_dec(&Z)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(dZ:int = ring_0 (integer_mod_ring p_256))` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((zo == &0) (mod &p_256))` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(dZ == zo) (mod &p_256)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[weierstrass_of_jacobian; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC JSM_FDIV THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; RING_POW; FIELD_POW_EQ_0;
     IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT; ARITH_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(LAND_CONV INT_REM_DOWN_CONV) THEN
  MATCH_MP_TAC JSM_REM_EQ_INT THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(dX == xo) (mod &p_256)`; `(dY == yo) (mod &p_256)`;
    `(dZ == zo) (mod &p_256)`; `(xo == xa * zo pow 2) (mod &p_256)`;
    `(yo == ya * zo pow 3) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let JSM_REPRESENTS_ID = prove
 (`!X Y Z zo. X < p_256 /\ Y < p_256 /\ Z < p_256 /\
              (p256_jsm_dec(&Z) == zo) (mod &p_256) /\ (zo == &0) (mod &p_256)
              ==> represents_p256 (group_id p256_group) (X,Y,Z)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[represents_p256; tripled; JSM_MONTDEC] THEN
  SUBGOAL_THEN `p256_jsm_dec(&Z) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC JSM_REDUCED_EQ THEN
    REWRITE_TAC[JSM_DEC_RANGE; INT_LE_REFL; INT_OF_NUM_LT; JSM_P256_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(p256_jsm_dec(&Z) == zo) (mod &p_256)`; `(zo == &0) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES; P256_GROUP]);;

let JSM_REPRESENTS_IN = prove
 (`!P x y z. represents_p256 P (x,y,z)
             ==> x < p_256 /\ y < p_256 /\ z < p_256 /\
                 (z = 0 ==> P = group_id p256_group) /\
                 (~(z = 0)
                  ==> ?xa ya. P = SOME(xa,ya) /\
                              (p256_jsm_dec(&x) == xa * p256_jsm_dec(&z) pow 2)
                                (mod &p_256) /\
                              (p256_jsm_dec(&y) == ya * p256_jsm_dec(&z) pow 3)
                                (mod &p_256))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p256; tripled; JSM_MONTDEC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_DEC_ZERO th)]) o
              check (fun th -> concl th = `z < p_256`)) THEN
  MAP_EVERY (fun v -> MP_TAC(SPEC v JSM_DEC_RANGE))
   [`&x:int`; `&y:int`; `&z:int`] THEN
  MAP_EVERY ABBREV_TAC
   [`qx = p256_jsm_dec(&x)`; `qy = p256_jsm_dec(&y)`; `qz = p256_jsm_dec(&z)`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES; P256_GROUP] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div (integer_mod_ring p_256) qx (qz pow 2 rem &p_256)`;
    `ring_div (integer_mod_ring p_256) qy (qz pow 3 rem &p_256)`] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring p_256`; `qx:int`; `qz pow 2 rem &p_256`]
    JSM_FDIV_MUL) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_256`; `qy:int`; `qz pow 3 rem &p_256`]
    JSM_FDIV_MUL) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~((qz == &0) (mod &p_256))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(qz:int = &0)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC JSM_REDUCED_EQ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LE_REFL; INT_OF_NUM_LT; JSM_P256_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_POS; INT_OF_NUM_LT;
                  INT_OF_NUM_EQ; JSM_REM_ZERO_CONG; JSM_ZERO_POW; JSM_P256_NZ] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP JSM_REM_CONG_EQ) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP JSM_REM_CONG_EQ) THEN
  ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The steps on tuples and the window: from the state of P^a and an entry    *)
(* of P^b, the state of P^(-(64 a + b)); its Z is 0 if 64 a + b == 0.        *)
(* ------------------------------------------------------------------------- *)

let JSM_STATE_DBLTAN_T = prove
 (`!fs P a s.
     P IN group_carrier p256_group /\
     p256_jsm_state fs (group_zpow p256_group P a) s
     ==> p256_jsm_state fs (group_zpow p256_group P (-- &2 * a)) (p256_jsmp_dbltan_t s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`fs:int`; `P:(int#int)option`; `a:int`;
                       `x:int`; `n:int`; `z:int`; `l:int`; `g:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[p256_jsmp_dbltan_t] THEN
  MP_TAC(SPECL
   [`fs:int`; `P:(int#int)option`; `a:int`;
    `x:int`; `n:int`; `z:int`; `l:int`; `g:int`;
    `FST(p256_jsmp_dbltan x n z l g)`; `FST(SND(p256_jsmp_dbltan x n z l g))`;
    `FST(SND(SND(p256_jsmp_dbltan x n z l g)))`;
    `FST(SND(SND(SND(p256_jsmp_dbltan x n z l g))))`;
    `SND(SND(SND(SND(p256_jsmp_dbltan x n z l g))))`] JSM_STATE_DBLTAN) THEN
  ASM_REWRITE_TAC[PAIR]);;

let JSM_STATE_DBL_T = prove
 (`!fs P a s.
     P IN group_carrier p256_group /\
     p256_jsm_state fs (group_zpow p256_group P a) s
     ==> p256_jsm_pt (fs * SND(SND(p256_jsmp_dbl_t s))) (group_zpow p256_group P (-- &2 * a))
                (FST(p256_jsmp_dbl_t s),FST(SND(p256_jsmp_dbl_t s)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`fs:int`; `P:(int#int)option`; `a:int`;
                       `x:int`; `n:int`; `z:int`; `l:int`; `g:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[p256_jsmp_dbl_t] THEN
  MP_TAC(SPECL
   [`fs:int`; `P:(int#int)option`; `a:int`;
    `x:int`; `n:int`; `z:int`; `l:int`; `g:int`;
    `FST(p256_jsmp_dbl x n z l g)`; `FST(SND(p256_jsmp_dbl x n z l g))`;
    `SND(SND(p256_jsmp_dbl x n z l g))`] JSM_STATE_DBL) THEN
  ASM_REWRITE_TAC[PAIR]);;

let JSM_STATE_MADD_T = prove
 (`!fs P a b t e.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     p256_jsm_pt (fs * SND(SND t)) (group_zpow p256_group P a) (FST t,FST(SND t)) /\
     p256_jsm_pt fs (group_zpow p256_group P b) e /\
     ~((a - b == &0) (mod &n_256)) /\ ~((a + b == &0) (mod &n_256))
     ==> p256_jsm_state fs (group_zpow p256_group P (--(a + b))) (p256_jsmp_madd_t t e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`fs:int`; `P:(int#int)option`; `a:int`; `b:int`;
                       `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[p256_jsmp_madd_t] THEN
  MP_TAC(SPECL
   [`fs:int`; `P:(int#int)option`; `a:int`; `b:int`;
    `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`;
    `FST(p256_jsmp_madd x n z xe ne)`; `FST(SND(p256_jsmp_madd x n z xe ne))`;
    `FST(SND(SND(p256_jsmp_madd x n z xe ne)))`;
    `FST(SND(SND(SND(p256_jsmp_madd x n z xe ne))))`;
    `SND(SND(SND(SND(p256_jsmp_madd x n z xe ne))))`] JSM_STATE_MADD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  ASM_REWRITE_TAC[PAIR]);;

let JSM_MADD_ZERO_T = prove
 (`!fs P a b t e.
     P IN group_carrier p256_group /\
     p256_jsm_pt (fs * SND(SND t)) (group_zpow p256_group P a) (FST t,FST(SND t)) /\
     p256_jsm_pt fs (group_zpow p256_group P b) e /\
     group_zpow p256_group P a = group_inv p256_group (group_zpow p256_group P b)
     ==> (FST(SND(SND(p256_jsmp_madd_t t e))) == &0) (mod &p_256)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`fs:int`; `P:(int#int)option`; `a:int`; `b:int`;
                       `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[p256_jsmp_madd_t] THEN
  MP_TAC(SPECL
   [`fs:int`; `P:(int#int)option`; `a:int`; `b:int`;
    `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`;
    `FST(p256_jsmp_madd x n z xe ne)`; `FST(SND(p256_jsmp_madd x n z xe ne))`;
    `FST(SND(SND(p256_jsmp_madd x n z xe ne)))`;
    `FST(SND(SND(SND(p256_jsmp_madd x n z xe ne))))`;
    `SND(SND(SND(SND(p256_jsmp_madd x n z xe ne))))`] JSM_MADD_ZERO) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* After the five tangent doublings and the doubling of a window. *)

let JSM_WINDOW_DBLS = prove
 (`!fs P a s.
     P IN group_carrier p256_group /\
     p256_jsm_state fs (group_zpow p256_group P a) s
     ==> p256_jsm_pt (fs * SND(SND(p256_jsmp_dbl_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t
                  (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t s))))))))
                (group_zpow p256_group P (&64 * a))
                (FST(p256_jsmp_dbl_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t
                  (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t s)))))),
                 FST(SND(p256_jsmp_dbl_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t
                  (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t (p256_jsmp_dbltan_t s))))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&64 * a = -- &2 * (-- &2 * (-- &2 * (-- &2 * (-- &2 * (-- &2 * a)))))`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC JSM_STATE_DBL_T THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC JSM_STATE_DBLTAN_T THEN ASM_REWRITE_TAC[]));;

let JSM_STATE_WINDOW = prove
 (`!fs P a b s e.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     p256_jsm_state fs (group_zpow p256_group P a) s /\
     p256_jsm_pt fs (group_zpow p256_group P b) e /\
     ~((&64 * a - b == &0) (mod &n_256)) /\ ~((&64 * a + b == &0) (mod &n_256))
     ==> p256_jsm_state fs (group_zpow p256_group P (--(&64 * a + b)))
                   (p256_jsmp_window s e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsmp_window] THEN
  MATCH_MP_TAC JSM_STATE_MADD_T THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_WINDOW_DBLS THEN ASM_REWRITE_TAC[]);;

let JSM_WINDOW_ZERO = prove
 (`!fs P a b s e.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     p256_jsm_state fs (group_zpow p256_group P a) s /\
     p256_jsm_pt fs (group_zpow p256_group P b) e /\
     (&64 * a + b == &0) (mod &n_256)
     ==> (FST(SND(SND(p256_jsmp_window s e))) == &0) (mod &p_256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsmp_window] THEN
  MATCH_MP_TAC JSM_MADD_ZERO_T THEN
  MAP_EVERY EXISTS_TAC [`fs:int`; `P:(int#int)option`; `&64 * a`; `b:int`] THEN
  ASM_SIMP_TAC[JSM_WINDOW_DBLS] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; JSM_ZPOW_EQ_N] THEN
  UNDISCH_TAC `(&64 * a + b == &0) (mod &n_256)` THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The recoding: k = n MOD n_256; K (p256_jsm_kk) the odd one of k and       *)
(* n_256 - k, or n_256 + the other one if that is below 256; u = K DIV 2 +   *)
(* 2^257, digits d_w = 2 h_w - 63 for h_w = (u >> 6 w) AND 63 (w < 43),      *)
(* tails S_w = sum_{j >= w} d_j 64^(j - w) = 2 (u >> 6 w) - 2^(258 - 6 w) +  *)
(* 1 (p256_jsm_tail), the state exponent after window w (-1)^(42 - w) S_w    *)
(* (p256_jsm_ex).                                                            *)
(* ------------------------------------------------------------------------- *)

let p256_jsm_kodd = new_definition
 `p256_jsm_kodd n = if ODD(n MOD n_256) then n MOD n_256 else n_256 - n MOD n_256`;;

let p256_jsm_kev = new_definition
 `p256_jsm_kev n = if ODD(n MOD n_256) then n_256 - n MOD n_256 else n MOD n_256`;;

let p256_jsm_kk = new_definition
 `p256_jsm_kk n =
    if p256_jsm_kev n < 256 then n_256 + p256_jsm_kev n else p256_jsm_kodd n`;;

let p256_jsm_flip = new_definition
 `p256_jsm_flip n <=> (ODD(n MOD n_256) <=> p256_jsm_kev n < 256)`;;

let p256_jsm_u = new_definition
 `p256_jsm_u n = p256_jsm_kk n DIV 2 + 2 EXP 257`;;

let p256_jsm_dig = new_definition
 `p256_jsm_dig u w = &2 * &((u DIV 2 EXP (6 * w)) MOD 64) - &63:int`;;

let p256_jsm_tail = new_definition
 `p256_jsm_tail u w = &2 * &(u DIV 2 EXP (6 * w)) - &2 pow (258 - 6 * w) + &1:int`;;

let p256_jsm_ex = new_definition
 `p256_jsm_ex u w = (-- &1) pow (42 - w) * p256_jsm_tail u w:int`;;

let JSM_N256_ODD = prove
 (`ODD n_256`,
  REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let JSM_KK_PROPS = prove
 (`!n. ODD(p256_jsm_kk n) /\ 1 <= p256_jsm_kk n /\ p256_jsm_kk n < n_256 + 256 /\
       ~(p256_jsm_kk n = n_256 - 34) /\ (p256_jsm_kk n = n_256 <=> n MOD n_256 = 0)`,
  GEN_TAC THEN REWRITE_TAC[p256_jsm_kk; p256_jsm_kev; p256_jsm_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 < n_256` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_256`,`k:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ODD k` THENL
   [SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[ODD]; ALL_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ODD_ADD; ODD_SUB; JSM_N256_ODD] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    not(can (find_term (fun t -> t = `ODD`)) (concl th))))) THEN
  REWRITE_TAC[n_256] THEN ARITH_TAC);;

let JSM_KK_LT = prove
 (`!n. p256_jsm_kk n < 2 EXP 256`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` JSM_KK_PROPS) THEN
  REWRITE_TAC[n_256] THEN ARITH_TAC);;

let JSM_U_BOUNDS = prove
 (`!n. 2 EXP 257 <= p256_jsm_u n /\ p256_jsm_u n < 2 EXP 258`,
  GEN_TAC THEN REWRITE_TAC[p256_jsm_u] THEN
  MP_TAC(SPEC `n:num` JSM_KK_LT) THEN ARITH_TAC);;

(* The tails. *)

let JSM_TAIL_STEP = prove
 (`!u w. w < 43 ==> p256_jsm_tail u w = &64 * p256_jsm_tail u (w + 1) + p256_jsm_dig u w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_tail; p256_jsm_dig] THEN
  SUBGOAL_THEN `u DIV 2 EXP (6 * (w + 1)) = (u DIV 2 EXP (6 * w)) DIV 64`
  SUBST1_TAC THENL
   [REWRITE_TAC[DIV_DIV] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `6 * (w + 1) = 6 * w + 6`; EXP_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `258 - 6 * w = (258 - 6 * (w + 1)) + 6` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_POW_ADD] THEN
  MP_TAC(SPECL [`u DIV 2 EXP (6 * w)`; `64`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`u DIV 2 EXP (6 * w)`,`q:num`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th])
    (K ALL_TAC)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let JSM_TAIL_43 = prove
 (`!u. u < 2 EXP 258 ==> p256_jsm_tail u 43 = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_tail] THEN
  REWRITE_TAC[ARITH_RULE `6 * 43 = 258 /\ 258 - 258 = 0`] THEN
  ASM_SIMP_TAC[DIV_LT] THEN CONV_TAC INT_REDUCE_CONV);;

let JSM_TAIL_0 = prove
 (`!n. p256_jsm_tail (p256_jsm_u n) 0 = &(p256_jsm_kk n)`,
  GEN_TAC THEN REWRITE_TAC[p256_jsm_tail; p256_jsm_u] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  MP_TAC(CONJUNCT1(SPEC `n:num` JSM_KK_PROPS)) THEN
  REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(SUC(2 * m)) DIV 2 = m`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN INT_ARITH_TAC);;

let JSM_TAIL_BOUNDS = prove
 (`!u w. 2 EXP 257 <= u /\ u < 2 EXP 258 /\ w < 43
         ==> &1 <= p256_jsm_tail u w /\ p256_jsm_tail u w < &2 pow (258 - 6 * w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_jsm_tail] THEN
  SUBGOAL_THEN `2 EXP (257 - 6 * w) <= u DIV 2 EXP (6 * w) /\
                u DIV 2 EXP (6 * w) < 2 EXP (258 - 6 * w)`
  MP_TAC THENL
   [SIMP_TAC[LE_RDIV_EQ; RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `w < 43 ==> 6 * w + 257 - 6 * w = 257 /\
                                          6 * w + 258 - 6 * w = 258`];
    ALL_TAC] THEN
  SUBGOAL_THEN `258 - 6 * w = (257 - 6 * w) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; INT_POW_ADD] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_POW] THEN
  INT_ARITH_TAC);;

let JSM_DIG_BOUNDS = prove
 (`!u w. -- &63 <= p256_jsm_dig u w /\ p256_jsm_dig u w <= &63`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_jsm_dig] THEN
  MP_TAC(SPECL [`u DIV 2 EXP (6 * w)`; `64`] MOD_LT_EQ) THEN
  REWRITE_TAC[ARITH_EQ; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

let JSM_NOT_CONG0 = prove
 (`!x. &0 < x /\ x < &n_256 ==> ~((x == &0) (mod &n_256))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_CONG]) THEN
  REWRITE_TAC[INT_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

(* No exceptional additions in the windows 1..41. *)

let JSM_NONEXC = prove
 (`!u w. 2 EXP 257 <= u /\ u < 2 EXP 258 /\ 1 <= w /\ w <= 41
         ==> ~((&64 * p256_jsm_tail u (w + 1) - p256_jsm_dig u w == &0) (mod &n_256)) /\
             ~((&64 * p256_jsm_tail u (w + 1) + p256_jsm_dig u w == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `w + 1`] JSM_TAIL_BOUNDS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`u:num`; `w:num`] JSM_DIG_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) pow (258 - 6 * (w + 1)) <= &2 pow 246` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC JSM_NOT_CONG0 THEN
  REWRITE_TAC[n_256] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The last window (w = 0): the doubling case K - 2 d_0 == 0 only for        *)
(* K = n_256 - 34, which the recoding excludes; K == 0 only for k = 0.       *)
(* ------------------------------------------------------------------------- *)

let JSM_U_MOD64 = prove
 (`!K. (K DIV 2 + 2 EXP 257) MOD 64 = (K MOD 128) DIV 2`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  CONV_TAC(LAND_CONV(LAND_CONV(RAND_CONV NUM_REDUCE_CONV))) THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL; DIV_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let JSM_DIG0 = prove
 (`!n. p256_jsm_dig (p256_jsm_u n) 0 = &(p256_jsm_kk n MOD 128) - &64`,
  GEN_TAC THEN
  REWRITE_TAC[p256_jsm_dig; MULT_CLAUSES; EXP; DIV_1; p256_jsm_u; JSM_U_MOD64] THEN
  SUBGOAL_THEN `(p256_jsm_kk n MOD 128) MOD 2 = 1` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `128 = 2 * 64`; MOD_MOD] THEN
    REWRITE_TAC[GSYM ODD_MOD; JSM_KK_PROPS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p256_jsm_kk n MOD 128`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`p256_jsm_kk n MOD 128`,`r:num`) THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(fun th ->
    DISCH_THEN(fun th' -> MP_TAC(REWRITE_RULE[th'] th))) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let JSM_CONG0_RANGE = prove
 (`!x. &0 < x /\ x < &2 * &n_256 /\ (x == &0) (mod &n_256) ==> x = &n_256`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_CONG]) THEN
  REWRITE_TAC[INT_SUB_RZERO; int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `t = &1` (fun th -> REWRITE_TAC[th; INT_MUL_RID]) THEN
  SUBGOAL_THEN `&0:int < &n_256` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; n_256] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t /\ t < &2` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LT_LCANCEL_IMP THEN
    EXISTS_TAC `&n_256:int` THEN ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
    ASM_INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let JSM_W0_ARITH = prove
 (`!K. 1 <= K /\ K < n_256 + 256 /\ ~(K = n_256 - 34)
       ==> ~((&K - &2 * (&(K MOD 128) - &64) == &0) (mod &n_256))`,
  GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `&K - &2 * (&(K MOD 128) - &64):int` JSM_CONG0_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`K:num`; `128`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  MP_TAC(ARITH_RULE `K DIV 128 + 1 <= n_256 DIV 128 \/ K DIV 128 = n_256 DIV 128 \/
                     n_256 DIV 128 + 1 <= K DIV 128`) THEN
  UNDISCH_TAC `1 <= K` THEN UNDISCH_TAC `K < n_256 + 256` THEN
  UNDISCH_TAC `~(K = n_256 - 34)` THEN
  REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`K DIV 128`,`q:num`) THEN SPEC_TAC(`K MOD 128`,`r:num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let JSM_W0_DIFF = prove
 (`!n. ~((&64 * p256_jsm_tail (p256_jsm_u n) 1 - p256_jsm_dig (p256_jsm_u n) 0 == &0)
         (mod &n_256))`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p256_jsm_u n`; `0`] JSM_TAIL_STEP) THEN
  REWRITE_TAC[ARITH; JSM_TAIL_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&64 * p256_jsm_tail (p256_jsm_u n) 1 - p256_jsm_dig (p256_jsm_u n) 0 =
                &(p256_jsm_kk n) - &2 * p256_jsm_dig (p256_jsm_u n) 0` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[JSM_DIG0] THEN MATCH_MP_TAC JSM_W0_ARITH THEN
  REWRITE_TAC[JSM_KK_PROPS]);;

let JSM_W0_SUM = prove
 (`!n. (&64 * p256_jsm_tail (p256_jsm_u n) 1 + p256_jsm_dig (p256_jsm_u n) 0 == &0)
         (mod &n_256) <=>
       n MOD n_256 = 0`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p256_jsm_u n`; `0`] JSM_TAIL_STEP) THEN
  REWRITE_TAC[ARITH; JSM_TAIL_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC `n:num` JSM_KK_PROPS) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC JSM_CONG0_RANGE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= p256_jsm_kk n` THEN UNDISCH_TAC `p256_jsm_kk n < n_256 + 256` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; n_256] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The scalar as K, the entries of the windows, the windows of a batch.      *)
(* ------------------------------------------------------------------------- *)

let JSM_RECODE_GROUP = prove
 (`!P n. P IN group_carrier p256_group
         ==> group_pow p256_group P n =
             group_zpow p256_group P
              (if p256_jsm_flip n then --(&(p256_jsm_kk n)) else &(p256_jsm_kk n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ; P256_GROUP_ELEMENT_ORDER] THEN
  ASM_CASES_TAC `P = group_id p256_group` THEN
  ASM_REWRITE_TAC[INT_CONG_MOD_1] THEN
  SUBGOAL_THEN `(&n:int == &(n MOD n_256)) (mod &n_256)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_congruent; CONG_RMOD; CONG_REFL]; ALL_TAC] THEN
  REWRITE_TAC[p256_jsm_flip; p256_jsm_kk; p256_jsm_kev; p256_jsm_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 < n_256` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_256`,`k:num`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `ODD k` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_ADD] THEN
  UNDISCH_TAC `(&n:int == &k) (mod &n_256)` THEN CONV_TAC INTEGER_RULE);;

let JSM_DIGIT_ENTRY = prove
 (`!i h. h < 64
         ==> (128 <= p256_jsm_digit_byte i h <=> ~((h < 32) <=> EVEN i)) /\
             (if h < 32 then --(&(2 * (p256_jsm_digit_byte i h MOD 32) + 1))
              else &(2 * (p256_jsm_digit_byte i h MOD 32) + 1)) = &2 * &h - &63:int`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[p256_jsm_digit_byte] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let JSM_DIVMOD64 = prove
 (`!j t. t < 64 ==> (64 * j + t) DIV 64 = j /\ (64 * j + t) MOD 64 = t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ARITH_EQ; ADD_CLAUSES]);;

let JSM_SELECTED_ENT = prove
 (`!TA D j. j < 32
     ==> p256_jsm_ent_x (p256_jsm_selected TA D) j =
         p256_jsm_ent_x TA (p256_jsm_idx D j) /\
         p256_jsm_ent_n (p256_jsm_selected TA D) j =
         p256_jsm_ent_n TA (p256_jsm_idx D j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC JSM_NUM_LIMB8_EQ THEN EXISTS_TAC `32` THEN
  REWRITE_TAC[ARITH_RULE `8 * 32 = 256`] THEN
  REWRITE_TAC[p256_jsm_ent_x; p256_jsm_ent_n; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `512 * j + 256 = 8 * (64 * j + 32)`;
              ARITH_RULE `512 * j = 8 * (64 * j)`] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 256 = 2 EXP (8 * 32)`] THEN
  ASM_SIMP_TAC[JSM_LIMB8_SLICE] THEN
  ASM_SIMP_TAC[JSM_SELECTED_LIMB; ARITH_RULE
   `j < 32 /\ t < 32 ==> 64 * j + t < 2048 /\ (64 * j + 32) + t < 2048`] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ASM_SIMP_TAC[JSM_DIVMOD64; ARITH_RULE `t < 32 ==> t < 64 /\ 32 + t < 64`]);;

let JSM_NEG1_POW = prove
 (`!n. (-- &1:int) pow n = if EVEN n then &1 else -- &1`,
  GEN_TAC THEN REWRITE_TAC[INT_POW_NEG; INT_POW_ONE]);;

(* The entry of window j of a batch from digit B + j: P^(-(-1)^(B + j) d). *)

let JSM_WENTRY_PT = prove
 (`!fs P TA D u B j.
     P IN group_carrier p256_group /\
     (!e. e < 32 ==> p256_jsm_pt fs (group_zpow p256_group P (&(2 * e + 1)))
                       (p256_jsm_dec(&(p256_jsm_ent_x TA e)),
                        p256_jsm_dec(&(p256_jsm_ent_n TA e)))) /\
     j < 32 /\
     limb 8 D j =
     p256_jsm_digit_byte (B + j) ((u DIV 2 EXP (6 * (B + j))) MOD 64)
     ==> p256_jsm_pt fs (group_zpow p256_group P
                          ((-- &1) pow ((B + j) + 1) * p256_jsm_dig u (B + j)))
                    (p256_jsmp_wentry (p256_jsm_selected TA D) D j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p256_jsmp_wentry] THEN ASM_SIMP_TAC[JSM_SELECTED_ENT] THEN
  SUBGOAL_THEN `p256_jsm_byte D j = limb 8 D j` SUBST1_TAC THENL
   [REWRITE_TAC[p256_jsm_byte; limb] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[p256_jsm_idx] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p256_jsm_dig] THEN
  ABBREV_TAC `h = (u DIV 2 EXP (6 * (B + j))) MOD 64` THEN
  SUBGOAL_THEN `h < 64` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(MP (SPECL [`B + j:num`; `h:num`] JSM_DIGIT_ENTRY)
            (ASSUME `h < 64`)) THEN
  ABBREV_TAC `e = p256_jsm_digit_byte (B + j) h MOD 32` THEN
  SUBGOAL_THEN `e < 32` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[JSM_NEG1_POW; EVEN_ADD; ARITH_EVEN] THEN
  ASM_CASES_TAC `h < 32` THEN ASM_CASES_TAC `EVEN B` THEN ASM_CASES_TAC `EVEN j` THEN
  ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG; INT_NEG_NEG] THEN
  DISCH_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_NEG] THEN MATCH_MP_TAC JSM_PT_NEG THEN
  EXISTS_TAC `p256_jsm_dec(&(p256_jsm_ent_n TA e))` THEN
  ASM_REWRITE_TAC[JSM_OP_CONGS]);;

let JSM_NEG1_POW_SUB = prove
 (`!m n. n <= m ==> (-- &1:int) pow (m - n) = (-- &1) pow m * (-- &1) pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[JSM_NEG1_POW; EVEN_SUB] THEN
  ASM_CASES_TAC `m:num <= n` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `m:num = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
    ASM_CASES_TAC `EVEN m` THEN ASM_CASES_TAC `EVEN n` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let JSM_EX_STEP = prove
 (`!u w. w < 42
         ==> --(&64 * p256_jsm_ex u (w + 1) + (-- &1) pow (w + 1) * p256_jsm_dig u w) =
             p256_jsm_ex u w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_ex] THEN
  ASM_SIMP_TAC[JSM_TAIL_STEP; ARITH_RULE `w < 42 ==> w < 43`] THEN
  REWRITE_TAC[ARITH_RULE `42 - (w + 1) = 41 - w`] THEN
  ASM_SIMP_TAC[JSM_NEG1_POW_SUB; ARITH_RULE `w < 42 ==> w <= 41 /\ w <= 42`] THEN
  REWRITE_TAC[INT_POW_ADD] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC INT_RING);;

let JSM_EX_NONEXC = prove
 (`!u w. w < 42
         ==> ((&64 * p256_jsm_ex u (w + 1) - (-- &1) pow (w + 1) * p256_jsm_dig u w == &0)
                (mod &n_256) <=>
              (&64 * p256_jsm_tail u (w + 1) - p256_jsm_dig u w == &0) (mod &n_256)) /\
             ((&64 * p256_jsm_ex u (w + 1) + (-- &1) pow (w + 1) * p256_jsm_dig u w == &0)
                (mod &n_256) <=>
              (&64 * p256_jsm_tail u (w + 1) + p256_jsm_dig u w == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p256_jsm_ex] THEN
  REWRITE_TAC[ARITH_RULE `42 - (w + 1) = 41 - w`] THEN
  ASM_SIMP_TAC[JSM_NEG1_POW_SUB; ARITH_RULE `w < 42 ==> w <= 41`] THEN
  REWRITE_TAC[INT_POW_ADD] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[JSM_NEG1_POW] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG; INT_MUL_RNEG;
                                  INT_MUL_RID; INT_NEG_NEG] THEN
  CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

(* The windows k - 1 - i, ..., of a batch of digit bytes D for the digits
   B + j (j < k): the state of P^(p256_jsm_ex u (B + k - i)) after i windows. *)

let JSM_WST_BATCH = prove
 (`!fs P TA D u B k s.
     P IN group_carrier p256_group /\ ~(P = group_id p256_group) /\
     (!e. e < 32 ==> p256_jsm_pt fs (group_zpow p256_group P (&(2 * e + 1)))
                       (p256_jsm_dec(&(p256_jsm_ent_x TA e)),
                        p256_jsm_dec(&(p256_jsm_ent_n TA e)))) /\
     k <= 32 /\ B + k <= 42 /\
     (!j. j < k
          ==> limb 8 D j =
              p256_jsm_digit_byte (B + j) ((u DIV 2 EXP (6 * (B + j))) MOD 64)) /\
     p256_jsm_state fs (group_zpow p256_group P (p256_jsm_ex u (B + k))) s
     ==> !i. i <= k /\
             (!j. k - i <= j /\ j < k
                  ==> ~((&64 * p256_jsm_tail u ((B + j) + 1) - p256_jsm_dig u (B + j) == &0)
                         (mod &n_256)) /\
                      ~((&64 * p256_jsm_tail u ((B + j) + 1) + p256_jsm_dig u (B + j) == &0)
                         (mod &n_256)))
             ==> p256_jsm_state fs (group_zpow p256_group P (p256_jsm_ex u (B + k - i)))
                           (p256_jsmp_wst s (p256_jsm_selected TA D) D k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[p256_jsmp_wst; SUB_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[p256_jsmp_wst] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    DISCH_TAC] THEN
  ABBREV_TAC `j0 = (k:num) - 1 - i` THEN
  SUBGOAL_THEN `(j0:num) < k /\ B + k - i = (B + j0) + 1 /\ B + k - SUC i = B + j0 /\
                B + j0 < 42 /\ j0 < 32`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "j0" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `(B:num) + k - i = (B + j0) + 1`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p256_jsm_tail`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`u:num`; `B + j0:num`] JSM_EX_NONEXC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `B + j0:num`] JSM_EX_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC JSM_STATE_WINDOW THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_WENTRY_PT THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The table (entries in the bytes TA, decoded), the digit bytes, the whole  *)
(* chain.                                                                    *)
(* ------------------------------------------------------------------------- *)

let jsm_table_tuple_plain =
  "(" ^ String.concat ","
    (flat(map (fun e -> ["p256_jsm_dec(&(p256_jsm_ent_x TA " ^ string_of_int e ^ "))";
                         "p256_jsm_dec(&(p256_jsm_ent_n TA " ^ string_of_int e ^ "))"])
              (0--31)) @
     ["p256_jsm_dec(&f)"]) ^ ")";;

let jsm_table_tuple_mont =
  "(" ^ String.concat ","
    (flat(map (fun e -> ["&(p256_jsm_ent_x TA " ^ string_of_int e ^ ")";
                         "&(p256_jsm_ent_n TA " ^ string_of_int e ^ ")"]) (0--31)) @
     ["&f"]) ^ ")";;

let JSM_TABLE_F_ZERO = prove
 (parse_term("!x y z TA f.
     (z == &0) (mod &p_256) /\\
     p256_jsmp_table x y z = " ^ jsm_table_tuple_plain ^ "
     ==> (p256_jsm_dec(&f) == &0) (mod &p_256)"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_table "v_" `p256_jsmp_table x y z` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(MP_TAC o TRANS (SYM th) o check (fun th' ->
      is_eq(concl th') && lhs(concl th') = lhs(concl th)))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(last(CONJUNCTS th))]) THEN
  JSM_OPCONGS_TAC THEN JSM_ICONG_TAC [`v_tF:int`; `z:int`]);;

let JSM_TABLE_ENTRIES = prove
 (parse_term("!P xa ya x y z TA f.
     P = SOME(xa,ya) /\\ P IN group_carrier p256_group /\\
     ~((z == &0) (mod &p_256)) /\\
     (x == xa * z pow 2) (mod &p_256) /\\ (y == ya * z pow 3) (mod &p_256) /\\
     p256_jsmp_table x y z = " ^ jsm_table_tuple_plain ^ "
     ==> ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\\
         !e. e < 32 ==> p256_jsm_pt (p256_jsm_dec(&f))
                          (group_zpow p256_group P (&(2 * e + 1)))
                          (p256_jsm_dec(&(p256_jsm_ent_x TA e)),
                           p256_jsm_dec(&(p256_jsm_ent_n TA e)))"),
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP JSM_TABLE_PT) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

(* The digit bytes. *)

let JSM_DPRE_NSUM = prove
 (`!u n. p256_jsm_dpre u n =
         nsum {i | i < n}
          (\i. 2 EXP (8 * i) * p256_jsm_digit_byte i ((u DIV 2 EXP (6 * i)) MOD 64))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[p256_jsm_dpre; NSUM_CLAUSES_NUMSEG_LT]);;

let JSM_DPRE_LIMB = prove
 (`!u i. i < 43
         ==> limb 8 (p256_jsm_dpre u 43) i =
             p256_jsm_digit_byte i ((u DIV 2 EXP (6 * i)) MOD 64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[JSM_DPRE_NSUM] THEN
  MATCH_MP_TAC JSM_LIMB_DIGITSUM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`; JSM_DIGIT_BYTE_LT]);;

let JSM_DPRE_BATCH = prove
 (`!u B j. B + 32 <= 43 /\ j < 32
           ==> limb 8 ((p256_jsm_dpre u 43 DIV 2 EXP (8 * B)) MOD 2 EXP (8 * 32)) j =
               p256_jsm_digit_byte (B + j) ((u DIV 2 EXP (6 * (B + j))) MOD 64)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[JSM_LIMB8_SLICE] THEN
  MATCH_MP_TAC JSM_DPRE_LIMB THEN ASM_ARITH_TAC);;

let JSM_WST_LAST = prove
 (`!s E D k i. p256_jsmp_wst s E D k (i + 1) =
               p256_jsmp_window (p256_jsmp_wst s E D k i)
                                (p256_jsmp_wentry E D (k - 1 - i))`,
  REWRITE_TAC[GSYM ADD1; p256_jsmp_wst]);;

(* The top digit is positive: the start entry is P^(p256_jsm_ex u 42). *)

let JSM_TOP_DIGIT = prove
 (`!n. 32 <= (p256_jsm_u n DIV 2 EXP (6 * 42)) MOD 64 /\
       p256_jsm_ex (p256_jsm_u n) 42 =
       &2 * &((p256_jsm_u n DIV 2 EXP (6 * 42)) MOD 64) - &63`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` JSM_U_BOUNDS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(p256_jsm_u n DIV 2 EXP (6 * 42)) MOD 64 =
                  p256_jsm_u n DIV 2 EXP (6 * 42)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      UNDISCH_TAC `p256_jsm_u n < 2 EXP 258` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      REWRITE_TAC[LE_RDIV_EQ; EXP_EQ_0; ARITH_EQ] THEN
      UNDISCH_TAC `2 EXP 257 <= p256_jsm_u n` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC];
    REWRITE_TAC[p256_jsm_ex] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`p256_jsm_u n`; `42`] JSM_TAIL_STEP) THEN
    ASM_SIMP_TAC[JSM_TAIL_43; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[p256_jsm_dig] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The Montgomery one R mod p_256 (the start's Z) decodes to 1. *)

let JSM_DEC_ONE = prove
 (`p256_jsm_dec(&26959946660873538059280334323183841250350249843923952699046031785985) =
   &1`,
  REWRITE_TAC[p256_jsm_dec; p_256] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV INVERSE_MOD_CONV) THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The composition: the result of the main code represents [n]P. The        *)
(* hypotheses are those of the routines (Montgomery chains); they are        *)
(* decoded first.                                                            *)
(* ------------------------------------------------------------------------- *)

let JSM_MAIN_MATH = prove
 (parse_term("!P x y z n TA f D1 D0 l0 g0 x1 n1 z1 l1 g1 x2 n2 z2 l2 g2 yo zo.
     P IN group_carrier p256_group /\\ represents_p256 P (x,y,z) /\\
     p256_jsm_table (&x) (&y) (&z) = " ^ jsm_table_tuple_mont ^ " /\\
     (!j. j < 32 ==> limb 8 D1 j =
                     p256_jsm_digit_byte (11 + j)
                       ((p256_jsm_u n DIV 2 EXP (6 * (11 + j))) MOD 64)) /\\
     (!j. j < 32 ==> limb 8 D0 j =
                     p256_jsm_digit_byte (0 + j)
                       ((p256_jsm_u n DIV 2 EXP (6 * (0 + j))) MOD 64)) /\\
     p256_jsm_start (&(p256_jsm_ent_x (p256_jsm_selected TA D1) 31))
                    (&(p256_jsm_ent_n (p256_jsm_selected TA D1) 31)) (&f) =
     (&l0,&g0) /\\
     p256_jsm_wst (&(p256_jsm_ent_x (p256_jsm_selected TA D1) 31),
                   &(p256_jsm_ent_n (p256_jsm_selected TA D1) 31),
                   &26959946660873538059280334323183841250350249843923952699046031785985,
                   &l0,&g0)
                  (p256_jsm_selected TA D1) D1 31 31 = (&x1,&n1,&z1,&l1,&g1) /\\
     p256_jsm_wst (&x1,&n1,&z1,&l1,&g1) (p256_jsm_selected TA D0) D0 11 11 =
     (&x2,&n2,&z2,&l2,&g2) /\\
     &yo = (if p256_jsm_flip n then p256_jsm_neg (p256_jsm_half (&n2))
            else p256_jsm_half (&n2)) /\\
     &zo = p256_jsm_mul (&z2) (&f) /\\
     x2 < p_256 /\\ yo < p_256 /\\ zo < p_256
     ==> represents_p256 (group_pow p256_group P n) (x2,yo,zo)"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (*** The decoded chains ***)
  FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_TRANSFER_TABLE o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "p256_jsm_table"
     with Failure _ -> false))) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_TRANSFER_START o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "p256_jsm_start"
     with Failure _ -> false))) THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `p256_jsm_dec5` o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "p256_jsm_wst"
     with Failure _ -> false)))) THEN
  REWRITE_TAC[JSM_DEC5_WST; p256_jsm_dec5; JSM_DEC_ONE] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(p256_jsm_dec(&zo) == p256_jsm_dec(&f) * p256_jsm_dec(&z2)) (mod &p_256)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[JSM_DEC_OPS] THEN
    MP_TAC(SPECL [`p256_jsm_dec(&z2)`; `p256_jsm_dec(&f)`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS))))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP JSM_REPRESENTS_IN) THEN
  ASM_CASES_TAC `z = 0` THENL
   [(*** The input is the point at infinity: F == 0 ***)
    SUBGOAL_THEN `P = group_id p256_group` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_ID] THEN MATCH_MP_TAC JSM_REPRESENTS_ID THEN
    EXISTS_TAC `p256_jsm_dec(&f) * p256_jsm_dec(&z2)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p256_jsm_dec(&x)`; `p256_jsm_dec(&y)`; `p256_jsm_dec(&z)`;
                  `TA:num`; `f:num`] JSM_TABLE_F_ZERO) THEN
    ASM_REWRITE_TAC[p256_jsm_dec; INT_MUL_RZERO; INT_REM_ZERO; INT_CONG_REFL] THEN
    REWRITE_TAC[GSYM p256_jsm_dec] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_neg(lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int`; `ya:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = group_id p256_group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[P256_GROUP; option_DISTINCT]; ALL_TAC] THEN
  SUBGOAL_THEN `~((p256_jsm_dec(&z) == &0) (mod &p_256))` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:num` JSM_DEC_ZERO) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&z:int` JSM_DEC_RANGE) THEN
    SPEC_TAC(`p256_jsm_dec(&z)`,`qz:int`) THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(qz:int = &0)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC JSM_REDUCED_EQ THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_OF_NUM_LT; JSM_P256_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `xa:int`; `ya:int`; `p256_jsm_dec(&x)`;
                `p256_jsm_dec(&y)`; `p256_jsm_dec(&z)`; `TA:num`; `f:num`]
    JSM_TABLE_ENTRIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `P = SOME(xa:int,ya:int)`)) THEN
  ABBREV_TAC `u = p256_jsm_u n` THEN
  MP_TAC(SPEC `n:num` JSM_U_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fs = p256_jsm_dec(&f)` THEN
  (*** The start ***)
  SUBGOAL_THEN
   `p256_jsm_state fs (group_zpow p256_group P (p256_jsm_ex u 42))
     (p256_jsm_dec(&(p256_jsm_ent_x (p256_jsm_selected TA D1) 31)),
      p256_jsm_dec(&(p256_jsm_ent_n (p256_jsm_selected TA D1) 31)),
      &1,p256_jsm_dec(&l0),p256_jsm_dec(&g0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JSM_STATE_START THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[JSM_SELECTED_ENT; ARITH] THEN
    MP_TAC(SPEC `n:num` JSM_TOP_DIGIT) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `h = (u DIV 2 EXP (6 * 42)) MOD 64` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p256_jsm_idx D1 31 = p256_jsm_digit_byte 42 h MOD 32` SUBST1_TAC THENL
     [REWRITE_TAC[p256_jsm_idx] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `31` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `D1:num`)) (concl th))) THEN
      REWRITE_TAC[ARITH_RULE `11 + 31 = 42`; ARITH_RULE `31 < 32`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`42`; `h:num`] JSM_DIGIT_ENTRY) THEN
    ANTS_TAC THENL [EXPAND_TAC "h" THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
                    ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `32 <= h ==> ~(h < 32)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  (*** Batch 1: windows 41 .. 11 ***)
  MP_TAC(SPECL [`fs:int`; `P:(int#int)option`; `TA:num`; `D1:num`; `u:num`;
                `11`; `31`;
                `(p256_jsm_dec(&(p256_jsm_ent_x (p256_jsm_selected TA D1) 31)),
                  p256_jsm_dec(&(p256_jsm_ent_n (p256_jsm_selected TA D1) 31)),
                  &1,p256_jsm_dec(&l0),p256_jsm_dec(&g0)):int#int#int#int#int`]
    JSM_WST_BATCH) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC JSM_NONEXC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (*** Batch 0: windows 10 .. 1 ***)
  MP_TAC(SPECL [`fs:int`; `P:(int#int)option`; `TA:num`; `D0:num`; `u:num`;
                `0`; `11`;
                `(p256_jsm_dec(&x1),p256_jsm_dec(&n1),p256_jsm_dec(&z1),
                  p256_jsm_dec(&l1),p256_jsm_dec(&g1)):int#int#int#int#int`]
    JSM_WST_BATCH) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `10`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC JSM_NONEXC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  (*** The last window ***)
  MP_TAC(SPECL [`(p256_jsm_dec(&x1),p256_jsm_dec(&n1),p256_jsm_dec(&z1),
                   p256_jsm_dec(&l1),p256_jsm_dec(&g1)):int#int#int#int#int`;
                `p256_jsm_selected TA D0`; `D0:num`; `11`; `10`] JSM_WST_LAST) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`fs:int`; `P:(int#int)option`; `TA:num`; `D0:num`; `u:num`;
                `0`; `0`] JSM_WENTRY_PT) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN ASM_SIMP_TAC[ARITH] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`u:num`; `0`] JSM_EX_NONEXC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[REWRITE_RULE[ASSUME `p256_jsm_u n = u`] (SPEC `n:num` JSM_W0_DIFF);
              REWRITE_RULE[ASSUME `p256_jsm_u n = u`] (SPEC `n:num` JSM_W0_SUM)] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `n MOD n_256 = 0` THENL
   [(*** k = 0: the last addition gives Z = 0 ***)
    SUBGOAL_THEN `group_pow p256_group P n = group_id p256_group` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID; P256_GROUP_ELEMENT_ORDER; DIVIDES_MOD];
      ALL_TAC] THEN
    MATCH_MP_TAC JSM_REPRESENTS_ID THEN
    EXISTS_TAC `fs * p256_jsm_dec(&z2)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`fs:int`; `P:(int#int)option`; `p256_jsm_ex u 1`;
                  `(-- &1) pow 1 * p256_jsm_dig u 0`;
                  `p256_jsmp_wst
                    (p256_jsm_dec(&x1),p256_jsm_dec(&n1),p256_jsm_dec(&z1),
                     p256_jsm_dec(&l1),p256_jsm_dec(&g1))
                    (p256_jsm_selected TA D0) D0 11 10`;
                  `p256_jsmp_wentry (p256_jsm_selected TA D0) D0 0`]
      JSM_WINDOW_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `p256_jsmp_window`)) (concl th))) THEN
    REWRITE_TAC[FST; SND] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  (*** k <> 0: the state of P^K ***)
  MP_TAC(SPECL [`fs:int`; `P:(int#int)option`; `p256_jsm_ex u 1`;
                `(-- &1) pow 1 * p256_jsm_dig u 0`;
                `p256_jsmp_wst
                  (p256_jsm_dec(&x1),p256_jsm_dec(&n1),p256_jsm_dec(&z1),
                   p256_jsm_dec(&l1),p256_jsm_dec(&g1))
                  (p256_jsm_selected TA D0) D0 11 10`;
                `p256_jsmp_wentry (p256_jsm_selected TA D0) D0 0`]
    JSM_STATE_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `p256_jsmp_window`)) (concl th))) THEN
  MP_TAC(SPECL [`u:num`; `0`] JSM_EX_STEP) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `p256_jsm_ex u 0 = &(p256_jsm_kk n)` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[p256_jsm_ex; JSM_TAIL_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p256_jsm_state] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[JSM_RECODE_GROUP] THEN
  JSM_PT_CHOOSE_TAC `group_zpow p256_group P (&(p256_jsm_kk n))` `xq:int` `yq:int` THEN
  SUBGOAL_THEN
   `(&2 * p256_jsmp_half (p256_jsm_dec(&n2)) == p256_jsm_dec(&n2)) (mod &p_256)`
  ASSUME_TAC THENL [REWRITE_TAC[JSM_OP_CONGS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p256_jsmp_half (p256_jsm_dec(&n2)) ==
     yq * (fs * p256_jsm_dec(&z2)) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p256_jsmp_half (p256_jsm_dec(&n2))`;
                  `yq * (fs * p256_jsm_dec(&z2)) pow 3`; `&2:int`] JSM_CANCEL) THEN
    ANTS_TAC THENL [CONV_TAC(ONCE_DEPTH_CONV JSM_NUMCONG_CONV) THEN REWRITE_TAC[];
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&2 * p256_jsmp_half (p256_jsm_dec(&n2)) == p256_jsm_dec(&n2)) (mod &p_256)`;
      `(p256_jsm_dec(&n2) == &2 * yq * (fs * p256_jsm_dec(&z2)) pow 3) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(xq:int,yq:int) IN group_carrier p256_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p256_jsm_dec(&yo) ==
     (if p256_jsm_flip n then --yq else yq) * (fs * p256_jsm_dec(&z2)) pow 3)
    (mod &p_256)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `&yo:int`)) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[JSM_DEC_OPS] THEN
    MP_TAC(SPEC `p256_jsmp_half (p256_jsm_dec(&n2))`
      (CONJUNCT1(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS)))) THEN
    UNDISCH_TAC
     `(p256_jsmp_half (p256_jsm_dec(&n2)) ==
       yq * (fs * p256_jsm_dec(&z2)) pow 3) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && (lhs(concl th) = `&yo:int` || lhs(concl th) = `&zo:int`)))) THEN
  ASM_CASES_TAC `p256_jsm_flip n` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
    MAP_EVERY EXISTS_TAC
     [`p256_jsm_dec(&x2)`; `p256_jsm_dec(&yo)`; `fs * p256_jsm_dec(&z2)`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL]] THEN
  SUBGOAL_THEN `group_zpow p256_group P (--(&(p256_jsm_kk n))) =
                group_inv p256_group (SOME(xq,yq))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> if concl th =
      `group_zpow p256_group P (&(p256_jsm_kk n)) = SOME(xq:int,yq:int)`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[JSM_P256_INV] THEN
  MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
  MAP_EVERY EXISTS_TAC
   [`p256_jsm_dec(&x2)`; `p256_jsm_dec(&yo)`; `fs * p256_jsm_dec(&z2)`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM JSM_P256_INV] THEN ASM_SIMP_TAC[GROUP_INV];
    MP_TAC(SPEC `--yq:int` JSM_CONG_REM) THEN
    UNDISCH_TAC `(p256_jsm_dec(&yo) == --yq * (fs * p256_jsm_dec(&z2)) pow 3)
                 (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE]);;

prioritize_int();;
prioritize_real();;
prioritize_num();;
