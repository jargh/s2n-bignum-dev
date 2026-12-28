(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Definitions for the proof of p384_jscalarmul_alt, the scalar              *)
(* multiplication [k]P on NIST P-384 by a run-time comb with five bases,     *)
(* with its field arithmetic in radix 2^48 (eight signed 64-bit limbs per    *)
(* field element): the radix 2^48 representation; the field computations of  *)
(* the code as exact integer let-chains (kp_entry, kp_double, kp_exit,       *)
(* kp_table, kp_step, kp_end, kp_w2end), of which the code computes values   *)
(* congruent modulo p_384; the doubling on tuples; the pair layout of the    *)
(* doubling state; the scalar recoding; the model kp_model of the whole      *)
(* computation; the column step as the code runs it (kp_mstep, kp_msteps);   *)
(* the representation predicate of the result.                               *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "Library/isum.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Field elements in radix 2^48: eight signed 64-bit limbs held in a 512-bit *)
(* number n (a 64-byte cell is bignum_from_memory(a,8) s), value sum_i       *)
(* ival(limb i) 2^(48 i), congruent mod p_384 to the element.                *)
(* ------------------------------------------------------------------------- *)

let r48_value = new_definition
 `r48_value (n:num) =
    isum (0..7) (\i. ival(word(bigdigit n i):int64) * &2 pow (48 * i))`;;

(* Every limb lies in [lo, hi] (as a signed 64-bit integer). *)

let r48_bounded = new_definition
 `r48_bounded (lo:int,hi:int) (n:num) <=>
    !i. i < 8 ==> lo <= ival(word(bigdigit n i):int64) /\
                  ival(word(bigdigit n i):int64) <= hi`;;

(* ------------------------------------------------------------------------- *)
(* The field computations of the code as let-chains over the integers        *)
(* (generated from the formulas of the code generator). Every operation is   *)
(* exact (no modular reduction): the code computes values congruent to these *)
(* modulo p_384, from inputs congruent to the arguments. Names that could    *)
(* clash with HOL Light or ARM-model constants have a trailing underscore.   *)
(* ------------------------------------------------------------------------- *)

(* Entry: the Jacobian input (X,Y,Z), read as the affine point (X,Y) on the
   curve E_Z with a = -3 Z^4, to the doubling state (sigma,t,eta,H), with
   Z^2, Z^6 and 2 Y kept for the exits and the table *)

let kp_entry = new_definition
 `kp_entry (X_:int) (Y_:int) (Z_:int) =
    let Z2_ = Z_ * Z_ in
    let Z4_ = Z2_ * Z2_ in
    let xx = X_ * X_ in
    let nn = Y_ + Y_ in
    let g = nn * nn in
    let L0_ = xx - Z4_ in
    let L_ = &3 * L0_ in
    let g2 = g * g in
    let LL_ = L_ * L_ in
    let gx = g * X_ in
    let gx3 = &3 * gx in
    let D_ = gx3 - LL_ in
    let LD_ = L_ * D_ in
    let DD_ = D_ * D_ in
    let r0 = LD_ + LD_ in
    let r = r0 - g2 in
    let sigma_ = DD_ * D_ in
    let eta0 = nn * r in
    let eta = &6 * eta0 in
    let t = r * r in
    let H_ = g2 * r in
    let Z6_ = Z2_ * Z4_ in
    (sigma_,t,eta,H_,Z2_,Z6_,nn)`;;

(* One doubling of the doubling state *)

let kp_double = new_definition
 `kp_double (sigma_:int) (eta:int) (t:int) (H_:int) =
    let w = H_ - sigma_ in
    let e = w - t in
    let T_ = t * t in
    let ww = w * w in
    let G_ = sigma_ * e in
    let E_ = e * e in
    let F_ = G_ - ww in
    let sigma2 = E_ * G_ in
    let eta2 = eta * F_ in
    let t2 = F_ * F_ in
    let H2_ = T_ * F_ in
    (sigma2,eta2,t2,H2_)`;;

(* Exit from the doubling state: (Xo,No) is the point (x, 2y) at scale Zx
   relative to E_Z, i.e. x = Xo / Zx^2 and 2y = No / Zx^3 *)

let kp_exit = new_definition
 `kp_exit (sigma_:int) (t:int) (eta:int) (H_:int) (Z2_:int) (Z6_:int) =
    let l = H_ + t in
    let st = t * sigma_ in
    let se = sigma_ * eta in
    let e2 = eta * eta in
    let C_ = e2 * se in
    let v = &4 * st in
    let bb = v * H_ in
    let u0 = l * l in
    let u = u0 + v in
    let lb = l * bb in
    let lb6 = &6 * lb in
    let uu = u * u in
    let w0 = uu - lb6 in
    let X0_ = u * w0 in
    let Xo = &27 * X0_ in
    let Zx = C_ * Z2_ in
    let C2_ = C_ * C_ in
    let N0_ = bb * Z6_ in
    let N1_ = N0_ * C2_ in
    let No = &54 * N1_ in
    (Xo,No,Zx)`;;

(* The table: the exits (x,n,M) for S = 2P and P_1..P_4 and P_0 = P as (x0,n0)
   at scale 1, to the 16 entries (tx_i,tn_i) = P_4 + sum_v s_v P_v (s_v = -1
   iff bit v of i is set) and the start point (sx,sn) = S, all as (x, 2y)
   at the common scale F3 *)

let kp_table = new_definition
 `kp_table (xS:int) (nS:int) (MS_:int) (x1:int) (n1:int) (M1_:int) (x2:int)
  (n2:int) (M2_:int) (x3:int) (n3:int) (M3_:int) (x4:int) (n4:int) (M4_:int)
    (x0:int) (n0:int) =
    let pre2 = MS_ * M1_ in
    let pre3 = pre2 * M2_ in
    let pre4 = pre3 * M3_ in
    let suf2 = M3_ * M4_ in
    let suf1 = M2_ * suf2 in
    let suf0 = M1_ * suf1 in
    let cof1 = MS_ * suf1 in
    let cof2 = pre2 * suf2 in
    let cof3 = pre3 * M4_ in
    let F0_ = pre4 * M4_ in
    let c2_S = suf0 * suf0 in
    let c3_S = c2_S * suf0 in
    let XS_ = xS * c2_S in
    let NS_ = nS * c3_S in
    let c2_1 = cof1 * cof1 in
    let c3_1 = c2_1 * cof1 in
    let X1_ = x1 * c2_1 in
    let N1_ = n1 * c3_1 in
    let c2_2 = cof2 * cof2 in
    let c3_2 = c2_2 * cof2 in
    let X2_ = x2 * c2_2 in
    let N2_ = n2 * c3_2 in
    let c2_3 = cof3 * cof3 in
    let c3_3 = c2_3 * cof3 in
    let X3_ = x3 * c2_3 in
    let N3_ = n3 * c3_3 in
    let c2_4 = pre4 * pre4 in
    let c3_4 = c2_4 * pre4 in
    let X4_ = x4 * c2_4 in
    let N4_ = n4 * c3_4 in
    let c2_0 = F0_ * F0_ in
    let c3_0 = c2_0 * F0_ in
    let X0_ = x0 * c2_0 in
    let N0_ = n0 * c3_0 in
    let h_A = X2_ - X3_ in
    let s_A = X3_ + X2_ in
    let e_A = N2_ - N3_ in
    let r_A = N3_ + N2_ in
    let h_B = X0_ - X1_ in
    let s_B = X1_ + X0_ in
    let e_B = N0_ - N1_ in
    let r_B = N1_ + N0_ in
    let Q1_ = h_A * h_B in
    let q2_1 = Q1_ * Q1_ in
    let W1_ = &4 * q2_1 in
    let C1_ = W1_ * Q1_ in
    let w_A = W1_ * s_A in
    let m_Ap = e_A * h_B in
    let mm_Ap = m_Ap * m_Ap in
    let X_Ap = mm_Ap - w_A in
    let t_Ap = X_Ap + X_Ap in
    let t2_Ap = t_Ap - w_A in
    let a_Ap = m_Ap * t2_Ap in
    let b_Ap = C1_ * r_A in
    let N_Ap = a_Ap + b_Ap in
    let m_Am = r_A * h_B in
    let mm_Am = m_Am * m_Am in
    let X_Am = mm_Am - w_A in
    let t_Am = X_Am + X_Am in
    let t2_Am = t_Am - w_A in
    let a_Am = m_Am * t2_Am in
    let b_Am = C1_ * e_A in
    let N_Am = a_Am + b_Am in
    let w_B = W1_ * s_B in
    let m_Bp = e_B * h_A in
    let mm_Bp = m_Bp * m_Bp in
    let X_Bp = mm_Bp - w_B in
    let t_Bp = X_Bp + X_Bp in
    let t2_Bp = t_Bp - w_B in
    let a_Bp = m_Bp * t2_Bp in
    let b_Bp = C1_ * r_B in
    let N_Bp = a_Bp + b_Bp in
    let m_Bm = r_B * h_A in
    let mm_Bm = m_Bm * m_Bm in
    let X_Bm = mm_Bm - w_B in
    let t_Bm = X_Bm + X_Bm in
    let t2_Bm = t_Bm - w_B in
    let a_Bm = m_Bm * t2_Bm in
    let b_Bm = C1_ * e_B in
    let N_Bm = a_Bm + b_Bm in
    let RX1_P4 = X4_ * W1_ in
    let c2x1_P4 = C1_ + C1_ in
    let RN1_P4 = N4_ * c2x1_P4 in
    let RX1_S = XS_ * W1_ in
    let c2x1_S = C1_ + C1_ in
    let RN1_S = NS_ * c2x1_S in
    let h_UA = X_Ap - RX1_P4 in
    let s_UA = RX1_P4 + X_Ap in
    let e_UA = N_Ap - RN1_P4 in
    let r_UA = RN1_P4 + N_Ap in
    let h_UB = X_Am - RX1_P4 in
    let s_UB = RX1_P4 + X_Am in
    let e_UB = N_Am - RN1_P4 in
    let r_UB = RN1_P4 + N_Am in
    let Q2_ = h_UA * h_UB in
    let q2_2 = Q2_ * Q2_ in
    let W2_ = &4 * q2_2 in
    let C2_ = W2_ * Q2_ in
    let w_UA = W2_ * s_UA in
    let m_UAp = e_UA * h_UB in
    let mm_UAp = m_UAp * m_UAp in
    let X_UAp = mm_UAp - w_UA in
    let t_UAp = X_UAp + X_UAp in
    let t2_UAp = t_UAp - w_UA in
    let a_UAp = m_UAp * t2_UAp in
    let b_UAp = C2_ * r_UA in
    let N_UAp = a_UAp + b_UAp in
    let m_UAm = r_UA * h_UB in
    let mm_UAm = m_UAm * m_UAm in
    let X_UAm = mm_UAm - w_UA in
    let t_UAm = X_UAm + X_UAm in
    let t2_UAm = t_UAm - w_UA in
    let a_UAm = m_UAm * t2_UAm in
    let b_UAm = C2_ * e_UA in
    let N_UAm = a_UAm + b_UAm in
    let w_UB = W2_ * s_UB in
    let m_UBp = e_UB * h_UA in
    let mm_UBp = m_UBp * m_UBp in
    let X_UBp = mm_UBp - w_UB in
    let t_UBp = X_UBp + X_UBp in
    let t2_UBp = t_UBp - w_UB in
    let a_UBp = m_UBp * t2_UBp in
    let b_UBp = C2_ * r_UB in
    let N_UBp = a_UBp + b_UBp in
    let m_UBm = r_UB * h_UA in
    let mm_UBm = m_UBm * m_UBm in
    let X_UBm = mm_UBm - w_UB in
    let t_UBm = X_UBm + X_UBm in
    let t2_UBm = t_UBm - w_UB in
    let a_UBm = m_UBm * t2_UBm in
    let b_UBm = C2_ * e_UB in
    let N_UBm = a_UBm + b_UBm in
    let RX2_Bp = X_Bp * W2_ in
    let c2x2_Bp = C2_ + C2_ in
    let RN2_Bp = N_Bp * c2x2_Bp in
    let RX2_Bm = X_Bm * W2_ in
    let c2x2_Bm = C2_ + C2_ in
    let RN2_Bm = N_Bm * c2x2_Bm in
    let RX2_S = RX1_S * W2_ in
    let c2x2_S = C2_ + C2_ in
    let RN2_S = RN1_S * c2x2_S in
    let h_TApBp = RX2_Bp - X_UAp in
    let s_TApBp = X_UAp + RX2_Bp in
    let e_TApBp = RN2_Bp - N_UAp in
    let r_TApBp = N_UAp + RN2_Bp in
    let h_TApBm = RX2_Bm - X_UAp in
    let s_TApBm = X_UAp + RX2_Bm in
    let e_TApBm = RN2_Bm - N_UAp in
    let r_TApBm = N_UAp + RN2_Bm in
    let h_TAmBp = RX2_Bp - X_UAm in
    let s_TAmBp = X_UAm + RX2_Bp in
    let e_TAmBp = RN2_Bp - N_UAm in
    let r_TAmBp = N_UAm + RN2_Bp in
    let h_TAmBm = RX2_Bm - X_UAm in
    let s_TAmBm = X_UAm + RX2_Bm in
    let e_TAmBm = RN2_Bm - N_UAm in
    let r_TAmBm = N_UAm + RN2_Bm in
    let h_TBpBp = RX2_Bp - X_UBp in
    let s_TBpBp = X_UBp + RX2_Bp in
    let e_TBpBp = RN2_Bp - N_UBp in
    let r_TBpBp = N_UBp + RN2_Bp in
    let h_TBpBm = RX2_Bm - X_UBp in
    let s_TBpBm = X_UBp + RX2_Bm in
    let e_TBpBm = RN2_Bm - N_UBp in
    let r_TBpBm = N_UBp + RN2_Bm in
    let h_TBmBp = RX2_Bp - X_UBm in
    let s_TBmBp = X_UBm + RX2_Bp in
    let e_TBmBp = RN2_Bp - N_UBm in
    let r_TBmBp = N_UBm + RN2_Bp in
    let h_TBmBm = RX2_Bm - X_UBm in
    let s_TBmBm = X_UBm + RX2_Bm in
    let e_TBmBm = RN2_Bm - N_UBm in
    let r_TBmBm = N_UBm + RN2_Bm in
    let lp3_2 = h_TApBp * h_TApBm in
    let lp3_3 = lp3_2 * h_TAmBp in
    let lp3_4 = lp3_3 * h_TAmBm in
    let lp3_5 = lp3_4 * h_TBpBp in
    let lp3_6 = lp3_5 * h_TBpBm in
    let lp3_7 = lp3_6 * h_TBmBp in
    let ls3_5 = h_TBmBp * h_TBmBm in
    let ls3_4 = h_TBpBm * ls3_5 in
    let ls3_3 = h_TBpBp * ls3_4 in
    let ls3_2 = h_TAmBm * ls3_3 in
    let ls3_1 = h_TAmBp * ls3_2 in
    let ls3_0 = h_TApBm * ls3_1 in
    let ll3_1 = h_TApBp * ls3_1 in
    let ll3_2 = lp3_2 * ls3_2 in
    let ll3_3 = lp3_3 * ls3_3 in
    let ll3_4 = lp3_4 * ls3_4 in
    let ll3_5 = lp3_5 * ls3_5 in
    let ll3_6 = lp3_6 * h_TBmBm in
    let Q3_ = lp3_7 * h_TBmBm in
    let q2_3 = Q3_ * Q3_ in
    let W3_ = &4 * q2_3 in
    let C3_ = W3_ * Q3_ in
    let w_TApBp = W3_ * s_TApBp in
    let m_TApBpp = e_TApBp * ls3_0 in
    let mm_TApBpp = m_TApBpp * m_TApBpp in
    let X_TApBpp = mm_TApBpp - w_TApBp in
    let t_TApBpp = X_TApBpp + X_TApBpp in
    let t2_TApBpp = t_TApBpp - w_TApBp in
    let a_TApBpp = m_TApBpp * t2_TApBpp in
    let b_TApBpp = C3_ * r_TApBp in
    let N_TApBpp = a_TApBpp + b_TApBpp in
    let m_TApBpm = r_TApBp * ls3_0 in
    let mm_TApBpm = m_TApBpm * m_TApBpm in
    let X_TApBpm = mm_TApBpm - w_TApBp in
    let t_TApBpm = X_TApBpm + X_TApBpm in
    let t2_TApBpm = t_TApBpm - w_TApBp in
    let a_TApBpm = m_TApBpm * t2_TApBpm in
    let b_TApBpm = C3_ * e_TApBp in
    let N_TApBpm = a_TApBpm + b_TApBpm in
    let w_TApBm = W3_ * s_TApBm in
    let m_TApBmp = e_TApBm * ll3_1 in
    let mm_TApBmp = m_TApBmp * m_TApBmp in
    let X_TApBmp = mm_TApBmp - w_TApBm in
    let t_TApBmp = X_TApBmp + X_TApBmp in
    let t2_TApBmp = t_TApBmp - w_TApBm in
    let a_TApBmp = m_TApBmp * t2_TApBmp in
    let b_TApBmp = C3_ * r_TApBm in
    let N_TApBmp = a_TApBmp + b_TApBmp in
    let m_TApBmm = r_TApBm * ll3_1 in
    let mm_TApBmm = m_TApBmm * m_TApBmm in
    let X_TApBmm = mm_TApBmm - w_TApBm in
    let t_TApBmm = X_TApBmm + X_TApBmm in
    let t2_TApBmm = t_TApBmm - w_TApBm in
    let a_TApBmm = m_TApBmm * t2_TApBmm in
    let b_TApBmm = C3_ * e_TApBm in
    let N_TApBmm = a_TApBmm + b_TApBmm in
    let w_TAmBp = W3_ * s_TAmBp in
    let m_TAmBpp = e_TAmBp * ll3_2 in
    let mm_TAmBpp = m_TAmBpp * m_TAmBpp in
    let X_TAmBpp = mm_TAmBpp - w_TAmBp in
    let t_TAmBpp = X_TAmBpp + X_TAmBpp in
    let t2_TAmBpp = t_TAmBpp - w_TAmBp in
    let a_TAmBpp = m_TAmBpp * t2_TAmBpp in
    let b_TAmBpp = C3_ * r_TAmBp in
    let N_TAmBpp = a_TAmBpp + b_TAmBpp in
    let m_TAmBpm = r_TAmBp * ll3_2 in
    let mm_TAmBpm = m_TAmBpm * m_TAmBpm in
    let X_TAmBpm = mm_TAmBpm - w_TAmBp in
    let t_TAmBpm = X_TAmBpm + X_TAmBpm in
    let t2_TAmBpm = t_TAmBpm - w_TAmBp in
    let a_TAmBpm = m_TAmBpm * t2_TAmBpm in
    let b_TAmBpm = C3_ * e_TAmBp in
    let N_TAmBpm = a_TAmBpm + b_TAmBpm in
    let w_TAmBm = W3_ * s_TAmBm in
    let m_TAmBmp = e_TAmBm * ll3_3 in
    let mm_TAmBmp = m_TAmBmp * m_TAmBmp in
    let X_TAmBmp = mm_TAmBmp - w_TAmBm in
    let t_TAmBmp = X_TAmBmp + X_TAmBmp in
    let t2_TAmBmp = t_TAmBmp - w_TAmBm in
    let a_TAmBmp = m_TAmBmp * t2_TAmBmp in
    let b_TAmBmp = C3_ * r_TAmBm in
    let N_TAmBmp = a_TAmBmp + b_TAmBmp in
    let m_TAmBmm = r_TAmBm * ll3_3 in
    let mm_TAmBmm = m_TAmBmm * m_TAmBmm in
    let X_TAmBmm = mm_TAmBmm - w_TAmBm in
    let t_TAmBmm = X_TAmBmm + X_TAmBmm in
    let t2_TAmBmm = t_TAmBmm - w_TAmBm in
    let a_TAmBmm = m_TAmBmm * t2_TAmBmm in
    let b_TAmBmm = C3_ * e_TAmBm in
    let N_TAmBmm = a_TAmBmm + b_TAmBmm in
    let w_TBpBp = W3_ * s_TBpBp in
    let m_TBpBpp = e_TBpBp * ll3_4 in
    let mm_TBpBpp = m_TBpBpp * m_TBpBpp in
    let X_TBpBpp = mm_TBpBpp - w_TBpBp in
    let t_TBpBpp = X_TBpBpp + X_TBpBpp in
    let t2_TBpBpp = t_TBpBpp - w_TBpBp in
    let a_TBpBpp = m_TBpBpp * t2_TBpBpp in
    let b_TBpBpp = C3_ * r_TBpBp in
    let N_TBpBpp = a_TBpBpp + b_TBpBpp in
    let m_TBpBpm = r_TBpBp * ll3_4 in
    let mm_TBpBpm = m_TBpBpm * m_TBpBpm in
    let X_TBpBpm = mm_TBpBpm - w_TBpBp in
    let t_TBpBpm = X_TBpBpm + X_TBpBpm in
    let t2_TBpBpm = t_TBpBpm - w_TBpBp in
    let a_TBpBpm = m_TBpBpm * t2_TBpBpm in
    let b_TBpBpm = C3_ * e_TBpBp in
    let N_TBpBpm = a_TBpBpm + b_TBpBpm in
    let w_TBpBm = W3_ * s_TBpBm in
    let m_TBpBmp = e_TBpBm * ll3_5 in
    let mm_TBpBmp = m_TBpBmp * m_TBpBmp in
    let X_TBpBmp = mm_TBpBmp - w_TBpBm in
    let t_TBpBmp = X_TBpBmp + X_TBpBmp in
    let t2_TBpBmp = t_TBpBmp - w_TBpBm in
    let a_TBpBmp = m_TBpBmp * t2_TBpBmp in
    let b_TBpBmp = C3_ * r_TBpBm in
    let N_TBpBmp = a_TBpBmp + b_TBpBmp in
    let m_TBpBmm = r_TBpBm * ll3_5 in
    let mm_TBpBmm = m_TBpBmm * m_TBpBmm in
    let X_TBpBmm = mm_TBpBmm - w_TBpBm in
    let t_TBpBmm = X_TBpBmm + X_TBpBmm in
    let t2_TBpBmm = t_TBpBmm - w_TBpBm in
    let a_TBpBmm = m_TBpBmm * t2_TBpBmm in
    let b_TBpBmm = C3_ * e_TBpBm in
    let N_TBpBmm = a_TBpBmm + b_TBpBmm in
    let w_TBmBp = W3_ * s_TBmBp in
    let m_TBmBpp = e_TBmBp * ll3_6 in
    let mm_TBmBpp = m_TBmBpp * m_TBmBpp in
    let X_TBmBpp = mm_TBmBpp - w_TBmBp in
    let t_TBmBpp = X_TBmBpp + X_TBmBpp in
    let t2_TBmBpp = t_TBmBpp - w_TBmBp in
    let a_TBmBpp = m_TBmBpp * t2_TBmBpp in
    let b_TBmBpp = C3_ * r_TBmBp in
    let N_TBmBpp = a_TBmBpp + b_TBmBpp in
    let m_TBmBpm = r_TBmBp * ll3_6 in
    let mm_TBmBpm = m_TBmBpm * m_TBmBpm in
    let X_TBmBpm = mm_TBmBpm - w_TBmBp in
    let t_TBmBpm = X_TBmBpm + X_TBmBpm in
    let t2_TBmBpm = t_TBmBpm - w_TBmBp in
    let a_TBmBpm = m_TBmBpm * t2_TBmBpm in
    let b_TBmBpm = C3_ * e_TBmBp in
    let N_TBmBpm = a_TBmBpm + b_TBmBpm in
    let w_TBmBm = W3_ * s_TBmBm in
    let m_TBmBmp = e_TBmBm * lp3_7 in
    let mm_TBmBmp = m_TBmBmp * m_TBmBmp in
    let X_TBmBmp = mm_TBmBmp - w_TBmBm in
    let t_TBmBmp = X_TBmBmp + X_TBmBmp in
    let t2_TBmBmp = t_TBmBmp - w_TBmBm in
    let a_TBmBmp = m_TBmBmp * t2_TBmBmp in
    let b_TBmBmp = C3_ * r_TBmBm in
    let N_TBmBmp = a_TBmBmp + b_TBmBmp in
    let m_TBmBmm = r_TBmBm * lp3_7 in
    let mm_TBmBmm = m_TBmBmm * m_TBmBmm in
    let X_TBmBmm = mm_TBmBmm - w_TBmBm in
    let t_TBmBmm = X_TBmBmm + X_TBmBmm in
    let t2_TBmBmm = t_TBmBmm - w_TBmBm in
    let a_TBmBmm = m_TBmBmm * t2_TBmBmm in
    let b_TBmBmm = C3_ * e_TBmBm in
    let N_TBmBmm = a_TBmBmm + b_TBmBmm in
    let RX3_S = RX2_S * W3_ in
    let c2x3_S = C3_ + C3_ in
    let RN3_S = RN2_S * c2x3_S in
    let tx12 = X_TApBpp in
    let tn12 = N_TApBpp in
    let tx15 = X_TApBpm in
    let tn15 = --N_TApBpm in
    let tx14 = X_TApBmp in
    let tn14 = N_TApBmp in
    let tx13 = X_TApBmm in
    let tn13 = --N_TApBmm in
    let tx3 = X_TAmBpp in
    let tn3 = --N_TAmBpp in
    let tx0 = X_TAmBpm in
    let tn0 = N_TAmBpm in
    let tx1 = X_TAmBmp in
    let tn1 = --N_TAmBmp in
    let tx2 = X_TAmBmm in
    let tn2 = N_TAmBmm in
    let tx4 = X_TBpBpp in
    let tn4 = N_TBpBpp in
    let tx7 = X_TBpBpm in
    let tn7 = --N_TBpBpm in
    let tx6 = X_TBpBmp in
    let tn6 = N_TBpBmp in
    let tx5 = X_TBpBmm in
    let tn5 = --N_TBpBmm in
    let tx11 = X_TBmBpp in
    let tn11 = --N_TBmBpp in
    let tx8 = X_TBmBpm in
    let tn8 = N_TBmBpm in
    let tx9 = X_TBmBmp in
    let tn9 = --N_TBmBmp in
    let tx10 = X_TBmBmm in
    let tn10 = N_TBmBmm in
    let sx = RX3_S in
    let sn = RN3_S in
    let Q12_ = Q1_ * Q2_ in
    let Q123_ = Q12_ * Q3_ in
    let FQ_ = F0_ * Q123_ in
    let F3_ = &8 * FQ_ in
    (tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7, tx8, tx9, tx10, tx11, tx12, tx13,
     tx14, tx15, tn0, tn1, tn2, tn3, tn4, tn5, tn6, tn7, tn8, tn9, tn10, tn11,
       tn12, tn13, tn14, tn15, sx, sn, F3_)`;;

(* A column step R := 2 R + T on the state (X,h,z,e,W2), with (x,n) the
   column's entry, m the previous column's n and v the next column's x *)

let kp_step = new_definition
 `kp_step (X_:int) (h:int) (z:int) (e:int) (W2_:int) (m:int) (x:int) (n:int)
  (v:int) =
    let I_ = h * h in
    let N1_ = n * e in
    let G_ = m * e in
    let N_ = W2_ - G_ in
    let r = N1_ - N_ in
    let rr = r * r in
    let h3 = &3 * X_ in
    let hX = h + h3 in
    let S_ = I_ * hX in
    let d = h * N_ in
    let S4_ = &4 * S_ in
    let E_ = rr - S4_ in
    let u = r * E_ in
    let EE_ = E_ * E_ in
    let f = d * I_ in
    let f4 = &4 * f in
    let k = u + f4 in
    let kf = k + f4 in
    let dk = d * k in
    let Nn = N_ * kf in
    let EEE_ = EE_ * E_ in
    let z2 = z * EE_ in
    let Nn2 = Nn + Nn in
    let NE_ = Nn2 + EE_ in
    let w2 = k * NE_ in
    let W22_ = w2 + w2 in
    let e2 = e * EEE_ in
    let X1_ = x * z2 in
    let U_ = v * z2 in
    let dk4 = &4 * dk in
    let X2_ = X1_ + dk4 in
    let h2 = U_ - X2_ in
    (X2_,h2,z2,e2,W22_)`;;

(* The end: the final state (X, W2, z, e) and the last column's n to the
   Jacobian output (Xo,Yo,Zo) on E (the scale-2 Jacobian triple of R) *)

let kp_end = new_definition
 `kp_end (X_:int) (W2_:int) (z:int) (e:int) (n:int) (F3_:int) (Z_:int) =
    let ne = n * e in
    let Nf = W2_ - ne in
    let Xz = X_ * z in
    let Xo = &4 * Xz in
    let Ye = Nf * e in
    let Yo = &4 * Ye in
    let FZ_ = F3_ * Z_ in
    let FZ2_ = &2 * FZ_ in
    let Zo = z * FZ2_ in
    (Xo,Yo,Zo)`;;

(* kp_end as computed by the code, from the state with W2 = 2 k NE *)

let kp_w2end = new_definition
 `kp_w2end (k:int) (NE_:int) (X_:int) (z:int) (e:int) (n:int) (F3_:int)
  (Z_:int) =
    let w = k * NE_ in
    let W2_ = w + w in
    let ne = n * e in
    let Nf = W2_ - ne in
    let Xz = X_ * z in
    let Xo = &4 * Xz in
    let Ye = Nf * e in
    let Yo = &4 * Ye in
    let FZ_ = F3_ * Z_ in
    let FZ2_ = &2 * FZ_ in
    let Zo = z * FZ2_ in
    (Xo,Yo,Zo)`;;

(* ------------------------------------------------------------------------- *)
(* The glue: the recoding of the scalar as HOL functions (k -> k MOD n_384   *)
(* -> glue_half_n384 -> + glue_recode_c0); the column bits of the lookups,   *)
(* in terms of the chunk words chw = bignum_from_memory (ch,10) s: for v =   *)
(* 0..4 the 128-bit number 2^64 A_v + B_v, of which column c uses bit 127 -  *)
(* c; the shifted chunk words; the negated cells; the selection masks.       *)
(* ------------------------------------------------------------------------- *)

let glue_half_n384 = new_definition
 `glue_half_n384 x = if EVEN x then x DIV 2 else (x + n_384) DIV 2`;;

let glue_recode_c0 = new_definition
 `glue_recode_c0 = (2 EXP 385 - 1 - n_384) DIV 2 - 2 EXP 77`;;

let glue_recode_u = new_definition
 `glue_recode_u k = glue_half_n384 (k MOD n_384) + glue_recode_c0`;;

let glue_chunkw = new_definition
 `glue_chunkw chw v =
  2 EXP 64 * bigdigit chw (2 * v) + bigdigit chw (2 * v + 1)`;;

let glue_lookup_bit = new_definition
 `glue_lookup_bit chw v c <=> ODD(glue_chunkw chw v DIV 2 EXP (127 - c))`;;

let glue_lookup_b4 = new_definition
 `glue_lookup_b4 chw c <=> glue_lookup_bit chw 4 c`;;

let glue_lookup_idx = new_definition
 `glue_lookup_idx chw c =
    bitval(~(glue_lookup_bit chw 0 c <=> glue_lookup_b4 chw c)) +
    2 * bitval(~(glue_lookup_bit chw 1 c <=> glue_lookup_b4 chw c)) +
    4 * bitval(~(glue_lookup_bit chw 2 c <=> glue_lookup_b4 chw c)) +
    8 * bitval(~(glue_lookup_bit chw 3 c <=> glue_lookup_b4 chw c))`;;

(* limbwise two's complement negation of an eight-limb cell                  *)

let glue_neg48 = new_definition
 `glue_neg48 n =
    bignum_of_wordlist
     [word_neg(word(bigdigit n 0)):int64; word_neg(word(bigdigit n 1));
      word_neg(word(bigdigit n 2)); word_neg(word(bigdigit n 3));
      word_neg(word(bigdigit n 4)); word_neg(word(bigdigit n 5));
      word_neg(word(bigdigit n 6)); word_neg(word(bigdigit n 7))]`;;

(* the shifted chunk words held in A_v, B_v after n single-bit shifts        *)

let glue_hi = new_definition
 `glue_hi chw v n = word((glue_chunkw chw v * 2 EXP n) DIV 2 EXP 64):int64`;;

let glue_lo = new_definition
 `glue_lo chw v n = word(glue_chunkw chw v * 2 EXP n):int64`;;

(* the selection masks (cmeq of the entry counter and the index)             *)

let glue_mask = new_definition
 `glue_mask b = if b then word_not(word 0):int128 else word 0`;;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* One doubling on the tuple (sigma, eta, t, H), the argument and result     *)
(* order of kp_double; n doublings are ITER n kp_double_tuple.               *)
(* ------------------------------------------------------------------------- *)

let kp_double_tuple = new_definition
 `kp_double_tuple (s:int#int#int#int) =
    kp_double (FST s) (FST(SND s)) (FST(SND(SND s))) (SND(SND(SND s)))`;;

(* ------------------------------------------------------------------------- *)
(* The pair layout of the doubling state: two R48 elements a, b held as      *)
(* 16-byte pairs [a_i, b_i], i = 0..7, i.e. a 128-byte area m =              *)
(* bignum_from_memory(p,16) s whose word 2 i is limb i of a and word 2 i + 1 *)
(* is limb i of b. kp_pair_fst m and kp_pair_snd m are the two 8-limb        *)
(* numbers, so the elements are r48_value(kp_pair_fst m),                    *)
(* r48_value(kp_pair_snd m).                                                 *)
(* ------------------------------------------------------------------------- *)

let kp_pair_fst = new_definition
 `kp_pair_fst (m:num) =
    bignum_of_wordlist
     (MAP (\i. word(bigdigit m (2 * i)):int64) [0;1;2;3;4;5;6;7])`;;

let kp_pair_snd = new_definition
 `kp_pair_snd (m:num) =
    bignum_of_wordlist
     (MAP (\i. word(bigdigit m (2 * i + 1)):int64) [0;1;2;3;4;5;6;7])`;;

(* ------------------------------------------------------------------------- *)
(* The scalar recoding: k (any num) -> k MOD n_384 -> kp_khalf k (k/2 mod    *)
(* n_384) -> the 385-bit u = kp_u k = kp_khalf k + kp_c0; the bits of u      *)
(* select the table entries of the columns (kp_bit, kp_idx).                 *)
(* ------------------------------------------------------------------------- *)

let kp_c0 = new_definition
 `kp_c0 = (2 EXP 385 - 1 - n_384) DIV 2 - 2 EXP 77`;;

let kp_khalf = new_definition
 `kp_khalf k = if EVEN(k MOD n_384) then (k MOD n_384) DIV 2
               else (k MOD n_384 + n_384) DIV 2`;;

let kp_u = new_definition
 `kp_u k = kp_khalf k + kp_c0`;;

let kp_bit = new_definition
 `kp_bit u i <=> ODD(u DIV 2 EXP i)`;;

let kp_idx = new_definition
 `kp_idx u j =
    nsum (0..3) (\v. bitval(~(kp_bit u (77 * v + j) <=> kp_bit u (308 + j))) *
                     2 EXP v)`;;

(* ------------------------------------------------------------------------- *)
(* The model of the whole computation: entry, five blocks of 1, 76, 77, 77,  *)
(* 77 doublings each followed by an exit, the table, 77 column steps, the    *)
(* end.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* The step loop over arbitrary column data: column c (0..76) has entry      *)
(* (xs c, ns c); the state is (X,h,z,e,W2,m), m = the previous column's n    *)
(* (0 before the first column); the step of column c uses v = xs (c + 1).    *)

let kp_cstep = define
 `kp_cstep (xs:num->int) (ns:num->int) c
           (xr:int,hr:int,zr:int,er:int,wr:int,mr:int) =
    let (x2,h2,z2,e2,w2) =
      kp_step xr hr zr er wr mr (xs c) (ns c) (xs (c + 1)) in
    (x2,h2,z2,e2,w2,ns c)`;;

let kp_steps = define
 `kp_steps (xs:num->int) (ns:num->int) 0 (st:int#int#int#int#int#int) = st /\
  kp_steps xs ns (SUC c) st = kp_cstep xs ns c (kp_steps xs ns c st)`;;

(* The model's columns: column c processes j = 76 - c; its entry is          *)
(* x = tx_idx, n = tn_idx if bit (308 + j) of u is 1, else --tn_idx, with    *)
(* idx = kp_idx u j (for c = 77, 76 - c = 0: the last step's v is not used). *)

let kp_colx = new_definition
 `kp_colx (u:num) (txs:int list) (j:num) = EL (kp_idx u j) txs`;;

let kp_coln = new_definition
 `kp_coln (u:num) (tns:int list) (j:num) =
    if kp_bit u (308 + j) then EL (kp_idx u j) tns
    else --(EL (kp_idx u j) tns)`;;

let kp_colxs = new_definition
 `kp_colxs (u:num) (txs:int list) (c:num) = kp_colx u txs (76 - c)`;;

let kp_colns = new_definition
 `kp_colns (u:num) (tns:int list) (c:num) = kp_coln u tns (76 - c)`;;

(* The model. X, Y, Z: the Jacobian input; k: the scalar.                    *)

let kp_model = new_definition
 `kp_model k (X:int) (Y:int) (Z:int) =
    let (sg,t,eta,h,z2,z6,nn) = kp_entry X Y Z in
    let (sg1,eta1,t1,h1) = ITER 1 kp_double_tuple (sg,eta,t,h) in
    let (xS,nS,MS) = kp_exit sg1 t1 eta1 h1 z2 z6 in
    let (sg2,eta2,t2,h2) = ITER 76 kp_double_tuple (sg1,eta1,t1,h1) in
    let (x1,n1,M1) = kp_exit sg2 t2 eta2 h2 z2 z6 in
    let (sg3,eta3,t3,h3) = ITER 77 kp_double_tuple (sg2,eta2,t2,h2) in
    let (x2,n2,M2) = kp_exit sg3 t3 eta3 h3 z2 z6 in
    let (sg4,eta4,t4,h4) = ITER 77 kp_double_tuple (sg3,eta3,t3,h3) in
    let (x3,n3,M3) = kp_exit sg4 t4 eta4 h4 z2 z6 in
    let (sg5,eta5,t5,h5) = ITER 77 kp_double_tuple (sg4,eta4,t4,h4) in
    let (x4,n4,M4) = kp_exit sg5 t5 eta5 h5 z2 z6 in
    let (tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7, tx8, tx9, tx10, tx11, tx12,
         tx13, tx14, tx15, tn0, tn1, tn2, tn3, tn4, tn5, tn6, tn7, tn8, tn9,
           tn10, tn11, tn12, tn13, tn14, tn15, sx, sn, F3) =
      kp_table xS nS MS x1 n1 M1 x2 n2 M2 x3 n3 M3 x4 n4 M4 X nn in
    let txs = [tx0; tx1; tx2; tx3; tx4; tx5; tx6; tx7; tx8; tx9; tx10; tx11;
               tx12; tx13; tx14; tx15] in
    let tns = [tn0; tn1; tn2; tn3; tn4; tn5; tn6; tn7; tn8; tn9; tn10; tn11;
               tn12; tn13; tn14; tn15] in
    let u = kp_u k in
    let (xf,hf,zf,ef,wf,mf) =
      kp_steps (kp_colxs u txs) (kp_colns u tns) 77
               (sx,kp_colxs u txs 0 - sx,&1,&1,sn,&0) in
    kp_end xf wf zf ef mf F3 Z`;;

(* ------------------------------------------------------------------------- *)
(* The column step as the code runs it: the machine state (X,h,z,e,k,NE,U)   *)
(* of the step loop, with the column data x = x_c, n = n_c, m = n_(c-1), v = *)
(* x_(c+1); one let per value computed by the code (generated from the code  *)
(* generator), and the loop over the columns.                                *)
(* ------------------------------------------------------------------------- *)

let kp_mstep = new_definition
 `kp_mstep (X_:int) (h:int) (z:int) (e:int) (kp:int) (NEp:int) (Uo:int) (x:int)
  (n:int) (m:int) (v:int) =
    let w = kp * NEp in
    let W2_ = w + w in
    let I_ = h * h in
    let hX = Uo + &2 * X_ in
    let N1_ = n * e in
    let G_ = m * e in
    let N_ = W2_ - G_ in
    let r = N1_ - N_ in
    let d = h * N_ in
    let rr = r * r in
    let S_ = I_ * hX in
    let E_ = rr - &4 * S_ in
    let u = r * E_ in
    let f = d * I_ in
    let EE_ = E_ * E_ in
    let z2 = z * EE_ in
    let X1_ = x * z2 in
    let U_ = v * z2 in
    let kk = u + &4 * f in
    let kf = kk + &4 * f in
    let dk = d * kk in
    let Nn = N_ * kf in
    let EEE_ = EE_ * E_ in
    let e2 = e * EEE_ in
    let NE_ = EE_ + &2 * Nn in
    let X2_ = X1_ + &4 * dk in
    let h2 = U_ - X2_ in
    (X2_,h2,z2,e2,kk,NE_,U_)`;;

let kp_mcstep = define
 `kp_mcstep (xs:num->int) (ns:num->int) c
            (X_:int,h:int,z:int,e:int,k:int,NE_:int,U_:int) =
    kp_mstep X_ h z e k NE_ U_ (xs c) (ns c)
             (if c = 0 then &0 else ns (c - 1)) (xs (c + 1))`;;

let kp_msteps = define
 `kp_msteps (xs:num->int) (ns:num->int) 0
            (st:int#int#int#int#int#int#int) = st /\
  kp_msteps xs ns (SUC c) st = kp_mcstep xs ns c (kp_msteps xs ns c st)`;;

(* ------------------------------------------------------------------------- *)
(* The representation of a point of P-384 in plain Jacobian coordinates (the *)
(* same definition as in the other P-384 proofs).                            *)
(* ------------------------------------------------------------------------- *)

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

prioritize_int();;
prioritize_real();;
prioritize_num();;
