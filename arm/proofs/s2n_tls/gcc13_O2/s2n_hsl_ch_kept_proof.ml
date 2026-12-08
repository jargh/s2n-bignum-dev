(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_kept_spec.ml: the bytes of the     *)
(* connection that the handler of the ClientHello keeps (numbers: the        *)
(* arithmetic of the bytes of a number and of the splices of writes, the     *)
(* chain of the pieces of the three statements of the chain; states: the     *)
(* reads of a region as the bytes of a number), the frame of the chain as    *)
(* equations of the bytes, and the classification of the kept bytes.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: the bytes of a number, of a number after writes               *)
(* (S2N_HCK_SPLICE), and the words of their values.                          *)
(* ------------------------------------------------------------------------- *)

(* the l bytes of a number reduced to its low bytes *)
let S2N_HCK_MOD_DIV = prove
 (`!y n k m. k + m <= n
     ==> ((y MOD 2 EXP (8 * n)) DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m) =
         (y DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (8 * n) (8 * k + 8 * m) = 8 * k + 8 * m` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_HCK_ELP_ELP = prove
 (`!x a n k m. k + m <= n
     ==> S2N_HCK_ELP (S2N_HCK_ELP x a n) k m =
         S2N_HCK_ELP x (a + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_ELP] THEN
  ASM_SIMP_TAC[S2N_HCK_MOD_DIV] THEN
  REWRITE_TAC[DIV_DIV; LEFT_ADD_DISTRIB; EXP_ADD]);;

(* the bytes of a sum a + 2^(8s) * w from the byte s on are those of w *)
let S2N_HCK_HIGH1 = prove
 (`!a w s k m. a < 2 EXP (8 * s) /\ s <= k
     ==> S2N_HCK_ELP (a + 2 EXP (8 * s) * w) k m =
         S2N_HCK_ELP w (k - s) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_ELP] THEN
  SUBGOAL_THEN `a DIV 2 EXP (8 * s) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a + 2 EXP (8 * s) * w) DIV 2 EXP (8 * s) = w`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `?j. k = s + j` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - s` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(s + j) - s = j`; LEFT_ADD_DISTRIB; EXP_ADD;
              GSYM DIV_DIV] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_HIGH2 = prove
 (`!a b r s l k m. a < 2 EXP (8 * s) /\ b < 2 EXP (8 * l) /\ s + l <= k
     ==> S2N_HCK_ELP (a + 2 EXP (8 * s) * (b + 2 EXP (8 * l) * r))
           k m =
         S2N_HCK_ELP r (k - s - l) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b + 2 EXP (8 * l) * r`; `s:num`; `k:num`; `m:num`]
         S2N_HCK_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`b:num`; `r:num`; `l:num`; `k - s:num`; `m:num`]
         S2N_HCK_HIGH1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* the low bytes of a sum a + 2^(8s) * w, with a = a number mod 2^(8s) *)
let S2N_HCK_LOW1 = prove
 (`!c k0 s w k m. k + m <= s
     ==> S2N_HCK_ELP
           ((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) k m =
         S2N_HCK_ELP c (k0 + k) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) + 2 EXP (8 * s) * w) MOD
    2 EXP (8 * s) = S2N_HCK_ELP c k0 s`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCK_ELP; MOD_MULT_ADD] THEN
    REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * s) +
                 2 EXP (8 * s) * w`; `s:num`; `k:num`; `m:num`]
         S2N_HCK_MOD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC S2N_HCK_ELP_ELP THEN
  ASM_REWRITE_TAC[]);;

(* the four steps for the splice of a list of writes *)
let S2N_HCK_SPLICE_NIL = prove
 (`!c k0 n k m. k + m <= n - k0
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c k0 n []) k m =
         S2N_HCK_ELP c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_SPLICE] THEN
  REWRITE_TAC[GSYM S2N_HCK_ELP] THEN
  MATCH_MP_TAC S2N_HCK_ELP_ELP THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_SPLICE_LOW = prove
 (`!c k0 n kw l v rest k m. k + m <= kw - k0
     ==> S2N_HCK_ELP
           (S2N_HCK_SPLICE c k0 n (CONS (kw,l,v) rest)) k m =
         S2N_HCK_ELP c (k0 + k) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_SPLICE; FST; SND] THEN
  MATCH_MP_TAC S2N_HCK_LOW1 THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_SPLICE_HIGH = prove
 (`!c k0 n kw l v rest k m. (kw - k0) + l <= k
     ==> S2N_HCK_ELP
           (S2N_HCK_SPLICE c k0 n (CONS (kw,l,v) rest)) k m =
         S2N_HCK_ELP
           (S2N_HCK_SPLICE c (kw + l) n rest) (k - (kw - k0) - l) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HCK_SPLICE; FST; SND] THEN
  MATCH_MP_TAC S2N_HCK_HIGH2 THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH]);;

let S2N_HCK_SPLICE_HIT = prove
 (`!c k0 n kw l v rest.
     S2N_HCK_ELP
       (S2N_HCK_SPLICE c k0 n (CONS (kw,l,v) rest)) (kw - k0) l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_SPLICE; FST; SND] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (kw - k0))`;
    `v MOD 2 EXP (8 * l) + 2 EXP (8 * l) *
     S2N_HCK_SPLICE c (kw + l) n rest`;
    `kw - k0:num`; `kw - k0:num`; `l:num`] S2N_HCK_HIGH1) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH; LE_REFL; SUB_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_HCK_ELP; MULT_CLAUSES; EXP; DIV_1] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN REWRITE_TAC[MOD_MOD_REFL]);;


(* ------------------------------------------------------------------------- *)
(* The bytes of a splice outside the writes, and the pieces of the           *)
(* chain of the statements.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_SORTED = define
 `(S2N_HCK_SORTED (k0:num) ([]:(num#num#num)list) <=> T) /\
  (S2N_HCK_SORTED k0 (CONS w rest) <=>
     k0 <= FST w /\ S2N_HCK_SORTED (FST w + FST(SND w)) rest)`;;

let S2N_HCK_OUTSIDE = define
 `(S2N_HCK_OUTSIDE (a:num) (b:num) ([]:(num#num#num)list) <=> T) /\
  (S2N_HCK_OUTSIDE a b (CONS w rest) <=>
     (a + b <= FST w \/ FST w + FST(SND w) <= a) /\
     S2N_HCK_OUTSIDE a b rest)`;;

let S2N_HCK_SPLICE_OUT = prove
 (`!(W:(num#num#num)list) c k0 n a b.
     S2N_HCK_SORTED k0 W /\ k0 <= a /\ a + b <= n /\ S2N_HCK_OUTSIDE a b W
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c k0 n W) (a - k0) b =
         S2N_HCK_ELP c a b`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:num`; `k0:num`; `n:num`; `a - k0`; `b:num`]
                 S2N_HCK_SPLICE_NIL) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `k0 + (a - k0) = a` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    SPEC_TAC(`h:num#num#num`,`w:num#num#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`kw:num`; `l:num`; `v:num`; `c:num`; `k0:num`;
                         `n:num`; `a:num`; `b:num`] THEN
    REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
    STRIP_TAC THENL
     [MP_TAC(SPECL [`c:num`; `k0:num`; `n:num`; `kw:num`; `l:num`; `v:num`;
                    `t:(num#num#num)list`; `a - k0`; `b:num`]
                   S2N_HCK_SPLICE_LOW) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `k0 + (a - k0) = a` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[]];
      MP_TAC(SPECL [`c:num`; `k0:num`; `n:num`; `kw:num`; `l:num`; `v:num`;
                    `t:(num#num#num)list`; `a - k0`; `b:num`]
                   S2N_HCK_SPLICE_HIGH) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `a - k0 - (kw - k0) - l = a - (kw + l)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `kw + l`; `n:num`; `a:num`;
                                    `b:num`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC]]);;


let S2N_HCK_PIECE1 = prove
 (`!cn ccp q n (W:(num#num#num)list) a b.
     S2N_HCK_ELP cn q n =
     S2N_HCK_SPLICE (S2N_HCK_ELP ccp q n) 0 n W /\
     S2N_HCK_SORTED 0 W /\ q <= a /\ a + b <= q + n /\
     S2N_HCK_OUTSIDE (a - q) b W
     ==> S2N_HCK_ELP cn a b = S2N_HCK_ELP ccp a b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cn:num`; `q:num`; `n:num`; `a - q`; `b:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q + (a - q) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`W:(num#num#num)list`;
                `S2N_HCK_ELP ccp q n`; `0`; `n:num`; `a - q`;
                `b:num`] S2N_HCK_SPLICE_OUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`ccp:num`; `q:num`; `n:num`; `a - q`; `b:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q + (a - q) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HCK_PIECE2 = prove
 (`!cn ccp q0 nn q n ofs (W:(num#num#num)list) a b.
     S2N_HCK_ELP cn q n =
     S2N_HCK_ELP
       (S2N_HCK_SPLICE (S2N_HCK_ELP ccp q0 nn) 0 nn W)
       ofs n /\
     S2N_HCK_SORTED 0 W /\ q <= a /\ a + b <= q + n /\ ofs + n <= nn /\
     q0 + ofs = q /\ S2N_HCK_OUTSIDE (ofs + (a - q)) b W
     ==> S2N_HCK_ELP cn a b = S2N_HCK_ELP ccp a b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cn:num`; `q:num`; `n:num`; `a - q`; `b:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q + (a - q) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`S2N_HCK_SPLICE (S2N_HCK_ELP ccp q0 nn)
                   0 nn (W:(num#num#num)list)`;
                `ofs:num`; `n:num`; `a - q`; `b:num`] S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`W:(num#num#num)list`;
                `S2N_HCK_ELP ccp q0 nn`; `0`; `nn:num`;
                `ofs + (a - q)`; `b:num`] S2N_HCK_SPLICE_OUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`ccp:num`; `q0:num`; `nn:num`; `ofs + (a - q)`; `b:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q0 + (ofs + (a - q)) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;


(* ------------------------------------------------------------------------- *)
(* Agreement of two numbers on a list of pieces.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_COVER = new_definition
 `S2N_HCK_COVER (R:(num#num)list) (G:(num#num)list) <=>
    ALL (\(k,l). EX (\(k0,l0). k0 <= k /\ k + l <= k0 + l0) R) G`;;

let S2N_HCK_ALL_EX = prove
 (`!(P:A->bool) Q R. ALL P R /\ EX Q R ==> ?r. P r /\ Q r`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let S2N_HCK_ELP_SUB = prove
 (`!x k0 l0 k l. k0 <= k /\ k + l <= k0 + l0
     ==> S2N_HCK_ELP x k l =
         S2N_HCK_ELP (S2N_HCK_ELP x k0 l0) (k - k0) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `k0:num`; `l0:num`; `k - k0`; `l:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k0 + (k - k0) = k` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let S2N_HCK_EQ_SUB = prove
 (`!x y k0 l0 k l.
     S2N_HCK_ELP x k0 l0 = S2N_HCK_ELP y k0 l0 /\
     k0 <= k /\ k + l <= k0 + l0
     ==> S2N_HCK_ELP x k l = S2N_HCK_ELP y k l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `k0:num`; `l0:num`; `k:num`; `l:num`]
               S2N_HCK_ELP_SUB) THEN
  MP_TAC(SPECL [`y:num`; `k0:num`; `l0:num`; `k:num`; `l:num`]
               S2N_HCK_ELP_SUB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_EQ_COVER = prove
 (`!x y R G. S2N_HCK_EQ x y R /\ S2N_HCK_COVER R G ==> S2N_HCK_EQ x y G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[S2N_HCK_EQ; S2N_HCK_COVER] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\(k0:num,l0:num).
                      S2N_HCK_ELP x k0 l0 =
                      S2N_HCK_ELP y k0 l0`;
                   `\(k0:num,l0:num). k0 <= k /\ k + l <= k0 + l0`;
                   `R:(num#num)list`] S2N_HCK_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num#num` MP_TAC) THEN
    SPEC_TAC(`r:num#num`,`r:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`k0:num`; `l0:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:num`; `y:num`; `k0:num`; `l0:num`; `k:num`; `l:num`]
                 S2N_HCK_EQ_SUB) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_EQ_TRANS = prove
 (`!x y z G. S2N_HCK_EQ x y G /\ S2N_HCK_EQ y z G ==> S2N_HCK_EQ x z G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[S2N_HCK_EQ] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_SPLICE_OUT0 = prove
 (`!(W:(num#num#num)list) c n a b.
     S2N_HCK_SORTED 0 W /\ a + b <= n /\ S2N_HCK_OUTSIDE a b W
     ==> S2N_HCK_ELP (S2N_HCK_SPLICE c 0 n W) a b =
         S2N_HCK_ELP c a b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`W:(num#num#num)list`; `c:num`; `0`; `n:num`; `a:num`;
                `b:num`] S2N_HCK_SPLICE_OUT) THEN
  ASM_REWRITE_TAC[LE_0; SUB_0]);;


(* ------------------------------------------------------------------------- *)
(* S2N_HCK_AGREE_NUM: the chain of the numbers.                              *)
(* ------------------------------------------------------------------------- *)

let hck_side =
  REWRITE_TAC[S2N_HCK_SORTED; S2N_HCK_OUTSIDE; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let hck_w1 = `[596,8,a1; 660,16,b1; 748,8,d1]:(num#num#num)list`;;
let hck_w2 = `[1116,4,e1; 1148,4,f1; 3208,4,g1]:(num#num#num)list`;;

let hck_p1 q n a b : tactic =
  let tm x = mk_small_numeral x in
  MP_TAC(SPECL [`cn:num`; `ccp:num`; tm q; tm n; hck_w1; tm a; tm b]
               S2N_HCK_PIECE1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; hck_side];
    DISCH_THEN ACCEPT_TAC];;

let hck_p2 q0 nn q n ofs a b : tactic =
  let tm x = mk_small_numeral x in
  MP_TAC(SPECL [`cn:num`; `ccp:num`; tm q0; tm nn; tm q; tm n; tm ofs;
                hck_w2; tm a; tm b] S2N_HCK_PIECE2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; hck_side];
    DISCH_THEN ACCEPT_TAC];;

let S2N_HCK_COVER_RCN = prove
 (`S2N_HCK_COVER [(4,596); (608,56); (680,72); (760,144); (912,504);
                  (1506,351); (1858,170); (2032,28); (2064,2056);
                  (4124,156)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_COVER_KEEPS = prove
 (`S2N_HCK_COVER
     [(3,80); (89,72); (162,1); (164,436); (608,8); (680,72); (760,8);
      (904,104); (1020,136); (1413,173); (1588,12); (1604,253); (1858,170);
      (2032,28); (2066,22); (2089,39); (2644,28); (2676,160); (2837,31);
      (2869,31); (2901,31); (2933,31); (2965,31); (2997,31); (3029,31);
      (3061,31); (3093,31); (3125,31); (3157,31); (3189,31); (3221,31);
      (3253,31); (3285,31); (3317,31); (3349,31); (3381,31); (3413,31);
      (3445,31); (3477,643); (4124,156)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_COVER_PK = prove
 (`S2N_HCK_COVER [(0,128); (162,1734); (1900,852); (3592,688)]
                 S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_COVER_CCX = prove
 (`S2N_HCK_COVER [(0,600); (608,3672)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_COVER_CCI = prove
 (`S2N_HCK_COVER [(0,162); (164,4116)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_EQ_REFL = prove
 (`!x R. S2N_HCK_EQ x x R`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCK_EQ] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_EQ_SPLICE = prove
 (`!(W:(num#num#num)list) c n R.
     S2N_HCK_SORTED 0 W /\
     ALL (\(a,b). a + b <= n /\ S2N_HCK_OUTSIDE a b W) R
     ==> S2N_HCK_EQ (S2N_HCK_SPLICE c 0 n W) c R`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[S2N_HCK_EQ] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_SPLICE_OUT0 THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_AGREE_NUM = prove(S2N_HCK_AGREE_NUM_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `c1 = S2N_HCK_ELP ccp 4 900`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `c2 = S2N_HCK_ELP ccp 912 3368`)) THEN
  (* the bytes of cn that the later steps do not write are those of ccp *)
  SUBGOAL_THEN
   `S2N_HCK_EQ cn ccp [(4,596); (608,56); (680,72); (760,144); (912,504);
                       (1506,351); (1858,170); (2032,28); (2064,2056);
                       (4124,156)]` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HCK_EQ; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [hck_p1 4 900 4 596; hck_p1 4 900 608 56; hck_p1 4 900 680 72;
      hck_p1 4 900 760 144;
      hck_p2 912 3368 912 504 0 912 504;
      hck_p2 912 3368 1506 351 594 1506 351;
      hck_p2 912 3368 1858 2422 946 1858 170;
      hck_p2 912 3368 1858 2422 946 2032 28;
      hck_p2 912 3368 1858 2422 946 2064 2056;
      hck_p2 912 3368 1858 2422 946 4124 156];
    ALL_TAC] THEN
  (* the steps before: ccx, cci, c0 and the entry *)
  SUBGOAL_THEN `S2N_HCK_EQ ccx cci S2N_HCP_GAPS` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
    EXISTS_TAC `[(0,600); (608,3672)]` THEN
    REWRITE_TAC[S2N_HCK_COVER_CCX] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
    REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_HCK_EQ cci c0 S2N_HCP_GAPS` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
      check (fun th -> is_disj(concl th))) THENL
     [REWRITE_TAC[S2N_HCK_EQ_REFL];
      MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
      EXISTS_TAC `[(0,162); (164,4116)]` THEN
      REWRITE_TAC[S2N_HCK_COVER_CCI] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCK_EQ_SPLICE THEN
      REWRITE_TAC[S2N_HCK_SORTED; ALL] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[S2N_HCK_OUTSIDE; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `ccp:num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_COVER THEN EXISTS_TAC
      `[(4,596); (608,56); (680,72); (760,144); (912,504);
        (1506,351); (1858,170); (2032,28); (2064,2056); (4124,156)]` THEN
    ASM_REWRITE_TAC[S2N_HCK_COVER_RCN];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `ccx:num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
    EXISTS_TAC `[(3,80); (89,72); (162,1); (164,436); (608,8); (680,72);
      (760,8); (904,104); (1020,136); (1413,173); (1588,12); (1604,253);
      (1858,170); (2032,28); (2066,22); (2089,39); (2644,28); (2676,160);
      (2837,31); (2869,31); (2901,31); (2933,31); (2965,31); (2997,31);
      (3029,31); (3061,31); (3093,31); (3125,31); (3157,31); (3189,31);
      (3221,31); (3253,31); (3285,31); (3317,31); (3349,31); (3381,31);
      (3413,31); (3445,31); (3477,643); (4124,156)]` THEN
    ASM_REWRITE_TAC[S2N_HCK_COVER_KEEPS];
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `cci:num` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_EQ_TRANS THEN EXISTS_TAC `c0:num` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HCK_EQ_COVER THEN
  EXISTS_TAC `[(0,128); (162,1734); (1900,852); (3592,688)]` THEN
  ASM_REWRITE_TAC[S2N_HCK_COVER_PK]);;


(* ------------------------------------------------------------------------- *)
(* S2N_HCK_AGREE: from the numbers to the states.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         S2N_HCK_ELP X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_HCK_ELP; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HCK_READ_COV = prove
 (`!R (conn:int64) (s:armstate) (X:num) a b.
     ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s =
                  S2N_HCK_ELP X k l) R /\
     EX (\(k0,l0). k0 <= a /\ a + b <= k0 + l0) R
     ==> read (memory :> bytes(word_add conn (word a),b)) s =
         S2N_HCK_ELP X a b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\(k:num,l:num). read (memory :> bytes(word_add (conn:int64)
                                 (word k),l)) (s:armstate) =
                                 S2N_HCK_ELP X k l`;
                 `\(k0:num,l0:num). k0 <= a /\ a + b <= k0 + l0`;
                 `R:(num#num)list`] S2N_HCK_ALL_EX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num#num` MP_TAC) THEN
  SPEC_TAC(`r:num#num`,`r:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k0:num`; `l0:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add (conn:int64) (word k0)`; `l0:num`;
                `S2N_HCK_ELP X k0 l0`; `a - k0`; `b:num`;
                `s:armstate`] S2N_HCK_READ_BYTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `k0 + (a - k0) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`X:num`; `k0:num`; `l0:num`; `a - k0`; `b:num`]
               S2N_HCK_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k0 + (a - k0) = a` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_HCK_READ_ALL = prove
 (`!R G (conn:int64) (s:armstate) (X:num).
     ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s =
                  S2N_HCK_ELP X k l) R /\
     S2N_HCK_COVER R G
     ==> ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s =
                      S2N_HCK_ELP X k l) G`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCK_COVER] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`; `conn:int64`; `s:armstate`;
                       `X:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_READ_COV THEN EXISTS_TAC `R:(num#num)list` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`conn:int64`; `s:armstate`; `X:num`]) THEN
    ASM_REWRITE_TAC[]]);;


let S2N_HCK_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_HCK_COMBINE = prove
 (`!G (conn:int64) (s0:armstate) (s1:armstate) (c0e:num) (cn:num).
     ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s0 =
                  S2N_HCK_ELP c0e k l) G /\
     ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s1 =
                  S2N_HCK_ELP cn k l) G /\
     S2N_HCK_EQ cn c0e G
     ==> ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s1 =
                      read (memory :> bytes(word_add conn (word k),l)) s0) G`,
  REWRITE_TAC[S2N_HCK_EQ] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  SPEC_TAC(`h:num#num`,`g:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`; `conn:int64`; `s0:armstate`;
                       `s1:armstate`; `c0e:num`; `cn:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`;
                                  `c0e:num`; `cn:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_COVER_ES = prove
 (`S2N_HCK_COVER [(0,1920); (1929,99); (2032,16); (2057,3); (2064,2056);
                  (4124,156)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_COVER_ENTRY = prove
 (`S2N_HCK_COVER [(0,4280)] S2N_HCP_GAPS`,
  REWRITE_TAC[S2N_HCK_COVER; S2N_HCP_GAPS; ALL; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCK_AGREE = prove(S2N_HCK_AGREE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_HCP_AGREE] THEN
  MATCH_MP_TAC S2N_HCK_COMBINE THEN
  EXISTS_TAC `c0e:num` THEN EXISTS_TAC `cn:num` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HCK_READ_ALL THEN EXISTS_TAC `[(0,4280)]` THEN
    REWRITE_TAC[S2N_HCK_COVER_ENTRY; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[WORD_ADD_0] THEN
    MP_TAC(MATCH_MP S2N_HCK_READ_BOUND
      (ASSUME `read (memory :> bytes(conn:int64,4280)) (s0:armstate) =
               c0e`)) THEN
    ASM_REWRITE_TAC[S2N_HCK_ELP; MULT_CLAUSES; EXP; DIV_1] THEN
    DISCH_THEN(fun bnd -> REWRITE_TAC[MATCH_MP MOD_LT bnd]);
    MATCH_MP_TAC S2N_HCK_READ_ALL THEN
    EXISTS_TAC `[(0,1920); (1929,99); (2032,16); (2057,3); (2064,2056);
                 (4124,156)]` THEN
    ASM_REWRITE_TAC[S2N_HCK_COVER_ES];
    FIRST_ASSUM ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The frame of the chain: the bytes outside its regions.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_REGS_KEEP_BYTES = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_HCK_SEQ_KEEP = prove
 (`!(c:(armstate,num)component) R1 R2.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_HCK_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HCK_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_HCK_REGS_KEEP_BYTES];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;





let S2N_HCK_SUBREGION = prove
 (`!(r:int64#num) (X:int64#num) (s0:armstate) (s1:armstate).
     contained r X /\
     read (memory :> bytes X) s1 = read (memory :> bytes X) s0
     ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `b:int64`; `m:num`;
                       `s0:armstate`; `s1:armstate`] THEN
  REWRITE_TAC[CONTAINED; READ_MEMORY_BYTES_EQ_BYTES8] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "word_add"))
        (concl th) && is_forall(concl th) &&
    can (find_term (fun t -> is_var t && fst(dest_var t) = "j"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The classification of the kept bytes.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_BYTE8 = prove
 (`!(x:int64) (s0:armstate) (s1:armstate).
     read (memory :> bytes(x,1)) s1 = read (memory :> bytes(x,1)) s0
     ==> read (memory :> bytes8 x) s1 = read (memory :> bytes8 x) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HCK_KB_GAP = prove
 (`!conn (s0:armstate) (s1:armstate) (x:int64).
     S2N_HCP_AGREE conn s0 s1 /\
     EX (\(a,b). contained (x,1) (word_add conn (word a),b)) S2N_HCP_GAPS
     ==> read (memory :> bytes8 x) s1 = read (memory :> bytes8 x) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCP_AGREE] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCK_BYTE8 THEN
  MP_TAC(ISPECL [`\(a:num,b:num). read (memory :> bytes(word_add (conn:int64)
                    (word a),b)) (s1:armstate) =
                    read (memory :> bytes(word_add conn (word a),b)) s0`;
                 `\(a:num,b:num). contained (x:int64,1)
                    (word_add (conn:int64) (word a),b)`;
                 `S2N_HCP_GAPS`] S2N_HCK_ALL_EX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num#num` MP_TAC) THEN
  SPEC_TAC(`r:num#num`,`r:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(x:int64,1)`;
                `(word_add (conn:int64) (word (a:num)),(b:num))`;
                `s0:armstate`; `s1:armstate`] S2N_HCK_SUBREGION) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_ALL_EX_MEM = prove
 (`!(P:A->bool) Q R. ALL P R /\ EX Q R ==> ?r. MEM r R /\ P r /\ Q r`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX; MEM] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:A` THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_KB_BLK = prove
 (`!blocks sec (s0:armstate) (s1:armstate) (x:int64).
     S2N_HCK_BLOCKS_KEPT blocks sec s0 s1 /\
     EX (contained (x,1)) blocks /\ nonoverlapping (x,1) (sec,8)
     ==> read (memory :> bytes8 x) s1 = read (memory :> bytes8 x) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_BLOCKS_KEPT] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCK_BYTE8 THEN
  MP_TAC(ISPECL [`\b:int64#num. ~(FST b = sec)
                    ==> read (memory :> bytes b) (s1:armstate) =
                        read (memory :> bytes b) (s0:armstate)`;
                 `contained (x:int64,1)`;
                 `blocks:(int64#num)list`] S2N_HCK_ALL_EX_MEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int64#num` MP_TAC) THEN
  SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int64`; `k:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  STRIP_TAC THEN ASM_CASES_TAC `p:int64 = sec` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(x:int64,1)`; `(p:int64,k:num)`;
                  `s0:armstate`; `s1:armstate`] S2N_HCK_SUBREGION) THEN
    ASM_REWRITE_TAC[]] THEN
  (* the block of the crypto parameters: the bytes from the 8th *)
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `contained (x:int64,1) (sec:int64,k)` THEN
  REWRITE_TAC[CONTAINED] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH; WORD_ADD_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `j < 8` THENL
   [UNDISCH_TAC `nonoverlapping (x:int64,1) (sec:int64,8)` THEN
    REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`0`; `j:num`]) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(x:int64,1)`; `(word_add (sec:int64) (word 8),k - 8)`;
                `s0:armstate`; `s1:armstate`] S2N_HCK_SUBREGION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `j - 8` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `i = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[WORD_ADD_0] THEN
      SUBGOAL_THEN `word j:int64 = word_add (word 8) (word (j - 8))`
        SUBST1_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        CONV_TAC WORD_RULE];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "MEM"))
            (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_KB_SAME = prove
 (`!conn blocks sec WL (s0:armstate) (s1:armstate) (x:int64).
     S2N_HCP_AGREE conn s0 s1 /\
     S2N_HCK_BLOCKS_KEPT blocks sec s0 s1 /\
     (!a. ALL (nonoverlapping (a,1)) WL
          ==> read (memory :> bytes8 a) s1 = read (memory :> bytes8 a) s0) /\
     S2N_HCK_KB conn blocks sec WL x
     ==> read (memory :> bytes8 x) s1 = read (memory :> bytes8 x) s0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HCK_KB] THEN STRIP_TAC THEN
  FIRST
   [MP_TAC(SPECL [`conn:int64`; `s0:armstate`; `s1:armstate`; `x:int64`]
                 S2N_HCK_KB_GAP) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MP_TAC(SPECL [`blocks:(int64#num)list`; `sec:int64`; `s0:armstate`;
                  `s1:armstate`; `x:int64`] S2N_HCK_KB_BLK) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "bytes8"))
          (concl th))) THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HCK_KEPT_SAME = prove
 (`!conn blocks sec WL (s0:armstate) (s1:armstate) (r:int64#num).
     S2N_HCP_AGREE conn s0 s1 /\
     S2N_HCK_BLOCKS_KEPT blocks sec s0 s1 /\
     (!a. ALL (nonoverlapping (a,1)) WL
          ==> read (memory :> bytes8 a) s1 = read (memory :> bytes8 a) s0) /\
     S2N_HCK_KEPT conn blocks sec WL r
     ==> read (memory :> bytes r) s1 = read (memory :> bytes r) s0`,
  REWRITE_TAC[FORALL_PAIR_THM; S2N_HCK_KEPT] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8; FST; SND] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_HCK_KB_SAME THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `blocks:(int64#num)list`; `sec:int64`;
                        `WL:(int64#num)list`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


let S2N_HCK_EX_MONO = prove
 (`!(P:A->bool) Q l. (!x. P x ==> Q x) /\ EX P l ==> EX Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_ALL_MONO = prove
 (`!(P:A->bool) Q l. (!x. P x ==> Q x) /\ ALL P l ==> ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A` o check (fun th -> is_forall(concl th)))
    THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCK_KEPT_BYTE = prove
 (`!(r:int64#num) (X:int64#num) (i:num).
     contained r X /\ i < SND r
     ==> contained (word_add (FST r) (word i),1) X`,
  REWRITE_TAC[FORALL_PAIR_THM; SND; FST] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `b:int64`; `m:num`; `i:num`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN
  ASM_SIMP_TAC[CONTAINED_BYTE]);;

let S2N_HCK_KEPT_GAP = prove
 (`!conn blocks sec WL (r:int64#num).
     EX (\(a,b). contained r (word_add conn (word a),b)) S2N_HCP_GAPS
     ==> S2N_HCK_KEPT conn blocks sec WL r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KEPT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KB] THEN
  DISJ1_TAC THEN
  MP_TAC(ISPECL [`\(a:num,b:num). contained (r:int64#num)
                    (word_add (conn:int64) (word a),b)`;
                 `\(a:num,b:num). contained (word_add (FST (r:int64#num))
                    (word i),1) (word_add (conn:int64) (word a),b)`;
                 `S2N_HCP_GAPS`] S2N_HCK_EX_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCK_KEPT_BYTE THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y ==> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_HCK_BYTE_IN = prove
 (`!(r:int64#num) (i:num). i < SND r
     ==> contained (word_add (FST r) (word i),1) r`,
  REWRITE_TAC[FORALL_PAIR_THM; SND; FST] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTAINED_BYTE]);;

let S2N_HCK_KEPT_BLK = prove
 (`!conn blocks sec WL (r:int64#num).
     EX (contained r) blocks /\ nonoverlapping r (sec,8)
     ==> S2N_HCK_KEPT conn blocks sec WL r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_HCK_KEPT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KB] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`contained (r:int64#num)`;
                   `contained (word_add (FST (r:int64#num)) (word i),1)`;
                   `blocks:(int64#num)list`] S2N_HCK_EX_MONO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
      MATCH_MP_TAC S2N_HCK_KEPT_BYTE THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `r:int64#num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HCK_BYTE_IN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_HCK_NOV_SYM THEN ASM_REWRITE_TAC[]]]);;

let S2N_HCK_KEPT_APART = prove
 (`!conn blocks sec WL (r:int64#num).
     ALL (nonoverlapping r) WL
     ==> S2N_HCK_KEPT conn blocks sec WL r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KEPT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KB] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping (r:int64#num)`;
                 `nonoverlapping (word_add (FST (r:int64#num)) (word i),1)`;
                 `WL:(int64#num)list`] S2N_HCK_ALL_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `r:int64#num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HCK_BYTE_IN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_HCK_NOV_SYM THEN ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_KEPT_EMPTY = prove
 (`!conn blocks sec WL (r:int64#num).
     SND r = 0 ==> S2N_HCK_KEPT conn blocks sec WL r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_HCK_KEPT] THEN
  ASM_REWRITE_TAC[LT]);;

let S2N_HCK_KEPT_MONO = prove
 (`!conn blocks sec WL (r:int64#num) (X:int64#num).
     contained r X /\ S2N_HCK_KEPT conn blocks sec WL X
     ==> S2N_HCK_KEPT conn blocks sec WL r`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`X:int64#num`,`X:int64#num`) THEN
  SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `b:int64`; `m:num`] THEN
  REWRITE_TAC[S2N_HCK_KEPT; CONTAINED; FST; SND] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_MESON_TAC[]);;


let S2N_HCK_FACTS_SAME = prove(S2N_HCK_FACTS_SAME_STMT,
  REWRITE_TAC[S2N_HCK_FACTS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCK_KEPT_SAME THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `blocks:(int64#num)list`; `sec:int64`;
                        `WL:(int64#num)list`] THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_FRAME_FACT = prove(S2N_HCK_FRAME_FACT_STMT,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_BYTE8 THEN
  MATCH_MP_TAC S2N_HCK_FRAME_BYTES THEN EXISTS_TAC `WL:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;
