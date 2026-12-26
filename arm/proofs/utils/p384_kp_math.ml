(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of p384_jscalarmul_alt, on the exact integer functions of *)
(* utils/p384_kp_spec.ml (no machine code is involved here). The Jacobian    *)
(* input (X,Y,Z) is read as the affine point (X,Y) on the curve E_Z : y^2 =  *)
(* x^3 - 3 Z^4 x + b Z^6, isomorphic to P-384; the doublings work on a       *)
(* slope-plane state (sigma, t, eta, H) of E_Z, the comb's five bases are    *)
(* 2^(77 v) P (v = 0..4) and its table the 16 combinations of them, and the  *)
(* column steps compute R := 2R + T. The main results:                       *)
(*   KP_MODEL_CORRECT the model kp_model computes [k]P                       *)
(*   KP_MODEL_CHAIN the same in relational form, for the composition:        *)
(*                     code values congruent to the functions of the         *)
(*                     previous code values                                  *)
(*   KP_MODEL_CHAIN_M the same with the step loop as the code runs it        *)
(* and the congruence lemmas (KP_CONG_RULE: every let-chain respects         *)
(* congruence mod p_384 componentwise), the lemmas of the pair layout.       *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p384_signed_comb.ml";;
needs "arm/proofs/utils/p384_kp_spec.ml";;

(* ========================================================================= *)
(* Let-chain tools for the let-chain definitions (no theorems here).         *)
(*                                                                           *)
(* KP_ABBREV_TAC `v = t`   adds the assumption v = t for a fresh variable v  *)
(*                         (no rewriting of the goal or the assumptions).    *)
(* KP_LET_WALK def pre tm  for tm = f args with f a let-chain definition:    *)
(*                         ([v1 = e1; ...; vk = ek],                         *)
(*                          {v1 = e1, ..., vk = ek} |- f args = tuple)       *)
(*                         with v_i = pre ^ (name of the i-th binding) and   *)
(*                         the e_i, tuple over the args and the v_j.         *)
(* KP_UNFOLD_TAC def pre tm  in a goal: the abbreviations as assumptions     *)
(*                         and the equation f args = tuple as another one.   *)
(* ========================================================================= *)

let KP_ABBREV_TAC eq ((asl,w) as gl) =
  let v,t = dest_eq eq in
  if mem v (itlist (union o thm_frees o snd) asl (frees w))
  then failwith "KP_ABBREV_TAC: variable already used" else
  (null_meta,[("",ASSUME eq)::asl,w],
   fun i ths -> match ths with
     [th] -> let t' = instantiate i t in
             PROVE_HYP (REFL t') (INST [t',v] th)
   | _ -> failwith "KP_ABBREV_TAC");;

let KP_LET_WALK =
  let let_tm = `LET:(A->B)->A->B` and letend_tm = `LET_END:A->A` in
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

let KP_UNFOLD_TAC def pre tm =
  let eqs,th = KP_LET_WALK def pre tm in
  MAP_EVERY KP_ABBREV_TAC eqs THEN ASSUME_TAC th;;

(* The abbreviation equations of a walk, as theorems (for MP / REWRITE). *)

let KP_LET_EQS def pre tm =
  let eqs,th = KP_LET_WALK def pre tm in
  map ASSUME eqs,th;;

(* Rewrite the goal with the abbreviation assumptions of the given names. *)

let KP_EXPAND_TAC names =
  ASSUM_LIST(fun ths ->
    REWRITE_TAC(filter (fun th ->
      try let l = lhs(concl th) in is_var l && mem (fst(dest_var l)) names
      with Failure _ -> false) ths));;

(* The assumption v = e for the variable named s (the abbreviation). *)

let KP_ABBREV_THM s asl =
  snd(find (fun (_,th) ->
    try let l = lhs(concl th) in is_var l && fst(dest_var l) = s
    with Failure _ -> false) asl);;

(* Use the unfolding equation (the first assumption, as left by              *)
(* KP_UNFOLD_TAC) on an antecedent f args = (o1,...,om) of the goal, and     *)
(* substitute the o_i (variables) by the abbreviation variables.             *)

let KP_UNFOLD_ANTE_TAC =
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
    if is_var(rand(concl th)) then SUBST1_TAC(SYM th)
    else ASSUME_TAC th));;

(* ASM_REWRITE_TAC without the abbreviations (assumptions v = e, v a var). *)

let KP_ASM_REWRITE_TAC ths =
  ASSUM_LIST(fun asms ->
    REWRITE_TAC(ths @ filter (fun th ->
      not(is_eq(concl th) && is_var(lhs(concl th)))) asms));;

(* ========================================================================= *)
(* The slope plane (kp_entry, kp_double, kp_exit) on the curve               *)
(* E_Z : y^2 = x^3 + a x + b with a = -3 Z^4, over the integers mod p_384.   *)
(*                                                                           *)
(* Points are integer pairs (x,y) and "2Q = Q'" is the tangent relation      *)
(* kp_tan a (x,y) (x',y') (some slope l with 2 y l == 3 x^2 + a, and the     *)
(* usual x', y'). A code state (sg,eta,t,h) represents Q (with 2Q and 4Q)    *)
(* iff for some scale u and s = (slope at Q) + (slope at 2Q):                *)
(*     sg == u s,  t s == u (x0 - x1),  h s == u (s^2 + x0 - x2),            *)
(*     eta^3 s == 216 u^2  (kp_plane, with s fixed by s 2y1 == (x0-x1)^2).   *)
(* Main results: KP_PLANE_DOUBLE, KP_PLANE_ENTRY, KP_PLANE_EXIT.             *)
(* No identity here needs the curve equation: only the tangent relations.    *)
(* ========================================================================= *)

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic mod p_384: cancellation and nonzero products.                  *)
(* ------------------------------------------------------------------------- *)

let KP_COPRIME = prove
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

let KP_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_384))
           ==> ((a * c == b * c) (mod &p_384) <=> (a == b) (mod &p_384))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP KP_COPRIME) THEN
  CONV_TAC INTEGER_RULE);;

let KP_ZERO_MUL = prove
 (`!a b. (a * b == &0) (mod &p_384) <=>
         (a == &0) (mod &p_384) \/ (b == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_CASES_TAC `(a == &0) (mod &p_384)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP KP_COPRIME) THEN CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

let KP_ZERO_POW = prove
 (`!a n. (a pow n == &0) (mod &p_384) <=> (a == &0) (mod &p_384) /\ ~(n = 0)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[INT_POW; KP_ZERO_MUL; NOT_SUC] THENL
   [REWRITE_TAC[GSYM INT_REM_EQ; p_384] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_CASES_TAC `(a == &0) (mod &p_384)` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[INT_POW] THEN
    REWRITE_TAC[GSYM INT_REM_EQ; p_384] THEN CONV_TAC INT_REDUCE_CONV]);;

let KP_NUM_NZ_CONV tm =
  let th = (REWRITE_CONV[GSYM INT_REM_EQ; p_384] THENC INT_REDUCE_CONV) tm in
  if rand(concl th) = `F` then th else failwith "KP_NUM_NZ_CONV";;

let kp_numcong_pat = `(&n:int == &0) (mod &p_384)`;;

let KP_NUMCONG_CONV tm =
  let i = term_match [] kp_numcong_pat tm in
  let n = instantiate i `n:num` in
  if is_numeral n then KP_NUM_NZ_CONV tm else failwith "KP_NUMCONG_CONV";;

(* Proves ~(product == 0) from the factors' facts in the assumptions. *)

let KP_NZ_TAC =
  REWRITE_TAC[KP_ZERO_MUL; KP_ZERO_POW; DE_MORGAN_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV KP_NUMCONG_CONV) THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[];;

(* Goal (a == b) (mod p) to ~(c == 0) and (a * c == b * c) (mod p). *)

let KP_CANCEL_L = prove
 (`!a b c. ~((c == &0) (mod &p_384))
           ==> ((c * a == c * b) (mod &p_384) <=> (a == b) (mod &p_384))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP KP_COPRIME) THEN
  CONV_TAC INTEGER_RULE);;

let kp_cong_pat = `(a:int == b) (mod &p_384)`;;

let KP_CANCEL_TAC c (asl,w as gl) =
  let i = term_match [] kp_cong_pat w in
  let a = instantiate i `a:int` and b = instantiate i `b:int` in
  let th = SPECL [a; b; c] KP_CANCEL in
  (MATCH_MP_TAC(MATCH_MP (TAUT `(p ==> (q <=> r)) ==> p /\ q ==> r`) th) THEN
   CONJ_TAC) gl;;

(* Substitute all assumptions v = e (v a variable) everywhere. *)

let KP_SUBST_VARS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))));;

(* INTEGER_RULE with all (positive) congruence assumptions mod p_384. *)

let KP_INT_TAC =
  POP_ASSUM_LIST(fun ths ->
    let cs = filter (can (term_match [] kp_cong_pat) o concl) ths in
    if cs = [] then ALL_TAC else MP_TAC(end_itlist CONJ cs)) THEN
  CONV_TAC INTEGER_RULE;;

(* After MP_TAC of a lemma instance whose antecedents are all assumptions. *)

let KP_ANTS_TAC =
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let KP_NZ_CONG = prove
 (`!a b. (a == b) (mod &p_384) /\ ~((b == &0) (mod &p_384))
         ==> ~((a == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~((b == &0) (mod &p_384))` THEN REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_384)`;
                         `(a == &0) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The tangent relation and the state.                                       *)
(* ------------------------------------------------------------------------- *)

let kp_tan = new_definition
 `kp_tan (a:int) (x0:int,y0:int) (x1:int,y1:int) <=>
    ?l. (l * (&2 * y0) == &3 * x0 pow 2 + a) (mod &p_384) /\
        (x1 == l pow 2 - &2 * x0) (mod &p_384) /\
        (y1 == l * (x0 - x1) - y0) (mod &p_384)`;;

let kp_plane = new_definition
 `kp_plane (x0:int,y0:int) (x1:int,y1:int) (x2:int,y2:int)
           (sg:int,eta:int,t:int,h:int) <=>
    ?u s. ~((u == &0) (mod &p_384)) /\ ~((s == &0) (mod &p_384)) /\
          (s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384) /\
          (sg == u * s) (mod &p_384) /\
          (t * s == u * (x0 - x1)) (mod &p_384) /\
          (h * s == u * (s pow 2 + x0 - x2)) (mod &p_384) /\
          (eta pow 3 * s == &216 * u pow 2) (mod &p_384)`;;

(* ------------------------------------------------------------------------- *)
(* Identities of two consecutive tangents (s = l0 + l1).                     *)
(* ------------------------------------------------------------------------- *)

let KP_TAN_I1 = prove
 (`!a x0 y0 x1 y1 l0 l1.
     (l0 * (&2 * y0) == &3 * x0 pow 2 + a) (mod &p_384) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     (y1 == l0 * (x0 - x1) - y0) (mod &p_384) /\
     (l1 * (&2 * y1) == &3 * x1 pow 2 + a) (mod &p_384)
     ==> ((l0 + l1) * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_TAN_I2 = prove
 (`!a x0 y0 x1 y1 x2 l0 l1.
     (l0 * (&2 * y0) == &3 * x0 pow 2 + a) (mod &p_384) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     (y1 == l0 * (x0 - x1) - y0) (mod &p_384) /\
     (l1 * (&2 * y1) == &3 * x1 pow 2 + a) (mod &p_384) /\
     (x2 == l1 pow 2 - &2 * x1) (mod &p_384)
     ==> (&2 * y0 * (l0 + l1) ==
          (x0 - x1) * ((l0 + l1) pow 2 + x0 - x2)) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_TAN_I3 = prove
 (`!a x0 y0 x1 y1 x2 y2 l0 l1.
     (l0 * (&2 * y0) == &3 * x0 pow 2 + a) (mod &p_384) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     (y1 == l0 * (x0 - x1) - y0) (mod &p_384) /\
     (l1 * (&2 * y1) == &3 * x1 pow 2 + a) (mod &p_384) /\
     (x2 == l1 pow 2 - &2 * x1) (mod &p_384) /\
     (y2 == l1 * (x1 - x2) - y1) (mod &p_384)
     ==> (&2 * y2 * (l0 + l1) ==
          (l0 + l1) pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

(* The state's s is the slope sum when x0 - x1 is invertible. *)

let KP_PLANE_SLOPE = prove
 (`!x0 x1 y1 s l. ~((x0 - x1 == &0) (mod &p_384)) /\
                  (s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384) /\
                  (l * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)
                  ==> (s == l) (mod &p_384) /\
                      ~((&2 * y1 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&2 * y1 == &0) (mod &p_384))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((x0 - x1 == &0) (mod &p_384))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(MESON[KP_ZERO_POW; ARITH_EQ]
     `((x:int) pow 2 == &0) (mod &p_384) ==> (x == &0) (mod &p_384)`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`;
      `(&2 * y1 == &0) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[] THEN KP_CANCEL_TAC `&2 * y1` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`;
      `(l * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The doubling.                                                             *)
(* ------------------------------------------------------------------------- *)

let KP_DBL_D = prove
 (`!u s sg t h wc ec fc x0 x1 x2 y2.
     (sg == u * s) (mod &p_384) /\
     (t * s == u * (x0 - x1)) (mod &p_384) /\
     (h * s == u * (s pow 2 + x0 - x2)) (mod &p_384) /\
     (&2 * y2 * s == s pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384) /\
     wc = h - sg /\ ec = wc - t /\ fc = sg * ec - wc * wc
     ==> (s * wc == u * (x0 - x2)) (mod &p_384) /\
         (s * ec == u * (x1 - x2)) (mod &p_384) /\
         (s * s * fc == s * u pow 2 * (&2 * y2)) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(h * s == u * (s pow 2 + x0 - x2)) (mod &p_384)` THEN
    UNDISCH_TAC `(sg == u * s) (mod &p_384)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(t * s == u * (x0 - x1)) (mod &p_384)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC
     `(&2 * y2 * s == s pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384)` THEN
    UNDISCH_TAC `(sg == u * s) (mod &p_384)` THEN
    UNDISCH_TAC `fc = sg * ec - wc * wc` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE]);;

let KP_DBL_B = prove
 (`!u s s' sg ec fc u' x1 x2 y2.
     (s * fc == u pow 2 * (&2 * y2)) (mod &p_384) /\
     (s * ec == u * (x1 - x2)) (mod &p_384) /\
     (sg == u * s) (mod &p_384) /\
     ((ec * ec) * (sg * ec) == u' * s') (mod &p_384) /\
     (s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384)
     ==> (((fc * fc) * s') * (s' * s pow 3) ==
          (u' * (x1 - x2)) * (s' * s pow 3)) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_DBL_C = prove
 (`!u s s' sg t ec fc u' x0 x1 x2 x3 y1 y2.
     (s * fc == u pow 2 * (&2 * y2)) (mod &p_384) /\
     (s * ec == u * (x1 - x2)) (mod &p_384) /\
     (sg == u * s) (mod &p_384) /\
     (t * s == u * (x0 - x1)) (mod &p_384) /\
     ((ec * ec) * (sg * ec) == u' * s') (mod &p_384) /\
     (s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384) /\
     (s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384) /\
     (&2 * y1 * s' == (x1 - x2) * (s' pow 2 + x1 - x3)) (mod &p_384)
     ==> ((((t * t) * fc) * s') * (s pow 3 * (x1 - x2)) ==
          (u' * (s' pow 2 + x1 - x3)) * (s pow 3 * (x1 - x2))) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_DBL_E = prove
 (`!u s s' sg eta ec fc u' x1 x2 y2.
     (s * fc == u pow 2 * (&2 * y2)) (mod &p_384) /\
     (s * ec == u * (x1 - x2)) (mod &p_384) /\
     (sg == u * s) (mod &p_384) /\
     (eta pow 3 * s == &216 * u pow 2) (mod &p_384) /\
     ((ec * ec) * (sg * ec) == u' * s') (mod &p_384) /\
     (s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384)
     ==> (((eta * fc) pow 3 * s') * (s' pow 2 * s pow 6) ==
          (&216 * u' pow 2) * (s' pow 2 * s pow 6)) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_DOUBLE_CORE = prove
 (`!u s s' sg eta t h wc ec fc x0 x1 x2 x3 y1 y2.
     ~((u == &0) (mod &p_384)) /\ ~((s == &0) (mod &p_384)) /\
     ~((x1 - x2 == &0) (mod &p_384)) /\
     (sg == u * s) (mod &p_384) /\
     (t * s == u * (x0 - x1)) (mod &p_384) /\
     (h * s == u * (s pow 2 + x0 - x2)) (mod &p_384) /\
     (eta pow 3 * s == &216 * u pow 2) (mod &p_384) /\
     (s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384) /\
     (&2 * y2 * s == s pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384) /\
     (s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384) /\
     (&2 * y1 * s' == (x1 - x2) * (s' pow 2 + x1 - x3)) (mod &p_384) /\
     wc = h - sg /\ ec = wc - t /\ fc = sg * ec - wc * wc
     ==> ?u'. ~((u' == &0) (mod &p_384)) /\ ~((s' == &0) (mod &p_384)) /\
              (s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384) /\
              ((ec * ec) * (sg * ec) == u' * s') (mod &p_384) /\
              ((fc * fc) * s' == u' * (x1 - x2)) (mod &p_384) /\
              (((t * t) * fc) * s' == u' * (s' pow 2 + x1 - x3))
              (mod &p_384) /\
              ((eta * fc) pow 3 * s' == &216 * u' pow 2) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:int`; `s:int`; `sg:int`; `t:int`; `h:int`; `wc:int`;
                `ec:int`; `fc:int`; `x0:int`; `x1:int`; `x2:int`; `y2:int`]
         KP_DBL_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  ASM_SIMP_TAC[KP_CANCEL_L] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((s' == &0) (mod &p_384))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((x1 - x2 == &0) (mod &p_384))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(MESON[KP_ZERO_POW; ARITH_EQ]
     `((x:int) pow 2 == &0) (mod &p_384) ==> (x == &0) (mod &p_384)`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(s' * (&2 * y2) == (x1 - x2) pow 2) (mod &p_384)`;
      `(s' == &0) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((ec == &0) (mod &p_384))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(u * (x1 - x2) == &0) (mod &p_384)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(s * ec == u * (x1 - x2)) (mod &p_384)`;
        `(ec == &0) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      KP_NZ_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((sg == &0) (mod &p_384))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(u * s == &0) (mod &p_384)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(sg == u * s) (mod &p_384)`; `(sg == &0) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      KP_NZ_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s':int`; `(ec * ec) * (sg * ec):int`; `&p_384:int`]
    INT_CONG_SOLVE) THEN
  ASM_SIMP_TAC[KP_COPRIME] THEN
  DISCH_THEN(X_CHOOSE_TAC `u':int`) THEN EXISTS_TAC `u':int` THEN
  SUBGOAL_THEN `((ec * ec) * (sg * ec) == u' * s') (mod &p_384)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s' * u' == (ec * ec) * (sg * ec)) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `((ec * ec) * (sg * ec) == &0) (mod &p_384)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`((ec * ec) * (sg * ec) == u' * s') (mod &p_384)`;
        `(u' == &0) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      KP_NZ_TAC];
    KP_CANCEL_TAC `s' * s pow 3` THENL
     [KP_NZ_TAC; MATCH_MP_TAC KP_DBL_B THEN
      MAP_EVERY EXISTS_TAC [`u:int`; `sg:int`; `ec:int`; `y2:int`] THEN
      ASM_REWRITE_TAC[]];
    KP_CANCEL_TAC `s pow 3 * (x1 - x2)` THENL
     [KP_NZ_TAC; MATCH_MP_TAC KP_DBL_C THEN
      MAP_EVERY EXISTS_TAC [`u:int`; `sg:int`; `ec:int`; `x0:int`; `y1:int`;
                            `y2:int`] THEN
      ASM_REWRITE_TAC[]];
    KP_CANCEL_TAC `s' pow 2 * s pow 6` THENL
     [KP_NZ_TAC; MATCH_MP_TAC KP_DBL_E THEN
      MAP_EVERY EXISTS_TAC [`u:int`; `sg:int`; `ec:int`; `x1:int`; `x2:int`;
                            `y2:int`] THEN
      ASM_REWRITE_TAC[]]]);;

let KP_PLANE_DOUBLE = prove
 (`!a x0 y0 x1 y1 x2 y2 x3 y3 sg eta t h.
     kp_tan a (x0,y0) (x1,y1) /\ kp_tan a (x1,y1) (x2,y2) /\
     kp_tan a (x2,y2) (x3,y3) /\
     ~((x0 - x1 == &0) (mod &p_384)) /\ ~((x1 - x2 == &0) (mod &p_384)) /\
     kp_plane (x0,y0) (x1,y1) (x2,y2) (sg,eta,t,h)
     ==> kp_plane (x1,y1) (x2,y2) (x3,y3) (kp_double sg eta t h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_tan] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l0:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l1:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l2:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[kp_plane] THEN
  DISCH_THEN(X_CHOOSE_THEN
             `u:int` (X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`a:int`; `x0:int`; `y0:int`; `x1:int`; `y1:int`;
                `l0:int`; `l1:int`] KP_TAN_I1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x0:int`; `x1:int`; `y1:int`; `s:int`; `l0 + l1:int`]
    KP_PLANE_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `x0:int`; `y0:int`; `x1:int`; `y1:int`; `x2:int`;
                `y2:int`; `l0:int`; `l1:int`] KP_TAN_I3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&2 * y2 * s == s pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(s == l0 + l1) (mod &p_384)`;
      `(&2 * y2 * (l0 + l1) ==
        (l0 + l1) pow 2 * (x1 - x2) - (x0 - x2) pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
                `l1:int`; `l2:int`] KP_TAN_I1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`; `x3:int`;
                `l1:int`; `l2:int`] KP_TAN_I2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[kp_double] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[kp_plane] THEN ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
  EXISTS_TAC `l1 + l2:int` THEN
  MATCH_MP_TAC KP_DOUBLE_CORE THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `s:int`; `h:int`; `h - sg:int`; `x0:int`;
                        `y1:int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entry: the affine point (x0,y0) of E_Z (a = -3 z^4) to its state.     *)
(* ------------------------------------------------------------------------- *)

let KP_ENTRY_CORE = prove
 (`!x0 y0 z x1 y1 l0 g ll d r.
     (l0 * (&2 * y0) == &3 * x0 pow 2 + -- &3 * z pow 4) (mod &p_384) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     (y1 == l0 * (x0 - x1) - y0) (mod &p_384) /\
     g = (y0 + y0) * (y0 + y0) /\
     ll = &3 * (x0 * x0 - (z * z) * (z * z)) /\
     d = &3 * (g * x0) - ll * ll /\
     r = (ll * d + ll * d) - g * g
     ==> (d == g * (x0 - x1)) (mod &p_384) /\
         (r == g * (&2 * y0) * (&2 * y1)) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ll == l0 * (&2 * y0)) (mod &p_384)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(l0 * (&2 * y0) == &3 * x0 pow 2 + -- &3 * z pow 4) (mod &p_384)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(d == g * (x0 - x1)) (mod &p_384)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ll == l0 * (&2 * y0)) (mod &p_384)`;
      `(x1 == l0 pow 2 - &2 * x0) (mod &p_384)`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY UNDISCH_TAC
   [`(ll == l0 * (&2 * y0)) (mod &p_384)`;
    `(d == g * (x0 - x1)) (mod &p_384)`;
    `(y1 == l0 * (x0 - x1) - y0) (mod &p_384)`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let KP_ENTRY_FACTS = prove
 (`!x0 y0 x1 y1 x2 s g d r.
     (s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384) /\
     (&2 * y0 * s == (x0 - x1) * (s pow 2 + x0 - x2)) (mod &p_384) /\
     g = (y0 + y0) * (y0 + y0) /\
     (d == g * (x0 - x1)) (mod &p_384) /\
     (r == g * (&2 * y0) * (&2 * y1)) (mod &p_384)
     ==> ((d * d) * d == (g pow 3 * (x0 - x1) * (&2 * y1)) * s)
         (mod &p_384) /\
         ((r * r) * s == (g pow 3 * (x0 - x1) * (&2 * y1)) * (x0 - x1))
         (mod &p_384) /\
         (((g * g) * r) * s ==
          (g pow 3 * (x0 - x1) * (&2 * y1)) * (s pow 2 + x0 - x2))
         (mod &p_384) /\
         ((&6 * ((y0 + y0) * r)) pow 3 * s ==
          &216 * (g pow 3 * (x0 - x1) * (&2 * y1)) pow 2) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(s * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`;
    `(&2 * y0 * s == (x0 - x1) * (s pow 2 + x0 - x2)) (mod &p_384)`;
    `(d == g * (x0 - x1)) (mod &p_384)`;
    `(r == g * (&2 * y0) * (&2 * y1)) (mod &p_384)`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let KP_PLANE_ENTRY = prove
 (`!x0 y0 z x1 y1 x2 y2 sg t eta h z2 z6 nn.
     kp_tan (-- &3 * z pow 4) (x0,y0) (x1,y1) /\
     kp_tan (-- &3 * z pow 4) (x1,y1) (x2,y2) /\
     ~((y0 == &0) (mod &p_384)) /\ ~((x0 - x1 == &0) (mod &p_384)) /\
     kp_entry x0 y0 z = (sg,t,eta,h,z2,z6,nn)
     ==> kp_plane (x0,y0) (x1,y1) (x2,y2) (sg,eta,t,h) /\
         z2 = z pow 2 /\ z6 = z pow 6 /\ nn = &2 * y0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_tan] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l0:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l1:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  KP_UNFOLD_TAC kp_entry "m_" `kp_entry x0 y0 z` THEN KP_UNFOLD_ANTE_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    KP_EXPAND_TAC ["m_Z2_"; "m_Z4_"; "m_Z6_"; "m_nn"] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING] THEN
  MP_TAC(SPECL [`--(&3) * z pow 4`; `x0:int`; `y0:int`; `x1:int`; `y1:int`;
                `l0:int`; `l1:int`] KP_TAN_I1) THEN
  KP_ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--(&3) * z pow 4`; `x0:int`; `y0:int`; `x1:int`; `y1:int`;
                `x2:int`; `l0:int`; `l1:int`] KP_TAN_I2) THEN
  KP_ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x0:int`; `y0:int`; `z:int`; `x1:int`; `y1:int`; `l0:int`;
                `m_g:int`; `m_L_:int`; `m_D_:int`; `m_r:int`]
    KP_ENTRY_CORE) THEN
  ANTS_TAC THENL
   [KP_ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    KP_EXPAND_TAC ["m_g"; "m_nn"; "m_L_"; "m_L0_"; "m_xx"; "m_Z4_"; "m_Z2_";
                   "m_D_"; "m_gx3"; "m_gx"; "m_LL_"; "m_r"; "m_r0"; "m_LD_";
                   "m_g2"] THEN
    CONV_TAC INT_RING;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`x0:int`; `y0:int`; `x1:int`; `y1:int`; `x2:int`;
                `l0 + l1:int`; `m_g:int`; `m_D_:int`; `m_r:int`]
    KP_ENTRY_FACTS) THEN
  ANTS_TAC THENL
   [KP_ASM_REWRITE_TAC[] THEN KP_EXPAND_TAC ["m_g"; "m_nn"];
    STRIP_TAC] THEN
  REWRITE_TAC[kp_plane] THEN
  MAP_EVERY EXISTS_TAC
   [`m_g pow 3 * (x0 - x1) * (&2 * y1):int`; `l0 + l1:int`] THEN
  KP_EXPAND_TAC ["m_sigma"; "m_sigma_"; "m_DD_"; "m_t"; "m_H_"; "m_g2";
                 "m_eta"; "m_eta0"; "m_nn"] THEN
  KP_ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`x0:int`; `x1:int`; `y1:int`; `l0 + l1:int`; `l0 + l1:int`]
    KP_PLANE_SLOPE) THEN
  KP_ASM_REWRITE_TAC[] THEN REWRITE_TAC[KP_ZERO_MUL; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((l0 + l1 == &0) (mod &p_384))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((x0 - x1 == &0) (mod &p_384))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[KP_ZERO_POW; ARITH_EQ]
     `((x:int) pow 2 == &0) (mod &p_384) ==> (x == &0) (mod &p_384)`) THEN
    MAP_EVERY UNDISCH_TAC
     [`((l0 + l1) * (&2 * y1) == (x0 - x1) pow 2) (mod &p_384)`;
      `(l0 + l1 == &0) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  KP_EXPAND_TAC ["m_g"; "m_nn"] THEN
  REWRITE_TAC[INT_ARITH `y0 + y0:int = &2 * y0`] THEN KP_NZ_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exit: the state of Q on E_Z (a = -3 z^4) to Jacobian-like (x,2y,Z).   *)
(* With s = l0 + l1: l == 2 u l0, st == u^2 (x0-x1), bb == 8 u^3 y0,         *)
(* uq == 12 u^2 x0, w0 == 144 u^4 z^4, C == 216 u^3, Zx == 216 u^3 z^2.      *)
(* ------------------------------------------------------------------------- *)

let KP_EXIT_L = prove
 (`!s l0 l1 x0 x1 x2 t h u l.
     (s == l0 + l1) (mod &p_384) /\ ~((s == &0) (mod &p_384)) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     (x2 == l1 pow 2 - &2 * x1) (mod &p_384) /\
     (t * s == u * (x0 - x1)) (mod &p_384) /\
     (h * s == u * (s pow 2 + x0 - x2)) (mod &p_384) /\
     l = h + t
     ==> (l == &2 * u * l0) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  KP_CANCEL_TAC `s:int` THEN ASM_REWRITE_TAC[] THEN KP_INT_TAC);;

let KP_EXIT_B = prove
 (`!s u sg t h x0 x1 x2 y0 st v bb.
     (sg == u * s) (mod &p_384) /\ ~((s == &0) (mod &p_384)) /\
     (t * s == u * (x0 - x1)) (mod &p_384) /\
     (h * s == u * (s pow 2 + x0 - x2)) (mod &p_384) /\
     (&2 * y0 * s == (x0 - x1) * (s pow 2 + x0 - x2)) (mod &p_384) /\
     st = t * sg /\ v = &4 * st /\ bb = v * h
     ==> (st == u pow 2 * (x0 - x1)) (mod &p_384) /\
         (bb == &8 * u pow 3 * y0) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN CONJ_TAC THENL
   [KP_INT_TAC;
    KP_CANCEL_TAC `s:int` THEN ASM_REWRITE_TAC[] THEN KP_INT_TAC]);;

let KP_EXIT_U = prove
 (`!u l0 x0 x1 l st v u0 uq.
     (l == &2 * u * l0) (mod &p_384) /\
     (st == u pow 2 * (x0 - x1)) (mod &p_384) /\
     (x1 == l0 pow 2 - &2 * x0) (mod &p_384) /\
     v = &4 * st /\ u0 = l * l /\ uq = u0 + v
     ==> (uq == &12 * u pow 2 * x0) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN KP_INT_TAC);;

let KP_EXIT_W = prove
 (`!u l0 x0 y0 z l bb uq lb lb6 uu w0.
     (l == &2 * u * l0) (mod &p_384) /\
     (bb == &8 * u pow 3 * y0) (mod &p_384) /\
     (uq == &12 * u pow 2 * x0) (mod &p_384) /\
     (l0 * (&2 * y0) == &3 * x0 pow 2 + -- &3 * z pow 4) (mod &p_384) /\
     lb = l * bb /\ lb6 = &6 * lb /\ uu = uq * uq /\ w0 = uu - lb6
     ==> (w0 == &144 * u pow 4 * z pow 4) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN KP_INT_TAC);;

let KP_EXIT_C = prove
 (`!u s sg eta se e2 cc.
     (sg == u * s) (mod &p_384) /\
     (eta pow 3 * s == &216 * u pow 2) (mod &p_384) /\
     se = sg * eta /\ e2 = eta * eta /\ cc = e2 * se
     ==> (cc == &216 * u pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN KP_INT_TAC);;

let KP_CONG_SQ_SUBST = prove
 (`!a x b c. (a == x * b pow 2) (mod &p_384) /\ (c == b) (mod &p_384)
             ==> (a == x * c pow 2) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_CONG_CUBE_SUBST = prove
 (`!a y b c. (a == &2 * y * b pow 3) (mod &p_384) /\ (c == b) (mod &p_384)
             ==> (a == &2 * y * c pow 3) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_EXIT_OUT = prove
 (`!u x0 y0 z z2 z6 bb uq w0 cc xx0 xo zx cc2 n0 n1 no.
     ~((u == &0) (mod &p_384)) /\ ~((z == &0) (mod &p_384)) /\
     (bb == &8 * u pow 3 * y0) (mod &p_384) /\
     (uq == &12 * u pow 2 * x0) (mod &p_384) /\
     (w0 == &144 * u pow 4 * z pow 4) (mod &p_384) /\
     (cc == &216 * u pow 3) (mod &p_384) /\
     (z2 == z pow 2) (mod &p_384) /\ (z6 == z pow 6) (mod &p_384) /\
     xx0 = uq * w0 /\ xo = &27 * xx0 /\ zx = cc * z2 /\
     cc2 = cc * cc /\ n0 = bb * z6 /\ n1 = n0 * cc2 /\ no = &54 * n1
     ==> ~((zx == &0) (mod &p_384)) /\
         (xo == x0 * zx pow 2) (mod &p_384) /\
         (no == &2 * y0 * zx pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  SUBGOAL_THEN `(cc * z2 == &216 * u pow 3 * z pow 2) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(cc == &216 * u pow 3) (mod &p_384)`;
      `(z2 == z pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC KP_NZ_CONG THEN
    EXISTS_TAC `&216 * u pow 3 * z pow 2` THEN ASM_REWRITE_TAC[] THEN
    KP_NZ_TAC;
    MATCH_MP_TAC KP_CONG_SQ_SUBST THEN
    EXISTS_TAC `&216 * u pow 3 * z pow 2` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(uq == &12 * u pow 2 * x0) (mod &p_384)`;
      `(w0 == &144 * u pow 4 * z pow 4) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC KP_CONG_CUBE_SUBST THEN
    EXISTS_TAC `&216 * u pow 3 * z pow 2` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(bb == &8 * u pow 3 * y0) (mod &p_384)`;
      `(cc == &216 * u pow 3) (mod &p_384)`;
      `(z6 == z pow 6) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let KP_PLANE_EXIT = prove
 (`!z x0 y0 x1 y1 x2 y2 sg eta t h z2 z6 xo no zx.
     kp_tan (-- &3 * z pow 4) (x0,y0) (x1,y1) /\
     kp_tan (-- &3 * z pow 4) (x1,y1) (x2,y2) /\
     ~((x0 - x1 == &0) (mod &p_384)) /\ ~((z == &0) (mod &p_384)) /\
     (z2 == z pow 2) (mod &p_384) /\ (z6 == z pow 6) (mod &p_384) /\
     kp_plane (x0,y0) (x1,y1) (x2,y2) (sg,eta,t,h) /\
     kp_exit sg t eta h z2 z6 = (xo,no,zx)
     ==> ~((zx == &0) (mod &p_384)) /\
         (xo == x0 * zx pow 2) (mod &p_384) /\
         (no == &2 * y0 * zx pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_tan; kp_plane] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l0:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `l1:int` STRIP_ASSUME_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC))
    MP_TAC) THEN
  KP_UNFOLD_TAC kp_exit "e_" `kp_exit sg t eta h z2 z6` THEN
  KP_UNFOLD_ANTE_TAC THEN
  MP_TAC(SPECL [`--(&3) * z pow 4`; `x0:int`; `y0:int`; `x1:int`; `y1:int`;
                `l0:int`; `l1:int`] KP_TAN_I1) THEN
  KP_ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--(&3) * z pow 4`; `x0:int`; `y0:int`; `x1:int`; `y1:int`;
                `x2:int`; `l0:int`; `l1:int`] KP_TAN_I2) THEN
  KP_ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x0:int`; `x1:int`; `y1:int`; `s:int`; `l0 + l1:int`]
    KP_PLANE_SLOPE) THEN
  KP_ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * y0 * s == (x0 - x1) * (s pow 2 + x0 - x2)) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(s == l0 + l1) (mod &p_384)`;
      `(&2 * y0 * (l0 + l1) == (x0 - x1) * ((l0 + l1) pow 2 + x0 - x2))
       (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:int`; `l0:int`; `l1:int`; `x0:int`; `x1:int`; `x2:int`;
                `t:int`; `h:int`; `u:int`; `e_l:int`] KP_EXIT_L) THEN
  KP_ANTS_TAC THEN
  MP_TAC(SPECL [`s:int`; `u:int`; `sg:int`; `t:int`; `h:int`; `x0:int`;
                `x1:int`; `x2:int`; `y0:int`; `e_st:int`; `e_v:int`;
                `e_bb:int`] KP_EXIT_B) THEN
  KP_ANTS_TAC THEN
  MP_TAC(SPECL [`u:int`; `l0:int`; `x0:int`; `x1:int`; `e_l:int`;
                `e_st:int`; `e_v:int`; `e_u0:int`; `e_u:int`] KP_EXIT_U) THEN
  KP_ANTS_TAC THEN
  MP_TAC(SPECL [`u:int`; `l0:int`; `x0:int`; `y0:int`; `z:int`; `e_l:int`;
                `e_bb:int`; `e_u:int`; `e_lb:int`; `e_lb6:int`; `e_uu:int`;
                `e_w0:int`] KP_EXIT_W) THEN
  KP_ANTS_TAC THEN
  MP_TAC(SPECL [`u:int`; `s:int`; `sg:int`; `eta:int`; `e_se:int`;
                `e_e2:int`; `e_C_:int`] KP_EXIT_C) THEN
  KP_ANTS_TAC THEN
  MP_TAC(SPECL [`u:int`; `x0:int`; `y0:int`; `z:int`; `z2:int`; `z6:int`;
                `e_bb:int`; `e_u:int`; `e_w0:int`; `e_C_:int`; `e_X0_:int`;
                `e_Xo:int`; `e_Zx:int`; `e_C2_:int`; `e_N0_:int`;
                `e_N1_:int`; `e_No:int`] KP_EXIT_OUT) THEN
  KP_ANTS_TAC THEN KP_ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The slope plane at the group level: the code states of the doubling       *)
(* chain Q, 2Q, 4Q, ...                                                      *)
(* of a point of p384_group, read on E_Z (a = -3 z^4) through the scaling    *)
(* (x,y) -> (x z^2, y z^3).                                                  *)
(*                                                                           *)
(* kp_pt z Q c (X,N): Q = SOME(x,y) in the group, c != 0 and                 *)
(*   X == x (c z)^2, N == 2 y (c z)^3 (mod p_384),                           *)
(* i.e. (X,N) is (x,2y) of the image of Q on E_Z at scale c.                 *)
(* kp_dstate z Q st: st is a code state (kp_plane) of the E_Z images of      *)
(*   Q, 2Q, 4Q.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Group facts: affine points, orders, equal x, the tangent.                 *)
(* ------------------------------------------------------------------------- *)

let KP_P384_SOME = prove
 (`!Q. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group)
       ==> ?xa ya. Q = SOME(xa,ya)`,
  REWRITE_TAC[P384_GROUP; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  MESON_TAC[]);;

let KP_P384_POW_NE_ID = prove
 (`!Q m. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
         0 < m /\ m < n_384
         ==> ~(group_pow p384_group Q m = group_id p384_group)`,
  SIMP_TAC[GROUP_POW_EQ_ID; P384_GROUP_ELEMENT_ORDER] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_ARITH_TAC);;

let KP_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_384 /\ &0 <= b /\ b < &p_384
         ==> ((a == b) (mod &p_384) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_384:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let KP_P384_SAME_X = prove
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
    ASM_SIMP_TAC[KP_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP KP_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_384) (mod &p_384)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC KP_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC]);;

let KP_P384_POW_X_DISTINCT = prove
 (`!Q i j xa ya xb yb.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
     group_pow p384_group Q i = SOME(xa,ya) /\
     group_pow p384_group Q j = SOME(xb,yb) /\ i < j /\ i + j < n_384
     ==> ~(xa = xb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`xb:int`; `ya:int`; `xb:int`; `yb:int`] KP_P384_SAME_X) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GROUP_POW]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_comb(rhs(concl th)) &&
                     fst(dest_const(rator(rhs(concl th)))) = "SOME"))) THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`p384_group`; `Q:(int#int)option`; `i:num`; `j:num`]
      GROUP_POW_EQ) THEN
    ASM_SIMP_TAC[P384_GROUP_ELEMENT_ORDER; CONG] THEN
    SUBGOAL_THEN `i < n_384 /\ j < n_384` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]] THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`Q:(int#int)option`; `i + j:num`] KP_P384_POW_NE_ID) THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL_LINV; GROUP_POW] THEN
    ASM_ARITH_TAC]);;

let KP_P384_DOUBLE = prove
 (`!xa ya. SOME(xa,ya) IN group_carrier p384_group
           ==> ?l. (l * (&2 * ya) == &3 * xa pow 2 - &3) (mod &p_384) /\
               ?xb yb.
                 group_pow p384_group (SOME(xa,ya)) 2 = SOME(xb,yb) /\
                 (xb == l pow 2 - &2 * xa) (mod &p_384) /\
                 (yb == l * (xa - xb) - ya) (mod &p_384)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HMB_P384_2Y_NONZERO) THEN
  SUBGOAL_THEN `coprime(&2 * ya:int,&p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_COPRIME THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * ya:int`; `&3 * xa pow 2 - &3:int`; `&p_384:int`]
    INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  EXISTS_TAC `l:int` THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HMB_P384_CURVE]) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `xa:int`; `ya:int`; `l rem &p_384`]
   HMB_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `((&2 * ya) * l == &3 * xa pow 2 - &3) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - &2 * xa) rem &p_384`;
    `(l * (xa - (l pow 2 - &2 * xa)) - ya) rem &p_384`] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_CONG_REFL];
    MP_TAC(SPECL [`l pow 2 - &2 * xa:int`; `&p_384:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE]);;

let KP_GROUP_TAN = prove
 (`!xa ya xb yb z.
     SOME(xa,ya) IN group_carrier p384_group /\
     group_pow p384_group (SOME(xa,ya)) 2 = SOME(xb,yb)
     ==> kp_tan (-- &3 * z pow 4) (xa * z pow 2,ya * z pow 3)
                (xb * z pow 2,yb * z pow 3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KP_P384_DOUBLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xc:int` (X_CHOOSE_THEN `yc:int` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rand(concl th) = `SOME(xc:int,yc:int)`)) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[kp_tan] THEN EXISTS_TAC `l * z:int` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(l * (&2 * ya) == &3 * xa pow 2 - &3) (mod &p_384)`;
    UNDISCH_TAC `(xb == l pow 2 - &2 * xa) (mod &p_384)`;
    UNDISCH_TAC `(yb == l * (xa - xb) - ya) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Congruence invariance of kp_tan and kp_plane.                             *)
(* ------------------------------------------------------------------------- *)

let KP_TAN_CONG = prove
 (`!a x0 y0 x1 y1 x0' y0' x1' y1'.
     (x0 == x0') (mod &p_384) /\ (y0 == y0') (mod &p_384) /\
     (x1 == x1') (mod &p_384) /\ (y1 == y1') (mod &p_384) /\
     kp_tan a (x0,y0) (x1,y1) ==> kp_tan a (x0',y0') (x1',y1')`,
  REWRITE_TAC[kp_tan] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `l:int` THEN
  REPEAT CONJ_TAC THEN KP_INT_TAC);;

let KP_PLANE_CONG = prove
 (`!x0 y0 x1 y1 x2 y2 x0' y0' x1' y1' x2' y2' st.
     (x0 == x0') (mod &p_384) /\ (x1 == x1') (mod &p_384) /\
     (y1 == y1') (mod &p_384) /\ (x2 == x2') (mod &p_384) /\
     kp_plane (x0,y0) (x1,y1) (x2,y2) st
     ==> kp_plane (x0',y0') (x1',y1') (x2',y2') st`,
  REWRITE_TAC[FORALL_PAIR_THM; kp_plane] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `s:int`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN KP_INT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Points at a scale, doubling states, iterated doubling.                    *)
(* ------------------------------------------------------------------------- *)

let kp_pt = new_definition
 `kp_pt (z:int) (Q:(int#int)option) (c:int) (X:int,N:int) <=>
    ~((c == &0) (mod &p_384)) /\
    ?xa ya. Q = SOME(xa,ya) /\ Q IN group_carrier p384_group /\
            (X == xa * (c * z) pow 2) (mod &p_384) /\
            (N == &2 * ya * (c * z) pow 3) (mod &p_384)`;;

let kp_dstate = new_definition
 `kp_dstate (z:int) (Q:(int#int)option) (st:int#int#int#int) <=>
    ?xa0 ya0 xa1 ya1 xa2 ya2.
      Q = SOME(xa0,ya0) /\
      group_pow p384_group Q 2 = SOME(xa1,ya1) /\
      group_pow p384_group Q 4 = SOME(xa2,ya2) /\
      kp_plane (xa0 * z pow 2,ya0 * z pow 3) (xa1 * z pow 2,ya1 * z pow 3)
               (xa2 * z pow 2,ya2 * z pow 3) st`;;

let kp_dbl = new_definition
 `kp_dbl (st:int#int#int#int) =
    kp_double (FST st) (FST(SND st)) (FST(SND(SND st))) (SND(SND(SND st)))`;;

let kp_dbls = define
 `kp_dbls 0 (st:int#int#int#int) = st /\
  kp_dbls (SUC n) st = kp_dbl (kp_dbls n st)`;;

(* ------------------------------------------------------------------------- *)
(* The chain Q^m of a point of order n_384.                                  *)
(* ------------------------------------------------------------------------- *)

let KP_CHAIN_SOME = prove
 (`!Q m. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
         0 < m /\ m < n_384
         ==> ?xa ya. group_pow p384_group Q m = SOME(xa,ya) /\
                     SOME(xa,ya) IN group_carrier p384_group`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `group_pow p384_group Q m` KP_P384_SOME) THEN
  ASM_SIMP_TAC[GROUP_POW; KP_P384_POW_NE_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_POW]);;

let KP_POW_SOME_IN = prove
 (`!Q m xa ya. Q IN group_carrier p384_group /\
               group_pow p384_group Q m = SOME(xa,ya)
               ==> SOME(xa,ya) IN group_carrier p384_group`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_POW]);;

let KP_P384_POW2_NE_ID = prove
 (`!Q k. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group)
         ==> ~(group_pow p384_group Q (2 EXP k) = group_id p384_group)`,
  SIMP_TAC[GROUP_POW_EQ_ID; P384_GROUP_ELEMENT_ORDER] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `n_384`; `2`] PRIME_DIVEXP) THEN
  ASM_REWRITE_TAC[PRIME_N384] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  REWRITE_TAC[n_384] THEN ARITH_TAC);;

let KP_P384_Y_NZ = prove
 (`!xa ya. SOME(xa,ya) IN group_carrier p384_group
           ==> ~((ya == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HMB_P384_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HMB_P384_CURVE]) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ya:int`; `&0:int`] KP_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_LE_REFL] THEN
    REWRITE_TAC[INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let KP_CHAIN_TAN = prove
 (`!Q m xa ya xb yb z.
     Q IN group_carrier p384_group /\
     group_pow p384_group Q m = SOME(xa,ya) /\
     group_pow p384_group Q (2 * m) = SOME(xb,yb)
     ==> kp_tan (-- &3 * z pow 4) (xa * z pow 2,ya * z pow 3)
                (xb * z pow 2,yb * z pow 3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KP_GROUP_TAN THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(xa:int,ya:int)`)) THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]);;

let KP_CHAIN_XNZ = prove
 (`!Q i j xa ya xb yb z.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
     group_pow p384_group Q i = SOME(xa,ya) /\
     group_pow p384_group Q j = SOME(xb,yb) /\ i < j /\ i + j < n_384 /\
     ~((z == &0) (mod &p_384))
     ==> ~((xa * z pow 2 - xb * z pow 2 == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `i:num`; `j:num`; `xa:int`; `ya:int`;
                `xb:int`; `yb:int`] KP_P384_POW_X_DISTINCT) THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `i:num`; `xa:int`; `ya:int`]
    KP_POW_SOME_IN) THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `j:num`; `xb:int`; `yb:int`]
    KP_POW_SOME_IN) THEN
  ASM_REWRITE_TAC[HMB_P384_CURVE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`xa:int`; `xb:int`] KP_REDUCED_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(xa * z pow 2 - xb * z pow 2 == &0) (mod &p_384)` THEN
  REWRITE_TAC[INT_ARITH
   `(xa:int) * z pow 2 - xb * z pow 2 = (xa - xb) * z pow 2`] THEN
  ASM_REWRITE_TAC[KP_ZERO_MUL; KP_ZERO_POW; ARITH_EQ;
    INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`]);;

(* ------------------------------------------------------------------------- *)
(* Entry, doubling, exit and iterated doubling on states of group points.    *)
(* ------------------------------------------------------------------------- *)

let KP_DSTATE_ENTRY = prove
 (`!xa ya z x y sg t eta h z2 z6 nn.
     SOME(xa,ya) IN group_carrier p384_group /\
     ~((z == &0) (mod &p_384)) /\
     (x == xa * z pow 2) (mod &p_384) /\ (y == ya * z pow 3) (mod &p_384) /\
     kp_entry x y z = (sg,t,eta,h,z2,z6,nn)
     ==> kp_dstate z (SOME(xa,ya)) (sg,eta,t,h) /\
         z2 = z pow 2 /\ z6 = z pow 6 /\ nn = &2 * y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(SOME(xa:int,ya:int) = group_id p384_group)` ASSUME_TAC THENL
   [REWRITE_TAC[P384_GROUP; option_DISTINCT]; ALL_TAC] THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `2`] KP_CHAIN_SOME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa1:int` (X_CHOOSE_THEN `ya1:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `4`] KP_CHAIN_SOME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa2:int` (X_CHOOSE_THEN `ya2:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_pow p384_group (SOME(xa,ya)) 1 = SOME(xa:int,ya:int)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `1`; `xa:int`; `ya:int`; `xa1:int`;
                `ya1:int`; `z:int`] KP_CHAIN_TAN) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `2`; `xa1:int`; `ya1:int`; `xa2:int`;
                `ya2:int`; `z:int`] KP_CHAIN_TAN) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`SOME(xa:int,ya:int)`; `1`; `2`; `xa:int`; `ya:int`;
                `xa1:int`; `ya1:int`; `z:int`] KP_CHAIN_XNZ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[n_384] THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `z:int`; `xa1 * z pow 2`; `ya1 * z pow 3`;
                `xa2 * z pow 2`; `ya2 * z pow 3`; `sg:int`; `t:int`;
                `eta:int`; `h:int`; `z2:int`; `z6:int`; `nn:int`]
    KP_PLANE_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC KP_TAN_CONG THEN
      MAP_EVERY EXISTS_TAC [`xa * z pow 2`; `ya * z pow 3`;
                            `xa1 * z pow 2`; `ya1 * z pow 3`] THEN
      ONCE_REWRITE_TAC[INT_CONG_SYM] THEN ASM_REWRITE_TAC[INT_CONG_REFL];
      MATCH_MP_TAC KP_NZ_CONG THEN EXISTS_TAC `ya * z pow 3` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`xa:int`; `ya:int`] KP_P384_Y_NZ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN KP_NZ_TAC;
      MATCH_MP_TAC KP_NZ_CONG THEN
      EXISTS_TAC `xa * z pow 2 - xa1 * z pow 2` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x == xa * z pow 2) (mod &p_384)` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[kp_dstate] THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`; `xa1:int`; `ya1:int`;
                        `xa2:int`; `ya2:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC KP_PLANE_CONG THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `xa1 * z pow 2`; `ya1 * z pow 3`;
                        `xa2 * z pow 2`; `ya2 * z pow 3`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

let KP_DSTATE_DOUBLE = prove
 (`!z Q st. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
            ~((z == &0) (mod &p_384)) /\ kp_dstate z Q st
            ==> kp_dstate z (group_pow p384_group Q 2) (kp_dbl st)`,
  REWRITE_TAC[FORALL_PAIR_THM; kp_dbl; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`z:int`; `Q:(int#int)option`; `sg:int`; `eta:int`;
                       `t:int`; `h:int`] THEN
  REWRITE_TAC[kp_dstate] THEN SIMP_TAC[GROUP_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa0:int`; `ya0:int`; `xa1:int`; `ya1:int`;
                       `xa2:int`; `ya2:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_pow p384_group Q 1 = SOME(xa0:int,ya0:int)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_POW_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `Q = SOME(xa0:int,ya0:int)`)) THEN
  MP_TAC(SPECL [`Q:(int#int)option`; `8`] KP_CHAIN_SOME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa3:int` (X_CHOOSE_THEN `ya3:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`xa1:int`; `ya1:int`; `xa2:int`; `ya2:int`;
                        `xa3:int`; `ya3:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`-- &3 * z pow 4`; `xa0 * z pow 2`; `ya0 * z pow 3`;
                `xa1 * z pow 2`; `ya1 * z pow 3`; `xa2 * z pow 2`;
                `ya2 * z pow 3`; `xa3 * z pow 2`; `ya3 * z pow 3`;
                `sg:int`; `eta:int`; `t:int`; `h:int`] KP_PLANE_DOUBLE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC KP_CHAIN_TAN THEN EXISTS_TAC `Q:(int#int)option` THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC KP_CHAIN_TAN THEN EXISTS_TAC `Q:(int#int)option` THEN
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC KP_CHAIN_TAN THEN EXISTS_TAC `Q:(int#int)option` THEN
    EXISTS_TAC `4` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC KP_CHAIN_XNZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `1`; `2`; `ya0:int`;
                          `ya1:int`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC;
    MATCH_MP_TAC KP_CHAIN_XNZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `2`; `4`; `ya1:int`;
                          `ya2:int`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC]);;

let KP_DSTATE_EXIT = prove
 (`!z Q sg eta t h z2 z6 xo no zx.
     Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\
     (z2 == z pow 2) (mod &p_384) /\ (z6 == z pow 6) (mod &p_384) /\
     kp_dstate z Q (sg,eta,t,h) /\
     kp_exit sg t eta h z2 z6 = (xo,no,zx)
     ==> kp_pt z Q zx (xo,no)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_dstate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa0:int`; `ya0:int`; `xa1:int`; `ya1:int`;
                       `xa2:int`; `ya2:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `Q = SOME(xa0:int,ya0:int)`)) THEN
  SUBGOAL_THEN
   `group_pow p384_group (SOME(xa0,ya0)) 1 = SOME(xa0:int,ya0:int)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`z:int`; `xa0 * z pow 2`; `ya0 * z pow 3`; `xa1 * z pow 2`;
                `ya1 * z pow 3`; `xa2 * z pow 2`; `ya2 * z pow 3`;
                `sg:int`; `eta:int`; `t:int`; `h:int`; `z2:int`; `z6:int`;
                `xo:int`; `no:int`; `zx:int`] KP_PLANE_EXIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC KP_CHAIN_TAN THEN
      EXISTS_TAC `SOME(xa0:int,ya0:int)` THEN
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC KP_CHAIN_TAN THEN
      EXISTS_TAC `SOME(xa0:int,ya0:int)` THEN
      EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC KP_CHAIN_XNZ THEN
      MAP_EVERY EXISTS_TAC [`SOME(xa0:int,ya0:int)`; `1`; `2`; `ya0:int`;
                            `ya1:int`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_384] THEN ARITH_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`xa0:int`; `ya0:int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(xo == (xa0 * z pow 2) * zx pow 2) (mod &p_384)`;
    UNDISCH_TAC `(no == &2 * (ya0 * z pow 3) * zx pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_DSTATE_DBLS = prove
 (`!n z Q st. Q IN group_carrier p384_group /\ ~(Q = group_id p384_group) /\
              ~((z == &0) (mod &p_384)) /\ kp_dstate z Q st
              ==> kp_dstate z (group_pow p384_group Q (2 EXP n))
                              (kp_dbls n st)`,
  INDUCT_TAC THEN REWRITE_TAC[kp_dbls; EXP] THENL
   [SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow p384_group Q (2 * 2 EXP n) =
    group_pow p384_group (group_pow p384_group Q (2 EXP n)) 2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC KP_DSTATE_DOUBLE THEN
  ASM_SIMP_TAC[GROUP_POW; KP_P384_POW2_NE_ID]);;

(* ========================================================================= *)
(* The scalar recoding, the comb identity and the integer argument that no   *)
(* step of the comb is exceptional.                                          *)
(*                                                                           *)
(* k (any num) -> k MOD n_384 -> kp_khalf k (k/2 mod n_384) -> the 385-bit   *)
(* u = kp_u k = kp_khalf k + kp_c0, digits e_i = hmb_sbit u i in {-1,+1}.    *)
(* kp_kk u = 2^78 + sum_{i<385} e_i 2^i (= K), kp_t u j = sum_{v<5}          *)
(* e_(77v+j) 2^(77v) (the column multiplier t_j), kp_mm u j = 2^(78-j) +     *)
(* sum_{i=j}^{76} 2^(i-j) t_i (the multiplier of R before column j is        *)
(* processed, i.e. after the steps for 76..j+1 it is kp_mm u (j+1)).         *)
(*                                                                           *)
(* Main results: KP_KK_CONG (K == k mod n), KP_KK_BOUND (-n <= K < n),       *)
(* KP_MM_0 (M_0 = K), KP_MM_77 (M_77 = 2), KP_MM_REC (M_j = 2 M_(j+1) + t_j),*)
(* KP_T_NZ, KP_MM_NZ (1 <= j <= 77), KP_MM_PM_T_NZ (M_(j+1) +- t_j != 0 mod  *)
(* n), KP_SELECT (t_j = sign * kp_tabm (kp_idx u j): the table selection).   *)
(* ========================================================================= *)

prioritize_int();;

let kp_kk = new_definition
 `kp_kk u = &2 pow 78 + isum (0..384) (\i. hmb_sbit u i * &2 pow i)`;;

let kp_t = new_definition
 `kp_t u j = isum (0..4) (\v. hmb_sbit u (77 * v + j) * &2 pow (77 * v))`;;

let kp_mm = new_definition
 `kp_mm u j = &2 pow (78 - j) + isum (j..76) (\i. &2 pow (i - j) * kp_t u i)`;;

let KP_C0 = prove
 (`2 * kp_c0 + n_384 + 2 EXP 78 + 1 = 2 EXP 385 /\
   n_384 < 2 EXP 384 /\ 2 EXP 383 < n_384 /\ ODD n_384`,
  REWRITE_TAC[kp_c0; n_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let KP_KHALF = prove
 (`!k. kp_khalf k < n_384 /\
       2 * kp_khalf k = (if EVEN(k MOD n_384) then k MOD n_384
                         else k MOD n_384 + n_384)`,
  GEN_TAC THEN REWRITE_TAC[kp_khalf] THEN
  SUBGOAL_THEN `k MOD n_384 < n_384` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC KP_C0 THEN
  SPEC_TAC(`k MOD n_384`,`r:num`) THEN GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `EVEN(r + n_384)` MP_TAC THENL
     [ASM_REWRITE_TAC[EVEN_ADD; GSYM NOT_ODD]; ALL_TAC] THEN
    REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (fun th -> REWRITE_TAC[th] THEN
      ASSUME_TAC th)) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_ARITH_TAC]);;

let KP_KHALF_CONG = prove
 (`!k. (&2 * &(kp_khalf k):int == &k) (mod &n_384)`,
  GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_MUL; KP_KHALF] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&k:int`; `&n_384:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let KP_U_LT = prove
 (`!k. kp_u k < 2 EXP 385`,
  GEN_TAC THEN REWRITE_TAC[kp_u] THEN
  MP_TAC(SPEC `k:num` KP_KHALF) THEN MP_TAC KP_C0 THEN ARITH_TAC);;

let KP_KK_U = prove
 (`!k. kp_kk (kp_u k) = &2 * &(kp_khalf k) - &n_384`,
  GEN_TAC THEN REWRITE_TAC[kp_kk; HMB_SBIT_SUM] THEN
  REWRITE_TAC[ARITH_RULE `384 + 1 = 385`] THEN
  SIMP_TAC[MOD_LT; KP_U_LT] THEN REWRITE_TAC[kp_u] THEN
  MP_TAC KP_C0 THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. (&x:int)` o CONJUNCT1) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let KP_KK_CONG = prove
 (`!k. (kp_kk (kp_u k) == &k) (mod &n_384)`,
  GEN_TAC THEN REWRITE_TAC[KP_KK_U] THEN
  MP_TAC(SPEC `k:num` KP_KHALF_CONG) THEN CONV_TAC INTEGER_RULE);;

let KP_KK_BOUND = prove
 (`!k. --(&n_384) <= kp_kk (kp_u k) /\ kp_kk (kp_u k) < &n_384`,
  GEN_TAC THEN REWRITE_TAC[KP_KK_U] THEN
  MP_TAC(CONJUNCT1(SPEC `k:num` KP_KHALF)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

let KP_ISUM_BLOCKS = prove
 (`!f b. isum (0..77 * b + 76) f =
         isum (0..b) (\v. isum (0..76) (\j. f (77 * v + j)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ISUM_SING_NUMSEG; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `77 * SUC b + 76 = (77 * b + 76) + 77`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(77 * b + 76) + 1 = 0 + 77 * SUC b`;
              ARITH_RULE `(77 * b + 76) + 77 = 76 + 77 * SUC b`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN ARITH_TAC);;

let KP_KK_COMB = prove
 (`!u. kp_kk u = &2 pow 78 + isum (0..76) (\j. &2 pow j * kp_t u j)`,
  GEN_TAC THEN REWRITE_TAC[kp_kk; kp_t] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `384 = 77 * 4 + 76`; KP_ISUM_BLOCKS] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
  REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING);;

let KP_MM_0 = prove
 (`!u. kp_mm u 0 = kp_kk u`,
  REWRITE_TAC[kp_mm; KP_KK_COMB; SUB_0]);;

let KP_MM_77 = prove
 (`!u. kp_mm u 77 = &2`,
  GEN_TAC THEN REWRITE_TAC[kp_mm] THEN
  SIMP_TAC[ISUM_TRIV_NUMSEG; ARITH] THEN CONV_TAC INT_REDUCE_CONV);;

let KP_MM_REC = prove
 (`!u j. j <= 76 ==> kp_mm u j = &2 * kp_mm u (j + 1) + kp_t u j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kp_mm] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT; ARITH_RULE `j <= 76 ==> j <= 76`] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN `78 - j = SUC(78 - (j + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (j + 1..76) (\i. &2 pow (i - j) * kp_t u i) =
    &2 * isum (j + 1..76) (\i. &2 pow (i - (j + 1)) * kp_t u i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `i - j = SUC(i - (j + 1))` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW; INT_MUL_ASSOC]];
    REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

let KP_SBIT_SHIFT = prove
 (`!u a p. hmb_sbit u (a + p) = hmb_sbit (u DIV 2 EXP a) p`,
  REWRITE_TAC[hmb_sbit; EXP_ADD; DIV_DIV]);;

let KP_SBIT_SUM_SHIFT = prove
 (`!u a n. isum (0..n) (\p. hmb_sbit u (a + p) * &2 pow p) =
           &2 * &((u DIV 2 EXP a) MOD 2 EXP (n + 1)) - (&2 pow (n + 1) - &1)`,
  REWRITE_TAC[KP_SBIT_SHIFT; HMB_SBIT_SUM]);;

let KP_D_CLOSED = prove
 (`!u v j. j <= 75
           ==> isum (j + 1..76)
                 (\i. &2 pow (i - (j + 1)) * hmb_sbit u (77 * v + i)) =
               &2 * &((u DIV 2 EXP (77 * v + j + 1)) MOD 2 EXP (76 - j)) -
               (&2 pow (76 - j) - &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. isum (j + 1..76) f = isum (0..75 - j) (\p. f (p + (j + 1)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM ISUM_OFFSET] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `76 - j = (75 - j) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM KP_SBIT_SUM_SHIFT] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ADD_SUB;
              ARITH_RULE `77 * v + p + j + 1 = (77 * v + j + 1) + p`] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let KP_MM_BLOCKS = prove
 (`!u j. kp_mm u (j + 1) =
         &2 pow (77 - j) +
         isum (0..4) (\v. &2 pow (77 * v) *
               isum (j + 1..76)
                 (\i. &2 pow (i - (j + 1)) * hmb_sbit u (77 * v + i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_mm; kp_t] THEN
  REWRITE_TAC[ARITH_RULE `78 - (j + 1) = 77 - j`] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC INT_RING);;

let KP_MOD_POW2_BOUND = prove
 (`!x k. &0 <= &(x MOD 2 EXP k):int /\ &(x MOD 2 EXP k):int < &2 pow k`,
  REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_LT; MOD_LT_EQ; EXP_EQ_0;
              ARITH_EQ]);;

let KP_MOD2_BOUND = prove
 (`!x. &0 <= &(x MOD 2):int /\ &(x MOD 2):int <= &1`,
  GEN_TAC THEN REWRITE_TAC[INT_POS; INT_OF_NUM_LE] THEN
  MP_TAC(SPECL [`x:num`; `2`] MOD_LT_EQ) THEN ARITH_TAC);;

let KP_DIGIT_CORE = prove
 (`!q a w. &1 <= q /\ q <= &2 pow 75 /\ &2 * q <= a /\ a <= &6 * q
           ==> ~(a + &2 pow 78 * w = &0)`,
  REPEAT GEN_TAC THEN CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `w <= -- &1 \/ &0 <= w:int`) THEN
  ASM_INT_ARITH_TAC);;

let KP_POW75 = prove
 (`!j. j <= 75 ==> &1 <= &2 pow (75 - j) /\ &2 pow (75 - j) <= &2 pow 75`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC INT_POW_LE_1; MATCH_MP_TAC INT_POW_MONO] THEN
  CONV_TAC INT_REDUCE_CONV THEN ARITH_TAC);;

let KP_DIGIT = prove
 (`!u j. j <= 75 ==> ~(kp_mm u (j + 1) + kp_t u j = &0) /\
                     ~(kp_mm u (j + 1) - kp_t u j = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[KP_MM_BLOCKS; kp_t] THEN
  ASM_SIMP_TAC[KP_D_CLOSED] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES; hmb_sbit] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t; `76 - j:num`] KP_MOD_POW2_BOUND))
   [`u DIV 2 EXP (j + 1)`; `u DIV 2 EXP (77 + j + 1)`;
    `u DIV 2 EXP (154 + j + 1)`; `u DIV 2 EXP (231 + j + 1)`;
    `u DIV 2 EXP (308 + j + 1)`] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t KP_MOD2_BOUND))
   [`u DIV 2 EXP j`; `u DIV 2 EXP (77 + j)`; `u DIV 2 EXP (154 + j)`;
    `u DIV 2 EXP (231 + j)`; `u DIV 2 EXP (308 + j)`] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`(&((u DIV 2 EXP (j + 1)) MOD 2 EXP (76 - j)):int)`,`c0:int`;
    `(&((u DIV 2 EXP (77 + j + 1)) MOD 2 EXP (76 - j)):int)`,`c1:int`;
    `(&((u DIV 2 EXP (154 + j + 1)) MOD 2 EXP (76 - j)):int)`,`c2:int`;
    `(&((u DIV 2 EXP (231 + j + 1)) MOD 2 EXP (76 - j)):int)`,`c3:int`;
    `(&((u DIV 2 EXP (308 + j + 1)) MOD 2 EXP (76 - j)):int)`,`c4:int`;
    `(&((u DIV 2 EXP j) MOD 2):int)`,`d0:int`;
    `(&((u DIV 2 EXP (77 + j)) MOD 2):int)`,`d1:int`;
    `(&((u DIV 2 EXP (154 + j)) MOD 2):int)`,`d2:int`;
    `(&((u DIV 2 EXP (231 + j)) MOD 2):int)`,`d3:int`;
    `(&((u DIV 2 EXP (308 + j)) MOD 2):int)`,`d4:int`] THEN
  SUBGOAL_THEN `77 - j = SUC(SUC(75 - j)) /\ 76 - j = SUC(75 - j)`
   (fun th -> REWRITE_TAC[th; INT_POW]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `j:num` KP_POW75) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(&2 pow (75 - j)):int`,`q:int`) THEN
  CONV_TAC INT_REDUCE_CONV THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`q:int`; `&2 * q + &2 * c0 + &2 * d0`;
     `(c1 - q + d1) + &2 pow 77 * (c2 - q + d2) +
      &2 pow 154 * (c3 - q + d3) + &2 pow 231 * (c4 - q + d4)`]
     KP_DIGIT_CORE);
    MP_TAC(SPECL [`q:int`; `&2 * q + &2 * c0 + &2 - &2 * d0`;
     `(c1 - q + &1 - d1) + &2 pow 77 * (c2 - q + &1 - d2) +
      &2 pow 154 * (c3 - q + &1 - d3) + &2 pow 231 * (c4 - q + &1 - d4)`]
     KP_DIGIT_CORE)] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  (ANTS_TAC THENL [ASM_INT_ARITH_TAC; INT_ARITH_TAC]));;

let KP_N384_GT309 = prove
 (`&2 pow 309 + &2 < &n_384:int`,
  REWRITE_TAC[n_384] THEN CONV_TAC INT_REDUCE_CONV);;

let KP_SBIT_ODD = prove
 (`!u i. (hmb_sbit u i == &1) (mod &2)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN SUBST1_TAC (SPECL [`u:num`; `i:num`] HMB_SBIT_CASES) THEN
  CONV_TAC INTEGER_RULE);;

let KP_SBIT_BOUND = prove
 (`!u i. -- &1 <= hmb_sbit u i /\ hmb_sbit u i <= &1`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN SUBST1_TAC (SPECL [`u:num`; `i:num`] HMB_SBIT_CASES) THEN
  CONV_TAC INT_REDUCE_CONV);;

let KP_T_EXPAND = prove
 (`!u j. kp_t u j =
         hmb_sbit u j + hmb_sbit u (77 + j) * &2 pow 77 +
         hmb_sbit u (154 + j) * &2 pow 154 +
         hmb_sbit u (231 + j) * &2 pow 231 +
         hmb_sbit u (308 + j) * &2 pow 308`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_t] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_POW; INT_MUL_RID]);;

let KP_T_ODD = prove
 (`!u j. (kp_t u j == &1) (mod &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[KP_T_EXPAND] THEN
  MP_TAC(SPECL [`u:num`; `j:num`] KP_SBIT_ODD) THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`hmb_sbit u (308 + j)`,`e4:int`; `hmb_sbit u (231 + j)`,`e3:int`;
    `hmb_sbit u (154 + j)`,`e2:int`; `hmb_sbit u (77 + j)`,`e1:int`;
    `hmb_sbit u j`,`e0:int`] THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  EXISTS_TAC `d + e1 * &2 pow 76 + e2 * &2 pow 153 + e3 * &2 pow 230 +
              e4 * &2 pow 307` THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let KP_T_BOUND = prove
 (`!u j. abs(kp_t u j) < &2 pow 309`,
  REPEAT GEN_TAC THEN REWRITE_TAC[KP_T_EXPAND] THEN
  MAP_EVERY (fun i -> MP_TAC(SPECL [`u:num`; i] KP_SBIT_BOUND))
   [`j:num`; `77 + j:num`; `154 + j:num`; `231 + j:num`; `308 + j:num`] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Congruences mod 2 (INTEGER_RULE fails with a numeral modulus and free     *)
(* variables, so these use explicit witnesses).                              *)

let KP_MOD2_LIN = prove
 (`!m t. (t == &1) (mod &2)
         ==> (&2 * m + t == &1) (mod &2) /\ (&2 + t == &1) (mod &2) /\
             (&2 - t == &1) (mod &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `m + b:int`; EXISTS_TAC `b + &1:int`; EXISTS_TAC `--b:int`] THEN
  ASM_INT_ARITH_TAC);;

let KP_MOD2_ADD = prove
 (`!m t. (m == &1) (mod &2) /\ (t == &1) (mod &2)
         ==> (m + t == &0) (mod &2) /\ (m - t == &0) (mod &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:int`) (X_CHOOSE_TAC
      `b:int`)) THEN
  CONJ_TAC THENL [EXISTS_TAC `a + b + &1:int`; EXISTS_TAC `a - b:int`] THEN
  ASM_INT_ARITH_TAC);;

let KP_CHINESE0 = prove
 (`!x a b:int. coprime(a,b) /\ (x == &0) (mod a) /\ (x == &0) (mod b)
               ==> (x == &0) (mod (a * b))`,
  CONV_TAC INTEGER_RULE);;

let KP_MM_ODD = prove
 (`!u j. j <= 76 ==> (kp_mm u j == &1) (mod &2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KP_MM_REC] THEN
  MP_TAC(SPECL [`kp_mm u (j + 1)`; `kp_t u j`] KP_MOD2_LIN) THEN
  REWRITE_TAC[KP_T_ODD] THEN SIMP_TAC[]);;

let KP_MM_BOUND_STEP = prove
 (`!u j. j <= 76 /\ abs(kp_mm u j) <= &n_384
         ==> abs(kp_mm u (j + 1)) < &n_384`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[KP_MM_REC] THEN
  MP_TAC(SPECL [`u:num`; `j:num`] KP_T_BOUND) THEN
  MP_TAC KP_N384_GT309 THEN INT_ARITH_TAC);;

let KP_MM_BOUND_LE = prove
 (`!u. abs(kp_mm u 0) <= &n_384
       ==> !j. j <= 77 ==> abs(kp_mm u j) <= &n_384`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_LT_IMP_LE THEN REWRITE_TAC[ADD1] THEN
  MATCH_MP_TAC KP_MM_BOUND_STEP THEN
  CONJ_TAC THENL
  [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let KP_MM_BOUND = prove
 (`!u j. abs(kp_mm u 0) <= &n_384 /\ 1 <= j /\ j <= 77
         ==> abs(kp_mm u j) < &n_384`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:num) = (j - 1) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC KP_MM_BOUND_STEP THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MP_TAC(SPEC `u:num` KP_MM_BOUND_LE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let KP_MM0_BOUND = prove
 (`!k. abs(kp_mm (kp_u k) 0) <= &n_384`,
  GEN_TAC THEN REWRITE_TAC[KP_MM_0] THEN
  MP_TAC(SPEC `k:num` KP_KK_BOUND) THEN INT_ARITH_TAC);;

let KP_ODD_NZ = prove
 (`!x. (x == &1) (mod &2) ==> ~(x = &0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&0:int = &1` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&2:int` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    CONV_TAC INT_REDUCE_CONV]);;

let KP_SMALL_NZ = prove
 (`!x. ~(x = &0) /\ abs x < &n_384 ==> ~((x == &0) (mod &n_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(x:int = &0)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_384:int` THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO]);;

let KP_COPRIME_2N = prove
 (`coprime(&2:int,&n_384)`,
  REWRITE_TAC[GSYM num_coprime] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
  REWRITE_TAC[PRIME_N384] THEN REWRITE_TAC[n_384] THEN ARITH_TAC);;

let KP_EVEN_SMALL_NZ = prove
 (`!x. ~(x = &0) /\ (x == &0) (mod &2) /\ abs x < &2 * &n_384
       ==> ~((x == &0) (mod &n_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(x:int = &0)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&2 * &n_384:int` THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
  MATCH_MP_TAC KP_CHINESE0 THEN ASM_REWRITE_TAC[KP_COPRIME_2N]);;

let KP_T_NZ = prove
 (`!u j. ~((kp_t u j == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC KP_SMALL_NZ THEN CONJ_TAC THENL
   [MATCH_MP_TAC KP_ODD_NZ THEN REWRITE_TAC[KP_T_ODD];
    MP_TAC(SPECL [`u:num`; `j:num`] KP_T_BOUND) THEN
    MP_TAC KP_N384_GT309 THEN INT_ARITH_TAC]);;

let KP_MM_NZ = prove
 (`!u j. abs(kp_mm u 0) <= &n_384 /\ 1 <= j /\ j <= 77
         ==> ~((kp_mm u j == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KP_SMALL_NZ THEN
  ASM_SIMP_TAC[KP_MM_BOUND] THEN
  ASM_CASES_TAC `(j:num) = 77` THENL
   [ASM_REWRITE_TAC[KP_MM_77] THEN CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC KP_ODD_NZ THEN MATCH_MP_TAC KP_MM_ODD THEN ASM_ARITH_TAC]);;

let KP_MM_PM_T_NZ = prove
 (`!u j. abs(kp_mm u 0) <= &n_384 /\ j <= 76
         ==> ~((kp_mm u (j + 1) + kp_t u j == &0) (mod &n_384)) /\
             ~((kp_mm u (j + 1) - kp_t u j == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `j:num`] KP_T_BOUND) THEN
  MP_TAC(SPECL [`u:num`; `j:num`] KP_T_ODD) THEN
  MP_TAC KP_N384_GT309 THEN
  ASM_CASES_TAC `(j:num) = 76` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[KP_MM_77] THEN
    SPEC_TAC(`kp_t u 76`,`t:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC KP_SMALL_NZ THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC KP_ODD_NZ THEN
       MP_TAC(SPECL [`&0:int`; `t:int`] KP_MOD2_LIN) THEN
       ASM_REWRITE_TAC[] THEN SIMP_TAC[];
       ASM_INT_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 77 /\ j <= 75 /\ j + 1 <= 76`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `j + 1:num`] KP_MM_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`u:num`; `j + 1:num`] KP_MM_ODD) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`u:num`; `j:num`] KP_DIGIT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`kp_t u j`,`t:int`) THEN SPEC_TAC(`kp_mm u (j + 1)`,`m:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC KP_EVEN_SMALL_NZ THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [MP_TAC(SPECL [`m:int`; `t:int`] KP_MOD2_ADD) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[];
     ASM_INT_ARITH_TAC]));;

let kp_tabm = new_definition
 `kp_tabm i =
    &2 pow 308 +
    isum (0..3) (\v. (if kp_bit i v then -- &1 else &1) * &2 pow (77 * v))`;;

let KP_SELECT = prove
 (`!u j. kp_t u j =
         (if kp_bit u (308 + j) then &1 else -- &1) * kp_tabm (kp_idx u j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[KP_T_EXPAND; kp_tabm; kp_idx; kp_bit; hmb_sbit] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_2_CASES; GSYM NOT_ODD] THEN
  MAP_EVERY ASM_CASES_TAC
   [`ODD(u DIV 2 EXP j)`; `ODD(u DIV 2 EXP (77 + j))`;
    `ODD(u DIV 2 EXP (154 + j))`; `ODD(u DIV 2 EXP (231 + j))`;
    `ODD(u DIV 2 EXP (308 + j))`] THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let KP_IDX_LT = prove
 (`!u j. kp_idx u j < 16`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_idx] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t BITVAL_BOUND))
   [`~(kp_bit u j <=> kp_bit u (308 + j))`;
    `~(kp_bit u (77 + j) <=> kp_bit u (308 + j))`;
    `~(kp_bit u (154 + j) <=> kp_bit u (308 + j))`;
    `~(kp_bit u (231 + j) <=> kp_bit u (308 + j))`] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN ARITH_TAC);;

(* ========================================================================= *)
(* The comb step kp_step (R := 2R + T through R + T and (R + T) + R).        *)
(*                                                                           *)
(* The state before a step, with kp_pt as above: for some                    *)
(* c (the product L of the step factors so far) and the table scale f:       *)
(*   kp_pt Z R (c * f) (X, W2 - m e),  kp_pt Z T f (x, n),                   *)
(*   z == c^2, e == c^3, h == x z - X.                                       *)
(* KP_STEP_PT: if R != T and R != -T then h2 = v z2 - X2 and for some E,     *)
(* z2 == (c E)^2, e2 == (c E)^3, (E == 0 <=> (R + T) + R = O), and if E != 0 *)
(* then kp_pt Z ((R + T) + R) ((c E) f) (X2, W22 - n e2).                    *)
(* The algebra is pure ring reasoning from the chord formulas (KP_STEP_AFF,  *)
(* KP_STEP_E/K/X/W, KP_STEP_CORE); no curve equation is needed.              *)
(* ========================================================================= *)

let KP_STEP_AFF = prove
 (`!xa ya xb yb l1 xc yc l2 xd yd om dl.
     (l1 * (xb - xa) == yb - ya) (mod &p_384) /\
     (xc == l1 pow 2 - xa - xb) (mod &p_384) /\
     (yc == l1 * (xa - xc) - ya) (mod &p_384) /\
     (l2 * (xa - xc) == ya - yc) (mod &p_384) /\
     (xd == l2 pow 2 - xc - xa) (mod &p_384) /\
     (yd == l2 * (xc - xd) - yc) (mod &p_384) /\
     om = xc - xa /\ dl = xb - xa
     ==> (xd * om pow 2 == xb * om pow 2 + &4 * ya * (l1 * om + ya))
         (mod &p_384) /\
         ((yd + yb) * om pow 3 ==
          &2 * (l1 * om + ya) *
            (&2 * ya * (l1 * om + &2 * ya) + dl * om pow 2))
         (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  CONJ_TAC THEN KP_INT_TAC);;

let KP_STEP_E = prove
 (`!xa ya xb yb q c t l1 om dl w xx h z e ww m x n
    vi vn1 vg vn vr vrr vh3 vhx vs vs4 ve.
     (xx == xa * q pow 2) (mod &p_384) /\
     (ww - m * e == &2 * ya * q pow 3) (mod &p_384) /\
     (x == xb * t pow 2) (mod &p_384) /\
     (n == &2 * yb * t pow 3) (mod &p_384) /\
     (z == c pow 2) (mod &p_384) /\ (e == c pow 3) (mod &p_384) /\
     (q == c * t) (mod &p_384) /\ (h == x * z - xx) (mod &p_384) /\
     (dl == xb - xa) (mod &p_384) /\ (l1 * dl == yb - ya) (mod &p_384) /\
     (om == l1 pow 2 - &2 * xa - xb) (mod &p_384) /\
     (w == &2 * dl * q pow 3) (mod &p_384) /\
     vi = h * h /\ vn1 = n * e /\ vg = m * e /\ vn = ww - vg /\
     vr = vn1 - vn /\ vrr = vr * vr /\ vh3 = &3 * xx /\ vhx = h + vh3 /\
     vs = vi * vhx /\ vs4 = &4 * vs /\ ve = vrr - vs4
     ==> (h == dl * q pow 2) (mod &p_384) /\
         (vn == &2 * ya * q pow 3) (mod &p_384) /\
         (vr == w * l1) (mod &p_384) /\
         (vi == dl pow 2 * q pow 4) (mod &p_384) /\
         (ve == w pow 2 * om) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  SUBGOAL_THEN `(h == dl * q pow 2) (mod &p_384)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(h == x * z - xx) (mod &p_384)`; `(xx == xa * q pow 2) (mod &p_384)`;
      `(x == xb * t pow 2) (mod &p_384)`; `(z == c pow 2) (mod &p_384)`;
      `(q == c * t) (mod &p_384)`; `(dl == xb - xa) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(n * e - (ww - m * e) == w * l1) (mod &p_384)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ww - m * e == &2 * ya * q pow 3) (mod &p_384)`;
      `(n == &2 * yb * t pow 3) (mod &p_384)`; `(e == c pow 3) (mod &p_384)`;
      `(q == c * t) (mod &p_384)`; `(l1 * dl == yb - ya) (mod &p_384)`;
      `(w == &2 * dl * q pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(h == dl * q pow 2) (mod &p_384)` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(n * e - (ww - m * e) == w * l1) (mod &p_384)`;
      `(h == dl * q pow 2) (mod &p_384)`; `(xx == xa * q pow 2) (mod &p_384)`;
      `(dl == xb - xa) (mod &p_384)`;
      `(om == l1 pow 2 - &2 * xa - xb) (mod &p_384)`;
      `(w == &2 * dl * q pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let KP_STEP_K = prove
 (`!ya q l1 om dl w h vn vr vi ve vd vf vf4 vu vk vkf.
     (h == dl * q pow 2) (mod &p_384) /\
     (vn == &2 * ya * q pow 3) (mod &p_384) /\
     (vr == w * l1) (mod &p_384) /\
     (vi == dl pow 2 * q pow 4) (mod &p_384) /\
     (ve == w pow 2 * om) (mod &p_384) /\
     (w == &2 * dl * q pow 3) (mod &p_384) /\
     vd = h * vn /\ vf = vd * vi /\ vf4 = &4 * vf /\ vu = vr * ve /\
     vk = vu + vf4 /\ vkf = vk + vf4
     ==> (vd == ya * w * q pow 2) (mod &p_384) /\
         (vk == w pow 3 * (l1 * om + ya)) (mod &p_384) /\
         (vkf == w pow 3 * (l1 * om + &2 * ya)) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  SUBGOAL_THEN `(h * vn == ya * w * q pow 2) (mod &p_384) /\
                (&4 * (h * vn) * vi == ya * w pow 3) (mod &p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(h == dl * q pow 2) (mod &p_384)`;
      `(vn == &2 * ya * q pow 3) (mod &p_384)`;
      `(vi == dl pow 2 * q pow 4) (mod &p_384)`;
      `(w == &2 * dl * q pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(&4 * (h * vn) * vi == ya * w pow 3) (mod &p_384)`;
    `(vr == w * l1) (mod &p_384)`; `(ve == w pow 2 * om) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_STEP_X = prove
 (`!xb ya xd q c t l1 om w x z ve vd vk vee vz2 vx1 vdk vdk4 vx2.
     (x == xb * t pow 2) (mod &p_384) /\ (z == c pow 2) (mod &p_384) /\
     (q == c * t) (mod &p_384) /\
     (vd == ya * w * q pow 2) (mod &p_384) /\
     (vk == w pow 3 * (l1 * om + ya)) (mod &p_384) /\
     (ve == w pow 2 * om) (mod &p_384) /\
     (xd * om pow 2 == xb * om pow 2 + &4 * ya * (l1 * om + ya))
     (mod &p_384) /\
     vee = ve * ve /\ vz2 = z * vee /\ vx1 = x * vz2 /\ vdk = vd * vk /\
     vdk4 = &4 * vdk /\ vx2 = vx1 + vdk4
     ==> (vx2 == xd * (q * ve) pow 2) (mod &p_384) /\
         (vz2 == (c * ve) pow 2) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(z == c pow 2) (mod &p_384)` THEN CONV_TAC INTEGER_RULE] THEN
  SUBGOAL_THEN `(x * z * ve * ve == xb * (q * ve) pow 2) (mod &p_384)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x == xb * t pow 2) (mod &p_384)`; `(z == c pow 2) (mod &p_384)`;
      `(q == c * t) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(vd == ya * w * q pow 2) (mod &p_384)`;
    `(vk == w pow 3 * (l1 * om + ya)) (mod &p_384)`;
    `(ve == w pow 2 * om) (mod &p_384)`;
    `(xd * om pow 2 == xb * om pow 2 + &4 * ya * (l1 * om + ya))
     (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_STEP_W = prove
 (`!ya yb yd q c t l1 om dl w n e vn vk vkf ve
    vee vnn veee vnn2 vne vw2 vw22 ve2.
     (n == &2 * yb * t pow 3) (mod &p_384) /\ (e == c pow 3) (mod &p_384) /\
     (q == c * t) (mod &p_384) /\
     (vn == &2 * ya * q pow 3) (mod &p_384) /\
     (vk == w pow 3 * (l1 * om + ya)) (mod &p_384) /\
     (vkf == w pow 3 * (l1 * om + &2 * ya)) (mod &p_384) /\
     (ve == w pow 2 * om) (mod &p_384) /\
     (w == &2 * dl * q pow 3) (mod &p_384) /\
     ((yd + yb) * om pow 3 ==
      &2 * (l1 * om + ya) * (&2 * ya * (l1 * om + &2 * ya) + dl * om pow 2))
     (mod &p_384) /\
     vee = ve * ve /\ vnn = vn * vkf /\ veee = vee * ve /\
     vnn2 = vnn + vnn /\ vne = vnn2 + vee /\ vw2 = vk * vne /\
     vw22 = vw2 + vw2 /\ ve2 = e * veee
     ==> (vw22 - n * ve2 == &2 * yd * (q * ve) pow 3) (mod &p_384) /\
         (ve2 == (c * ve) pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(e == c pow 3) (mod &p_384)` THEN CONV_TAC INTEGER_RULE] THEN
  SUBGOAL_THEN
    `(n * e * ve * ve * ve == &2 * yb * (q * ve) pow 3) (mod &p_384)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(n == &2 * yb * t pow 3) (mod &p_384)`; `(e == c pow 3) (mod &p_384)`;
      `(q == c * t) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&2 * vn * vkf + ve * ve ==
     &2 * w pow 3 * q pow 3 * (&2 * ya * (l1 * om + &2 * ya) + dl * om pow 2))
    (mod &p_384)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(vn == &2 * ya * q pow 3) (mod &p_384)`;
      `(vkf == w pow 3 * (l1 * om + &2 * ya)) (mod &p_384)`;
      `(ve == w pow 2 * om) (mod &p_384)`;
      `(w == &2 * dl * q pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(vk == w pow 3 * (l1 * om + ya)) (mod &p_384)`;
    `(ve == w pow 2 * om) (mod &p_384)`;
    `((yd + yb) * om pow 3 ==
      &2 * (l1 * om + ya) * (&2 * ya * (l1 * om + &2 * ya) + dl * om pow 2))
     (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_ANTS2_TAC =
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC[INT_CONG_REFL]);
    STRIP_TAC];;

let KP_STEP_CORE = prove
 (`!xa ya xb yb l1 xc yc q c t xx h z e ww m x n v vx2 vh2 vz2 ve2 vw22.
     (xx == xa * q pow 2) (mod &p_384) /\
     (ww - m * e == &2 * ya * q pow 3) (mod &p_384) /\
     (x == xb * t pow 2) (mod &p_384) /\
     (n == &2 * yb * t pow 3) (mod &p_384) /\
     (z == c pow 2) (mod &p_384) /\ (e == c pow 3) (mod &p_384) /\
     (q == c * t) (mod &p_384) /\ (h == x * z - xx) (mod &p_384) /\
     (l1 * (xb - xa) == yb - ya) (mod &p_384) /\
     (xc == l1 pow 2 - xa - xb) (mod &p_384) /\
     (yc == l1 * (xa - xc) - ya) (mod &p_384) /\
     kp_step xx h z e ww m x n v = (vx2,vh2,vz2,ve2,vw22)
     ==> vh2 = v * vz2 - vx2 /\
         ?E. (E == (&2 * (xb - xa) * q pow 3) pow 2 * (xc - xa))
             (mod &p_384) /\
             (vz2 == (c * E) pow 2) (mod &p_384) /\
             (ve2 == (c * E) pow 3) (mod &p_384) /\
             !l2 xd yd. (l2 * (xa - xc) == ya - yc) (mod &p_384) /\
                        (xd == l2 pow 2 - xc - xa) (mod &p_384) /\
                        (yd == l2 * (xc - xd) - yc) (mod &p_384)
                        ==> (vx2 == xd * (q * E) pow 2) (mod &p_384) /\
                            (vw22 - n * ve2 == &2 * yd * (q * E) pow 3)
                            (mod &p_384)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  KP_UNFOLD_TAC kp_step "s_" `kp_step xx h z e ww m x n v` THEN
  KP_UNFOLD_ANTE_TAC THEN
  SUBGOAL_THEN `(xc - xa == l1 pow 2 - &2 * xa - xb) (mod &p_384)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(xc == l1 pow 2 - xa - xb) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `q:int`; `c:int`;
    `t:int`; `l1:int`; `xc - xa:int`; `xb - xa:int`;
    `&2 * (xb - xa) * (q:int) pow 3`; `xx:int`; `h:int`; `z:int`; `e:int`;
    `ww:int`; `m:int`; `x:int`; `n:int`; `s_I_:int`; `s_N1_:int`;
    `s_G_:int`; `s_N_:int`; `s_r:int`; `s_rr:int`; `s_h3:int`;
    `s_hX:int`; `s_S_:int`; `s_S4_:int`; `s_E_:int`] KP_STEP_E) THEN
  KP_ANTS2_TAC THEN
  MP_TAC(SPECL [`ya:int`; `q:int`; `l1:int`; `xc - xa:int`; `xb - xa:int`;
    `&2 * (xb - xa) * (q:int) pow 3`; `h:int`; `s_N_:int`; `s_r:int`;
    `s_I_:int`; `s_E_:int`; `s_d:int`; `s_f:int`; `s_f4:int`; `s_u:int`;
    `s_k:int`; `s_kf:int`] KP_STEP_K) THEN
  KP_ANTS2_TAC THEN
  CONJ_TAC THENL [KP_EXPAND_TAC ["s_h2"; "s_U_"]; ALL_TAC] THEN
  EXISTS_TAC `s_E_:int` THEN KP_ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [KP_EXPAND_TAC ["s_z2"; "s_EE_"] THEN
    UNDISCH_TAC `(z == c pow 2) (mod &p_384)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [KP_EXPAND_TAC ["s_e2"; "s_EEE_"; "s_EE_"] THEN
    UNDISCH_TAC `(e == c pow 3) (mod &p_384)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l2:int`; `xd:int`; `yd:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l1:int`; `xc:int`;
    `yc:int`; `l2:int`; `xd:int`; `yd:int`; `xc - xa:int`; `xb - xa:int`]
    KP_STEP_AFF) THEN
  ANTS_TAC THENL [KP_ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`xb:int`; `ya:int`; `xd:int`; `q:int`; `c:int`; `t:int`;
    `l1:int`; `xc - xa:int`; `&2 * (xb - xa) * (q:int) pow 3`; `x:int`;
    `z:int`; `s_E_:int`; `s_d:int`; `s_k:int`; `s_EE_:int`; `s_z2:int`;
    `s_X1_:int`; `s_dk:int`; `s_dk4:int`; `s_X2_:int`] KP_STEP_X) THEN
  KP_ANTS2_TAC THEN
  MP_TAC(SPECL [`ya:int`; `yb:int`; `yd:int`; `q:int`; `c:int`; `t:int`;
    `l1:int`; `xc - xa:int`; `xb - xa:int`; `&2 * (xb - xa) * (q:int) pow 3`;
    `n:int`; `e:int`; `s_N_:int`; `s_k:int`; `s_kf:int`; `s_E_:int`;
    `s_EE_:int`; `s_Nn:int`; `s_EEE_:int`; `s_Nn2:int`; `s_NE_:int`;
    `s_w2:int`; `s_W22_:int`; `s_e2:int`] KP_STEP_W) THEN
  KP_ANTS2_TAC THEN KP_ASM_REWRITE_TAC[]);;

let KP_P384_ADD = prove
 (`!xa ya xb yb.
     SOME(xa,ya) IN group_carrier p384_group /\
     SOME(xb,yb) IN group_carrier p384_group /\ ~(xa = xb)
     ==> ?l. (l * (xb - xa) == yb - ya) (mod &p_384) /\
             ?xc yc.
               group_mul p384_group (SOME(xa, ya)) (SOME(xb, yb)) =
                 SOME(xc, yc) /\
               (xc == l pow 2 - xa - xb) (mod &p_384) /\
               (yc == l * (xa - xc) - ya) (mod &p_384)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_COPRIME THEN DISCH_TAC THEN
    UNDISCH_TAC `~(xa:int = xb)` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`xa:int`; `xb:int`] KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(xb - xa == &0) (mod &p_384)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_384:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  EXISTS_TAC `l:int` THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `xa:int`; `ya:int`; `xb:int`; `yb:int`; `l rem &p_384`]
   HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - (xa + xb)) rem &p_384`;
    `(l * (xa - (l pow 2 - (xa + xb))) - ya) rem &p_384`] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE;
    MP_TAC(SPECL [`l pow 2 - (xa + xb):int`;
                  `&p_384:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE]);;

let KP_SECOND_ADD = prove
 (`!xa ya xb yb xc yc.
     SOME(xa,ya) IN group_carrier p384_group /\
     SOME(xb,yb) IN group_carrier p384_group /\
     group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb)) = SOME(xc,yc)
     ==> (group_mul p384_group (SOME(xc,yc)) (SOME(xa,ya)) =
          group_id p384_group <=> xc = xa)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SOME(xc:int,yc:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_RINV_EQ] THEN EQ_TAC THENL
   [REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `yc:int`; `xa:int`; `ya:int`] KP_P384_SAME_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `SOME(xb:int,yb:int) = group_id p384_group` MP_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
    MAP_EVERY EXISTS_TAC [`p384_group`; `SOME(xa:int,ya:int)`] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    REWRITE_TAC[P384_GROUP] THEN MESON_TAC[option_DISTINCT]]);;

let KP_SUB_ZERO = prove
 (`!a b. (a - b == &0) (mod &p_384) <=> (a == b) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_CONG_ZERO_IFF = prove
 (`!a b. (a == b) (mod &p_384)
         ==> ((a == &0) (mod &p_384) <=> (b == &0) (mod &p_384))`,
  CONV_TAC INTEGER_RULE);;

let kp_cong_lhs tm =
  try instantiate (term_match [] kp_cong_pat tm) `a:int`
  with Failure _ -> `F`;;

let KP_CARRIER_FACTS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [HMB_P384_CURVE])
    (filter (fun th -> can (term_match []
      `SOME(a:int,b:int) IN group_carrier p384_group`) (concl th)) ths));;

let KP_STEP_PT = prove
 (`!zz R T c f xx h z e ww m x n v vx2 vh2 vz2 ve2 vw22.
     ~((zz == &0) (mod &p_384)) /\
     kp_pt zz R (c * f) (xx,ww - m * e) /\ kp_pt zz T f (x,n) /\
     (z == c pow 2) (mod &p_384) /\ (e == c pow 3) (mod &p_384) /\
     (h == x * z - xx) (mod &p_384) /\
     ~(R = T) /\ ~(R = group_inv p384_group T) /\
     kp_step xx h z e ww m x n v = (vx2,vh2,vz2,ve2,vw22)
     ==> vh2 = v * vz2 - vx2 /\
         ?E. (vz2 == (c * E) pow 2) (mod &p_384) /\
             (ve2 == (c * E) pow 3) (mod &p_384) /\
             ((E == &0) (mod &p_384) <=>
              group_mul p384_group (group_mul p384_group R T) R =
              group_id p384_group) /\
             (~((E == &0) (mod &p_384))
              ==> kp_pt zz (group_mul p384_group (group_mul p384_group R T) R)
                        ((c * E) * f) (vx2,vw22 - n * ve2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_pt] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC)))
    MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC)))
    MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`xb:int`; `ya:int`; `xb:int`; `yb:int`] KP_P384_SAME_X) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`] KP_P384_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xc:int` (X_CHOOSE_THEN `yc:int` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l1:int`; `xc:int`;
    `yc:int`; `(c * f) * zz:int`; `c:int`; `f * zz:int`; `xx:int`; `h:int`;
    `z:int`; `e:int`; `ww:int`; `m:int`; `x:int`; `n:int`; `v:int`;
    `vx2:int`; `vh2:int`; `vz2:int`; `ve2:int`; `vw22:int`] KP_STEP_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `E:int` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `E:int` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SOME(xc:int,yc:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(xc:int,yc:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[KP_ZERO_MUL; DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  SUBGOAL_THEN `~((xb - xa == &0) (mod &p_384))` ASSUME_TAC THENL
   [REWRITE_TAC[KP_SUB_ZERO] THEN KP_CARRIER_FACTS_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] KP_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(E == &0) (mod &p_384) <=> xc:int = xa` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP KP_CONG_ZERO_IFF
      (check (fun th -> kp_cong_lhs (concl th) = `E:int`) th)]) THEN
    REWRITE_TAC[KP_ZERO_MUL; KP_ZERO_POW] THEN
    CONV_TAC(ONCE_DEPTH_CONV KP_NUMCONG_CONV) THEN REWRITE_TAC[ARITH_EQ] THEN
    ASM_REWRITE_TAC[KP_SUB_ZERO] THEN KP_CARRIER_FACTS_TAC THEN
    MATCH_MP_TAC KP_REDUCED_CONG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `xc:int`; `yc:int`]
    KP_SECOND_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`xc:int`; `yc:int`; `xa:int`; `ya:int`] KP_P384_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l2:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xd:int` (X_CHOOSE_THEN `yd:int` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l2:int`; `xd:int`; `yd:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[KP_ZERO_MUL; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`xd:int`; `yd:int`] THEN
  SUBGOAL_THEN `SOME(xd:int,yd:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(xd:int,yd:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(vx2 == xd * (((c * f) * zz) * E) pow 2) (mod &p_384)`;
    UNDISCH_TAC `(vw22 - n * ve2 == &2 * yd * (((c * f) * zz) * E) pow 3)
                 (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* The end kp_end / kp_w2end and represents_plain_p384.                      *)
(*                                                                           *)
(* KP_W2END: kp_w2end k ne ... = kp_end ... (2 k ne) ....                    *)
(* KP_END_PT: from the step state of R (as above) kp_end gives a             *)
(* Jacobian triple (xo,yo,zo) of R: zo != 0, xo == xa zo^2, yo == ya zo^3.   *)
(* KP_END_ZERO: zo == 0 if z == 0 or Z == 0.                                 *)
(* KP_REPRESENTS_IN / _OUT / _ID: represents_plain_p384 from and to          *)
(* congruences.                                                              *)
(* ========================================================================= *)

let KP_W2END = prove
 (`!k ne xx z e n f zz.
     kp_w2end k ne xx z e n f zz = kp_end xx (&2 * k * ne) z e n f zz`,
  REWRITE_TAC[kp_w2end; kp_end] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

let KP_END_EQ = prove
 (`!xx ww z e n f zz.
     kp_end xx ww z e n f zz =
     (&4 * (xx * z), &4 * ((ww - n * e) * e), z * (&2 * (f * zz)))`,
  REWRITE_TAC[kp_end] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let KP_END_ZERO = prove
 (`!xx ww z e n f zz xo yo zo.
     kp_end xx ww z e n f zz = (xo,yo,zo) /\
     ((z == &0) (mod &p_384) \/ (zz == &0) (mod &p_384))
     ==> (zo == &0) (mod &p_384)`,
  REWRITE_TAC[KP_END_EQ; PAIR_EQ] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM))
    MP_TAC) THEN
  CONV_TAC INTEGER_RULE);;

let KP_END_PT = prove
 (`!zz R c f xx ww z e n xo yo zo.
     ~((zz == &0) (mod &p_384)) /\ kp_pt zz R (c * f) (xx,ww - n * e) /\
     (z == c pow 2) (mod &p_384) /\ (e == c pow 3) (mod &p_384) /\
     kp_end xx ww z e n f zz = (xo,yo,zo)
     ==> ?xa ya. R = SOME(xa,ya) /\ R IN group_carrier p384_group /\
                 ~((zo == &0) (mod &p_384)) /\
                 (xo == xa * zo pow 2) (mod &p_384) /\
                 (yo == ya * zo pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_pt; KP_END_EQ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC)))
    MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)))) THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[KP_ZERO_MUL; DE_MORGAN_THM]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c pow 2 * (&2 * (f * zz)) == &0) (mod &p_384)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == c pow 2) (mod &p_384)`;
        `(z * (&2 * (f * zz)) == &0) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      KP_NZ_TAC];
    MAP_EVERY UNDISCH_TAC
     [`(xx == xa * ((c * f) * zz) pow 2) (mod &p_384)`;
      `(z == c pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(ww - n * e == &2 * ya * ((c * f) * zz) pow 3) (mod &p_384)`;
      `(z == c pow 2) (mod &p_384)`; `(e == c pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let KP_FDIV = prove
 (`!f a b c:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(b = ring_0 f) /\ ring_mul f b c = a
        ==> ring_div f a b = c`,
  FIELD_TAC);;

let KP_REM_LT = prove
 (`!w. w < p_384 ==> &w rem &p_384 = &w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_REM_LT THEN
  ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

let KP_REM_EQ_NUM = prove
 (`!a w. w < p_384 /\ (a == &w) (mod &p_384) ==> a rem &p_384 = &w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `&w rem &p_384` THEN ASM_SIMP_TAC[KP_REM_LT; INT_REM_EQ]);;

let KP_REPRESENTS_OUT = prove
 (`!xa ya X Y Z xo yo zo.
     SOME(xa,ya) IN group_carrier p384_group /\
     X < p_384 /\ Y < p_384 /\ Z < p_384 /\
     (&X == xo) (mod &p_384) /\ (&Y == yo) (mod &p_384) /\
     (&Z == zo) (mod &p_384) /\ ~((zo == &0) (mod &p_384)) /\
     (xo == xa * zo pow 2) (mod &p_384) /\ (yo == ya * zo pow 3) (mod &p_384)
     ==> represents_plain_p384 (SOME(xa,ya)) (X,Y,Z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[represents_plain_p384; tripled; modular_decode; KP_REM_LT] THEN
  SUBGOAL_THEN `~(&Z:int = ring_0 (integer_mod_ring p_384))` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((zo == &0) (mod &p_384))` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(&Z == zo) (mod &p_384)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[weierstrass_of_jacobian; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC KP_FDIV THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; RING_POW; FIELD_POW_EQ_0;
     IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT; ARITH_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(LAND_CONV INT_REM_DOWN_CONV) THEN
  MATCH_MP_TAC KP_REM_EQ_NUM THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&X == xo) (mod &p_384)`; `(&Y == yo) (mod &p_384)`;
    `(&Z == zo) (mod &p_384)`; `(xo == xa * zo pow 2) (mod &p_384)`;
    `(yo == ya * zo pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_REPRESENTS_ID = prove
 (`!X Y Z zo. X < p_384 /\ Y < p_384 /\ Z < p_384 /\
              (&Z == zo) (mod &p_384) /\ (zo == &0) (mod &p_384)
              ==> represents_plain_p384 (group_id p384_group) (X,Y,Z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[represents_plain_p384; tripled; modular_decode; KP_REM_LT] THEN
  SUBGOAL_THEN `&Z:int = &0` SUBST1_TAC THENL
   [MP_TAC(SPECL [`&Z:int`; `&0:int`] KP_REDUCED_CONG) THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_LE_REFL] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[p_384] THEN ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&Z == zo) (mod &p_384)`; `(zo == &0) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES; P384_GROUP]);;

let KP_FDIV_MUL = prove
 (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
             ~(b = ring_0 f)
             ==> ring_mul f b (ring_div f a b) = a`,
  FIELD_TAC);;

let KP_REM_ZERO_CONG = prove
 (`!a. a rem &p_384 = &0 <=> (a == &0) (mod &p_384)`,
  GEN_TAC THEN MP_TAC(SPECL [`a:int`; `&0:int`; `&p_384:int`] INT_REM_EQ) THEN
  REWRITE_TAC[INT_REM_ZERO]);;

let KP_NUM_CONG_ZERO = prove
 (`!z. z < p_384 ==> ((&z == &0) (mod &p_384) <=> z = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&z:int`; `&0:int`] KP_REDUCED_CONG) THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_LE_REFL; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p_384] THEN ARITH_TAC);;

let KP_P384_NZ = prove
 (`~(p_384 = 0) /\ 0 < p_384`,
  REWRITE_TAC[p_384] THEN ARITH_TAC);;

let KP_REM_CONG_EQ = prove
 (`!a b. a rem &p_384 = b ==> (b == a) (mod &p_384)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let KP_REPRESENTS_IN = prove
 (`!P x y z. represents_plain_p384 P (x,y,z)
             ==> x < p_384 /\ y < p_384 /\ z < p_384 /\
                 (z = 0 ==> P = group_id p384_group) /\
                 (~(z = 0)
                  ==> ?xa ya. P = SOME(xa,ya) /\
                              (&x == xa * &z pow 2) (mod &p_384) /\
                              (&y == ya * &z pow 3) (mod &p_384))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_plain_p384; tripled; modular_decode] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[KP_REM_LT] THEN
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES; P384_GROUP;
              INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div (integer_mod_ring p_384) (&x) (&z pow 2 rem &p_384)`;
    `ring_div (integer_mod_ring p_384) (&y) (&z pow 3 rem &p_384)`] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`; `&x:int`; `&z pow 2 rem &p_384`]
    KP_FDIV_MUL) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`; `&y:int`; `&z pow 3 rem &p_384`]
    KP_FDIV_MUL) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_POS; INT_OF_NUM_LT;
                  INT_OF_NUM_EQ; KP_REM_ZERO_CONG; KP_ZERO_POW] THEN
  ASM_SIMP_TAC[KP_NUM_CONG_ZERO; ARITH_EQ] THEN
  REWRITE_TAC[KP_P384_NZ] THEN CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP KP_REM_CONG_EQ) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP KP_REM_CONG_EQ) THEN
  ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The table. KP_TABLE_PT: kp_table on the exits of S = 2P,                  *)
(* P_v = 2^(77v) P (v = 1..4) at scales MS, M1..M4 and on P_0 = P at scale 1 *)
(* gives entry i = kp_tabm i P (i < 16) and S, all at the scale F3.          *)
(* Generic pieces: KP_PAIR_ZPOW (one pair of a level: both outputs           *)
(* -(A+B), A-B), KP_PAIR_H, KP_PT_EXTRA, KP_PT_RESCALE, KP_PT_SCALE_CONG,    *)
(* KP_PT_NEG, KP_PT_ZPOW_NEG, KP_PROD2, KP_PROD8, KP_TABLE_COF, KP_TABLE_F3. *)
(* ========================================================================= *)

let KP_PAIR_P_ALG = prove
 (`!xa ya xb yb L l mu x3 y3 xA nA xB nB h s e r Q q2 W C w
    m mm X t t2 a b N.
     (xA == xa * L pow 2) (mod &p_384) /\
     (nA == &2 * ya * L pow 3) (mod &p_384) /\
     (xB == xb * L pow 2) (mod &p_384) /\
     (nB == &2 * yb * L pow 3) (mod &p_384) /\
     (mu * (xb - xa) == yb - ya) (mod &p_384) /\
     (x3 == mu pow 2 - xa - xb) (mod &p_384) /\
     (y3 == mu * (xa - x3) - ya) (mod &p_384) /\
     h = xB - xA /\ s = xA + xB /\ e = nB - nA /\ r = nA + nB /\
     (Q == h * l) (mod &p_384) /\
     q2 = Q * Q /\ W = &4 * q2 /\ C = W * Q /\ w = W * s /\
     m = e * l /\ mm = m * m /\ X = mm - w /\ t = X + X /\ t2 = t - w /\
     a = m * t2 /\ b = C * r /\ N = a + b
     ==> (X == x3 * (&2 * Q * L) pow 2) (mod &p_384) /\
         (N == &2 * --y3 * (&2 * Q * L) pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  SUBGOAL_THEN `((nB - nA) * l == mu * (&2 * Q * L)) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(xA == xa * L pow 2) (mod &p_384)`; `(xB == xb * L pow 2) (mod &p_384)`;
      `(nA == &2 * ya * L pow 3) (mod &p_384)`;
      `(nB == &2 * yb * L pow 3) (mod &p_384)`;
      `(mu * (xb - xa) == yb - ya) (mod &p_384)`;
      `(Q == (xB - xA) * l) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
                (mod &p_384) /\
                ((&4 * (Q * Q)) * Q * (nA + nB) ==
                 (ya + yb) * (&2 * Q * L) pow 3) (mod &p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(xA == xa * L pow 2) (mod &p_384)`; `(xB == xb * L pow 2) (mod &p_384)`;
      `(nA == &2 * ya * L pow 3) (mod &p_384)`;
      `(nB == &2 * yb * L pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((nB - nA) * l * (nB - nA) * l - &4 * (Q * Q) * (xA + xB) ==
     x3 * (&2 * Q * L) pow 2) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`((nB - nA) * l == mu * (&2 * Q * L)) (mod &p_384)`;
      `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
       (mod &p_384)`;
      `(x3 == mu pow 2 - xa - xb) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `((nB - nA) * l * (nB - nA) * l - &4 * (Q * Q) * (xA + xB) ==
       x3 * (&2 * Q * L) pow 2) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`((nB - nA) * l == mu * (&2 * Q * L)) (mod &p_384)`;
    `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
     (mod &p_384)`;
    `((&4 * (Q * Q)) * Q * (nA + nB) ==
      (ya + yb) * (&2 * Q * L) pow 3) (mod &p_384)`;
    `((nB - nA) * l * (nB - nA) * l - &4 * (Q * Q) * (xA + xB) ==
      x3 * (&2 * Q * L) pow 2) (mod &p_384)`;
    `(y3 == mu * (xa - x3) - ya) (mod &p_384)`;
    `(mu * (xb - xa) == yb - ya) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_PAIR_M_ALG = prove
 (`!xa ya xb yb L l mu x3 y3 xA nA xB nB h s e r Q q2 W C w
    m mm X t t2 a b N.
     (xA == xa * L pow 2) (mod &p_384) /\
     (nA == &2 * ya * L pow 3) (mod &p_384) /\
     (xB == xb * L pow 2) (mod &p_384) /\
     (nB == &2 * yb * L pow 3) (mod &p_384) /\
     (mu * (xb - xa) == --yb - ya) (mod &p_384) /\
     (x3 == mu pow 2 - xa - xb) (mod &p_384) /\
     (y3 == mu * (xa - x3) - ya) (mod &p_384) /\
     h = xB - xA /\ s = xA + xB /\ e = nB - nA /\ r = nA + nB /\
     (Q == h * l) (mod &p_384) /\
     q2 = Q * Q /\ W = &4 * q2 /\ C = W * Q /\ w = W * s /\
     m = r * l /\ mm = m * m /\ X = mm - w /\ t = X + X /\ t2 = t - w /\
     a = m * t2 /\ b = C * e /\ N = a + b
     ==> (X == x3 * (&2 * Q * L) pow 2) (mod &p_384) /\
         (N == &2 * y3 * (&2 * Q * L) pow 3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  SUBGOAL_THEN `((nA + nB) * l == --mu * (&2 * Q * L)) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(xA == xa * L pow 2) (mod &p_384)`; `(xB == xb * L pow 2) (mod &p_384)`;
      `(nA == &2 * ya * L pow 3) (mod &p_384)`;
      `(nB == &2 * yb * L pow 3) (mod &p_384)`;
      `(mu * (xb - xa) == --yb - ya) (mod &p_384)`;
      `(Q == (xB - xA) * l) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
                (mod &p_384) /\
                ((&4 * (Q * Q)) * Q * (nB - nA) ==
                 (yb - ya) * (&2 * Q * L) pow 3) (mod &p_384)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(xA == xa * L pow 2) (mod &p_384)`; `(xB == xb * L pow 2) (mod &p_384)`;
      `(nA == &2 * ya * L pow 3) (mod &p_384)`;
      `(nB == &2 * yb * L pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((nA + nB) * l * (nA + nB) * l - &4 * (Q * Q) * (xA + xB) ==
     x3 * (&2 * Q * L) pow 2) (mod &p_384)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`((nA + nB) * l == --mu * (&2 * Q * L)) (mod &p_384)`;
      `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
       (mod &p_384)`;
      `(x3 == mu pow 2 - xa - xb) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `((nA + nB) * l * (nA + nB) * l - &4 * (Q * Q) * (xA + xB) ==
       x3 * (&2 * Q * L) pow 2) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`((nA + nB) * l == --mu * (&2 * Q * L)) (mod &p_384)`;
    `(&4 * (Q * Q) * (xA + xB) == (xa + xb) * (&2 * Q * L) pow 2)
     (mod &p_384)`;
    `((&4 * (Q * Q)) * Q * (nB - nA) ==
      (yb - ya) * (&2 * Q * L) pow 3) (mod &p_384)`;
    `((nA + nB) * l * (nA + nB) * l - &4 * (Q * Q) * (xA + xB) ==
      x3 * (&2 * Q * L) pow 2) (mod &p_384)`;
    `(y3 == mu * (xa - x3) - ya) (mod &p_384)`;
    `(mu * (xb - xa) == --yb - ya) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_P384_INV = prove
 (`!x y. group_inv p384_group (SOME(x,y)) = SOME(x,(--y) rem &p_384)`,
  REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES]);;

let KP_ZPOW_EQ_N = prove
 (`!P a b. P IN group_carrier p384_group /\ ~(P = group_id p384_group)
           ==> (group_zpow p384_group P a = group_zpow p384_group P b <=>
                (a == b) (mod &n_384))`,
  SIMP_TAC[GROUP_ZPOW_EQ; P384_GROUP_ELEMENT_ORDER]);;

let KP_ZPOW_X_NE = prove
 (`!P a b xa ya xb yb.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((a - b == &0) (mod &n_384)) /\ ~((a + b == &0) (mod &n_384)) /\
     group_zpow p384_group P a = SOME(xa,ya) /\
     group_zpow p384_group P b = SOME(xb,yb)
     ==> ~(xa = xb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`xb:int`; `ya:int`; `xb:int`; `yb:int`] KP_P384_SAME_X) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(xb:int,yb:int)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(xb:int,ya:int)`)) THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; KP_ZPOW_EQ_N] THEN
  SUBGOAL_THEN
   `((a:int == b) (mod &n_384) <=> (a - b == &0) (mod &n_384)) /\
    ((a:int == --b) (mod &n_384) <=> (a + b == &0) (mod &n_384))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

let kp_pt_const = fst(strip_comb(lhs(snd(strip_forall(concl kp_pt)))));;

let KP_PT_CHOOSE_TAC q xa ya =
  FIRST_X_ASSUM(fun th ->
    let f,args = strip_comb(concl th) in
    if f = kp_pt_const && el 1 args = q then
      let th1 = GEN_REWRITE_RULE I [kp_pt] th in
      CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN xa (X_CHOOSE_THEN ya STRIP_ASSUME_TAC)) th1
    else failwith "KP_PT_CHOOSE_TAC");;

let KP_PT_NEG = prove
 (`!z Q c X N. kp_pt z Q c (X,N)
               ==> kp_pt z (group_inv p384_group Q) c (X,--N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  KP_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[kp_pt] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `(--ya) rem &p_384`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[KP_P384_INV] THEN
  SUBGOAL_THEN `((--ya) rem &p_384 == --ya) (mod &p_384)` MP_TAC THENL
   [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
  UNDISCH_TAC `(N == &2 * ya * (c * z) pow 3) (mod &p_384)` THEN
  CONV_TAC INTEGER_RULE);;

let KP_PT_ZPOW_NEG = prove
 (`!z P m c X N. P IN group_carrier p384_group /\
                 kp_pt z (group_zpow p384_group P m) c (X,N)
                 ==> kp_pt z (group_zpow p384_group P (--m)) c (X,--N)`,
  SIMP_TAC[GROUP_ZPOW_NEG; KP_PT_NEG]);;

let KP_PT_SCALE_CONG = prove
 (`!z Q c c' X N. kp_pt z Q c (X,N) /\ (c == c') (mod &p_384)
                  ==> kp_pt z Q c' (X,N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL
   [MATCH_MP_TAC KP_NZ_CONG THEN EXISTS_TAC `c:int` THEN
    ASM_MESON_TAC[INT_CONG_SYM];
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN KP_INT_TAC]);;

let KP_PT_RESCALE = prove
 (`!z Q c k c2 c3 x n X N c'.
     kp_pt z Q c (x,n) /\ ~((k == &0) (mod &p_384)) /\
     c2 = k * k /\ c3 = c2 * k /\ X = x * c2 /\ N = n * c3 /\ c' = c * k
     ==> kp_pt z Q c' (X,N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  KP_SUBST_VARS_TAC THEN REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL
   [KP_NZ_TAC;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN KP_INT_TAC]);;

let KP_PT_EXTRA = prove
 (`!z Q c X N q q2 W C RX cc RN.
     kp_pt z Q c (X,N) /\ ~((q == &0) (mod &p_384)) /\
     q2 = q * q /\ W = &4 * q2 /\ C = W * q /\ RX = X * W /\ cc = C + C /\
     RN = N * cc
     ==> kp_pt z Q (&2 * q * c) (RX,RN)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  KP_SUBST_VARS_TAC THEN REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL
   [KP_NZ_TAC;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN KP_INT_TAC]);;

let KP_PAIR_H = prove
 (`!z P a b c xA nA xB nB h.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\
     ~((a - b == &0) (mod &n_384)) /\ ~((a + b == &0) (mod &n_384)) /\
     kp_pt z (group_zpow p384_group P a) c (xA,nA) /\
     kp_pt z (group_zpow p384_group P b) c (xB,nB) /\ h = xB - xA
     ==> ~((h == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `group_zpow p384_group P a` `xa:int` `ya:int` THEN
  KP_PT_CHOOSE_TAC `group_zpow p384_group P b` `xb:int` `yb:int` THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `b:int`; `xa:int`; `ya:int`;
                `xb:int`; `yb:int`] KP_ZPOW_X_NE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `SOME(xa:int,ya:int) IN group_carrier p384_group /\
                SOME(xb:int,yb:int) IN group_carrier p384_group`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((xb - xa == &0) (mod &p_384))` ASSUME_TAC THENL
   [REWRITE_TAC[KP_SUB_ZERO] THEN ASM_SIMP_TAC[KP_REDUCED_CONG] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC KP_NZ_CONG THEN EXISTS_TAC `(xb - xa) * (c * z) pow 2` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(xA == xa * (c * z) pow 2) (mod &p_384)`;
      `(xB == xb * (c * z) pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    KP_NZ_TAC]);;

let KP_PAIR_ZPOW = prove
 (`!z P a b c xA nA xB nB l h s e r Q q2 W C w
    mp mmp Xp tp t2p ap bp Np mm mmm Xm tm t2m am bm Nm.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\
     ~((a - b == &0) (mod &n_384)) /\ ~((a + b == &0) (mod &n_384)) /\
     kp_pt z (group_zpow p384_group P a) c (xA,nA) /\
     kp_pt z (group_zpow p384_group P b) c (xB,nB) /\
     ~((Q == &0) (mod &p_384)) /\ (Q == h * l) (mod &p_384) /\
     h = xB - xA /\ s = xA + xB /\ e = nB - nA /\ r = nA + nB /\
     q2 = Q * Q /\ W = &4 * q2 /\ C = W * Q /\ w = W * s /\
     mp = e * l /\ mmp = mp * mp /\ Xp = mmp - w /\ tp = Xp + Xp /\
     t2p = tp - w /\ ap = mp * t2p /\ bp = C * r /\ Np = ap + bp /\
     mm = r * l /\ mmm = mm * mm /\ Xm = mmm - w /\ tm = Xm + Xm /\
     t2m = tm - w /\ am = mm * t2m /\ bm = C * e /\ Nm = am + bm
     ==> kp_pt z (group_zpow p384_group P (--(a + b))) (&2 * Q * c) (Xp,Np) /\
         kp_pt z (group_zpow p384_group P (a - b)) (&2 * Q * c) (Xm,Nm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `group_zpow p384_group P a` `xa:int` `ya:int` THEN
  KP_PT_CHOOSE_TAC `group_zpow p384_group P b` `xb:int` `yb:int` THEN
  MP_TAC(SPECL [`P:(int#int)option`; `a:int`; `b:int`; `xa:int`; `ya:int`;
                `xb:int`; `yb:int`] KP_ZPOW_X_NE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `SOME(xa:int,ya:int) IN group_carrier p384_group /\
                SOME(xb:int,yb:int) IN group_carrier p384_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&2 * Q * c == &0) (mod &p_384))` ASSUME_TAC THENL
   [KP_NZ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`] KP_P384_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `xc:int` (X_CHOOSE_THEN `yc:int` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `group_zpow p384_group P (--(a + b)) =
                  SOME(xc,(--yc) rem &p_384)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_ADD] THEN
      REWRITE_TAC[KP_P384_INV];
      ALL_TAC] THEN
    REWRITE_TAC[kp_pt] THEN KP_ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`xc:int`; `(--yc) rem &p_384`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        lhand(concl th) = `group_zpow p384_group P (--(a + b))`)) THEN
      ASM_SIMP_TAC[GROUP_ZPOW];
      ALL_TAC] THEN
    MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `c * z:int`;
      `l:int`; `mu:int`; `xc:int`; `yc:int`; `xA:int`; `nA:int`;
      `xB:int`; `nB:int`; `h:int`; `s:int`; `e:int`; `r:int`; `Q:int`;
      `q2:int`; `W:int`; `C:int`; `w:int`; `mp:int`; `mmp:int`; `Xp:int`;
      `tp:int`; `t2p:int`; `ap:int`; `bp:int`; `Np:int`] KP_PAIR_P_ALG) THEN
    KP_ANTS_TAC THEN
    SUBGOAL_THEN `((--yc) rem &p_384 == --yc) (mod &p_384)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(Xp == xc * (&2 * Q * c * z) pow 2) (mod &p_384)`;
      `(Np == &2 * --yc * (&2 * Q * c * z) pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `(--yb) rem &p_384`]
    KP_P384_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM KP_P384_INV] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `xc:int` (X_CHOOSE_THEN `yc:int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `group_zpow p384_group P (a - b) = SOME(xc,yc)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_SUB] THEN ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_ADD] THEN
    ASM_REWRITE_TAC[KP_P384_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mu * (xb - xa) == --yb - ya) (mod &p_384)` ASSUME_TAC THENL
   [SUBGOAL_THEN `((--yb) rem &p_384 == --yb) (mod &p_384)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(mu * (xb - xa) == (--yb) rem &p_384 - ya) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[kp_pt] THEN KP_ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`xc:int`; `yc:int`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhand(concl th) = `group_zpow p384_group P (a - b)`)) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `c * z:int`;
    `l:int`; `mu:int`; `xc:int`; `yc:int`; `xA:int`; `nA:int`;
    `xB:int`; `nB:int`; `h:int`; `s:int`; `e:int`; `r:int`; `Q:int`;
    `q2:int`; `W:int`; `C:int`; `w:int`; `mm:int`; `mmm:int`; `Xm:int`;
    `tm:int`; `t2m:int`; `am:int`; `bm:int`; `Nm:int`] KP_PAIR_M_ALG) THEN
  KP_ANTS_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(Xm == xc * (&2 * Q * c * z) pow 2) (mod &p_384)`;
    `(Nm == &2 * yc * (&2 * Q * c * z) pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let KP_PROD2 = prove
 (`!h0 h1 Q. Q = h0 * h1 /\ ~((h0 == &0) (mod &p_384)) /\
             ~((h1 == &0) (mod &p_384))
             ==> (Q == h0 * h1) (mod &p_384) /\ (Q == h1 * h0) (mod &p_384) /\
                 ~((Q == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE; KP_NZ_TAC]);;

let KP_PROD8 = prove
 (`!h0 h1 h2 h3 h4 h5 h6 h7 lp2 lp3 lp4 lp5 lp6 lp7 ls5 ls4 ls3 ls2 ls1 ls0
    ll1 ll2 ll3 ll4 ll5 ll6 Q.
     lp2 = h0 * h1 /\ lp3 = lp2 * h2 /\ lp4 = lp3 * h3 /\ lp5 = lp4 * h4 /\
     lp6 = lp5 * h5 /\ lp7 = lp6 * h6 /\
     ls5 = h6 * h7 /\ ls4 = h5 * ls5 /\ ls3 = h4 * ls4 /\ ls2 = h3 * ls3 /\
     ls1 = h2 * ls2 /\ ls0 = h1 * ls1 /\
     ll1 = h0 * ls1 /\ ll2 = lp2 * ls2 /\ ll3 = lp3 * ls3 /\
     ll4 = lp4 * ls4 /\ ll5 = lp5 * ls5 /\ ll6 = lp6 * h7 /\ Q = lp7 * h7 /\
     ~((h0 == &0) (mod &p_384)) /\ ~((h1 == &0) (mod &p_384)) /\
     ~((h2 == &0) (mod &p_384)) /\ ~((h3 == &0) (mod &p_384)) /\
     ~((h4 == &0) (mod &p_384)) /\ ~((h5 == &0) (mod &p_384)) /\
     ~((h6 == &0) (mod &p_384)) /\ ~((h7 == &0) (mod &p_384))
     ==> (Q == h0 * ls0) (mod &p_384) /\ (Q == h1 * ll1) (mod &p_384) /\
         (Q == h2 * ll2) (mod &p_384) /\ (Q == h3 * ll3) (mod &p_384) /\
         (Q == h4 * ll4) (mod &p_384) /\ (Q == h5 * ll5) (mod &p_384) /\
         (Q == h6 * ll6) (mod &p_384) /\ (Q == h7 * lp7) (mod &p_384) /\
         ~((Q == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  REPEAT CONJ_TAC THEN
  (CONV_TAC INTEGER_RULE ORELSE KP_NZ_TAC));;

let KP_TABLE_COF = prove
 (`!MS M1 M2 M3 M4 pre2 pre3 pre4 suf2 suf1 suf0 cof1 cof2 cof3 F0.
     pre2 = MS * M1 /\ pre3 = pre2 * M2 /\ pre4 = pre3 * M3 /\
     suf2 = M3 * M4 /\ suf1 = M2 * suf2 /\ suf0 = M1 * suf1 /\
     cof1 = MS * suf1 /\ cof2 = pre2 * suf2 /\ cof3 = pre3 * M4 /\
     F0 = pre4 * M4 /\
     ~((MS == &0) (mod &p_384)) /\ ~((M1 == &0) (mod &p_384)) /\
     ~((M2 == &0) (mod &p_384)) /\ ~((M3 == &0) (mod &p_384)) /\
     ~((M4 == &0) (mod &p_384))
     ==> F0 = MS * suf0 /\ F0 = M1 * cof1 /\ F0 = M2 * cof2 /\
         F0 = M3 * cof3 /\ F0 = M4 * pre4 /\ F0 = &1 * F0 /\
         ~((suf0 == &0) (mod &p_384)) /\ ~((cof1 == &0) (mod &p_384)) /\
         ~((cof2 == &0) (mod &p_384)) /\ ~((cof3 == &0) (mod &p_384)) /\
         ~((pre4 == &0) (mod &p_384)) /\ ~((F0 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  REPEAT CONJ_TAC THEN (CONV_TAC INT_RING ORELSE KP_NZ_TAC));;

let KP_TABLE_F3 = prove
 (`!F0 Q1 Q2 Q3 Q12 Q123 FQ F3.
     Q12 = Q1 * Q2 /\ Q123 = Q12 * Q3 /\ FQ = F0 * Q123 /\ F3 = &8 * FQ
     ==> (&2 * Q3 * &2 * Q2 * &2 * Q1 * F0 == F3) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KP_SUBST_VARS_TAC THEN
  CONV_TAC INTEGER_RULE);;

let KP_TABM_CONV tm =
  match tm with
    Comb(Const("kp_tabm",_),n) when is_numeral n ->
      (REWR_CONV kp_tabm THENC ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
       DEPTH_CONV BETA_CONV THENC REWRITE_CONV[kp_bit] THENC
       NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC INT_REDUCE_CONV) tm
  | _ -> failwith "KP_TABM_CONV";;
let kp_red tm = rhs(concl((NUM_REDUCE_CONV THENC INT_REDUCE_CONV) tm));;

let KP_PT_NZ = prove
 (`!z Q c X N. kp_pt z Q c (X,N) ==> ~((c == &0) (mod &p_384))`,
  SIMP_TAC[kp_pt]);;

let kp_is_zpow_tm tm =
  try let f,args = strip_comb tm in
      fst(dest_const f) = "group_zpow" && length args = 3
  with Failure _ -> false;;

let rec KP_ZPOW_RED_CONV tm =
  if kp_is_zpow_tm tm then RAND_CONV(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) tm
  else SUB_CONV KP_ZPOW_RED_CONV tm;;

let kp_neg_sum a b =
  kp_red(mk_comb(`(--):int->int`, mk_binop `(+):int->int->int` a b));;
let kp_sub a b = kp_red(mk_binop `(-):int->int->int` a b);;
let kp_bv s = mk_var("b_" ^ s,`:int`);;
let kp_zpP m = mk_comb(`group_zpow p384_group (P:(int#int)option)`, m);;
let kp_scale q c =
  mk_binop `( * ):int->int->int` `&2`
   (mk_binop `( * ):int->int->int` (kp_bv q) c);;

let KP_NUM_N_NZ_TAC =
  REWRITE_TAC[GSYM INT_REM_EQ; n_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[] THEN NO_TAC;;

let KP_TAB_ANTS_TAC =
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP KP_PT_NZ th));
           KP_NUM_N_NZ_TAC];
    CONV_TAC(LAND_CONV KP_ZPOW_RED_CONV) THEN STRIP_TAC];;

let KP_USE_TAC th args = MP_TAC(SPECL args th) THEN KP_TAB_ANTS_TAC;;

let kp_zv = `z:int` and kp_Pv = `P:(int#int)option`;;

(* One pair (A,B) of a level: a, b multipliers, c the common scale,
   (xA,nA), (xB,nB) the inputs, l the cofactor, pn the pair name, and
   (q,q2,w4,cc) the level's names of Q, q2, W, C. *)

let kp_pair_tac (a,b) c (xA,nA,xB,nB) l pn (q,q2,w4,cc) =
  let op = pn ^ "p" and om = pn ^ "m" in
  KP_USE_TAC KP_PAIR_ZPOW
   ([kp_zv; kp_Pv; a; b; c; xA; nA; xB; nB; kp_bv l;
     kp_bv("h_"^pn); kp_bv("s_"^pn); kp_bv("e_"^pn); kp_bv("r_"^pn);
     kp_bv q; kp_bv q2; kp_bv w4; kp_bv cc; kp_bv("w_"^pn)] @
    map (fun s -> kp_bv(s ^ op)) ["m_";"mm_";"X_";"t_";"t2_";"a_";"b_";"N_"] @
    map (fun s -> kp_bv(s ^ om)) ["m_";"mm_";"X_";"t_";"t2_";"a_";"b_";"N_"]);;

let kp_h_tac (a,b) c (xA,nA,xB,nB) pn =
  KP_USE_TAC KP_PAIR_H [kp_zv; kp_Pv; a; b; c; xA; nA; xB; nB;
                        kp_bv("h_"^pn)];;

let kp_extra_tac m c (x,n) (q,q2,w4,cc) (rx,c2x,rn) =
  KP_USE_TAC KP_PT_EXTRA
   [kp_zv; kp_zpP m; c; x; n; kp_bv q; kp_bv q2; kp_bv w4; kp_bv cc;
    kp_bv rx; kp_bv c2x; kp_bv rn];;

let kp_a0 = `&1` and kp_aS = `&2`;;
let kp_a1 = kp_red `&2 pow 77` and kp_a2 = kp_red `&2 pow 154`
and kp_a3 = kp_red `&2 pow 231` and kp_a4 = kp_red `&2 pow 308`;;
let kp_mAp = kp_neg_sum kp_a3 kp_a2 and kp_mAm = kp_sub kp_a3 kp_a2;;
let kp_mBp = kp_neg_sum kp_a1 kp_a0 and kp_mBm = kp_sub kp_a1 kp_a0;;
let kp_mUAp = kp_neg_sum kp_a4 kp_mAp and kp_mUAm = kp_sub kp_a4 kp_mAp;;
let kp_mUBp = kp_neg_sum kp_a4 kp_mAm and kp_mUBm = kp_sub kp_a4 kp_mAm;;

let kp_c1 = kp_bv "F0_";;
let kp_c2 = kp_scale "Q1_" kp_c1;;
let kp_c3 = kp_scale "Q2_" kp_c2;;
let kp_c4 = kp_scale "Q3_" kp_c3;;

let kp_lev1 = ("Q1_","q2_1","W1_","C1_")
and kp_lev2 = ("Q2_","q2_2","W2_","C2_")
and kp_lev3 = ("Q3_","q2_3","W3_","C3_");;

let kp_l3_us = ["Ap",kp_mUAp; "Am",kp_mUAm; "Bp",kp_mUBp; "Bm",kp_mUBm]
and kp_l3_vs = ["Bp",kp_mBp; "Bm",kp_mBm];;
let kp_l3_pairs =
  itlist (fun (un,mu) acc ->
    map (fun (vn,mv) -> ("T"^un^vn, un, mu, vn, mv)) kp_l3_vs @ acc)
   kp_l3_us [];;
let kp_l3_ls =
  ["ls3_0"; "ll3_1"; "ll3_2"; "ll3_3"; "ll3_4"; "ll3_5"; "ll3_6"; "lp3_7"];;

(* the 16 outputs (name, multiplier) *)
let kp_l3_outs =
  itlist (fun (pn,_,mu,_,mv) acc ->
    (pn^"p", kp_neg_sum mu mv) :: (pn^"m", kp_sub mu mv) :: acc)
   kp_l3_pairs [];;

let kp_rescale_tac m c k (c2,c3) (x,n) (xx,nn) =
  KP_USE_TAC KP_PT_RESCALE
   [kp_zv; kp_zpP m; c; kp_bv k; kp_bv c2; kp_bv c3; x; n; kp_bv xx;
    kp_bv nn; kp_bv "F0_"];;

let KP_TABLE_PT = prove
 (`!z P xS nS MS x1 n1 M1 x2 n2 M2 x3 n3 M3 x4 n4 M4 x0 n0
    tx0 tx1 tx2 tx3 tx4 tx5 tx6 tx7 tx8 tx9 tx10 tx11 tx12 tx13 tx14 tx15 tn0
      tn1 tn2 tn3 tn4 tn5 tn6 tn7 tn8 tn9 tn10 tn11 tn12 tn13 tn14 tn15 sx sn
        F3.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\
     kp_pt z (group_pow p384_group P 2) MS (xS,nS) /\
     kp_pt z (group_pow p384_group P (2 EXP 77)) M1 (x1,n1) /\
     kp_pt z (group_pow p384_group P (2 EXP 154)) M2 (x2,n2) /\
     kp_pt z (group_pow p384_group P (2 EXP 231)) M3 (x3,n3) /\
     kp_pt z (group_pow p384_group P (2 EXP 308)) M4 (x4,n4) /\
     kp_pt z P (&1) (x0,n0) /\
     kp_table xS nS MS x1 n1 M1 x2 n2 M2 x3 n3 M3 x4 n4 M4 x0 n0 =
       (tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7, tx8, tx9, tx10, tx11, tx12,
        tx13, tx14, tx15, tn0, tn1, tn2, tn3, tn4, tn5, tn6, tn7, tn8, tn9,
          tn10, tn11, tn12, tn13, tn14, tn15, sx, sn, F3)
     ==> kp_pt z (group_pow p384_group P 2) F3 (sx,sn) /\
         !i. i < 16
             ==> kp_pt z (group_zpow p384_group P (kp_tabm i)) F3
                  (EL i [tx0; tx1; tx2; tx3; tx4; tx5; tx6; tx7; tx8; tx9;
                         tx10; tx11; tx12; tx13; tx14;
                           tx15], EL i [tn0; tn1; tn2; tn3; tn4; tn5; tn6; tn7;
                                        tn8; tn9; tn10; tn11; tn12; tn13; tn14;
                                          tn15])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM(CONJUNCT1 GROUP_ZPOW_POW)]) THEN
  RULE_ASSUM_TAC(CONV_RULE KP_ZPOW_RED_CONV) THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  SUBGOAL_THEN `kp_pt z (group_zpow p384_group P (&1)) (&1) (x0,n0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "kp_table"
     with Failure _ -> false))) THEN
  KP_UNFOLD_TAC kp_table "b_"
   `kp_table xS nS MS x1 n1 M1 x2 n2 M2 x3 n3 M3 x4 n4 M4 x0 n0` THEN
  KP_UNFOLD_ANTE_TAC THEN
  (* common scale F0 *)
  KP_USE_TAC KP_TABLE_COF
   ([`MS:int`; `M1:int`; `M2:int`; `M3:int`; `M4:int`] @
    map kp_bv ["pre2";"pre3";"pre4";"suf2";"suf1";"suf0";"cof1";"cof2";
               "cof3";"F0_"]) THEN
  kp_rescale_tac kp_aS `MS:int` "suf0" ("c2_S","c3_S")
    (`xS:int`,`nS:int`) ("XS_","NS_") THEN
  kp_rescale_tac kp_a1 `M1:int` "cof1" ("c2_1","c3_1")
    (`x1:int`,`n1:int`) ("X1_","N1_") THEN
  kp_rescale_tac kp_a2 `M2:int` "cof2" ("c2_2","c3_2")
    (`x2:int`,`n2:int`) ("X2_","N2_") THEN
  kp_rescale_tac kp_a3 `M3:int` "cof3" ("c2_3","c3_3")
    (`x3:int`,`n3:int`) ("X3_","N3_") THEN
  kp_rescale_tac kp_a4 `M4:int` "pre4" ("c2_4","c3_4")
    (`x4:int`,`n4:int`) ("X4_","N4_") THEN
  kp_rescale_tac kp_a0 `&1` "F0_" ("c2_0","c3_0")
    (`x0:int`,`n0:int`) ("X0_","N0_") THEN
  (* level 1: A = (P3,P2), B = (P1,P0); extras P4, S *)
  kp_h_tac (kp_a3,kp_a2) kp_c1
    (kp_bv "X3_",kp_bv "N3_",kp_bv "X2_",kp_bv "N2_") "A" THEN
  kp_h_tac (kp_a1,kp_a0) kp_c1
    (kp_bv "X1_",kp_bv "N1_",kp_bv "X0_",kp_bv "N0_") "B" THEN
  KP_USE_TAC KP_PROD2 (map kp_bv ["h_A";"h_B";"Q1_"]) THEN
  kp_pair_tac (kp_a3,kp_a2) kp_c1
    (kp_bv "X3_",kp_bv "N3_",kp_bv "X2_",kp_bv "N2_") "h_B" "A" kp_lev1 THEN
  kp_pair_tac (kp_a1,kp_a0) kp_c1
    (kp_bv "X1_",kp_bv "N1_",kp_bv "X0_",kp_bv "N0_") "h_A" "B" kp_lev1 THEN
  kp_extra_tac kp_a4 kp_c1 (kp_bv "X4_",kp_bv "N4_") kp_lev1
    ("RX1_P4","c2x1_P4","RN1_P4") THEN
  kp_extra_tac kp_aS kp_c1 (kp_bv "XS_",kp_bv "NS_") kp_lev1
    ("RX1_S","c2x1_S","RN1_S") THEN
  (* level 2: UA = (P4,Ap), UB = (P4,Am); extras Bp, Bm, S *)
  kp_h_tac (kp_a4,kp_mAp) kp_c2
    (kp_bv "RX1_P4",kp_bv "RN1_P4",kp_bv "X_Ap",kp_bv "N_Ap") "UA" THEN
  kp_h_tac (kp_a4,kp_mAm) kp_c2
    (kp_bv "RX1_P4",kp_bv "RN1_P4",kp_bv "X_Am",kp_bv "N_Am") "UB" THEN
  KP_USE_TAC KP_PROD2 (map kp_bv ["h_UA";"h_UB";"Q2_"]) THEN
  kp_pair_tac (kp_a4,kp_mAp) kp_c2
    (kp_bv "RX1_P4",kp_bv "RN1_P4",kp_bv "X_Ap",kp_bv "N_Ap")
    "h_UB" "UA" kp_lev2 THEN
  kp_pair_tac (kp_a4,kp_mAm) kp_c2
    (kp_bv "RX1_P4",kp_bv "RN1_P4",kp_bv "X_Am",kp_bv "N_Am")
    "h_UA" "UB" kp_lev2 THEN
  kp_extra_tac kp_mBp kp_c2 (kp_bv "X_Bp",kp_bv "N_Bp") kp_lev2
    ("RX2_Bp","c2x2_Bp","RN2_Bp") THEN
  kp_extra_tac kp_mBm kp_c2 (kp_bv "X_Bm",kp_bv "N_Bm") kp_lev2
    ("RX2_Bm","c2x2_Bm","RN2_Bm") THEN
  kp_extra_tac kp_aS kp_c2 (kp_bv "RX1_S",kp_bv "RN1_S") kp_lev2
    ("RX2_S","c2x2_S","RN2_S") THEN
  (* level 3: the 8 pairs (u,v), u in UAp UAm UBp UBm, v in Bp Bm; extra S *)
  MAP_EVERY (fun (pn,un,mu,vn,mv) ->
    kp_h_tac (mu,mv) kp_c3
      (kp_bv("X_U"^un),kp_bv("N_U"^un),kp_bv("RX2_"^vn),kp_bv("RN2_"^vn)) pn)
   kp_l3_pairs THEN
  KP_USE_TAC KP_PROD8
   (map (fun (pn,_,_,_,_) -> kp_bv("h_"^pn)) kp_l3_pairs @
    map kp_bv ["lp3_2";"lp3_3";"lp3_4";"lp3_5";"lp3_6";"lp3_7";
               "ls3_5";"ls3_4";"ls3_3";"ls3_2";"ls3_1";"ls3_0";
               "ll3_1";"ll3_2";"ll3_3";"ll3_4";"ll3_5";"ll3_6";"Q3_"]) THEN
  MAP_EVERY (fun ((pn,un,mu,vn,mv),l) ->
    kp_pair_tac (mu,mv) kp_c3
      (kp_bv("X_U"^un),kp_bv("N_U"^un),kp_bv("RX2_"^vn),kp_bv("RN2_"^vn))
      l pn kp_lev3)
   (zip kp_l3_pairs kp_l3_ls) THEN
  kp_extra_tac kp_aS kp_c3 (kp_bv "RX2_S",kp_bv "RN2_S") kp_lev3
    ("RX3_S","c2x3_S","RN3_S") THEN
  (* the final scale F3, and the negated entries *)
  KP_USE_TAC KP_TABLE_F3
   (map kp_bv ["F0_";"Q1_";"Q2_";"Q3_";"Q12_";"Q123_";"FQ_";"F3_"]) THEN
  MAP_EVERY (fun (on,m) ->
    KP_USE_TAC KP_PT_SCALE_CONG
     [kp_zv; kp_zpP m; kp_c4; kp_bv "F3_"; kp_bv("X_"^on); kp_bv("N_"^on)])
   kp_l3_outs THEN
  KP_USE_TAC KP_PT_SCALE_CONG
   [kp_zv; kp_zpP kp_aS; kp_c4; kp_bv "F3_"; kp_bv "RX3_S"; kp_bv "RN3_S"] THEN
  MAP_EVERY (fun (on,m) ->
    KP_USE_TAC KP_PT_ZPOW_NEG
     [kp_zv; kp_Pv; m; kp_bv "F3_"; kp_bv("X_"^on); kp_bv("N_"^on)])
   kp_l3_outs THEN
  KP_EXPAND_TAC (map (fun i -> "b_tx" ^ string_of_int i) (0--15) @
                 map (fun i -> "b_tn" ^ string_of_int i) (0--15) @
                 ["b_sx"; "b_sn"]) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV KP_TABM_CONV) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The model kp_model of p384_jscalarmul_alt (entry, doubling blocks of 1,   *)
(* 76, 77, 77, 77 doublings each followed by an exit, table, 77 column       *)
(* steps, end) and the final theorem KP_MODEL_CORRECT.                       *)
(* ========================================================================= *)

(* The n-fold doubling ITER n kp_double_tuple: its unfolding, and the        *)
(* bridge from kp_dbls.                                                      *)

let KP_DOUBLE_TUPLE = prove
 (`!a b c d. kp_double_tuple (a,b,c,d) = kp_double a b c d`,
  REWRITE_TAC[kp_double_tuple]);;

let KP_ITER_DOUBLE = prove
 (`(!s. ITER 0 kp_double_tuple s = s) /\
   (!n s. ITER (SUC n) kp_double_tuple s =
          kp_double_tuple (ITER n kp_double_tuple s))`,
  REWRITE_TAC[ITER]);;

let KP_DBLS_ITER = prove
 (`!n st. kp_dbls n st = ITER n kp_double_tuple st`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[kp_dbls; ITER; kp_dbl; kp_double_tuple]);;

let KP_CSTEP = prove
 (`!xs ns c xr hr zr er wr mr x2 h2 z2 e2 w2.
     kp_step xr hr zr er wr mr (xs c) (ns c) (xs (c + 1)) = (x2,h2,z2,e2,w2)
     ==> kp_cstep xs ns c (xr,hr,zr,er,wr,mr) = (x2,h2,z2,e2,w2,ns c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[kp_cstep] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

let KP_PT_CONG = prove
 (`!z Q c c' X X' N N'.
     kp_pt z Q c (X,N) /\ (c == c') (mod &p_384) /\ (X == X') (mod &p_384) /\
     (N == N') (mod &p_384)
     ==> kp_pt z Q c' (X',N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KP_PT_CHOOSE_TAC `Q:(int#int)option` `xa:int` `ya:int` THEN
  REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL
   [MATCH_MP_TAC KP_NZ_CONG THEN EXISTS_TAC `c:int` THEN
    ASM_MESON_TAC[INT_CONG_SYM];
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN KP_INT_TAC]);;

let KP_ZPOW_ID_N = prove
 (`!P a. P IN group_carrier p384_group /\ ~(P = group_id p384_group)
         ==> (group_zpow p384_group P a = group_id p384_group <=>
              (a == &0) (mod &n_384))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_id p384_group = group_zpow p384_group P (&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_0]; ASM_SIMP_TAC[KP_ZPOW_EQ_N]]);;

let KP_ZPOW_RTR = prove
 (`!P a b. P IN group_carrier p384_group
           ==> group_mul p384_group
                (group_mul p384_group (group_zpow p384_group P a)
                                      (group_zpow p384_group P b))
                (group_zpow p384_group P a) =
               group_zpow p384_group P (&2 * a + b)`,
  SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

let KP_COL_PT = prove
 (`!z P F3 u txs tns.
     P IN group_carrier p384_group /\
     (!i. i < 16 ==> kp_pt z (group_zpow p384_group P (kp_tabm i)) F3
                          (EL i txs,EL i tns))
     ==> !j. kp_pt z (group_zpow p384_group P (kp_t u j)) F3
                   (kp_colx u txs j,kp_coln u tns j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[KP_SELECT; kp_colx; kp_coln] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `kp_idx u j`) THEN REWRITE_TAC[KP_IDX_LT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG] THEN
  ASM_SIMP_TAC[KP_PT_ZPOW_NEG]);;

let KP_TUPLE3 = prove
 (`!p:A#B#C. ?a b c. p = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;
let KP_TUPLE5 = prove
 (`!p:A#B#C#D#E. ?a b c d e. p = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;
let KP_TUPLE6 = prove
 (`!p:A#B#C#D#E#F. ?a b c d e f. p = (a,b,c,d,e,f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let KP_COL_STEP = prove
 (`!z P u txs tns F3 c L xr hr zr er wr mr x2 h2 z2 e2 w2.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\ abs(kp_mm u 0) <= &n_384 /\ c <= 76 /\
     (!j. kp_pt z (group_zpow p384_group P (kp_t u j)) F3
                (kp_colx u txs j,kp_coln u tns j)) /\
     (zr == L pow 2) (mod &p_384) /\ (er == L pow 3) (mod &p_384) /\
     kp_pt z (group_zpow p384_group P (kp_mm u (77 - c))) (L * F3)
          (xr,wr - mr * er) /\
     (hr == kp_colxs u txs c * zr - xr) (mod &p_384) /\
     kp_step xr hr zr er wr mr (kp_colxs u txs c) (kp_colns u tns c)
             (kp_colxs u txs (c + 1)) =
     (x2,h2,z2,e2,w2)
     ==> h2 = kp_colxs u txs (c + 1) * z2 - x2 /\
         ?E. (z2 == (L * E) pow 2) (mod &p_384) /\
             (e2 == (L * E) pow 3) (mod &p_384) /\
             ((E == &0) (mod &p_384) <=>
              (kp_mm u (76 - c) == &0) (mod &n_384)) /\
             (~((E == &0) (mod &p_384))
              ==> kp_pt z (group_zpow p384_group P (kp_mm u (76 - c)))
                       ((L * E) * F3)
                       (x2,w2 - kp_colns u tns c * e2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[kp_colxs; kp_colns; ARITH_RULE `76 - (c + 1) = 75 - c`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `77 - c = (76 - c) + 1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_zpow p384_group P (kp_mm u ((76 - c) + 1)) =
      group_zpow p384_group P (kp_t u (76 - c))) /\
    ~(group_zpow p384_group P (kp_mm u ((76 - c) + 1)) =
      group_inv p384_group (group_zpow p384_group P (kp_t u (76 - c))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; KP_ZPOW_EQ_N] THEN
    MP_TAC(SPECL [`u:num`; `76 - c`] KP_MM_PM_T_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `(p <=> q') /\ (q <=> p') ==> (~p /\ ~q ==> ~p' /\ ~q')`) THEN
    CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:int`; `group_zpow p384_group P (kp_mm u ((76 - c) + 1))`;
                `group_zpow p384_group P (kp_t u (76 - c))`; `L:int`;
                `F3:int`; `xr:int`; `hr:int`; `zr:int`; `er:int`; `wr:int`;
                `mr:int`; `kp_colx u txs (76 - c)`; `kp_coln u tns (76 - c)`;
                `kp_colx u txs (75 - c)`; `x2:int`; `h2:int`; `z2:int`;
                `e2:int`; `w2:int`] KP_STEP_PT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[KP_ZPOW_RTR] THEN
  SUBGOAL_THEN
   `&2 * kp_mm u ((76 - c) + 1) + kp_t u (76 - c) = kp_mm u (76 - c)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC KP_MM_REC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[KP_ZPOW_ID_N]);;

let KP_RUN_INV = prove
 (`!z P u txs tns F3 sx sn.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\ abs(kp_mm u 0) <= &n_384 /\
     kp_pt z (group_pow p384_group P 2) F3 (sx,sn) /\
     (!j. kp_pt z (group_zpow p384_group P (kp_t u j)) F3
                (kp_colx u txs j,kp_coln u tns j))
     ==> !c. c <= 76
             ==> !xr hr zr er wr mr.
                   kp_steps (kp_colxs u txs) (kp_colns u tns) c
                            (sx,kp_colxs u txs 0 - sx,&1,&1,sn,&0) =
                   (xr,hr,zr,er,wr,mr)
                   ==> ?L. (zr == L pow 2) (mod &p_384) /\
                           (er == L pow 3) (mod &p_384) /\
                           kp_pt z
                            (group_zpow p384_group P (kp_mm u (77 - c)))
                            (L * F3) (xr,wr - mr * er) /\
                           (hr == kp_colxs u txs c * zr - xr) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[kp_steps; PAIR_EQ] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    EXISTS_TAC `&1:int` THEN
    REWRITE_TAC[SUB_0; KP_MM_77; INT_POW_ONE; INT_CONG_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC KP_PT_CONG THEN
      MAP_EVERY EXISTS_TAC [`F3:int`; `sx:int`; `sn:int`] THEN
      ASM_REWRITE_TAC[CONJUNCT1 GROUP_ZPOW_POW; INT_CONG_REFL] THEN
      CONJ_TAC THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `kp_steps (kp_colxs u txs) (kp_colns u tns) c
                         (sx,kp_colxs u txs 0 - sx,&1,&1,sn,&0)`
    KP_TUPLE6) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xr0:int`; `hr0:int`; `zr0:int`; `er0:int`;
                       `wr0:int`; `mr0:int`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`xr0:int`; `hr0:int`; `zr0:int`; `er0:int`;
                                `wr0:int`; `mr0:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `kp_step xr0 hr0 zr0 er0 wr0 mr0 (kp_colxs u txs c)
                        (kp_colns u tns c) (kp_colxs u txs (c + 1))`
    KP_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`] THEN
  DISCH_TAC THEN REWRITE_TAC[kp_steps] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP KP_CSTEP th]) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(SPECL [`z:int`; `P:(int#int)option`; `u:num`; `txs:int list`;
                `tns:int list`; `F3:int`; `c:num`; `L:int`; `xr0:int`;
                `hr0:int`; `zr0:int`; `er0:int`; `wr0:int`; `mr0:int`;
                `x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`]
    KP_COL_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `E:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((kp_mm u (76 - c) == &0) (mod &n_384))` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_MM_NZ THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((E == &0) (mod &p_384))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `L * E:int` THEN
  SUBGOAL_THEN `77 - SUC c = 76 - c /\ SUC c = c + 1`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[INT_CONG_REFL]]);;

let KP_PT_INPUT = prove
 (`!xa ya z x y. SOME(xa,ya) IN group_carrier p384_group /\
       (x == xa * z pow 2) (mod &p_384) /\ (y == ya * z pow 3) (mod &p_384)
       ==> kp_pt z (SOME(xa,ya)) (&1) (x,&2 * y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kp_pt] THEN CONJ_TAC THENL
   [KP_NZ_TAC;
    MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN KP_INT_TAC]);;

let KP_DSTATE_DBLS_POW = prove
 (`!a n z P st.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\ 0 < a /\ a * 2 EXP n < n_384 /\
     kp_dstate z (group_pow p384_group P a) st
     ==> kp_dstate z (group_pow p384_group P (a * 2 EXP n)) (kp_dbls n st)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_pow p384_group P (a * 2 EXP n) =
                group_pow p384_group (group_pow p384_group P a) (2 EXP n)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_POW_POW]; ALL_TAC] THEN
  MATCH_MP_TAC KP_DSTATE_DBLS THEN ASM_SIMP_TAC[GROUP_POW] THEN
  MATCH_MP_TAC KP_P384_POW_NE_ID THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a * 2 EXP n` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0; ARITH_EQ]);;

let KP_DSTATE_ITER_POW = prove
 (`!a n z P st.
     P IN group_carrier p384_group /\ ~(P = group_id p384_group) /\
     ~((z == &0) (mod &p_384)) /\ 0 < a /\ a * 2 EXP n < n_384 /\
     kp_dstate z (group_pow p384_group P a) st
     ==> kp_dstate z (group_pow p384_group P (a * 2 EXP n))
                   (ITER n kp_double_tuple st)`,
  REWRITE_TAC[GSYM KP_DBLS_ITER; KP_DSTATE_DBLS_POW]);;

(* ------------------------------------------------------------------------- *)
(* The final theorem.                                                        *)
(* ------------------------------------------------------------------------- *)

let KP_POW_ANTS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ASM_SIMP_TAC[GROUP_POW_1] THEN NO_TAC;
         ASM_SIMP_TAC[GROUP_POW] THEN NO_TAC;
         MATCH_MP_TAC KP_P384_POW_NE_ID THEN ASM_REWRITE_TAC[n_384] THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ASM_REWRITE_TAC[INT_CONG_REFL] THEN NO_TAC];;

let kp_num e = rand(concl(NUM_REDUCE_CONV e));;

let kp_tl s n = map (fun i -> mk_var(s ^ string_of_int i,`:int`)) (0--(n-1));;

(* n doublings of the state st (a kp_dstate of P^a), ITER ... st = st'.      *)

let kp_iblock_tac a n st st' =
  MP_TAC(SPECL [a; n; `&z:int`; `P:(int#int)option`; st]
    KP_DSTATE_ITER_POW) THEN
  ANTS_TAC THENL [KP_POW_ANTS_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME(mk_eq(vsubst [n,`n:num`; st,`st:int#int#int#int`]
                                 `ITER n kp_double_tuple st`, st'))] THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_TAC;;

(* The exit of the state (sgk,etak,tk,hk) of q.                              *)

let kp_exit_tac q sgk etak tk hk xo no zx =
  MP_TAC(SPECL [`&z:int`; q; sgk; etak; tk; hk; `z2:int`; `z6:int`;
                xo; no; zx] KP_DSTATE_EXIT) THEN
  ANTS_TAC THENL [KP_POW_ANTS_TAC; DISCH_TAC];;

let kp_powP e = mk_comb(`group_pow p384_group P`,kp_num e);;

let KP_MODEL_CORRECT = prove
 (`!P k x y z.
     P IN group_carrier p384_group /\ represents_plain_p384 P (x,y,z)
     ==> !X' Y' Z'.
           X' < p_384 /\ Y' < p_384 /\ Z' < p_384 /\
           (&X' == FST(kp_model k (&x) (&y) (&z))) (mod &p_384) /\
           (&Y' == FST(SND(kp_model k (&x) (&y) (&z)))) (mod &p_384) /\
           (&Z' == SND(SND(kp_model k (&x) (&y) (&z)))) (mod &p_384)
           ==> represents_plain_p384 (group_pow p384_group P k) (X',Y',Z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `kp_model k (&x) (&y) (&z)` KP_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xo:int`; `Yo:int`; `Zo:int`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; FST; SND] THEN MP_TAC th) THEN
  REWRITE_TAC[kp_model] THEN REPEAT LET_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KP_REPRESENTS_IN) THEN STRIP_TAC THEN

  (* Z = 0: P is the identity and the output z is 0 *)

  ASM_CASES_TAC `z = 0` THENL
   [SUBGOAL_THEN `P = group_id p384_group` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_ID] THEN MATCH_MP_TAC KP_REPRESENTS_ID THEN
    EXISTS_TAC `Zo:int` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC KP_END_ZERO THEN
    MAP_EVERY EXISTS_TAC [`xf:int`; `wf:int`; `zf:int`; `ef:int`; `mf:int`;
                          `F3:int`; `&z:int`; `Xo:int`; `Yo:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN

  (* Entry *)

  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_neg(lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((&z == &0) (mod &p_384))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[KP_NUM_CONG_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = group_id p384_group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[P384_GROUP; option_DISTINCT]; ALL_TAC] THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `&z:int`; `&x:int`; `&y:int`; `sg:int`;
                `t:int`; `eta:int`; `h:int`; `z2:int`; `z6:int`; `nn:int`]
    KP_DSTATE_ENTRY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `kp_dstate (&z) P (sg,eta,t,h) /\ kp_pt (&z) P (&1) (&x,nn)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC KP_PT_INPUT THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `P = SOME(xa:int,ya:int)`)) THEN

  (* The doubling blocks and their exits: S = 2P, P_v = 2^(77 v) P *)

  kp_iblock_tac `1` `1` `(sg:int,eta:int,t:int,h:int)`
    `(sg1:int,eta1:int,t1:int,h1:int)` THEN
  kp_exit_tac `group_pow p384_group P 2` `sg1:int` `eta1:int` `t1:int`
    `h1:int` `xS:int` `nS:int` `MS:int` THEN
  kp_iblock_tac `2` `76` `(sg1:int,eta1:int,t1:int,h1:int)`
    `(sg2:int,eta2:int,t2:int,h2:int)` THEN
  kp_exit_tac (kp_powP `2 EXP 77`) `sg2:int` `eta2:int` `t2:int` `h2:int`
    `x1:int` `n1:int` `M1:int` THEN
  kp_iblock_tac (kp_num `2 EXP 77`) `77` `(sg2:int,eta2:int,t2:int,h2:int)`
    `(sg3:int,eta3:int,t3:int,h3:int)` THEN
  kp_exit_tac (kp_powP `2 EXP 154`) `sg3:int` `eta3:int` `t3:int` `h3:int`
    `x2:int` `n2:int` `M2:int` THEN
  kp_iblock_tac (kp_num `2 EXP 154`) `77` `(sg3:int,eta3:int,t3:int,h3:int)`
    `(sg4:int,eta4:int,t4:int,h4:int)` THEN
  kp_exit_tac (kp_powP `2 EXP 231`) `sg4:int` `eta4:int` `t4:int` `h4:int`
    `x3:int` `n3:int` `M3:int` THEN
  kp_iblock_tac (kp_num `2 EXP 231`) `77` `(sg4:int,eta4:int,t4:int,h4:int)`
    `(sg5:int,eta5:int,t5:int,h5:int)` THEN
  kp_exit_tac (kp_powP `2 EXP 308`) `sg5:int` `eta5:int` `t5:int` `h5:int`
    `x4:int` `n4:int` `M4:int` THEN

  (* The table, the columns, the bound on K *)

  MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL ([`&z:int`; `P:(int#int)option`;
    `xS:int`; `nS:int`; `MS:int`; `x1:int`; `n1:int`; `M1:int`;
    `x2:int`; `n2:int`; `M2:int`; `x3:int`; `n3:int`; `M3:int`;
    `x4:int`; `n4:int`; `M4:int`; `&x:int`; `nn:int`] @
    kp_tl "tx" 16 @ kp_tl "tn" 16 @ [`sx:int`; `sn:int`; `F3:int`])
    KP_TABLE_PT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  KP_ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&z:int`; `P:(int#int)option`; `F3:int`; `u:num`;
                `txs:int list`; `tns:int list`] KP_COL_PT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC `k:num` KP_MM0_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (* The first 76 steps *)

  MP_TAC(ISPEC `kp_steps (kp_colxs u txs) (kp_colns u tns) 76
                         (sx, kp_colxs u txs 0 - sx, &1, &1, sn, &0)`
                           KP_TUPLE6) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xr:int`; `hr:int`; `zr:int`; `er:int`; `wr:int`;
                       `mr:int`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`&z:int`; `P:(int#int)option`; `u:num`; `txs:int list`;
                `tns:int list`; `F3:int`; `sx:int`; `sn:int`] KP_RUN_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `76`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL [`xr:int`; `hr:int`; `zr:int`; `er:int`;
                             `wr:int`; `mr:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:int` STRIP_ASSUME_TAC) THEN

  (* The last step (column 76, j = 0) *)

  SUBGOAL_THEN
   `kp_steps (kp_colxs u txs) (kp_colns u tns) 77
             (sx,kp_colxs u txs 0 - sx,&1,&1,sn,&0) =
    kp_cstep (kp_colxs u txs) (kp_colns u tns) 76 (xr,hr,zr,er,wr,mr)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ARITH_RULE `77 = SUC 76`; kp_steps] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kp_step xr hr zr er wr mr (kp_colxs u txs 76)
                        (kp_colns u tns 76) (kp_colxs u txs (76 + 1))`
    KP_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xq:int`; `hq:int`; `zq:int`; `eqq:int`; `wq:int`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
              RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP KP_CSTEP th])) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = ","
    with Failure _ -> false)) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(SPECL [`&z:int`; `P:(int#int)option`; `u:num`; `txs:int list`;
                `tns:int list`; `F3:int`; `76`; `L:int`; `xr:int`; `hr:int`;
                `zr:int`; `er:int`; `wr:int`; `mr:int`; `xq:int`; `hq:int`;
                `zq:int`; `eqq:int`; `wq:int`] KP_COL_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `E:int` STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_REFL]) THEN

  (* The multiplier: [K] P = [k] P *)

  SUBGOAL_THEN `group_zpow p384_group P (kp_mm u 0) = group_pow p384_group P k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    ASM_SIMP_TAC[KP_ZPOW_EQ_N] THEN REWRITE_TAC[KP_MM_0] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `kp_u k = u`)) THEN
    REWRITE_TAC[KP_KK_CONG];
    ALL_TAC] THEN

  (* The end: k P = O (exactly when E == 0), or the affine output *)

  ASM_CASES_TAC `(E == &0) (mod &p_384)` THENL
   [SUBGOAL_THEN `group_pow p384_group P k = group_id p384_group`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_zpow p384_group P (kp_mm u 0) =
                    group_pow p384_group P k`)) THEN
      ASM_SIMP_TAC[KP_ZPOW_ID_N] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC KP_REPRESENTS_ID THEN EXISTS_TAC `Zo:int` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC KP_END_ZERO THEN
    MAP_EVERY EXISTS_TAC [`xq:int`; `wq:int`; `zq:int`; `eqq:int`;
                          `kp_colns u tns 76`; `F3:int`; `&z:int`;
                          `Xo:int`; `Yo:int`] THEN
    ASM_REWRITE_TAC[] THEN TRY DISJ1_TAC THEN
    UNDISCH_TAC `(zq == (L * E) pow 2) (mod &p_384)` THEN
    UNDISCH_TAC `(E == &0) (mod &p_384)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&z:int`; `group_pow p384_group P k`; `L * E:int`; `F3:int`;
                `xq:int`; `wq:int`; `zq:int`; `eqq:int`; `kp_colns u tns 76`;
                `Xo:int`; `Yo:int`; `Zo:int`] KP_END_PT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_zpow p384_group P (kp_mm u 0) =
                    group_pow p384_group P k`)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xb:int`; `yb:int`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC KP_REPRESENTS_OUT THEN
  MAP_EVERY EXISTS_TAC [`Xo:int`; `Yo:int`; `Zo:int`] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* Congruence lemmas. Each kp_* let-chain function respects congruence       *)
(* mod p_384, componentwise: KP_CONG_RULE derives this for any let-chain     *)
(* definition over :int built from + - * neg pow and closed terms. Also      *)
(* ITER n kp_double_tuple and kp_steps.                                      *)
(*                                                                           *)
(* Shape (e.g. KP_EXIT_CONG):                                                *)
(*   !args args' outs outs'. (arg == arg') (mod &p_384) /\ ... /\            *)
(*      kp_exit args = (outs) /\ kp_exit args' = (outs')                     *)
(*      ==> (out == out') (mod &p_384) /\ ...                                *)
(* with the formal names of the definitions, primed for the second instance; *)
(* outputs are named after the let-chain's result tuple.                     *)
(* ========================================================================= *)

let KP_CONG_ADD = prove
 (`!a b c d:int. (a == b) (mod &p_384) /\ (c == d) (mod &p_384)
                 ==> (a + c == b + d) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;
let KP_CONG_SUB = prove
 (`!a b c d:int. (a == b) (mod &p_384) /\ (c == d) (mod &p_384)
                 ==> (a - c == b - d) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;
let KP_CONG_MUL = prove
 (`!a b c d:int. (a == b) (mod &p_384) /\ (c == d) (mod &p_384)
                 ==> (a * c == b * d) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;
let KP_CONG_NEG = prove
 (`!a b:int. (a == b) (mod &p_384) ==> (--a == --b) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;
let KP_CONG_POW = prove
 (`!a b:int. (a == b) (mod &p_384) ==> !k. (a pow k == b pow k) (mod &p_384)`,
  SIMP_TAC[INT_CONG_POW]);;
let KP_CONG_REFL = prove
 (`!a:int. (a == a) (mod &p_384)`,
  REWRITE_TAC[INT_CONG_REFL]);;
let KP_CONG_SUBST = prove
 (`!x y a b:int. x = a /\ y = b /\ (a == b) (mod &p_384)
                 ==> (x == y) (mod &p_384)`,
  MESON_TAC[]);;

let kp_mk_cong =
  let pat = `(a:int == b) (mod &p_384)` in
  fun a b -> vsubst [a,`a:int`; b,`b:int`] pat;;

let kp_cong_term env =
  let rec cong e =
    try assoc e env with Failure _ ->
    if frees e = [] then SPEC e KP_CONG_REFL else
    match e with
      Comb(Comb(Const("int_add",_),l),r) ->
        MATCH_MP KP_CONG_ADD (CONJ (cong l) (cong r))
    | Comb(Comb(Const("int_sub",_),l),r) ->
        MATCH_MP KP_CONG_SUB (CONJ (cong l) (cong r))
    | Comb(Comb(Const("int_mul",_),l),r) ->
        MATCH_MP KP_CONG_MUL (CONJ (cong l) (cong r))
    | Comb(Const("int_neg",_),l) -> MATCH_MP KP_CONG_NEG (cong l)
    | Comb(Comb(Const("int_pow",_),l),k) ->
        SPEC k (MATCH_MP KP_CONG_POW (cong l))
    | _ -> failwith ("kp_cong_term: " ^ string_of_term e) in
  cong;;

let kp_mk_tuple = end_itlist (curry mk_pair);;

let rec kp_strip_tuple tm =
  try let l,r = dest_pair tm in l :: kp_strip_tuple r with Failure _ -> [tm];;

(* KP_CONG_RULE_EXCEPT excl def: for a let-chain definition def of f with
   formals x1..xn (excluding the names in excl from the congruence
   hypotheses) and outputs o1..om, the theorem
     !xs xs' os os'. (x_i == x_i') (mod &p_384) [i not excluded] /\
                     f xs = (o1,...,om) /\ f xs' = (o1',...,om')
                     ==> (o_j == o_j') (mod &p_384) [o_j independent of excl]
   KP_CONG_RULE = KP_CONG_RULE_EXCEPT []. *)

let KP_CONG_RULE_EXCEPT excl def =
  let lhs_pat = lhs(snd(strip_forall(concl def))) in
  let f,formals = strip_comb lhs_pat in
  let prime v = mk_var(fst(dest_var v) ^ "'",type_of v) in
  let bvars = map prime formals in
  let tm_b = list_mk_comb(f,bvars) in
  let eqs_a,th_a = KP_LET_WALK def "a_" lhs_pat in
  let eqs_b,th_b = KP_LET_WALK def "b_" tm_b in
  let cformals = filter (fun v -> not(mem (fst(dest_var v)) excl)) formals in
  let hyps_args = map (fun a -> kp_mk_cong a (prime a)) cformals in
  let env0 = map2 (fun a h -> (a,ASSUME h)) cformals hyps_args in
  let rec walk env ea eb =
    match ea,eb with
      [],[] -> env
    | e1::r1,e2::r2 ->
        let va,xa = dest_eq e1 and vb,xb = dest_eq e2 in
        (try let cth = kp_cong_term env xa in
             if rand(rator(concl cth)) <> xb then
               failwith ("KP_CONG_RULE: mismatch at " ^ fst(dest_var va)) else
             let th = MATCH_MP KP_CONG_SUBST
                       (CONJ (ASSUME e1) (CONJ (ASSUME e2) cth)) in
             walk ((va,th)::env) r1 r2
         with Failure s when excl <> [] && String.length s > 12 &&
                             String.sub s 0 12 = "kp_cong_term" ->
           walk env r1 r2)
    | _ -> failwith "KP_CONG_RULE: walk" in
  let env = walk env0 eqs_a eqs_b in
  let outs_a = kp_strip_tuple(rand(concl th_a))
  and outs_b = kp_strip_tuple(rand(concl th_b)) in
  let fnames = map (fst o dest_var) formals in
  let oname v =
    let s = fst(dest_var v) in
    let s' = if String.length s > 2 && String.sub s 0 2 = "a_"
             then String.sub s 2 (String.length s - 2) else s ^ "_o" in
    if mem s' fnames then s' ^ "_o" else s' in
  let rs = map (fun v -> mk_var(oname v,type_of v)) outs_a in
  let ss = map prime rs in
  let hyp_fa = mk_eq(lhs_pat,kp_mk_tuple rs)
  and hyp_fb = mk_eq(tm_b,kp_mk_tuple ss) in
  let eqra = CONJUNCTS(REWRITE_RULE[PAIR_EQ]
                       (TRANS (SYM th_a) (ASSUME hyp_fa)))
  and eqsb = CONJUNCTS(REWRITE_RULE[PAIR_EQ]
                       (TRANS (SYM th_b) (ASSUME hyp_fb))) in
  let ths = mapfilter (fun ((ea,eb),oa) ->
      MATCH_MP KP_CONG_SUBST
        (CONJ (SYM ea) (CONJ (SYM eb) (assoc oa env))))
    (zip (zip eqra eqsb) outs_a) in
  let th = end_itlist CONJ ths in
  let elim eq th =
    let v, e = dest_eq eq in PROVE_HYP (REFL e) (INST [e, v] th) in
  let th1 = itlist elim (eqs_a @ eqs_b) th in
  let ante = list_mk_conj(hyps_args @ [hyp_fa; hyp_fb]) in
  let th2 = itlist PROVE_HYP (CONJUNCTS(ASSUME ante)) th1 in
  GENL (formals @ bvars @ rs @ ss) (DISCH ante th2);;

let KP_CONG_RULE = KP_CONG_RULE_EXCEPT [];;

let KP_ENTRY_CONG = KP_CONG_RULE kp_entry;;
let KP_DOUBLE_CONG = KP_CONG_RULE kp_double;;
let KP_EXIT_CONG = KP_CONG_RULE kp_exit;;
let KP_TABLE_CONG = KP_CONG_RULE kp_table;;
let KP_STEP_CONG = KP_CONG_RULE kp_step;;
let KP_END_CONG = KP_CONG_RULE kp_end;;
let KP_W2END_CONG = KP_CONG_RULE kp_w2end;;

(* kp_step's X2, z2, e2, W22 do not depend on v (only h2 does).              *)

let KP_STEP_CONG_V = KP_CONG_RULE_EXCEPT ["v"] kp_step;;

(* ------------------------------------------------------------------------- *)
(* n doublings (ITER n kp_double_tuple) and the step loop (kp_steps). For    *)
(* kp_steps, the c steps read xs 0..c and                                    *)
(* ns 0..c-1; xs c (the v of the last step) only affects h.                  *)
(* ------------------------------------------------------------------------- *)

let KP_TUPLE4 = prove
 (`!p:A#B#C#D. ?a b c d. p = (a,b,c,d)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let KP_ITER_DOUBLE_CONG = prove
 (`!n sg eta t h sg' eta' t' h' sg2 eta2 t2 h2 sg2' eta2' t2' h2'.
     (sg == sg') (mod &p_384) /\ (eta == eta') (mod &p_384) /\
     (t == t') (mod &p_384) /\ (h == h') (mod &p_384) /\
     ITER n kp_double_tuple (sg,eta,t,h) = (sg2,eta2,t2,h2) /\
     ITER n kp_double_tuple (sg',eta',t',h') = (sg2',eta2',t2',h2')
     ==> (sg2 == sg2') (mod &p_384) /\ (eta2 == eta2') (mod &p_384) /\
         (t2 == t2') (mod &p_384) /\ (h2 == h2') (mod &p_384)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ITER; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ITER] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ITER n kp_double_tuple (sg',eta',t',h')` KP_TUPLE4) THEN
  MP_TAC(ISPEC `ITER n kp_double_tuple (sg,eta,t,h)` KP_TUPLE4) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; KP_DOUBLE_TUPLE]) THEN
                       ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; KP_DOUBLE_TUPLE]) THEN
                       ASSUME_TAC th) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`sg:int`; `eta:int`; `t:int`; `h:int`; `sg':int`; `eta':int`; `t':int`;
    `h':int`; `a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`;
    `c':int`; `d':int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC KP_DOUBLE_CONG THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`;
                        `c':int`; `d':int`] THEN
  ASM_REWRITE_TAC[]);;

let KP_STEPS_CONG = prove
 (`!c xs ns xs' ns' x h z e w m x' h' z' e' w' m'
     xf hf zf ef wf mf xf' hf' zf' ef' wf' mf'.
     (!i. i < c ==> (xs i == xs' i) (mod &p_384) /\
                    (ns i == ns' i) (mod &p_384)) /\
     (x == x') (mod &p_384) /\ (h == h') (mod &p_384) /\
     (z == z') (mod &p_384) /\ (e == e') (mod &p_384) /\
     (w == w') (mod &p_384) /\ (m == m') (mod &p_384) /\
     kp_steps xs ns c (x,h,z,e,w,m) = (xf,hf,zf,ef,wf,mf) /\
     kp_steps xs' ns' c (x',h',z',e',w',m') = (xf',hf',zf',ef',wf',mf')
     ==> (xf == xf') (mod &p_384) /\ (zf == zf') (mod &p_384) /\
         (ef == ef') (mod &p_384) /\ (wf == wf') (mod &p_384) /\
         (mf == mf') (mod &p_384) /\
         ((xs c == xs' c) (mod &p_384) ==> (hf == hf') (mod &p_384))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[kp_steps; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_steps] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `kp_steps xs' ns' c (x',h',z',e',w',m')` KP_TUPLE6) THEN
  MP_TAC(ISPEC `kp_steps xs ns c (x,h,z,e,w,m)` KP_TUPLE6) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `h1:int`; `z1:int`; `e1:int`; `w1:int`;
                       `m1:int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`x1':int`; `h1':int`; `z1':int`; `e1':int`; `w1':int`;
                       `m1':int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `c < SUC c`)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`xs:num->int`; `ns:num->int`; `xs':num->int`; `ns':num->int`;
    `x:int`; `h:int`; `z:int`; `e:int`; `w:int`; `m:int`;
    `x':int`; `h':int`; `z':int`; `e':int`; `w':int`; `m':int`;
    `x1:int`; `h1:int`; `z1:int`; `e1:int`; `w1:int`; `m1:int`;
    `x1':int`; `h1':int`; `z1':int`; `e1':int`; `w1':int`; `m1':int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ARITH_RULE `i < c ==> i < SUC c`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `kp_step x1' h1' z1' e1' w1' m1' ((xs':num->int) c)
                        ((ns':num->int) c) ((xs':num->int) (c + 1))`
    KP_TUPLE5) THEN
  MP_TAC(ISPEC `kp_step x1 h1 z1 e1 w1 m1 ((xs:num->int) c)
                        ((ns:num->int) c) ((xs:num->int) (c + 1))`
    KP_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x2':int`; `h2':int`; `z2':int`; `e2':int`;
                       `w2':int`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`x1:int`; `h1:int`; `z1:int`; `e1:int`; `w1:int`; `m1:int`;
                `(xs:num->int) c`; `(ns:num->int) c`; `(xs:num->int) (c + 1)`;
                `x1':int`; `h1':int`; `z1':int`; `e1':int`; `w1':int`;
                `m1':int`; `(xs':num->int) c`; `(ns':num->int) c`;
                `(xs':num->int) (c + 1)`;
                `x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`;
                `x2':int`; `h2':int`; `z2':int`; `e2':int`; `w2':int`]
    KP_STEP_CONG_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((xs:num->int) (SUC c) == (xs':num->int) (SUC c)) (mod &p_384)
                ==> (h2 == h2') (mod &p_384)` ASSUME_TAC THENL
   [REWRITE_TAC[ADD1] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x1:int`; `h1:int`; `z1:int`; `e1:int`; `w1:int`; `m1:int`;
                  `(xs:num->int) c`; `(ns:num->int) c`;
                  `(xs:num->int) (c + 1)`;
                  `x1':int`; `h1':int`; `z1':int`; `e1':int`; `w1':int`;
                  `m1':int`; `(xs':num->int) c`; `(ns':num->int) c`;
                  `(xs':num->int) (c + 1)`;
                  `x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`;
                  `x2':int`; `h2':int`; `z2':int`; `e2':int`; `w2':int`]
      KP_STEP_CONG) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "kp_cstep"
        with Failure _ -> false)
    then MP_TAC th else failwith "")) THEN
  ASM_SIMP_TAC[KP_CSTEP] THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* KP_MODEL_CHAIN: KP_MODEL_CORRECT in relational form, for the top-level    *)
(* composition. Each piece's code values (suffix _c) need only be            *)
(* congruent, componentwise, to the kp_* function applied to the previous    *)
(* code values (stated as !a0... f args = (a0,...) ==> (v_c == a0) /\ ...);  *)
(* the step loop's start state, the column records and the W2END inputs      *)
(* are related by congruences. The statement is generated from the code      *)
(* generator's data.                                                         *)
(* ========================================================================= *)

(* kp_idx in the form of the lookup's GLUE_LOOKUP_U (with j = 76 - c), so    *)
(* that glue_lookup_idx chw c = kp_idx u (76 - c) and glue_lookup_b4 chw c   *)
(* <=> kp_bit u (308 + (76 - c)) for c <= 76 follow by rewriting.            *)

let KP_IDX_EXPAND = prove
 (`!u j. kp_idx u j =
         bitval(~(ODD(u DIV 2 EXP j) <=> ODD(u DIV 2 EXP (308 + j)))) +
         2 * bitval(~(ODD(u DIV 2 EXP (77 + j)) <=>
                      ODD(u DIV 2 EXP (308 + j)))) +
         4 * bitval(~(ODD(u DIV 2 EXP (154 + j)) <=>
                      ODD(u DIV 2 EXP (308 + j)))) +
         8 * bitval(~(ODD(u DIV 2 EXP (231 + j)) <=>
                      ODD(u DIV 2 EXP (308 + j))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_idx; kp_bit] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
  ARITH_TAC);;

let KP_COLXS_CONG = prove
 (`!u txs txs' c.
     (!i. i < 16 ==> (EL i txs == EL i txs') (mod &p_384))
     ==> (kp_colxs u txs c == kp_colxs u txs' c) (mod &p_384)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kp_colxs; kp_colx] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[KP_IDX_LT]);;

let KP_COLNS_CONG = prove
 (`!u tns tns' c.
     (!i. i < 16 ==> (EL i tns == EL i tns') (mod &p_384))
     ==> (kp_colns u tns c == kp_colns u tns' c) (mod &p_384)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kp_colns; kp_coln] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN TRY(MATCH_MP_TAC KP_CONG_NEG) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[KP_IDX_LT]);;

let KP_STEPS_M = prove
 (`!xs ns c st x h z e w m.
     kp_steps xs ns (SUC c) st = (x,h,z,e,w,m) ==> m = ns c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_steps] THEN
  MP_TAC(ISPEC `kp_steps xs ns c st` KP_TUPLE6) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x1:int`; `h1:int`; `z1:int`; `e1:int`; `w1:int`;
                       `m1:int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `kp_step x1 h1 z1 e1 w1 m1 ((xs:num->int) c) ((ns:num->int) c)
                        ((xs:num->int) (c + 1))` KP_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x2:int`; `h2:int`; `z2:int`; `e2:int`; `w2:int`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP KP_CSTEP th]) THEN
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let KP_CONG_TRANS2 = prove
 (`!a b c d x y:int.
     (a == b) (mod &p_384) /\ (c == d) (mod &p_384)
     ==> (x == a) (mod &p_384) /\ (y == c) (mod &p_384)
         ==> (x == b) (mod &p_384) /\ (y == d) (mod &p_384)`,
  MESON_TAC[INT_CONG_TRANS]);;

let KP_CONG_SUB3 = prove
 (`!h0 a b a' b':int.
     (h0 == a - b) (mod &p_384) /\ (a == a') (mod &p_384) /\
     (b == b') (mod &p_384)
     ==> (h0 == a' - b') (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let kp_fst t =
  match dest_type(type_of t) with
    "prod",[a;b] -> mk_comb(mk_const("FST",[a,`:A`; b,`:B`]),t)
  | _ -> failwith "kp_fst";;

let kp_snd t =
  match dest_type(type_of t) with
    "prod",[a;b] -> mk_comb(mk_const("SND",[a,`:A`; b,`:B`]),t)
  | _ -> failwith "kp_snd";;

let KP_TUPLE_N n =
  let vs = map (fun i -> mk_var("a"^string_of_int i,`:int`)) (0--(n-1)) in
  let tup = kp_mk_tuple vs in
  let p = mk_var("p",type_of tup) in
  let rec projs t k =
    if k = 1 then [t] else kp_fst t :: projs (kp_snd t) (k-1) in
  prove(mk_forall(p,list_mk_exists(vs,mk_eq(p,tup))),
        GEN_TAC THEN MAP_EVERY EXISTS_TAC (projs p n) THEN REWRITE_TAC[PAIR]);;

let kp_dest_cong tm =
  match snd(strip_comb tm) with [a;b;_] -> a,b | _ -> failwith "kp_dest_cong";;

let kp_trans_ths hs cs =
  mapfilter (fun h ->
    let a,b = kp_dest_cong(concl h) in
    let c = find (fun c -> try fst(kp_dest_cong(concl c)) = b
                           with Failure _ -> false) cs in
    MATCH_MP INT_CONG_TRANS (CONJ h c)) hs;;

let kp_is_hyp_for fa tm =
  is_forall tm &&
  (try lhs(lhand(snd(strip_forall tm))) = fa with Failure _ -> false);;

let KP_PIECE_TAC pre fa args_c args_m outs_m cong =
  let m = length outs_m in
  let bs = map (fun i -> mk_var(pre^string_of_int i,`:int`)) (0--(m-1)) in
  MP_TAC(ISPEC fa (KP_TUPLE_N m)) THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC bs THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL bs o check (kp_is_hyp_for fa o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun hth ->
    MP_TAC(SPECL (args_c @ args_m @ bs @ outs_m) cong) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun cth ->
      MAP_EVERY ASSUME_TAC (kp_trans_ths (CONJUNCTS hth) (CONJUNCTS cth))));;

let kp_vl s = map (fun v -> mk_var(v,`:int`))
  (filter (fun w -> w <> "") (String.split_on_char ' ' s));;

let kp_blocks =
  [1, "sg_c eta_c t_c h_c", "sg eta t h", "sg1 eta1 t1 h1",
   "sg1_c t1_c eta1_c h1_c", "xS nS MS";
   76, "sg1_c eta1_c t1_c h1_c", "sg1 eta1 t1 h1", "sg2 eta2 t2 h2",
     "sg2_c t2_c eta2_c h2_c", "x1 n1 M1";
   77, "sg2_c eta2_c t2_c h2_c", "sg2 eta2 t2 h2", "sg3 eta3 t3 h3",
     "sg3_c t3_c eta3_c h3_c", "x2 n2 M2";
   77, "sg3_c eta3_c t3_c h3_c", "sg3 eta3 t3 h3", "sg4 eta4 t4 h4",
     "sg4_c t4_c eta4_c h4_c", "x3 n3 M3";
   77, "sg4_c eta4_c t4_c h4_c", "sg4 eta4 t4 h4", "sg5 eta5 t5 h5",
     "sg5_c t5_c eta5_c h5_c", "x4 n4 M4"];;

let kp_block_tac i (n,ac,am,om,ec,eo) =
  let ntm = mk_small_numeral n in
  let fa = vsubst [ntm,`n:num`; kp_mk_tuple(kp_vl ac),`s:int#int#int#int`]
             `ITER n kp_double_tuple s` in
  let ecv = kp_vl ec in
  let em = (match kp_vl om with [a;b;c;d] -> [a;c;b;d] | _ -> failwith "") in
  let fe = list_mk_comb(`kp_exit`,ecv @ [`z2_c:int`; `z6_c:int`]) in
  KP_PIECE_TAC ("bd"^string_of_int i^"_") fa (kp_vl ac) (kp_vl am) (kp_vl om)
    (SPEC ntm KP_ITER_DOUBLE_CONG) THEN
  KP_PIECE_TAC ("be"^string_of_int i^"_") fe (ecv @ kp_vl "z2_c z6_c")
    (em @ kp_vl "z2 z6") (kp_vl eo) KP_EXIT_CONG;;

let kp_tab_args_c =
  kp_vl ("xS_c nS_c MS_c x1_c n1_c M1_c x2_c n2_c M2_c x3_c n3_c M3_c " ^
         "x4_c n4_c M4_c x0_c n0_c");;

let kp_tab_args_m =
  kp_vl "xS nS MS x1 n1 M1 x2 n2 M2 x3 n3 M3 x4 n4 M4" @ [`&x:int`; `nn:int`];;

let kp_tab_outs_m = kp_tl "tx" 16 @ kp_tl "tn" 16 @ kp_vl "sx sn F3";;

let kp_is_rec_hyp tm =
  try let v,bod = dest_forall tm in
      fst(dest_var v) = "c" && is_imp bod &&
      lhand bod = `c <= 76` &&
      can (find_term (fun t -> t = `xs:num->int`)) (rand bod)
  with Failure _ -> false;;

let kp_is_rec_m tm =
  try let v,bod = dest_forall tm in
      fst(dest_var v) = "c" && is_imp bod &&
      lhand bod = `c <= 76` &&
      can (find_term (fun t -> t = `txs:int list`)) (rand bod)
  with Failure _ -> false;;

let kp_steps_fa = `kp_steps xs ns 77 (xst,hst,zst,est,wst,mst)`;;

let kp_end_fa = `kp_w2end kf_c NEf_c xf_c zf_c ef_c nf_c Ff_c Zf_c`;;

let KP_MODEL_CHAIN = prove
 (`!P k x y z sg_c t_c eta_c h_c z2_c z6_c nn_c sg1_c eta1_c t1_c h1_c xS_c
   nS_c MS_c sg2_c eta2_c t2_c h2_c x1_c n1_c M1_c sg3_c eta3_c t3_c h3_c x2_c
     n2_c M2_c sg4_c eta4_c t4_c h4_c x3_c n3_c M3_c sg5_c eta5_c t5_c h5_c
       x4_c n4_c M4_c x0_c n0_c tx0_c tx1_c tx2_c tx3_c tx4_c tx5_c tx6_c tx7_c
         tx8_c tx9_c tx10_c tx11_c tx12_c tx13_c tx14_c tx15_c tn0_c tn1_c
           tn2_c tn3_c tn4_c tn5_c tn6_c tn7_c tn8_c tn9_c tn10_c tn11_c tn12_c
             tn13_c tn14_c tn15_c sx_c sn_c F3_c xs ns xst hst zst est wst mst
               xf_c zf_c ef_c kf_c NEf_c nf_c Ff_c Zf_c Xo_c Yo_c Zo_c X' Y'
                 Z'.
    P IN group_carrier p384_group /\ represents_plain_p384 P (x,y,z) /\
    (!a0 a1 a2 a3 a4 a5 a6. kp_entry (&x) (&y) (&z) = (a0,a1,a2,a3,a4,a5,a6)
      ==> (sg_c == a0) (mod &p_384) /\
        (t_c == a1) (mod &p_384) /\
        (eta_c == a2) (mod &p_384) /\
        (h_c == a3) (mod &p_384) /\
        (z2_c == a4) (mod &p_384) /\
        (z6_c == a5) (mod &p_384) /\
        (nn_c == a6) (mod &p_384)) /\
    (!a0 a1 a2 a3. ITER 1 kp_double_tuple (sg_c,eta_c,t_c,h_c) = (a0,a1,a2,a3)
      ==> (sg1_c == a0) (mod &p_384) /\
        (eta1_c == a1) (mod &p_384) /\
        (t1_c == a2) (mod &p_384) /\
        (h1_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg1_c t1_c eta1_c h1_c z2_c z6_c = (a0,a1,a2)
      ==> (xS_c == a0) (mod &p_384) /\
        (nS_c == a1) (mod &p_384) /\
        (MS_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 76 kp_double_tuple (sg1_c, eta1_c, t1_c, h1_c) = (a0, a1, a2, a3)
      ==> (sg2_c == a0) (mod &p_384) /\
        (eta2_c == a1) (mod &p_384) /\
        (t2_c == a2) (mod &p_384) /\
        (h2_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg2_c t2_c eta2_c h2_c z2_c z6_c = (a0,a1,a2)
      ==> (x1_c == a0) (mod &p_384) /\
        (n1_c == a1) (mod &p_384) /\
        (M1_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg2_c, eta2_c, t2_c, h2_c) = (a0, a1, a2, a3)
      ==> (sg3_c == a0) (mod &p_384) /\
        (eta3_c == a1) (mod &p_384) /\
        (t3_c == a2) (mod &p_384) /\
        (h3_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg3_c t3_c eta3_c h3_c z2_c z6_c = (a0,a1,a2)
      ==> (x2_c == a0) (mod &p_384) /\
        (n2_c == a1) (mod &p_384) /\
        (M2_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg3_c, eta3_c, t3_c, h3_c) = (a0, a1, a2, a3)
      ==> (sg4_c == a0) (mod &p_384) /\
        (eta4_c == a1) (mod &p_384) /\
        (t4_c == a2) (mod &p_384) /\
        (h4_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg4_c t4_c eta4_c h4_c z2_c z6_c = (a0,a1,a2)
      ==> (x3_c == a0) (mod &p_384) /\
        (n3_c == a1) (mod &p_384) /\
        (M3_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg4_c, eta4_c, t4_c, h4_c) = (a0, a1, a2, a3)
      ==> (sg5_c == a0) (mod &p_384) /\
        (eta5_c == a1) (mod &p_384) /\
        (t5_c == a2) (mod &p_384) /\
        (h5_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg5_c t5_c eta5_c h5_c z2_c z6_c = (a0,a1,a2)
      ==> (x4_c == a0) (mod &p_384) /\
        (n4_c == a1) (mod &p_384) /\
        (M4_c == a2) (mod &p_384)) /\
    (x0_c == &x) (mod &p_384) /\ (n0_c == nn_c) (mod &p_384) /\
    (!a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
     a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34.
       kp_table xS_c nS_c MS_c x1_c n1_c M1_c x2_c n2_c M2_c x3_c n3_c M3_c
         x4_c n4_c M4_c x0_c n0_c =
           (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
            a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27,
              a28, a29, a30, a31, a32, a33, a34)
      ==> (tx0_c == a0) (mod &p_384) /\
        (tx1_c == a1) (mod &p_384) /\
        (tx2_c == a2) (mod &p_384) /\
        (tx3_c == a3) (mod &p_384) /\
        (tx4_c == a4) (mod &p_384) /\
        (tx5_c == a5) (mod &p_384) /\
        (tx6_c == a6) (mod &p_384) /\
        (tx7_c == a7) (mod &p_384) /\
        (tx8_c == a8) (mod &p_384) /\
        (tx9_c == a9) (mod &p_384) /\
        (tx10_c == a10) (mod &p_384) /\
        (tx11_c == a11) (mod &p_384) /\
        (tx12_c == a12) (mod &p_384) /\
        (tx13_c == a13) (mod &p_384) /\
        (tx14_c == a14) (mod &p_384) /\
        (tx15_c == a15) (mod &p_384) /\
        (tn0_c == a16) (mod &p_384) /\
        (tn1_c == a17) (mod &p_384) /\
        (tn2_c == a18) (mod &p_384) /\
        (tn3_c == a19) (mod &p_384) /\
        (tn4_c == a20) (mod &p_384) /\
        (tn5_c == a21) (mod &p_384) /\
        (tn6_c == a22) (mod &p_384) /\
        (tn7_c == a23) (mod &p_384) /\
        (tn8_c == a24) (mod &p_384) /\
        (tn9_c == a25) (mod &p_384) /\
        (tn10_c == a26) (mod &p_384) /\
        (tn11_c == a27) (mod &p_384) /\
        (tn12_c == a28) (mod &p_384) /\
        (tn13_c == a29) (mod &p_384) /\
        (tn14_c == a30) (mod &p_384) /\
        (tn15_c == a31) (mod &p_384) /\
        (sx_c == a32) (mod &p_384) /\
        (sn_c == a33) (mod &p_384) /\
        (F3_c == a34) (mod &p_384)) /\
    (!c. c <= 76
      ==> (xs c == kp_colxs (kp_u k) [tx0_c; tx1_c; tx2_c; tx3_c; tx4_c; tx5_c;
                                      tx6_c; tx7_c; tx8_c; tx9_c; tx10_c;
                                        tx11_c; tx12_c; tx13_c; tx14_c;
                                          tx15_c] c) (mod &p_384) /\
          (ns c == kp_colns (kp_u k) [tn0_c; tn1_c; tn2_c; tn3_c; tn4_c; tn5_c;
                                      tn6_c; tn7_c; tn8_c; tn9_c; tn10_c;
                                        tn11_c; tn12_c; tn13_c; tn14_c;
                                          tn15_c] c) (mod &p_384)) /\
    (xst == sx_c) (mod &p_384) /\
    (hst == xs 0 - xst) (mod &p_384) /\
    (zst == &1) (mod &p_384) /\
    (est == &1) (mod &p_384) /\
    (wst == sn_c) (mod &p_384) /\
    (mst == &0) (mod &p_384) /\
    (!a0 a1 a2 a3 a4 a5.
     kp_steps xs ns 77 (xst, hst, zst, est, wst, mst) =
       (a0, a1, a2, a3, a4, a5)
      ==> (xf_c == a0) (mod &p_384) /\
        (zf_c == a2) (mod &p_384) /\
        (ef_c == a3) (mod &p_384) /\
        (&2 * kf_c * NEf_c == a4) (mod &p_384)) /\
    (nf_c == ns 76) (mod &p_384) /\ (Ff_c == F3_c) (mod &p_384)
      /\ (Zf_c == &z) (mod &p_384) /\
    (!a0 a1 a2. kp_w2end kf_c NEf_c xf_c zf_c ef_c nf_c Ff_c Zf_c = (a0,a1,a2)
      ==> (Xo_c == a0) (mod &p_384) /\
        (Yo_c == a1) (mod &p_384) /\
        (Zo_c == a2) (mod &p_384)) /\
    X' < p_384 /\ Y' < p_384 /\ Z' < p_384 /\
    (&X' == Xo_c) (mod &p_384) /\
    (&Y' == Yo_c) (mod &p_384) /\
    (&Z' == Zo_c) (mod &p_384)
    ==> represents_plain_p384 (group_pow p384_group P k) (X',Y',Z')`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:(int#int)option`; `k:num`; `x:num`; `y:num`; `z:num`]
    KP_MODEL_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `kp_model k (&x) (&y) (&z)` KP_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xm:int`; `Ym:int`; `Zm:int`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; FST; SND] THEN MP_TAC th) THEN
  REWRITE_TAC[kp_model] THEN REPEAT LET_TAC THEN DISCH_TAC) THEN
  (FIRST_ASSUM(MP_TAC o SPECL (kp_vl "sg t eta h z2 z6 nn") o
    check (kp_is_hyp_for
           (kp_mk_tuple(kp_vl "sg t eta h z2 z6 nn")) o concl)) THEN
  REWRITE_TAC[] THEN STRIP_TAC) THEN
  (EVERY (map2 kp_block_tac (1--5) kp_blocks)) THEN
  (SUBGOAL_THEN `(n0_c == nn) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `nn_c:int` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  KP_PIECE_TAC "bt_" (list_mk_comb(`kp_table`,kp_tab_args_c)) kp_tab_args_c
    kp_tab_args_m kp_tab_outs_m KP_TABLE_CONG) THEN
  (SUBGOAL_THEN
   `!c. c <= 76 ==> ((xs:num->int) c == kp_colxs u txs c) (mod &p_384) /\
                    ((ns:num->int) c == kp_colns u tns c) (mod &p_384)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `c <= 76`) o
      check (kp_is_rec_hyp o concl)) THEN
    MATCH_MP_TAC KP_CONG_TRANS2 THEN
    EXPAND_TAC "txs" THEN EXPAND_TAC "tns" THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC KP_COLXS_CONG; MATCH_MP_TAC KP_COLNS_CONG] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `0 <= 76`) o
    check (kp_is_rec_m o concl)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `76 <= 76`) o
    check (kp_is_rec_m o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(xst == sx) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `sx_c:int` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(wst == sn) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `sn_c:int` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(hst == kp_colxs u txs 0 - sx) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_CONG_SUB3 THEN
    MAP_EVERY EXISTS_TAC [`(xs:num->int) 0`; `xst:int`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPEC kp_steps_fa (KP_TUPLE_N 6)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC (kp_vl "bs_0 bs_1 bs_2 bs_3 bs_4 bs_5") THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL (kp_vl "bs_0 bs_1 bs_2 bs_3 bs_4 bs_5") o
    check (kp_is_hyp_for kp_steps_fa o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun hth ->
    MP_TAC(SPECL ([`77`; `xs:num->int`; `ns:num->int`; `kp_colxs u txs`;
                   `kp_colns u tns`] @
                  kp_vl "xst hst zst est wst mst" @
                  [`sx:int`; `kp_colxs u txs 0 - sx`; `&1:int`; `&1:int`;
                   `sn:int`; `&0:int`] @
                  kp_vl "bs_0 bs_1 bs_2 bs_3 bs_4 bs_5" @
                  kp_vl "xf hf zf ef wf mf") KP_STEPS_CONG) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (kp_is_rec_m o concl)) THEN
        ASM_ARITH_TAC;
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun cth ->
      MAP_EVERY ASSUME_TAC
        (kp_trans_ths (CONJUNCTS hth) (CONJUNCTS cth))))) THEN
  (SUBGOAL_THEN `(nf_c == mf) (mod &p_384)` ASSUME_TAC THENL
   [SUBGOAL_THEN `mf = kp_colns u tns 76` SUBST1_TAC THENL
     [MATCH_MP_TAC KP_STEPS_M THEN
      MAP_EVERY EXISTS_TAC [`kp_colxs u txs`;
        `(sx, kp_colxs u txs 0 - sx, (&1:int), (&1:int), (sn:int), (&0:int))`;
          `xf:int`; `hf:int`;
        `zf:int`; `ef:int`; `wf:int`] THEN
      REWRITE_TAC[ARITH_RULE `SUC 76 = 77`] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `(ns:num->int) 76` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Ff_c == F3) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `F3_c:int` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC kp_end_fa (KP_TUPLE_N 3)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC (kp_vl "bo_0 bo_1 bo_2") THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[KP_W2END] o
    check (fun th -> try lhs(concl th) = kp_end_fa with Failure _ ->
           false)) THEN
  FIRST_ASSUM(MP_TAC o SPECL (kp_vl "bo_0 bo_1 bo_2") o
    check (kp_is_hyp_for kp_end_fa o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun hth ->
    MP_TAC(SPECL ([`xf_c:int`; `&2 * kf_c * NEf_c`] @
                  kp_vl "zf_c ef_c nf_c Ff_c Zf_c xf wf zf ef mf F3" @
                  [`&z:int`] @ kp_vl "bo_0 bo_1 bo_2 Xm Ym Zm")
                    KP_END_CONG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun cth ->
      MAP_EVERY ASSUME_TAC
        (kp_trans_ths (CONJUNCTS hth) (CONJUNCTS cth)))) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_CONG_TRANS THENL
   [EXISTS_TAC `Xo_c:int`; EXISTS_TAC `Yo_c:int`; EXISTS_TAC `Zo_c:int`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* ========================================================================= *)
(* The step loop as the code runs it.                                        *)
(*                                                                           *)
(* kp_mstep (generated by running the code generator's column step on a      *)
(* symbolic recorder) is the code's column step on the machine state         *)
(* (X,h,z,e,k,NE,U) stored at x28 (SX SH SZ SE SK SNE SU), with the column   *)
(* data x = x_c, n = n_c, m = n_(c-1), v = x_(c+1): one let per value of     *)
(* the code (the normalizations as the identity).                            *)
(*                                                                           *)
(*   kp_mcstep, kp_msteps  the loop over the columns (m = 0 for c = 0)       *)
(*   KP_MSTEP_CONG, KP_MSTEP_CONG_V, KP_MSTEPS_CONG  congruence              *)
(*   KP_MSTEP_LETS   one congruence per let of the code values ==> kp_mstep  *)
(*   KP_MSTEP_STEP   one code step = kp_step mod p_384 under the relation    *)
(*                   W2 = 2 k NE, U = h + X (and the m's congruent)          *)
(*   KP_MSTEPS_STEPS c code steps vs c kp_steps under the relation           *)
(*   KP_MSTEPS_START the stored start state vs kp_steps' start               *)
(*   KP_MODEL_CHAIN_M  KP_MODEL_CHAIN with the step loop in kp_msteps form   *)
(* ========================================================================= *)

let KP_TUPLE7 = KP_TUPLE_N 7;;

(* ------------------------------------------------------------------------- *)
(* Congruence. The c code steps read xs 0..c and ns 0..c-1; xs c (the v of   *)
(* the last step) only affects h and U.                                      *)
(* ------------------------------------------------------------------------- *)

let KP_MSTEP_CONG = KP_CONG_RULE kp_mstep;;

let KP_MSTEP_CONG_V = KP_CONG_RULE_EXCEPT ["v"] kp_mstep;;

let KP_MSTEPS_CONG = prove
 (`!c xs ns xs' ns' X_ h z e kp NEp Uo X_' h' z' e' kp' NEp' Uo'
     X2_ h2 z2 e2 kk NE_ U_ X2_' h2' z2' e2' kk' NE_' U_'.
     (!i. i < c ==> (xs i == xs' i) (mod &p_384) /\
                    (ns i == ns' i) (mod &p_384)) /\
     (X_ == X_') (mod &p_384) /\ (h == h') (mod &p_384) /\
     (z == z') (mod &p_384) /\ (e == e') (mod &p_384) /\
     (kp == kp') (mod &p_384) /\ (NEp == NEp') (mod &p_384) /\
     (Uo == Uo') (mod &p_384) /\
     kp_msteps xs ns c (X_,h,z,e,kp,NEp,Uo) = (X2_,h2,z2,e2,kk,NE_,U_) /\
     kp_msteps xs' ns' c (X_',h',z',e',kp',NEp',Uo') =
       (X2_',h2',z2',e2',kk',NE_',U_')
     ==> (X2_ == X2_') (mod &p_384) /\ (z2 == z2') (mod &p_384) /\
         (e2 == e2') (mod &p_384) /\ (kk == kk') (mod &p_384) /\
         (NE_ == NE_') (mod &p_384) /\
         ((xs c == xs' c) (mod &p_384)
          ==> (h2 == h2') (mod &p_384) /\ (U_ == U_') (mod &p_384))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[kp_msteps; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_msteps] THEN STRIP_TAC THEN
  MP_TAC(ISPEC
         `kp_msteps xs' ns' c (X_', h', z', e', kp', NEp', Uo')`
           KP_TUPLE7) THEN
  MP_TAC(ISPEC `kp_msteps xs ns c (X_,h,z,e,kp,NEp,Uo)` KP_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`;
                       `NEc:int`; `Uc:int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`Xc':int`; `hc':int`; `zc':int`; `ec':int`; `kc':int`;
                       `NEc':int`; `Uc':int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `c < SUC c`)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`xs:num->int`; `ns:num->int`; `xs':num->int`; `ns':num->int`;
    `X_:int`; `h:int`; `z:int`; `e:int`; `kp:int`; `NEp:int`; `Uo:int`;
    `X_':int`; `h':int`; `z':int`; `e':int`; `kp':int`; `NEp':int`; `Uo':int`;
    `Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`; `NEc:int`; `Uc:int`;
    `Xc':int`; `hc':int`; `zc':int`; `ec':int`; `kc':int`; `NEc':int`;
    `Uc':int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ARITH_RULE `i < c ==> i < SUC c`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((if c = 0 then &0 else (ns:num->int) (c - 1)) ==
     (if c = 0 then &0 else (ns':num->int) (c - 1))) (mod &p_384)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[INT_CONG_REFL] THEN
    ASM_MESON_TAC[ARITH_RULE `~(c = 0) ==> c - 1 < SUC c`];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[kp_mcstep]) THEN
  MP_TAC(SPECL
   [`Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`; `NEc:int`; `Uc:int`;
    `(xs:num->int) c`; `(ns:num->int) c`;
    `if c = 0 then &0 else (ns:num->int) (c - 1)`; `(xs:num->int) (c + 1)`;
    `Xc':int`; `hc':int`; `zc':int`; `ec':int`; `kc':int`; `NEc':int`;
    `Uc':int`; `(xs':num->int) c`; `(ns':num->int) c`;
    `if c = 0 then &0 else (ns':num->int) (c - 1)`; `(xs':num->int) (c + 1)`;
    `X2_:int`; `h2:int`; `z2:int`; `e2:int`; `kk:int`; `NE_:int`; `U_:int`;
    `X2_':int`; `h2':int`; `z2':int`; `e2':int`; `kk':int`; `NE_':int`;
    `U_':int`] KP_MSTEP_CONG_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD1] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`; `NEc:int`; `Uc:int`;
    `(xs:num->int) c`; `(ns:num->int) c`;
    `if c = 0 then &0 else (ns:num->int) (c - 1)`; `(xs:num->int) (c + 1)`;
    `Xc':int`; `hc':int`; `zc':int`; `ec':int`; `kc':int`; `NEc':int`;
    `Uc':int`; `(xs':num->int) c`; `(ns':num->int) c`;
    `if c = 0 then &0 else (ns':num->int) (c - 1)`; `(xs':num->int) (c + 1)`;
    `X2_:int`; `h2:int`; `z2:int`; `e2:int`; `kk:int`; `NE_:int`; `U_:int`;
    `X2_':int`; `h2':int`; `z2':int`; `e2':int`; `kk':int`; `NE_':int`;
    `U_':int`] KP_MSTEP_CONG) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KP_LETS_RULE def: for a let-chain definition def of f (formals x1..xn,    *)
(* lets v1 = e1, ..., vk = ek, a tuple of lets as result), the theorem       *)
(*   !x1..xn v1_c..vk_c o1..om.                                              *)
(*      (v1_c == e1) /\ ... /\ (vk_c == ek) /\ f x1 .. xn = (o1,...,om)      *)
(*      ==> (r1_c == o1) /\ ... /\ (rm_c == om)                              *)
(* (mod &p_384), where in the ei each vj is replaced by vj_c and ri is the   *)
(* let of the i-th result component: one congruence per let of the code      *)
(* values vj_c gives the relation to f. Names: vj_c is vj without a          *)
(* trailing underscore, then _c (W2_ -> W2_c).                               *)
(* ------------------------------------------------------------------------- *)

let KP_LETS_RULE def =
  let lhs_pat = lhs(snd(strip_forall(concl def))) in
  let f,formals = strip_comb lhs_pat in
  let eqs,th_a = KP_LET_WALK def "a_" lhs_pat in
  let cname v =
    let s = fst(dest_var v) in
    let s = String.sub s 2 (String.length s - 2) in
    let n = String.length s in
    let s = if n > 1 && s.[n - 1] = '_' then String.sub s 0 (n - 1) else s in
    let nm = s ^ "_c" in
    if can get_const_type nm then failwith ("KP_LETS_RULE: constant " ^ nm)
    else mk_var(nm,type_of v) in
  let avs = map lhs eqs in
  let cvs = map cname avs in
  let sub = zip cvs avs in
  let hyps = map2 (fun cv eq ->
                   kp_mk_cong cv (vsubst sub (rand eq))) cvs eqs in
  let env0 = map (fun a -> a,SPEC a KP_CONG_REFL) formals in
  let rec walk env ces =
    match ces with
      [] -> env
    | ((cv,eq),h)::rest ->
        let av,ea = dest_eq eq in
        let ec = snd(kp_dest_cong h) in
        let cth = kp_cong_term env ec in
        if rand(rator(concl cth)) <> ea then failwith "KP_LETS_RULE: walk" else
        let th0 = MATCH_MP INT_CONG_TRANS (CONJ (ASSUME h) cth) in
        let th = MATCH_MP KP_CONG_SUBST
                   (CONJ (REFL cv) (CONJ (ASSUME eq) th0)) in
        walk ((cv,th)::env) rest in
  let env = walk env0 (zip (zip cvs eqs) hyps) in
  let outs_a = kp_strip_tuple(rand(concl th_a)) in
  let fnames = map (fst o dest_var) (formals @ cvs) in
  let oname v =
    let s = fst(dest_var v) in
    let s' = if String.length s > 2 && String.sub s 0 2 = "a_"
             then String.sub s 2 (String.length s - 2) else s ^ "_o" in
    if mem s' fnames then s' ^ "_o" else s' in
  let rs = map (fun v -> mk_var(oname v,type_of v)) outs_a in
  let hyp_fa = mk_eq(lhs_pat,kp_mk_tuple rs) in
  let eqra = CONJUNCTS(REWRITE_RULE[PAIR_EQ]
                       (TRANS (SYM th_a) (ASSUME hyp_fa))) in
  let sub' = map (fun (c,a) -> a,c) sub in
  let ths = map2 (fun ea oa ->
      let cv = try assoc oa sub' with Failure _ -> oa in
      MATCH_MP KP_CONG_SUBST
        (CONJ (REFL cv) (CONJ (SYM ea) (assoc cv env))))
    eqra outs_a in
  let th = end_itlist CONJ ths in
  let elim eq th =
    let v, e = dest_eq eq in PROVE_HYP (REFL e) (INST [e, v] th) in
  let th1 = itlist elim eqs th in
  let ante = list_mk_conj(hyps @ [hyp_fa]) in
  let th2 = itlist PROVE_HYP (CONJUNCTS(ASSUME ante)) th1 in
  let th3 = GENL (formals @ cvs @ rs) (DISCH ante th2) in
  if hyp th3 = [] then th3 else failwith "KP_LETS_RULE: hypotheses left";;

let KP_MSTEP_LETS = KP_LETS_RULE kp_mstep;;

(* ------------------------------------------------------------------------- *)
(* KP_REL_RULE tm def_a def_b partner: proves tm of the shape                *)
(*   !vs. H1 /\ ... /\ Hk /\ fa args = (outs) /\ fb args' = (outs')          *)
(*        ==> (l1 == r1) (mod &p_384) /\ ...                                 *)
(* for let-chain definitions def_a of fa and def_b of fb, the Hi             *)
(* congruences (x == t) on fa's arguments x (others: reflexivity) or         *)
(* (t == y) with y named by a Kp_hyp partner. Walking fa's lets in order,    *)
(* each a-value is congruent to its partner: by default the b-value of the   *)
(* same name (Kp_var renames, Kp_hyp y the hypothesis (t == y), Kp_aux       *)
(* none); the partner's definition, with the b-values that are no partner    *)
(* expanded, must agree with the congruence image of the a-definition up     *)
(* to INT_RING. The li (over outs) and ri (over outs' and fb's b-values      *)
(* that are outputs, expanded) likewise.                                     *)
(* ------------------------------------------------------------------------- *)

type kp_partner = Kp_var of string | Kp_hyp of string | Kp_aux;;

let kp_prove_eq ths l r =
  if l = r then REFL l else
  let th1 = PURE_REWRITE_CONV ths l and th2 = PURE_REWRITE_CONV ths r in
  let l1 = rand(concl th1) and r1 = rand(concl th2) in
  let th3 = if l1 = r1 then REFL l1 else INT_RING(mk_eq(l1,r1)) in
  TRANS th1 (TRANS th3 (SYM th2));;

let KP_REL_RULE tm def_a def_b partner =
  let vs,body = strip_forall tm in
  let ante,cncl = dest_imp body in
  let hs = conjuncts ante in
  let nh = length hs in
  let hyp_fa = el (nh - 2) hs and hyp_fb = el (nh - 1) hs in
  let in_hyps = map ASSUME (butlast(butlast hs)) in
  let eqs_a,th_a = KP_LET_WALK def_a "a_" (lhs hyp_fa) in
  let eqs_b,th_b = KP_LET_WALK def_b "b_" (lhs hyp_fb) in
  let args_a = filter is_var (snd(strip_comb(lhs hyp_fa))) in
  let env0 = map (fun a ->
      a,(try find (fun h -> fst(kp_dest_cong(concl h)) = a) in_hyps
         with Failure _ -> SPEC a KP_CONG_REFL)) args_a in
  let bdef v = find (fun e -> lhs e = v) eqs_b in
  let pof va =
    let s = fst(dest_var va) in
    match partner (String.sub s 2 (String.length s - 2)) with
      Kp_var b -> Kp_var ("b_" ^ b)
    | p -> p in
  let pvars = mapfilter (fun e ->
      match pof(lhs e) with
        Kp_var b -> mk_var(b,type_of(lhs e))
      | _ -> failwith "") eqs_a in
  let aux_ths = map ASSUME
    (filter (fun e -> not(mem (lhs e) pvars)) eqs_b) in
  let rec walk env eqs =
    match eqs with
      [] -> env
    | e1::rest ->
        let va,xa = dest_eq e1 in
        let cth = kp_cong_term env xa in
        let xa' = rand(rator(concl cth)) in
        let th =
          match pof va with
            Kp_var b ->
              let eb = bdef (mk_var(b,type_of va)) in
              let eq = kp_prove_eq aux_ths xa' (rand eb) in
              MATCH_MP KP_CONG_SUBST
                (CONJ (ASSUME e1) (CONJ (TRANS (ASSUME eb) (SYM eq)) cth))
          | Kp_hyp y ->
              let hth = find (fun h ->
                  try fst(dest_var(snd(kp_dest_cong(concl h)))) = y
                  with Failure _ -> false) in_hyps in
              let t = fst(kp_dest_cong(concl hth)) in
              let eq = kp_prove_eq aux_ths xa' t in
              let th0 = MATCH_MP KP_CONG_SUBST
                          (CONJ (ASSUME e1) (CONJ (SYM eq) cth)) in
              MATCH_MP INT_CONG_TRANS (CONJ th0 hth)
          | Kp_aux ->
              MATCH_MP KP_CONG_SUBST
                (CONJ (ASSUME e1) (CONJ (REFL xa') cth)) in
        walk ((va,th)::env) rest in
  let env = walk env0 eqs_a in
  let eqra = CONJUNCTS(REWRITE_RULE[PAIR_EQ]
                       (TRANS (SYM th_a) (ASSUME hyp_fa)))
  and eqsb = CONJUNCTS(REWRITE_RULE[PAIR_EQ]
                       (TRANS (SYM th_b) (ASSUME hyp_fb))) in
  let ra = map SYM eqra and sb = map SYM eqsb in
  let outb_ths = mapfilter (fun th -> ASSUME(bdef(rand(concl th)))) sb in
  let prove_concl c =
    let l,r = kp_dest_cong c in
    let thl = PURE_REWRITE_CONV ra l and thr = PURE_REWRITE_CONV sb r in
    let la = rand(concl thl) and rb = rand(concl thr) in
    let cth = kp_cong_term env la in
    let la' = rand(rator(concl cth)) in
    let eq = kp_prove_eq (aux_ths @ outb_ths) la' rb in
    MATCH_MP KP_CONG_SUBST (CONJ thl (CONJ (TRANS thr (SYM eq)) cth)) in
  let th = end_itlist CONJ (map prove_concl (conjuncts cncl)) in
  let elim eq th =
    let v, e = dest_eq eq in PROVE_HYP (REFL e) (INST [e, v] th) in
  let th1 = itlist elim (eqs_a @ eqs_b) th in
  let th2 = itlist PROVE_HYP (CONJUNCTS(ASSUME ante)) th1 in
  let th3 = GENL vs (DISCH ante th2) in
  if hyp th3 = [] && aconv (concl th3) tm then th3
  else failwith "KP_REL_RULE: result mismatch";;

(* ------------------------------------------------------------------------- *)
(* One code step against kp_step. The code keeps U (= h + X, the v z' of     *)
(* the previous step) and k, NE (with the model's W2 = 2 k NE); it uses      *)
(* U + 2 X for the model's h + 3 X.                                          *)
(* ------------------------------------------------------------------------- *)

let KP_MSTEP_STEP = KP_REL_RULE
 `!X_ h z e kp NEp Uo x n m v X_' h' z' e' W2_' m'
   X2_ h2 z2 e2 kk NE_ U_ X2_' h2' z2' e2' W22_'.
     (X_ == X_') (mod &p_384) /\ (h == h') (mod &p_384) /\
     (z == z') (mod &p_384) /\ (e == e') (mod &p_384) /\
     (&2 * kp * NEp == W2_') (mod &p_384) /\
     (Uo == h' + X_') (mod &p_384) /\ (m == m') (mod &p_384) /\
     kp_mstep X_ h z e kp NEp Uo x n m v = (X2_,h2,z2,e2,kk,NE_,U_) /\
     kp_step X_' h' z' e' W2_' m' x n v = (X2_',h2',z2',e2',W22_')
     ==> (X2_ == X2_') (mod &p_384) /\ (h2 == h2') (mod &p_384) /\
         (z2 == z2') (mod &p_384) /\ (e2 == e2') (mod &p_384) /\
         (&2 * kk * NE_ == W22_') (mod &p_384) /\
         (U_ == h2' + X2_') (mod &p_384)`
 kp_mstep kp_step
 (function "w" -> Kp_aux | "W2_" -> Kp_hyp "W2_'" | "kk" -> Kp_var "k"
         | s -> Kp_var s);;

(* ------------------------------------------------------------------------- *)
(* c code steps against c kp_steps (same columns).                           *)
(* ------------------------------------------------------------------------- *)

let KP_MSTEPS_STEPS = prove
 (`!c xs ns X_ h z e kp NEp Uo X_' h' z' e' W2_' m'
     X2_ h2 z2 e2 kk NE_ U_ X2_' h2' z2' e2' W22_' m2'.
     (X_ == X_') (mod &p_384) /\ (h == h') (mod &p_384) /\
     (z == z') (mod &p_384) /\ (e == e') (mod &p_384) /\
     (&2 * kp * NEp == W2_') (mod &p_384) /\
     (Uo == h' + X_') (mod &p_384) /\ (&0 == m') (mod &p_384) /\
     kp_msteps xs ns c (X_,h,z,e,kp,NEp,Uo) = (X2_,h2,z2,e2,kk,NE_,U_) /\
     kp_steps xs ns c (X_',h',z',e',W2_',m') = (X2_',h2',z2',e2',W22_',m2')
     ==> (X2_ == X2_') (mod &p_384) /\ (h2 == h2') (mod &p_384) /\
         (z2 == z2') (mod &p_384) /\ (e2 == e2') (mod &p_384) /\
         (&2 * kk * NE_ == W22_') (mod &p_384) /\
         (U_ == h2' + X2_') (mod &p_384) /\
         ((if c = 0 then &0 else ns (c - 1)) == m2') (mod &p_384)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[kp_msteps; kp_steps; PAIR_EQ] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[kp_msteps; kp_steps] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `kp_steps xs ns c (X_',h',z',e',W2_',m')` KP_TUPLE6) THEN
  MP_TAC(ISPEC `kp_msteps xs ns c (X_,h,z,e,kp,NEp,Uo)` KP_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`;
                       `NEc:int`; `Uc:int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`Xc':int`; `hc':int`; `zc':int`; `ec':int`; `Wc':int`;
                       `mc':int`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`xs:num->int`; `ns:num->int`;
    `X_:int`; `h:int`; `z:int`; `e:int`; `kp:int`; `NEp:int`; `Uo:int`;
    `X_':int`; `h':int`; `z':int`; `e':int`; `W2_':int`; `m':int`;
    `Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`; `NEc:int`; `Uc:int`;
    `Xc':int`; `hc':int`; `zc':int`; `ec':int`; `Wc':int`; `mc':int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[kp_mcstep]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "kp_cstep"
        with Failure _ -> false)
    then MP_TAC th else failwith "")) THEN
  MP_TAC(ISPEC `kp_step Xc' hc' zc' ec' Wc' mc' ((xs:num->int) c)
                        ((ns:num->int) c) ((xs:num->int) (c + 1))`
    KP_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q0:int`; `q1:int`; `q2:int`; `q3:int`; `q4:int`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP KP_CSTEP th] THEN
             ASSUME_TAC th) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(SPECL
   [`Xc:int`; `hc:int`; `zc:int`; `ec:int`; `kc:int`; `NEc:int`; `Uc:int`;
    `(xs:num->int) c`; `(ns:num->int) c`;
    `if c = 0 then &0 else (ns:num->int) (c - 1)`; `(xs:num->int) (c + 1)`;
    `Xc':int`; `hc':int`; `zc':int`; `ec':int`; `Wc':int`; `mc':int`;
    `X2_:int`; `h2:int`; `z2:int`; `e2:int`; `kk:int`; `NE_:int`; `U_:int`;
    `q0:int`; `q1:int`; `q2:int`; `q3:int`; `q4:int`] KP_MSTEP_STEP) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[NOT_SUC; SUC_SUB1; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The code's stored start state (X = sx, h = x_0 - sx, z = e = 1, k = sn,   *)
(* NE = (p_384 + 1) / 2, U = x_0) against kp_steps' (sx, x_0 - sx, 1, 1, sn, *)
(* 0): after any number of columns X, z, e (and h) agree and 2 k NE is the   *)
(* W2 component.                                                             *)
(* ------------------------------------------------------------------------- *)

let KP_HALF = prove
 (`&2 * &((p_384 + 1) DIV 2):int = &p_384 + &1`,
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let KP_NE_START = prove
 (`!k s ne:int. (k == s) (mod &p_384) /\
                (ne == &((p_384 + 1) DIV 2)) (mod &p_384)
                ==> (&2 * k * ne == s) (mod &p_384)`,
  REPEAT GEN_TAC THEN MP_TAC KP_HALF THEN
  SPEC_TAC(`&((p_384 + 1) DIV 2):int`,`q:int`) THEN
  SPEC_TAC(`&p_384:int`,`p:int`) THEN CONV_TAC INTEGER_RULE);;

let KP_CONG_2MUL = prove
 (`!k ne k' ne' w:int.
     (k == k') (mod &p_384) /\ (ne == ne') (mod &p_384) /\
     (&2 * k' * ne' == w) (mod &p_384)
     ==> (&2 * k * ne == w) (mod &p_384)`,
  CONV_TAC INTEGER_RULE);;

let KP_MSTEPS_START = prove
 (`!xs ns c sx sn Xst hst zst est kst NEst Ust
     X2_ h2 z2 e2 kk NE_ U_ X2_' h2' z2' e2' W22_' m2'.
     (Xst == sx) (mod &p_384) /\ (hst == xs 0 - sx) (mod &p_384) /\
     (zst == &1) (mod &p_384) /\ (est == &1) (mod &p_384) /\
     (kst == sn) (mod &p_384) /\
     (NEst == &((p_384 + 1) DIV 2)) (mod &p_384) /\
     (Ust == xs 0) (mod &p_384) /\
     kp_msteps xs ns c (Xst,hst,zst,est,kst,NEst,Ust) =
       (X2_,h2,z2,e2,kk,NE_,U_) /\
     kp_steps xs ns c (sx,xs 0 - sx,&1,&1,sn,&0) =
       (X2_',h2',z2',e2',W22_',m2')
     ==> (X2_ == X2_') (mod &p_384) /\ (z2 == z2') (mod &p_384) /\
         (e2 == e2') (mod &p_384) /\ (&2 * kk * NE_ == W22_') (mod &p_384) /\
         (h2 == h2') (mod &p_384) /\ (U_ == h2' + X2_') (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2 * kst * NEst == sn) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_NE_START THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(Ust == ((xs:num->int) 0 - sx) + sx) (mod &p_384)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_ARITH `(a - b) + b:int = a`]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`c:num`; `xs:num->int`; `ns:num->int`;
    `Xst:int`; `hst:int`; `zst:int`; `est:int`; `kst:int`; `NEst:int`;
    `Ust:int`; `sx:int`; `(xs:num->int) 0 - sx`; `&1:int`; `&1:int`;
    `sn:int`; `&0:int`;
    `X2_:int`; `h2:int`; `z2:int`; `e2:int`; `kk:int`; `NE_:int`; `U_:int`;
    `X2_':int`; `h2':int`; `z2':int`; `e2':int`; `W22_':int`; `m2':int`]
    KP_MSTEPS_STEPS) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KP_MODEL_CHAIN_M: KP_MODEL_CHAIN with the step loop as the code runs it:  *)
(* the stored start state (Xst,...,Ust) and the loop's result congruent to   *)
(* kp_msteps xs ns 77 of it (k and NE separately: the end computes           *)
(* W2 = 2 k NE). The statement is generated from the code generator's        *)
(* data.                                                                     *)
(* ------------------------------------------------------------------------- *)

let kp_msteps_fa = `kp_msteps xs ns 77 (Xst,hst,zst,est,kst,NEst,Ust)`;;

let KP_MODEL_CHAIN_M = prove
 (`!P k x y z sg_c t_c eta_c h_c z2_c z6_c nn_c sg1_c eta1_c t1_c h1_c xS_c
   nS_c MS_c sg2_c eta2_c t2_c h2_c x1_c n1_c M1_c sg3_c eta3_c t3_c h3_c x2_c
     n2_c M2_c sg4_c eta4_c t4_c h4_c x3_c n3_c M3_c sg5_c eta5_c t5_c h5_c
       x4_c n4_c M4_c x0_c n0_c tx0_c tx1_c tx2_c tx3_c tx4_c tx5_c tx6_c tx7_c
         tx8_c tx9_c tx10_c tx11_c tx12_c tx13_c tx14_c tx15_c tn0_c tn1_c
           tn2_c tn3_c tn4_c tn5_c tn6_c tn7_c tn8_c tn9_c tn10_c tn11_c tn12_c
             tn13_c tn14_c tn15_c sx_c sn_c F3_c xs ns Xst hst zst est kst NEst
               Ust xf_c zf_c ef_c kf_c NEf_c nf_c Ff_c Zf_c Xo_c Yo_c Zo_c X'
                 Y' Z'.
    P IN group_carrier p384_group /\ represents_plain_p384 P (x,y,z) /\
    (!a0 a1 a2 a3 a4 a5 a6. kp_entry (&x) (&y) (&z) = (a0,a1,a2,a3,a4,a5,a6)
      ==> (sg_c == a0) (mod &p_384) /\
        (t_c == a1) (mod &p_384) /\
        (eta_c == a2) (mod &p_384) /\
        (h_c == a3) (mod &p_384) /\
        (z2_c == a4) (mod &p_384) /\
        (z6_c == a5) (mod &p_384) /\
        (nn_c == a6) (mod &p_384)) /\
    (!a0 a1 a2 a3. ITER 1 kp_double_tuple (sg_c,eta_c,t_c,h_c) = (a0,a1,a2,a3)
      ==> (sg1_c == a0) (mod &p_384) /\
        (eta1_c == a1) (mod &p_384) /\
        (t1_c == a2) (mod &p_384) /\
        (h1_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg1_c t1_c eta1_c h1_c z2_c z6_c = (a0,a1,a2)
      ==> (xS_c == a0) (mod &p_384) /\
        (nS_c == a1) (mod &p_384) /\
        (MS_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 76 kp_double_tuple (sg1_c, eta1_c, t1_c, h1_c) = (a0, a1, a2, a3)
      ==> (sg2_c == a0) (mod &p_384) /\
        (eta2_c == a1) (mod &p_384) /\
        (t2_c == a2) (mod &p_384) /\
        (h2_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg2_c t2_c eta2_c h2_c z2_c z6_c = (a0,a1,a2)
      ==> (x1_c == a0) (mod &p_384) /\
        (n1_c == a1) (mod &p_384) /\
        (M1_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg2_c, eta2_c, t2_c, h2_c) = (a0, a1, a2, a3)
      ==> (sg3_c == a0) (mod &p_384) /\
        (eta3_c == a1) (mod &p_384) /\
        (t3_c == a2) (mod &p_384) /\
        (h3_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg3_c t3_c eta3_c h3_c z2_c z6_c = (a0,a1,a2)
      ==> (x2_c == a0) (mod &p_384) /\
        (n2_c == a1) (mod &p_384) /\
        (M2_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg3_c, eta3_c, t3_c, h3_c) = (a0, a1, a2, a3)
      ==> (sg4_c == a0) (mod &p_384) /\
        (eta4_c == a1) (mod &p_384) /\
        (t4_c == a2) (mod &p_384) /\
        (h4_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg4_c t4_c eta4_c h4_c z2_c z6_c = (a0,a1,a2)
      ==> (x3_c == a0) (mod &p_384) /\
        (n3_c == a1) (mod &p_384) /\
        (M3_c == a2) (mod &p_384)) /\
    (!a0 a1 a2 a3.
     ITER 77 kp_double_tuple (sg4_c, eta4_c, t4_c, h4_c) = (a0, a1, a2, a3)
      ==> (sg5_c == a0) (mod &p_384) /\
        (eta5_c == a1) (mod &p_384) /\
        (t5_c == a2) (mod &p_384) /\
        (h5_c == a3) (mod &p_384)) /\
    (!a0 a1 a2. kp_exit sg5_c t5_c eta5_c h5_c z2_c z6_c = (a0,a1,a2)
      ==> (x4_c == a0) (mod &p_384) /\
        (n4_c == a1) (mod &p_384) /\
        (M4_c == a2) (mod &p_384)) /\
    (x0_c == &x) (mod &p_384) /\ (n0_c == nn_c) (mod &p_384) /\
    (!a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
     a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34.
       kp_table xS_c nS_c MS_c x1_c n1_c M1_c x2_c n2_c M2_c x3_c n3_c M3_c
         x4_c n4_c M4_c x0_c n0_c =
           (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
            a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27,
              a28, a29, a30, a31, a32, a33, a34)
      ==> (tx0_c == a0) (mod &p_384) /\
        (tx1_c == a1) (mod &p_384) /\
        (tx2_c == a2) (mod &p_384) /\
        (tx3_c == a3) (mod &p_384) /\
        (tx4_c == a4) (mod &p_384) /\
        (tx5_c == a5) (mod &p_384) /\
        (tx6_c == a6) (mod &p_384) /\
        (tx7_c == a7) (mod &p_384) /\
        (tx8_c == a8) (mod &p_384) /\
        (tx9_c == a9) (mod &p_384) /\
        (tx10_c == a10) (mod &p_384) /\
        (tx11_c == a11) (mod &p_384) /\
        (tx12_c == a12) (mod &p_384) /\
        (tx13_c == a13) (mod &p_384) /\
        (tx14_c == a14) (mod &p_384) /\
        (tx15_c == a15) (mod &p_384) /\
        (tn0_c == a16) (mod &p_384) /\
        (tn1_c == a17) (mod &p_384) /\
        (tn2_c == a18) (mod &p_384) /\
        (tn3_c == a19) (mod &p_384) /\
        (tn4_c == a20) (mod &p_384) /\
        (tn5_c == a21) (mod &p_384) /\
        (tn6_c == a22) (mod &p_384) /\
        (tn7_c == a23) (mod &p_384) /\
        (tn8_c == a24) (mod &p_384) /\
        (tn9_c == a25) (mod &p_384) /\
        (tn10_c == a26) (mod &p_384) /\
        (tn11_c == a27) (mod &p_384) /\
        (tn12_c == a28) (mod &p_384) /\
        (tn13_c == a29) (mod &p_384) /\
        (tn14_c == a30) (mod &p_384) /\
        (tn15_c == a31) (mod &p_384) /\
        (sx_c == a32) (mod &p_384) /\
        (sn_c == a33) (mod &p_384) /\
        (F3_c == a34) (mod &p_384)) /\
    (!c. c <= 76
      ==> (xs c == kp_colxs (kp_u k) [tx0_c; tx1_c; tx2_c; tx3_c; tx4_c; tx5_c;
                                      tx6_c; tx7_c; tx8_c; tx9_c; tx10_c;
                                        tx11_c; tx12_c; tx13_c; tx14_c;
                                          tx15_c] c) (mod &p_384) /\
          (ns c == kp_colns (kp_u k) [tn0_c; tn1_c; tn2_c; tn3_c; tn4_c; tn5_c;
                                      tn6_c; tn7_c; tn8_c; tn9_c; tn10_c;
                                        tn11_c; tn12_c; tn13_c; tn14_c;
                                          tn15_c] c) (mod &p_384)) /\
    (Xst == sx_c) (mod &p_384) /\
    (hst == xs 0 - Xst) (mod &p_384) /\
    (zst == &1) (mod &p_384) /\
    (est == &1) (mod &p_384) /\
    (kst == sn_c) (mod &p_384) /\
    (NEst == &((p_384 + 1) DIV 2)) (mod &p_384) /\
    (Ust == xs 0) (mod &p_384) /\
    (!a0 a1 a2 a3 a4 a5 a6.
     kp_msteps xs ns 77 (Xst, hst, zst, est, kst, NEst, Ust) =
       (a0, a1, a2, a3, a4, a5, a6)
      ==> (xf_c == a0) (mod &p_384) /\
        (zf_c == a2) (mod &p_384) /\
        (ef_c == a3) (mod &p_384) /\
        (kf_c == a4) (mod &p_384) /\
        (NEf_c == a5) (mod &p_384)) /\
    (nf_c == ns 76) (mod &p_384) /\ (Ff_c == F3_c) (mod &p_384)
      /\ (Zf_c == &z) (mod &p_384) /\
    (!a0 a1 a2. kp_w2end kf_c NEf_c xf_c zf_c ef_c nf_c Ff_c Zf_c = (a0,a1,a2)
      ==> (Xo_c == a0) (mod &p_384) /\
        (Yo_c == a1) (mod &p_384) /\
        (Zo_c == a2) (mod &p_384)) /\
    X' < p_384 /\ Y' < p_384 /\ Z' < p_384 /\
    (&X' == Xo_c) (mod &p_384) /\
    (&Y' == Yo_c) (mod &p_384) /\
    (&Z' == Zo_c) (mod &p_384)
    ==> represents_plain_p384 (group_pow p384_group P k) (X',Y',Z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(hst == (xs:num->int) 0 - sx_c) (mod &p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC KP_CONG_SUB3 THEN
    MAP_EVERY EXISTS_TAC [`(xs:num->int) 0`; `Xst:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST [`sx_c:int`,`xst:int`; `(xs:num->int) 0 - sx_c`,`hst:int`;
                     `&1:int`,`zst:int`; `&1:int`,`est:int`;
                     `sn_c:int`,`wst:int`; `&0:int`,`mst:int`]
                    (SPEC_ALL KP_MODEL_CHAIN)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_ACCEPT_TAC INT_CONG_REFL) THEN
  MAP_EVERY X_GEN_TAC (kp_vl "a0 a1 a2 a3 a4 a5") THEN DISCH_TAC THEN
  MP_TAC(ISPEC kp_msteps_fa KP_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC (kp_vl "b0 b1 b2 b3 b4 b5 b6") THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL (kp_vl "b0 b1 b2 b3 b4 b5 b6") o
    check (kp_is_hyp_for kp_msteps_fa o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL ([`xs:num->int`; `ns:num->int`; `77`; `sx_c:int`; `sn_c:int`] @
                kp_vl "Xst hst zst est kst NEst Ust b0 b1 b2 b3 b4 b5 b6" @
                kp_vl "a0 a1 a2 a3 a4 a5") KP_MSTEPS_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `b0:int`;
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `b2:int`;
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `b3:int`;
    MATCH_MP_TAC KP_CONG_2MUL THEN
    MAP_EVERY EXISTS_TAC [`b4:int`; `b5:int`]] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pair layout of the doubling state.                                    *)
(* ------------------------------------------------------------------------- *)

let KP_PAIR_BOUND = prove
 (`!m. kp_pair_fst m < 2 EXP 512 /\ kp_pair_snd m < 2 EXP 512`,
  GEN_TAC THEN REWRITE_TAC[kp_pair_fst; kp_pair_snd] THEN
  CONJ_TAC THEN MATCH_MP_TAC BIGNUM_FROM_WORDLIST_BOUND_GEN THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let KP_PAIR_DIGITS = prove
 (`!m i. i < 8
         ==> bigdigit (kp_pair_fst m) i = bigdigit m (2 * i) /\
             bigdigit (kp_pair_snd m) i = bigdigit m (2 * i + 1)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[kp_pair_fst; kp_pair_snd; MAP] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[VAL_WORD_BIGDIGIT]);;

(* Limbwise forms of r48_value / r48_bounded on the two halves.              *)

let R48_VALUE_PAIR = prove
 (`!m. r48_value(kp_pair_fst m) =
       isum (0..7) (\i. ival(word(bigdigit m (2 * i)):int64) *
                        &2 pow (48 * i)) /\
       r48_value(kp_pair_snd m) =
       isum (0..7) (\i. ival(word(bigdigit m (2 * i + 1)):int64) *
                        &2 pow (48 * i))`,
  GEN_TAC THEN REWRITE_TAC[r48_value] THEN CONJ_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  SIMP_TAC[KP_PAIR_DIGITS; ARITH_RULE `i <= 7 ==> i < 8`]);;

let R48_BOUNDED_PAIR = prove
 (`!m lo hi.
     (r48_bounded (lo,hi) (kp_pair_fst m) <=>
      !i. i < 8 ==> lo <= ival(word(bigdigit m (2 * i)):int64) /\
                    ival(word(bigdigit m (2 * i)):int64) <= hi) /\
     (r48_bounded (lo,hi) (kp_pair_snd m) <=>
      !i. i < 8 ==> lo <= ival(word(bigdigit m (2 * i + 1)):int64) /\
                    ival(word(bigdigit m (2 * i + 1)):int64) <= hi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_bounded] THEN
  CONJ_TAC THEN EQ_TAC THEN SIMP_TAC[KP_PAIR_DIGITS]);;

(* Two numbers below 2^(64 k) with the same k digits are equal.              *)

let KP_BIGDIGIT_EQ = prove
 (`!x y k. x < 2 EXP (64 * k) /\ y < 2 EXP (64 * k) /\
           (!i. i < k ==> bigdigit x i = bigdigit y i) ==> x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP BIGDIGITSUM_WORKS)
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP BIGDIGITSUM_WORKS) ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

(* From limbwise equalities (what to_pairs gives) to equality of the         *)
(* numbers (a, b plain 8-limb cells, hence < 2^512).                         *)

let KP_PAIR_EQ = prove
 (`!m a b.
     a < 2 EXP 512 /\ b < 2 EXP 512 /\
     (!i. i < 8 ==> bigdigit m (2 * i) = bigdigit a i /\
                    bigdigit m (2 * i + 1) = bigdigit b i)
     ==> kp_pair_fst m = a /\ kp_pair_snd m = b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KP_BIGDIGIT_EQ THEN EXISTS_TAC `8` THEN
  ASM_SIMP_TAC[KP_PAIR_BOUND; KP_PAIR_DIGITS; ARITH_RULE `64 * 8 = 512`]);;

(* The converse direction.                                                   *)

let KP_PAIR_DIGITS_EQ = prove
 (`!m a b. kp_pair_fst m = a /\ kp_pair_snd m = b
           ==> !i. i < 8 ==> bigdigit a i = bigdigit m (2 * i) /\
                             bigdigit b i = bigdigit m (2 * i + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  SIMP_TAC[KP_PAIR_DIGITS]);;

prioritize_int();;
prioritize_real();;
prioritize_num();;
