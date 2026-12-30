(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The shared part of the proofs of the ARM signed-comb fixed-base scalar    *)
(* multiplications edwards448_scalarmulbase and curve448_x448base, loaded    *)
(* by                                                                        *)
(*                                                                           *)
(*   arm/proofs/edwards448_scalarmulbase.ml                                  *)
(*   arm/proofs/curve448_x448base.ml                                         *)
(*                                                                           *)
(* The comb selects the entry of each mixed addition from a window of the    *)
(* table, by a scan with scalar ldp / csel, and the field arithmetic of the  *)
(* point operations is in radix 2^28 with NEON pairs. On top of the shared   *)
(* part arm/proofs/utils/edwards448_scalarmulbase_common.ml (the comb        *)
(* mathematics, the point lemmas, the main-code pieces in common with the    *)
(* _alt functions and their tactics) and the radix-2^28 support of           *)
(* arm/proofs/utils/p448_radix28.ml, this file has the scan stepper, the     *)
(* radix-2^28 representations of the accumulator and the selected entry, the *)
(* hints and tactics of the local subroutines madd_scan and dbl, the         *)
(* statements of the pieces proved separately, the table lemma, the          *)
(* main-code driver and the safety machinery.                                *)
(* ========================================================================= *)

needs "arm/proofs/utils/edwards448_scalarmulbase_common.ml";;
needs "arm/proofs/utils/p448_radix28.ml";;

(* ------------------------------------------------------------------------- *)
(* Pairs kept through a product: "NKEEP" (ints: pair ids), before a product, *)
(* keeps those pairs (and their atoms) registered after its "NEND" (a pair   *)
(* or an R-buffer used by a second product). A product end also forgets      *)
(* any other pair whose atoms it drops, and never drops the atoms of the     *)
(* registered elements (a pair of elements, e.g. (X, Y), is only a view).    *)
(* ------------------------------------------------------------------------- *)

let c28_keep = ref ([] : int list);;

let C28_NEND_TAC regs pid : tactic =
  let lane r i (asl,w) = let lb, la = dest_wj (get_reg_asl asl r) in
                         if i = 0 then la else lb in
  let atomize = EVERY (map (fun r -> N28_ATOMIZE_TAC (lane r 0) THEN
                                     N28_ATOMIZE_TAC (lane r 1)) regs) in
  let finish : tactic = fun (asl,w as gl) ->
    let keep = !c28_keep in
    c28_keep := [];
    let ls = map (fun r -> dest_wj (get_reg_asl asl r)) regs in
    let outA = map snd ls and outB = map fst ls in
    let (xp, yp, sq) = !n28_k in
    let lemma = if sq then SQR28_LEMMA else MUL28_LEMMA in
    let congs = r28_all_congs asl in
    let one lane outs =
      let zs = map (fun k -> assoc (lane, k) !n28_cols) (0--15) in
      let th1 = n28_lincong asl [zs] outs in
      let xs = n28_lane xp lane and ys = n28_lane yp lane in
      let args = map val_tm (xs @ (if sq then [] else ys) @ zs) in
      let th2 = SPECL args lemma in
      let hyps = map (fun h -> snd(find (fun (_,th) -> concl th = h) asl))
                     (conjuncts(lhand(concl th2))) in
      let th3 = MP th2 (end_itlist CONJ hyps) in
      let th4 = n28_compose congs th3 in
      MP (SPECL [`&p_448:int`; cong_lhs th1; cong_rhs th1; cong_rhs th4]
                R56_CONG_TRANS) (CONJ th1 th4) in
    let thA = one 0 outA and thB = one 1 outB in
    let xa, xb, _, _ = n28_pair xp and ya, yb, _, _ = n28_pair yp in
    let kept = filter (fun (p, _) -> mem p keep) !n28_pairs in
    let katoms = flat (map (fun (_, (a, b, _, _)) -> a @ b) kept) in
    let fatoms = flat (map snd !r28_fes) in
    let dead = subtract (subtract (!n28_inst @ xa @ xb @ ya @ yb)
                                  (outA @ outB))
                        (katoms @ fatoms) in
    let outdefs = n28_defs_of asl (outA @ outB) in
    n28_pairs := filter (fun (p, (a, b, _, _)) ->
                   mem p keep ||
                   (p <> xp && p <> yp &&
                    not (exists (fun v -> mem v dead) (a @ b)))) !n28_pairs;
    n28_add_pair pid outA outB;
    n28_inst := []; n28_cols := [];
    (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
     N28_DROP_TAC dead THEN ASSUME_TAC thA THEN ASSUME_TAC thB) gl in
  atomize THEN finish;;

let c28_nkeep_prev_hint = !r56_extra_hint;;
r56_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
  match kind with
    "NKEEP" -> (fun gl -> c28_keep := ints; ALL_TAC gl)
  | "NEND" -> C28_NEND_TAC (map r56_reg regs) (hd ints)
  | _ -> c28_nkeep_prev_hint h);;

(* ------------------------------------------------------------------------- *)
(* "NH" (tag LIN) when a lane masks or shifts an atom directly: the carry    *)
(* normalization of a pair with a registered element as one lane, as for     *)
(* (k, x + y) in the mixed addition. Such atoms are split as well (the       *)
(* library's N28_SPLITS_TAC only splits non-atomic arguments, abbreviating   *)
(* them first).                                                              *)
(* ------------------------------------------------------------------------- *)

let c28_split_arg t =
  let cands = find_terms (fun s -> match s with
      Comb(Comb(Const("word_ushr",_),q),n) -> n = `28`
    | Comb(Comb(Const("word_and",_),a),b) -> is_mask28 a || is_mask28 b
    | _ -> false) t in
  let arg s = match s with
      Comb(Comb(Const("word_ushr",_),q),_) -> q
    | Comb(Comb(Const("word_and",_),a),b) -> if is_mask28 a then b else a
    | _ -> failwith "c28_split_arg" in
  let qs = map arg cands in
  find (fun q -> not (exists (fun q' -> q' <> q && free_in q' q) qs)) qs;;

let rec C28_SPLITS_TAC (get : goal -> term) : tactic = fun gl ->
  match (try Some(c28_split_arg (get gl)) with Failure _ -> None) with
    None -> ALL_TAC gl
  | Some q ->
      if is_var q then (N28_SPLIT_TAC q THEN C28_SPLITS_TAC get) gl else
      let u = n28_var "u" (type_of q) in
      (N28_ABBREV_LIN_TAC u q THEN N28_SPLIT_TAC u THEN
       C28_SPLITS_TAC get) gl;;

let C28_NH_LIN_TAC reg pid m : tactic =
  let el_i i (asl,w) = el i (n28_elems4 (get_reg_asl asl reg)) in
  let one i = C28_SPLITS_TAC (el_i i) THEN N28_ATOMIZE_TAC (el_i i) in
  EVERY (map one (0--3)) THEN
  (fun (asl,w as gl) ->
     n28_elems := ((pid, m), n28_elems4 (get_reg_asl asl reg)) :: !n28_elems;
     ALL_TAC gl);;

let c28_linatom_prev_hint = !r56_extra_hint;;
r56_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
  match kind with
    "NH" when tag = "LIN" ->
      C28_NH_LIN_TAC (r56_reg (hd regs)) (el 0 ints) (el 1 ints)
  | _ -> c28_linatom_prev_hint h);;

(* ------------------------------------------------------------------------- *)
(* Representations of the non-alt comb (radix 2^28: 16 limbs as 32-bit       *)
(* words, two per 64-bit word): the selection of a (possibly negated) table  *)
(* entry, the accumulator and the selected entry, the postconditions of the  *)
(* point operations and the point steps on them. On top of the shared        *)
(* comb library arm/proofs/utils/edwards448_scalarmulbase_common.ml (its     *)
(* c448_limb, c448_negw, c448_sely, point forms and point lemmas).           *)
(* ------------------------------------------------------------------------- *)

(* The selection as three 8-word numbers: entry e of the window t, with x
   and k replaced by 2p - x, 2p - k limbwise (32-bit halves, radix-2^28
   limbs of 2 p_448) if nb. *)

let c28_selx = new_definition
 `c28_selx t e nb =
    bignum_of_wordlist
     [c448_negw nb 2305843001160630270 (c448_limb t e 0);
      c448_negw nb 2305843001160630270 (c448_limb t e 1);
      c448_negw nb 2305843001160630270 (c448_limb t e 2);
      c448_negw nb 2305843001160630270 (c448_limb t e 3);
      c448_negw nb 2305843001160630268 (c448_limb t e 4);
      c448_negw nb 2305843001160630270 (c448_limb t e 5);
      c448_negw nb 2305843001160630270 (c448_limb t e 6);
      c448_negw nb 2305843001160630270 (c448_limb t e 7)]`;;

let c28_selk = new_definition
 `c28_selk t e nb =
    bignum_of_wordlist
     [c448_negw nb 2305843001160630270 (c448_limb t e 16);
      c448_negw nb 2305843001160630270 (c448_limb t e 17);
      c448_negw nb 2305843001160630270 (c448_limb t e 18);
      c448_negw nb 2305843001160630270 (c448_limb t e 19);
      c448_negw nb 2305843001160630268 (c448_limb t e 20);
      c448_negw nb 2305843001160630270 (c448_limb t e 21);
      c448_negw nb 2305843001160630270 (c448_limb t e 22);
      c448_negw nb 2305843001160630270 (c448_limb t e 23)]`;;

let c28_entry = new_definition
 `c28_entry P t e <=>
    r28_bounded 268435455 (c28_selx t e F) /\
    r28_bounded 268435455 (c448_sely t e) /\
    r28_bounded 268435455 (c28_selk t e F) /\
    c448_niels P (r28_value(c28_selx t e F),r28_value(c448_sely t e),
                  r28_value(c28_selk t e F))`;;

let c28_selrep = define
 `c28_selrep Q (sx,sy,sk) <=>
    r28_bounded 536870910 sx /\ r28_bounded 268435455 sy /\
    r28_bounded 536870910 sk /\
    c448_niels Q (r28_value sx,r28_value sy,r28_value sk)`;;

let c28_accrep = define
 `c28_accrep P (x,y,z,w) <=>
    r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
    r28_bounded 268437503 z /\ r28_bounded 268437503 w /\
    c448_exprojective P (r28_value x,r28_value y,r28_value z,r28_value w)`;;

(* The postconditions of the mixed addition and the doubling. *)

let c28_maddpost = define
 `c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3) <=>
    r28_bounded 268437503 x3 /\ r28_bounded 268437503 y3 /\
    r28_bounded 268437503 z3 /\ r28_bounded 268437503 t3 /\
    (&(r28_value x3):int ==
     ((&(r28_value x) + &(r28_value y)) *
      (&(r28_value sx) + &(r28_value sy)) -
      (&(r28_value x) * &(r28_value sx) +
       &(r28_value y) * &(r28_value sy))) *
     (&(r28_value z) - &(r28_value t) * &(r28_value sk))) (mod &p_448) /\
    (&(r28_value y3):int ==
     (&(r28_value z) + &(r28_value t) * &(r28_value sk)) *
     (&(r28_value y) * &(r28_value sy) -
      &(r28_value x) * &(r28_value sx))) (mod &p_448) /\
    (&(r28_value z3):int ==
     (&(r28_value z) - &(r28_value t) * &(r28_value sk)) *
     (&(r28_value z) + &(r28_value t) * &(r28_value sk))) (mod &p_448) /\
    (&(r28_value t3):int ==
     ((&(r28_value x) + &(r28_value y)) *
      (&(r28_value sx) + &(r28_value sy)) -
      (&(r28_value x) * &(r28_value sx) +
       &(r28_value y) * &(r28_value sy))) *
     (&(r28_value y) * &(r28_value sy) -
      &(r28_value x) * &(r28_value sx))) (mod &p_448)`;;

let c28_dblpost = define
 `c28_dblpost (x,y,z) (x3,y3,z3,t3) <=>
    r28_bounded 268437503 x3 /\ r28_bounded 268437503 y3 /\
    r28_bounded 268437503 z3 /\ r28_bounded 268437503 t3 /\
    (&(r28_value x3):int ==
     ((&(r28_value x) + &(r28_value y)) pow 2 -
      (&(r28_value x) pow 2 + &(r28_value y) pow 2)) *
     (&2 * &(r28_value z) pow 2 -
      (&(r28_value x) pow 2 + &(r28_value y) pow 2))) (mod &p_448) /\
    (&(r28_value y3):int ==
     (&(r28_value x) pow 2 + &(r28_value y) pow 2) *
     (&(r28_value y) pow 2 - &(r28_value x) pow 2)) (mod &p_448) /\
    (&(r28_value z3):int ==
     (&(r28_value x) pow 2 + &(r28_value y) pow 2) *
     (&2 * &(r28_value z) pow 2 -
      (&(r28_value x) pow 2 + &(r28_value y) pow 2))) (mod &p_448) /\
    (&(r28_value t3):int ==
     ((&(r28_value x) + &(r28_value y)) pow 2 -
      (&(r28_value x) pow 2 + &(r28_value y) pow 2)) *
     (&(r28_value y) pow 2 - &(r28_value x) pow 2)) (mod &p_448)`;;

(* ------------------------------------------------------------------------- *)
(* The radix-2^28 digits of an 8-word number: the halves of its words.       *)
(* ------------------------------------------------------------------------- *)

let C28_DIGIT_BIGDIGIT = prove
 (`!n i. r28_digit n (2 * i) = bigdigit n i MOD 2 EXP 32 /\
         r28_digit n (2 * i + 1) = bigdigit n i DIV 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r28_digit; bigdigit] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `32 * 2 * i = 64 * i`; MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ARITH_RULE `32 * (2 * i + 1) = 64 * i + 32`] THEN
    REWRITE_TAC[EXP_ADD] THEN REWRITE_TAC[GSYM DIV_DIV] THEN
    REWRITE_TAC[DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let C28_DIGIT_BIGDIGIT_CONV tm =
  match tm with
    Comb(Comb(Const("r28_digit",_),n),k) when is_numeral k ->
      let kk = dest_small_numeral k in
      let th = SPECL [n; mk_small_numeral (kk / 2)] C28_DIGIT_BIGDIGIT in
      let th1 = if kk mod 2 = 0 then CONJUNCT1 th else CONJUNCT2 th in
      let th2 = CONV_RULE (LAND_CONV (RAND_CONV NUM_REDUCE_CONV)) th1 in
      if lhs(concl th2) = tm then th2 else failwith "C28_DIGIT_BIGDIGIT_CONV"
  | _ -> failwith "C28_DIGIT_BIGDIGIT_CONV";;

(* the halves of c - l for a word constant c with halves c0, c1 and a word l
   with smaller halves *)
let C28_SUB_HALVES = prove
 (`!c0 c1 l. l MOD 2 EXP 32 <= c0 /\ l DIV 2 EXP 32 <= c1 /\ c0 < 2 EXP 32
             ==> ((c0 + 2 EXP 32 * c1) - l) MOD 2 EXP 32 =
                 c0 - l MOD 2 EXP 32 /\
                 ((c0 + 2 EXP 32 * c1) - l) DIV 2 EXP 32 =
                 c1 - l DIV 2 EXP 32`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `2 EXP 32`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  ABBREV_TAC `lo = l MOD 2 EXP 32` THEN ABBREV_TAC `hi = l DIV 2 EXP 32` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(c0 + 2 EXP 32 * c1) - l = (c0 - lo) + 2 EXP 32 * (c1 - hi)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[LEFT_SUB_DISTRIB] THEN
    SUBGOAL_THEN `2 EXP 32 * hi <= 2 EXP 32 * c1` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `c1 - hi:num` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `c0 - lo:num` THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The selection lemma: an entry, negated under nb, represents the entry or  *)
(* its inverse.                                                              *)
(* ------------------------------------------------------------------------- *)

let C28_LIMB_LT = prove
 (`!t e j. c448_limb t e j < 2 EXP 64`,
  REWRITE_TAC[c448_limb; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let C28_VAL_WORD_LIMB = prove
 (`!t e j. val(word(c448_limb t e j):int64) = c448_limb t e j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[C28_LIMB_LT]);;

(* val of a negated limb with halves below 2^28 *)
let C28_NEGW_HALVES_GEN = prove
 (`!c0 c1 nb l.
     l MOD 2 EXP 32 <= c0 /\ l DIV 2 EXP 32 <= c1 /\
     c0 < 2 EXP 32 /\ c1 < 2 EXP 32 /\ l < 2 EXP 64
     ==> val(c448_negw nb (c0 + 2 EXP 32 * c1) l) MOD 2 EXP 32 =
         (if nb then c0 - l MOD 2 EXP 32 else l MOD 2 EXP 32) /\
         val(c448_negw nb (c0 + 2 EXP 32 * c1) l) DIV 2 EXP 32 =
         (if nb then c1 - l DIV 2 EXP 32 else l DIV 2 EXP 32)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `l <= c0 + 2 EXP 32 * c1 /\ c0 + 2 EXP 32 * c1 < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`l:num`; `2 EXP 32`] DIVISION) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC `l DIV 2 EXP 32 <= c1` THEN
    UNDISCH_TAC `l MOD 2 EXP 32 <= c0` THEN
    UNDISCH_TAC `c0 < 2 EXP 32` THEN UNDISCH_TAC `c1 < 2 EXP 32` THEN
    SPEC_TAC(`l DIV 2 EXP 32`,`h:num`) THEN
    SPEC_TAC(`l MOD 2 EXP 32`,`r:num`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[C448_NEGW_VAL] THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC C28_SUB_HALVES THEN ASM_REWRITE_TAC[]);;

let C28_NEGW_HALVES = prove
 (`(!nb l. l < 2 EXP 64 /\ l MOD 2 EXP 32 <= 268435455 /\
           l DIV 2 EXP 32 <= 268435455
           ==> val(c448_negw nb 2305843001160630270 l) MOD 2 EXP 32 =
               (if nb then 536870910 - l MOD 2 EXP 32 else l MOD 2 EXP 32) /\
               val(c448_negw nb 2305843001160630270 l) DIV 2 EXP 32 =
               (if nb then 536870910 - l DIV 2 EXP 32 else l DIV 2 EXP 32)) /\
   (!nb l. l < 2 EXP 64 /\ l MOD 2 EXP 32 <= 268435455 /\
           l DIV 2 EXP 32 <= 268435455
           ==> val(c448_negw nb 2305843001160630268 l) MOD 2 EXP 32 =
               (if nb then 536870908 - l MOD 2 EXP 32 else l MOD 2 EXP 32) /\
               val(c448_negw nb 2305843001160630268 l) DIV 2 EXP 32 =
               (if nb then 536870910 - l DIV 2 EXP 32 else l DIV 2 EXP 32))`,
  SUBGOAL_THEN `2305843001160630270 = 536870910 + 2 EXP 32 * 536870910 /\
                2305843001160630268 = 536870908 + 2 EXP 32 * 536870910`
   (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC C28_NEGW_HALVES_GEN THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  ASM_ARITH_TAC);;

let C448_NEGW_F = prove
 (`!c x. c448_negw F c x = word x`,
  REWRITE_TAC[c448_negw]);;

let C28_INT_SUB = prove
 (`(!x. x <= 268435455 ==> &(536870910 - x):int = &536870910 - &x) /\
   (!x. x <= 268435455 ==> &(536870908 - x):int = &536870908 - &x)`,
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC);;

let C28_SEL_LEMMA = prove
 (`!P t e nb.
     c28_entry P t e
     ==> c28_selrep (if nb then group_inv edwards448_group P else P)
                    (c28_selx t e nb,c448_sely t e,c28_selk t e nb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c28_entry; c28_selrep] THEN
  REWRITE_TAC[r28_bounded; r28_value] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV) THEN
  REWRITE_TAC[c28_selx; c448_sely; c28_selk] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[C448_NEGW_F; C28_VAL_WORD_LIMB] THEN
  MP_TAC(end_itlist CONJ (map (fun j ->
    SPECL [`t:num`; `e:num`; mk_small_numeral j] C28_LIMB_LT) (0--23))) THEN
  MAP_EVERY (fun j ->
     ABBREV_TAC (mk_eq(mk_var("l"^string_of_int j,`:num`),
       list_mk_comb(`c448_limb`,[`t:num`; `e:num`; mk_small_numeral j]))))
   (0--23) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `c448_niels P q`) (concl th))) THEN
  ASM_SIMP_TAC[C28_NEGW_HALVES] THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP C448_NIELS_NEG_IMP) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE `x:int = &2 * n ==> (x == &0) (mod n)`) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; C28_INT_SUB] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The point steps on the representations.                                   *)
(* ------------------------------------------------------------------------- *)

let C28_ACCREP_MADD = prove
 (`!P Q x y z t sx sy sk x3 y3 z3 t3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     c28_accrep P (x,y,z,t) /\ c28_selrep Q (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c28_accrep (group_mul edwards448_group P Q) (x3,y3,z3,t3)`,
  REWRITE_TAC[c28_accrep; c28_selrep; c28_maddpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r28_value x`; `r28_value y`; `r28_value z`; `r28_value t`;
    `r28_value sx`; `r28_value sy`; `r28_value sk`] THEN
  ASM_REWRITE_TAC[]);;

let C28_ACCREP_DBL = prove
 (`!P x y z t x3 y3 z3 t3.
     P IN group_carrier edwards448_group /\
     c28_accrep P (x,y,z,t) /\ c28_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> c28_accrep (group_mul edwards448_group P P) (x3,y3,z3,t3)`,
  REWRITE_TAC[c28_accrep; c28_dblpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r28_value x`; `r28_value y`; `r28_value z`; `r28_value t`] THEN
  ASM_REWRITE_TAC[]);;

(* the neutral point (0,1,1,0) as the starting accumulator *)
let C28_R28_SMALL = prove
 (`r28_value 0 = 0 /\ r28_value 1 = 1 /\
   (!k. r28_bounded k 0) /\ (!k. r28_bounded k 1 <=> 1 <= k)`,
  REWRITE_TAC[r28_value; r28_bounded; r28_digit] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LE_0]);;

let C28_ACCREP_NEUTRAL = prove
 (`c28_accrep (group_id edwards448_group) (0,1,1,0)`,
  REWRITE_TAC[c28_accrep; C28_R28_SMALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[c448_exprojective; EDWARDS448_GROUP; edwards_0;
              INTEGER_MOD_RING_CLAUSES] THEN
  MP_TAC(SPECL [`&0:int`; `&1:int`] C448_AFFINE_EXPROJECTIVE) THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalar table scan of the non-alt edwards448 comb. A window of the     *)
(* table has 32 entries of 192 bytes (x, y, k as 8 words each, word j of an  *)
(* element holding radix-2^28 limbs 2j, 2j + 1 in its halves), 24 words per  *)
(* entry. The scan selects entry bf - 1 (1 <= bf <= 32) for each element     *)
(* (the 8 words of entry 0 loaded, then for e = 1, ..., 31 each word of      *)
(* entry e replaces its accumulator under "bf > e": cmp bf, #e and csel hi), *)
(* replaces the x and k words by 2p - word (limbwise) under the negation     *)
(* mask (cmp neg, #0 and csel ne), and stores the 8 words.                   *)
(* ------------------------------------------------------------------------- *)

let c28s_ent = new_definition
 `c28s_ent (t:num) (e:num) (j:num) : int64 =
    word (t DIV 2 EXP (64 * (24 * e + j)))`;;

let c28s_sel = new_definition
 `c28s_sel (t:num) (bf:int64) (e:num) (j:num) : int64 =
    if MIN (val bf) e = 0 then word 0
    else c28s_ent t (MIN (val bf) e - 1) j`;;

let C28S_READ_BYTES_SLICE8 = prove
 (`!(a:A word) n m s t.
      read (bytes(a,m)) s = t /\ n + 8 <= m
      ==> read (bytes(word_add a (word n),8)) s =
          (t DIV 2 EXP (8 * n)) MOD 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add a (word n):A word`; `m - n:num`; `8`;
                 `s:A word->byte`] READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:A word`; `m:num`; `n:num`; `s:A word->byte`]
    READ_BYTES_DIV) THEN
  ASM_SIMP_TAC[ARITH_RULE `n + 8 <= m ==> MIN (m - n) 8 = 8`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`]);;

let C28S_ROW_READ = prove
 (`!(row:int64) t s n e j.
     read (memory :> bytes(row,6144)) s = t /\ 24 * e + j < 768 /\
     n = 192 * e + 8 * j
     ==> read (memory :> bytes64 (word_add row (word n))) s =
         c28s_ent t e j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[c28s_ent] THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`row:int64`; `192 * e + 8 * j`; `6144`; `read memory s`;
                 `t:num`] C28S_READ_BYTES_SLICE8) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]);
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (192 * e + 8 * j) = 64 * (24 * e + j)`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; MOD_MOD_REFL]);;

let C28S_ROW_READ_0 = prove
 (`!(row:int64) t s.
     read (memory :> bytes(row,6144)) s = t
     ==> read (memory :> bytes64 row) s = c28s_ent t 0 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`row:int64`; `t:num`; `s:armstate`; `0`; `0`; `0`]
    C28S_ROW_READ) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let C28S_SEL_1 = prove
 (`!t bf j. 1 <= val bf
            ==> c28s_ent t 0 j = c28s_sel t bf 1 j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c28s_sel] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> MIN a 1 = 1`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let C28S_SEL_STEP = prove
 (`!t bf e j.
     (if e < val bf then c28s_ent t e j else c28s_sel t bf e j) =
     c28s_sel t bf (e + 1) j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c28s_sel] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = e + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]];
    SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = MIN (val bf) e` SUBST1_TAC
    THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* After all 32 entries: word j of entry bf - 1. *)

let C28S_SEL_32 = prove
 (`!t bf j. 1 <= val bf /\ val bf <= 32
            ==> c28s_sel t bf 32 j = c28s_ent t (val bf - 1) j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c28s_sel] THEN
  SUBGOAL_THEN `MIN (val(bf:int64)) 32 = val bf` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> ~(a = 0)`]);;

let C28S_NEG_ZERO = prove
 (`!nb. word_neg(word(bitval nb)):int64 = word 0 <=> ~nb`,
  GEN_TAC THEN BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The scan-aware stepper of the non-alt code: every instruction is stepped  *)
(* as s<n> (n its number in the piece). NEON instructions (those mentioning  *)
(* a Q register) by R28_STEPS_TAC; the others (the scan, and the address     *)
(* computations of the NEON code) with the scan registers in closed forms:   *)
(*   ldp (entry 0)    c28s_sel tt bf 1 j                                     *)
(*   ldp (entry e)    c28s_ent tt e j                                        *)
(*   add (pointer)    word_add row (word (192 * e)), normalized              *)
(*   csel hi          c28s_sel tt bf (e + 1) j                               *)
(*   csel ne          if nb then .. else ..                                  *)
(* The window is the fact read (memory :> bytes(row,6144)) s = tt (row the   *)
(* value of X1 on entry), 1 <= val bf in c28s_bf_th.                         *)
(* ------------------------------------------------------------------------- *)

let c28s_bf_th = ref TRUTH;;

let c28s_is_qreg t =
  match t with
    Const(c,_) ->
      String.length c >= 2 && c.[0] = 'Q' &&
      (try ignore(int_of_string (String.sub c 1 (String.length c - 1))); true
       with _ -> false)
  | _ -> false;;

let c28s_inst_at execth off =
  if off < 0 || off >= Array.length (snd execth) then None else
  match (snd execth).(off) with
    Some th -> Some (rand (snd (dest_imp (snd (strip_forall (concl th))))))
  | None -> None;;

let c28s_pc_offset (asl,w) =
  let s = rand w in
  let pcth = snd (find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc (lhs c) && rand (lhs c) = s) asl) in
  match rand (concl pcth) with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n
  | _ -> failwith "c28s_pc_offset";;

let c28s_find_row (asl:(string*thm) list) (s:term) =
  let pat = `read (memory :> bytes(p:int64,6144)) s = t:num` in
  let ok th =
    try let i = term_match [] pat (concl th) in
        rand(lhand(instantiate i pat)) = s
    with Failure _ -> false in
  snd (find (fun (_,th) -> ok th) asl);;

let c28s_reg_value (asl:(string*thm) list) r s =
  rhs(concl(snd(find (fun (_,th) ->
    let c = concl th in
    is_eq c &&
    (match lhs c with
       Comb(Comb(Const("read",_),Const(r',_)),s') -> r' = r && s' = s
     | _ -> false)) asl)));;

(* offset of a register value from the row: row -> 0, row + n -> n *)
let c28s_row_offset row v =
  if v = row then 0 else
  match v with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n))
      when b = row && is_numeral n -> dest_small_numeral n
  | _ -> failwith "c28s_row_offset";;

let c28s_imm tm =
  match tm with
    Comb(Const("word",_),n) -> dest_small_numeral n
  | Comb(Const("iword",_),Comb(Const("int_of_num",_),n)) ->
      dest_small_numeral n
  | _ -> failwith "c28s_imm";;

let c28s_offset tm =
  match tm with
    Comb(Const("Immediate_Offset",_),w) -> c28s_imm w
  | _ -> failwith "c28s_offset: addressing mode";;

(* the fact read (memory :> bytes64 (row + n)) s = c28s_ent tt e j *)
let c28s_read_fact rowth s n =
  let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
  let tt = rand(concl rowth) in
  let e = n / 192 and j = (n mod 192) / 8 in
  if n mod 8 <> 0 || e >= 32 then failwith "c28s_read_fact: offset" else
  if n = 0 then MP (SPECL [row; tt; s] C28S_ROW_READ_0) rowth else
  let nn = mk_small_numeral n in
  let ee = mk_small_numeral e and jj = mk_small_numeral j in
  let bnd = EQT_ELIM(NUM_REDUCE_CONV
    (mk_binary "<" (mk_binary "+" (mk_binary "*" (`24`,ee),jj),`768`)))
  and eqn = EQT_ELIM(NUM_REDUCE_CONV
    (mk_eq(nn,mk_binary "+" (mk_binary "*" (`192`,ee),
                            mk_binary "*" (`8`,jj))))) in
  MP (SPECL [row; tt; s; nn; ee; jj] C28S_ROW_READ)
     (CONJ rowth (CONJ bnd eqn));;

let c28s_is_entry_read tm =
  is_eq tm &&
  (match lhs tm, rhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes64",_),_))),_),
     Comb(Comb(Comb(Const("c28s_ent",_),_),_),_) -> true
   | _ -> false);;

let C28S_DROP_READS_TAC =
  DISCARD_ASSUMPTIONS_TAC (c28s_is_entry_read o concl);;

let C28S_REG_CONV_TAC r conv : tactic =
  fun (asl,w) ->
    let s = rand w in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c &&
         (match lhs c with
            Comb(Comb(Const("read",_),Const(r',_)),s') -> r' = r && s' = s
          | _ -> false)
      then CONV_RULE (RAND_CONV conv) th else th) (asl,w);;

let C28S_ENT_LIMB = prove
 (`!t e j. c28s_ent t e j = word(c448_limb t e j)`,
  REWRITE_TAC[c28s_ent; c448_limb; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64;
              MOD_MOD_REFL]);;

let c28s_is_sp_add inst =
  match inst with
    Comb(Comb(Comb(Const("arm_ADD",_),_),Const("SP",_)),_) -> true
  | _ -> false;;

let c28s_is_scan_inst inst =
  not (can (find_term c28s_is_qreg) inst) && not (c28s_is_sp_add inst);;

(* the address offset of a register value from the row *)
let c28s_reg_offset asl row r s =
  c28s_row_offset row (c28s_reg_value asl r s);;

(* before an ldp of two table words: their read facts *)
let C28S_LDP_PRE_TAC rn off : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let rowth = c28s_find_row asl s in
  let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
  let base = c28s_reg_offset asl row rn s in
  let n = base + off in
  (ASSUME_TAC (c28s_read_fact rowth s n) THEN
   ASSUME_TAC (c28s_read_fact rowth s (n + 8))) gl;;

(* entry-0 values as the selection of one entry *)
let C28S_DIRECT_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("c28s_ent",_),tt),e),j) when e = `0` ->
      let bfth = !c28s_bf_th in
      let bf = rand(rand(concl bfth)) in
      MP (SPECL [tt; bf; j] C28S_SEL_1) bfth
  | _ -> failwith "C28S_DIRECT_CONV";;

(* the conditions of the csel instructions after cmp bf, #e (hi) and after
   cmp neg, #0 (ne), neg = word_neg(word(bitval nb)) *)
let C28S_HI_COND = prove
 (`!(bf:int64) e.
     e < 2 EXP 64
     ==> ((&(val bf) - &e:int = &(val(word_sub bf (word e))) /\
           ~(val(word_sub bf (word e)) = 0)) <=> e < val bf)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word e:int64) = e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`bf:int64`; `word e:int64`] VAL_WORD_SUB_CASES) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN
  MP_TAC(ISPEC `bf:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  COND_CASES_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_ARITH `x - y:int = z <=> x = y + z`;
                INT_OF_NUM_CLAUSES] THEN
    ASM_ARITH_TAC]);;

(* the same with the other forms of the carry (e <= val bf, which is the
   stepper's, and ~(val bf < e)), and with the immediate as val(word e) *)
let C28S_HI_COND_ALT = prove
 (`(!(bf:int64) e.
      e < 2 EXP 64
      ==> (e <= val bf /\ ~(val(word_sub bf (word e)) = 0) <=>
           e < val bf)) /\
   (!(bf:int64) e.
      e < 2 EXP 64
      ==> (val(word e:int64) <= val bf /\
           ~(val(word_sub bf (word e)) = 0) <=>
           e < val bf)) /\
   (!(bf:int64) e.
      e < 2 EXP 64
      ==> (~(val bf < e) /\ ~(val(word_sub bf (word e)) = 0) <=>
           e < val bf)) /\
   (!(bf:int64) e.
      e < 2 EXP 64
      ==> (~(val bf < val(word e:int64)) /\
           ~(val(word_sub bf (word e)) = 0) <=>
           e < val bf)) /\
   (!(bf:int64) e.
      e < 2 EXP 64
      ==> ((&(val bf) - &(val(word e:int64)):int =
            &(val(word_sub bf (word e))) /\
            ~(val(word_sub bf (word e)) = 0)) <=>
           e < val bf))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  (SUBGOAL_THEN `val(word e:int64) = e` ASSUME_TAC THENL
    [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC C28S_HI_COND THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let c28s_hi_conds =
  C28S_HI_COND :: CONJUNCTS C28S_HI_COND_ALT;;

let C28S_NE_COND = prove
 (`(!nb. ~(val(word_neg(word(bitval nb)):int64) = 0) <=> nb) /\
   (!nb. ~(val(word_sub (word_neg(word(bitval nb))) (word 0):int64) = 0)
         <=> nb)`,
  CONJ_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `nb:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* after a csel: hi folds to the selection of one more entry, ne becomes
   the conditional on nb *)
let C28S_COND_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("COND",_) as cnd,c),a),b) ->
      let cth =
        try tryfind (fun hth ->
              let th = PART_MATCH (lhand o rand) hth c in
              MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))))
            c28s_hi_conds
        with Failure _ ->
        try PART_MATCH lhand (CONJUNCT1 C28S_NE_COND) c
        with Failure _ -> PART_MATCH lhand (CONJUNCT2 C28S_NE_COND) c in
      let th1 = AP_THM (AP_THM (AP_TERM cnd cth) a) b in
      (try let th2 = PART_MATCH lhs C28S_SEL_STEP (rhs(concl th1)) in
           CONV_RULE (RAND_CONV (RATOR_CONV (RAND_CONV NUM_ADD_CONV)))
                     (TRANS th1 th2)
       with Failure _ -> th1)
  | _ -> failwith "C28S_COND_CONV";;

let c28s_regname t = fst(dest_const t);;

(* one scan instruction, stepped as state s<n> *)
let C28S_STEP_TAC execth n : tactic = fun (asl,w as gl) ->
  let off = c28s_pc_offset gl in
  let inst = match c28s_inst_at execth off with
      Some i -> i | None -> failwith "C28S_STEP_TAC: no instruction" in
  let f, args = strip_comb inst in
  let opc = fst(dest_const f) in
  let s = rand w in
  let pre, post =
    if opc = "arm_LDP" then
      let rt1 = c28s_regname (el 0 args) and rt2 = c28s_regname (el 1 args)
      and rn = c28s_regname (el 2 args) in
      let ldoff = c28s_offset (el 3 args) in
      let is_tab =
        try let rowth = c28s_find_row asl s in
            let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
            ignore(c28s_reg_offset asl row rn s); true
        with Failure _ -> false in
      if not is_tab then ALL_TAC, ALL_TAC else
      C28S_LDP_PRE_TAC rn ldoff,
      (C28S_DROP_READS_TAC THEN
       C28S_REG_CONV_TAC rt1 (TRY_CONV C28S_DIRECT_CONV) THEN
       C28S_REG_CONV_TAC rt2 (TRY_CONV C28S_DIRECT_CONV))
    else if opc = "arm_CSEL" then
      ALL_TAC,
      C28S_REG_CONV_TAC (c28s_regname (el 0 args)) (TRY_CONV C28S_COND_CONV)
    else if opc = "arm_ADD" then
      ALL_TAC,
      C28S_REG_CONV_TAC (c28s_regname (el 0 args))
        (TRY_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    else if opc = "arm_MOVZ" || opc = "arm_MOVK" then
      ALL_TAC,
      C28S_REG_CONV_TAC (c28s_regname (el 0 args)) (TRY_CONV WORD_REDUCE_CONV)
    else ALL_TAC, ALL_TAC in
  (pre THEN N28_HIDE_TAC (ARM_STEPS_TAC execth [n]) THEN post) gl;;

(* the stepping of interleaved code: scan instructions by C28S_STEP_TAC,
   the others (NEON, and the SP-relative address computations) by
   R28_STEPS_TAC *)
let C28_MIXED_STEPS_TAC execth (ns : int list) : tactic =
  let compact : tactic = fun gl ->
    n28_stepcount := !n28_stepcount + 1;
    if !n28_stepcount mod !n28_compact_every = 0
    then N28_HIDE_TAC N28_COMPACT_MAYCHANGE_TAC gl else ALL_TAC gl in
  MAP_EVERY (fun n -> fun gl ->
     let scan = try match c28s_inst_at execth (c28s_pc_offset gl) with
                      Some i -> c28s_is_scan_inst i | None -> false
                with Failure _ -> false in
     if scan then (C28S_STEP_TAC execth n THEN compact) gl
     else R28_STEPS_TAC execth [n] gl) ns;;

(* the end of a scan: the stored selection (bytes64 facts at st + 256 ...
   st + 440) as c28_selx/sely/selk of entry val bf - 1 *)
let C28S_SEL_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let th1 = snd(find (fun (_,th) ->
              can (term_match [] `1 <= val(b:int64)`) (concl th)) asl)
  and th2 = snd(find (fun (_,th) ->
              can (term_match [] `val(b:int64) <= 32`) (concl th)) asl) in
  let bf = rand(rand(concl th1)) in
  let selth = GENL [`t:num`; `j:num`]
    (MP (SPECL [`t:num`; bf; `j:num`] C28S_SEL_32) (CONJ th1 th2)) in
  (CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[selth; C28S_ENT_LIMB; c28_selx; c448_sely; c28_selk;
               c448_negw]) gl;;

let C28_SCAN_INTRO_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  (fun g -> c28s_bf_th := snd(find (fun (_,th) ->
      can (term_match [] `1 <= val(b:int64)`) (concl th)) (fst g));
            ALL_TAC g) THEN
  ENSURES_INIT_TAC "s0";;

let C28_SELECT_TAC execth =
  C28_SCAN_INTRO_TAC THEN
  MAP_EVERY (C28S_STEP_TAC execth) (1--1369) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C28S_SEL_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof hints emitted by the code generator for the subroutines         *)
(* madd_scan and dbl (the same code in both functions).                      *)
(* ------------------------------------------------------------------------- *)

let c28_madd_scan_hints = [
  ("NM", 0, ["X0"], [256; 272], "");
  ("NM", 1, ["X0"], [288; 304], "");
  ("NM", 2, ["X0"], [320; 336], "");
  ("NM", 3, ["X0"], [352; 368], "");
  ("NH", 9, ["Q12"], [41; 0], "LIN");
  ("NH", 10, ["Q0"], [41; 1], "LIN");
  ("NH", 11, ["Q4"], [41; 2], "LIN");
  ("NH", 12, ["Q1"], [41; 3], "LIN");
  ("NH", 13, ["Q5"], [41; 4], "LIN");
  ("NH", 14, ["Q2"], [41; 5], "LIN");
  ("NH", 15, ["Q6"], [41; 6], "LIN");
  ("NH", 16, ["Q3"], [41; 7], "LIN");
  ("NLIN28", 16, [], [41], "");
  ("NS", 26, ["X4"], [-112; -96], "");
  ("NS", 27, ["X4"], [-80; -64], "");
  ("NS", 28, ["X4"], [-48; -32], "");
  ("NS", 29, ["X4"], [-16; 0], "");
  ("NS", 30, ["X4"], [32; 48], "");
  ("NS", 31, ["X4"], [64; 80], "");
  ("NS", 32, ["X4"], [112; 128], "");
  ("NS", 33, ["X4"], [144; 160], "");
  ("NM", 33, ["X0"], [384; 400], "");
  ("NM", 34, ["X0"], [416; 432], "");
  ("NH", 78, ["Q4"], [42; 0], "LIN");
  ("NH", 78, ["Q0"], [42; 1], "LIN");
  ("NH", 78, ["Q5"], [42; 2], "LIN");
  ("NH", 78, ["Q1"], [42; 3], "LIN");
  ("NH", 78, ["Q6"], [42; 4], "LIN");
  ("NH", 78, ["Q2"], [42; 5], "LIN");
  ("NH", 78, ["Q7"], [42; 6], "LIN");
  ("NH", 78, ["Q3"], [42; 7], "LIN");
  ("NLIN28", 78, [], [42], "");
  ("NS", 88, ["X5"], [-112; -96], "");
  ("NS", 89, ["X5"], [-80; -64], "");
  ("NS", 90, ["X5"], [-48; -32], "");
  ("NS", 91, ["X5"], [-16; 0], "");
  ("NS", 92, ["X5"], [32; 48], "");
  ("NS", 93, ["X5"], [64; 80], "");
  ("NS", 94, ["X5"], [112; 128], "");
  ("NS", 95, ["X5"], [144; 160], "");
  ("NM", 95, ["X0"], [0; 16], "");
  ("NM", 96, ["X0"], [32; 48], "");
  ("NM", 97, ["X0"], [64; 80], "");
  ("NM", 98, ["X0"], [96; 112], "");
  ("NH", 100, ["Q8"], [43; 0], "LIN");
  ("NH", 101, ["Q0"], [43; 1], "LIN");
  ("NH", 102, ["Q4"], [43; 2], "LIN");
  ("NH", 103, ["Q1"], [43; 3], "LIN");
  ("NH", 104, ["Q5"], [43; 4], "LIN");
  ("NH", 105, ["Q2"], [43; 5], "LIN");
  ("NH", 106, ["Q6"], [43; 6], "LIN");
  ("NH", 107, ["Q3"], [43; 7], "LIN");
  ("NLIN28", 107, [], [43], "");
  ("NBEG", 107, [], [43; 41; 0], "");
  ("NM", 107, ["X4"], [-112], "");
  ("NM", 115, ["X4"], [-48], "");
  ("NM", 124, ["X4"], [0], "");
  ("NM", 133, ["X4"], [80], "");
  ("NM", 141, ["X4"], [-16], "");
  ("NM", 150, ["X4"], [64], "");
  ("NM", 160, ["X4"], [-32], "");
  ("NM", 179, ["X4"], [48], "");
  ("NM", 188, ["X4"], [32], "");
  ("NM", 192, ["X4"], [-96], "");
  ("NM", 205, ["X4"], [-80], "");
  ("NM", 213, ["X4"], [-64], "");
  ("NCOL", 218, ["Q7"], [0], "");
  ("NCOL", 220, ["Q13"], [2], "");
  ("NCOL", 223, ["Q14"], [4], "");
  ("NCOL", 225, ["Q15"], [6], "");
  ("NM", 226, ["X4"], [32], "");
  ("NM", 251, ["X4"], [160], "");
  ("NM", 268, ["X4"], [144], "");
  ("NM", 281, ["X4"], [128], "");
  ("NM", 289, ["X4"], [112], "");
  ("NM", 293, ["X4"], [48], "");
  ("NM", 306, ["X4"], [64], "");
  ("NM", 315, ["X4"], [80], "");
  ("NCOL", 320, ["Q9"], [8], "");
  ("NCOL", 322, ["Q10"], [10], "");
  ("NCOL", 324, ["Q11"], [12], "");
  ("NCOL", 326, ["Q12"], [14], "");
  ("NM", 327, ["X4"], [-104], "");
  ("NM", 344, ["X4"], [-40], "");
  ("NM", 363, ["X4"], [-120], "");
  ("NM", 374, ["X4"], [-56], "");
  ("NM", 387, ["X4"], [8], "");
  ("NM", 397, ["X4"], [88], "");
  ("NM", 406, ["X4"], [-8], "");
  ("NM", 425, ["X4"], [72], "");
  ("NM", 437, ["X4"], [-24], "");
  ("NM", 456, ["X4"], [56], "");
  ("NM", 465, ["X4"], [40], "");
  ("NM", 469, ["X4"], [-88], "");
  ("NM", 482, ["X4"], [-72], "");
  ("NCOL", 491, ["Q0"], [1], "");
  ("NCOL", 493, ["Q1"], [3], "");
  ("NCOL", 495, ["Q2"], [5], "");
  ("NCOL", 498, ["Q3"], [7], "");
  ("NM", 499, ["X4"], [40], "");
  ("NM", 516, ["X4"], [24], "");
  ("NM", 526, ["X4"], [168], "");
  ("NM", 535, ["X4"], [152], "");
  ("NM", 547, ["X4"], [136], "");
  ("NM", 556, ["X4"], [120], "");
  ("NM", 560, ["X4"], [56], "");
  ("NM", 573, ["X4"], [72], "");
  ("NM", 581, ["X4"], [88], "");
  ("NCOL", 586, ["Q4"], [9], "");
  ("NCOL", 588, ["Q5"], [11], "");
  ("NCOL", 591, ["Q6"], [13], "");
  ("NCOL", 593, ["Q8"], [15], "");
  ("NCR", 601, ["Q7"], [0], "");
  ("NCR", 605, ["Q9"], [8], "");
  ("NCR", 610, ["Q0"], [1], "");
  ("NCR", 614, ["Q4"], [9], "");
  ("NCR", 618, ["Q13"], [2], "");
  ("NCR", 622, ["Q10"], [10], "");
  ("NCR", 627, ["Q1"], [3], "");
  ("NCR", 631, ["Q5"], [11], "");
  ("NCR", 635, ["Q14"], [4], "");
  ("NCR", 639, ["Q11"], [12], "");
  ("NCR", 643, ["Q2"], [5], "");
  ("NCR", 648, ["Q6"], [13], "");
  ("NCR", 652, ["Q15"], [6], "");
  ("NCR", 656, ["Q12"], [14], "");
  ("NCR", 665, ["Q3"], [7], "");
  ("NCR", 667, ["Q8"], [15], "");
  ("NCR", 671, ["Q7"], [0], "");
  ("NCR", 675, ["Q9"], [8], "");
  ("NEND", 675, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [44], "");
  ("NS", 694, ["SP"], [0; 16], "");
  ("NS", 696, ["SP"], [32; 48], "");
  ("NS", 698, ["SP"], [64; 80], "");
  ("NS", 701, ["SP"], [96; 112], "");
  ("NM", 702, ["X0"], [0; 16], "");
  ("NM", 704, ["X0"], [32; 48], "");
  ("NM", 706, ["X0"], [64; 80], "");
  ("NM", 708, ["X0"], [96; 112], "");
  ("NM", 710, ["X0"], [192; 208], "");
  ("NM", 712, ["X0"], [224; 240], "");
  ("NH", 724, ["Q4"], [45; 0], "LIN");
  ("NH", 726, ["Q0"], [45; 1], "LIN");
  ("NH", 728, ["Q5"], [45; 2], "LIN");
  ("NH", 730, ["Q1"], [45; 3], "LIN");
  ("NH", 732, ["Q6"], [45; 4], "LIN");
  ("NH", 734, ["Q2"], [45; 5], "LIN");
  ("NH", 736, ["Q7"], [45; 6], "LIN");
  ("NH", 739, ["Q3"], [45; 7], "LIN");
  ("NLIN28", 739, [], [45], "");
  ("NBEG", 740, [], [45; 42; 0], "");
  ("NM", 740, ["X5"], [-112], "");
  ("NM", 757, ["X5"], [-48], "");
  ("NM", 776, ["X5"], [0], "");
  ("NM", 795, ["X5"], [80], "");
  ("NM", 812, ["X5"], [-16], "");
  ("NM", 831, ["X5"], [64], "");
  ("NM", 843, ["X5"], [-32], "");
  ("NM", 862, ["X5"], [48], "");
  ("NM", 871, ["X5"], [32], "");
  ("NM", 875, ["X5"], [-96], "");
  ("NM", 888, ["X5"], [-80], "");
  ("NM", 896, ["X5"], [-64], "");
  ("NCOL", 901, ["Q8"], [0], "");
  ("NCOL", 904, ["Q13"], [2], "");
  ("NCOL", 906, ["Q14"], [4], "");
  ("NCOL", 908, ["Q15"], [6], "");
  ("NM", 909, ["X5"], [32], "");
  ("NM", 934, ["X5"], [160], "");
  ("NM", 951, ["X5"], [144], "");
  ("NM", 964, ["X5"], [128], "");
  ("NM", 972, ["X5"], [112], "");
  ("NM", 977, ["X5"], [48], "");
  ("NM", 992, ["X5"], [64], "");
  ("NM", 1001, ["X5"], [80], "");
  ("NCOL", 1006, ["Q9"], [8], "");
  ("NCOL", 1011, ["Q10"], [10], "");
  ("NCOL", 1013, ["Q11"], [12], "");
  ("NCOL", 1015, ["Q12"], [14], "");
  ("NM", 1016, ["X5"], [-104], "");
  ("NM", 1033, ["X5"], [-40], "");
  ("NM", 1052, ["X5"], [-120], "");
  ("NM", 1063, ["X5"], [-56], "");
  ("NM", 1076, ["X5"], [8], "");
  ("NM", 1086, ["X5"], [88], "");
  ("NM", 1095, ["X5"], [-8], "");
  ("NM", 1114, ["X5"], [72], "");
  ("NM", 1126, ["X5"], [-24], "");
  ("NM", 1145, ["X5"], [56], "");
  ("NM", 1154, ["X5"], [40], "");
  ("NM", 1158, ["X5"], [-88], "");
  ("NM", 1171, ["X5"], [-72], "");
  ("NCOL", 1180, ["Q0"], [1], "");
  ("NCOL", 1182, ["Q1"], [3], "");
  ("NCOL", 1185, ["Q2"], [5], "");
  ("NCOL", 1187, ["Q3"], [7], "");
  ("NM", 1188, ["X5"], [40], "");
  ("NM", 1205, ["X5"], [24], "");
  ("NM", 1215, ["X5"], [168], "");
  ("NM", 1224, ["X5"], [152], "");
  ("NM", 1236, ["X5"], [136], "");
  ("NM", 1245, ["X5"], [120], "");
  ("NM", 1249, ["X5"], [56], "");
  ("NM", 1262, ["X5"], [72], "");
  ("NM", 1270, ["X5"], [88], "");
  ("NCOL", 1275, ["Q4"], [9], "");
  ("NCOL", 1278, ["Q5"], [11], "");
  ("NCOL", 1280, ["Q6"], [13], "");
  ("NCOL", 1282, ["Q7"], [15], "");
  ("NCR", 1290, ["Q8"], [0], "");
  ("NCR", 1294, ["Q9"], [8], "");
  ("NCR", 1299, ["Q0"], [1], "");
  ("NCR", 1303, ["Q4"], [9], "");
  ("NCR", 1307, ["Q13"], [2], "");
  ("NCR", 1311, ["Q10"], [10], "");
  ("NCR", 1316, ["Q1"], [3], "");
  ("NCR", 1320, ["Q5"], [11], "");
  ("NCR", 1324, ["Q14"], [4], "");
  ("NCR", 1328, ["Q11"], [12], "");
  ("NCR", 1333, ["Q2"], [5], "");
  ("NCR", 1337, ["Q6"], [13], "");
  ("NCR", 1341, ["Q15"], [6], "");
  ("NCR", 1345, ["Q12"], [14], "");
  ("NCR", 1354, ["Q3"], [7], "");
  ("NCR", 1356, ["Q7"], [15], "");
  ("NCR", 1360, ["Q8"], [0], "");
  ("NCR", 1364, ["Q9"], [8], "");
  ("NEND", 1364, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [46], "");
  ("NM", 1382, ["SP"], [0; 16], "");
  ("NM", 1384, ["SP"], [32; 48], "");
  ("NM", 1387, ["SP"], [64; 80], "");
  ("NM", 1389, ["SP"], [96; 112], "");
  ("NM", 1391, ["X0"], [128; 144], "");
  ("NM", 1393, ["X0"], [160; 176], "");
  ("NH", 1597, ["Q25"], [47; 0], "LIN");
  ("NH", 1597, ["Q16"], [47; 1], "LIN");
  ("NH", 1597, ["Q9"], [47; 2], "LIN");
  ("NH", 1597, ["Q10"], [47; 3], "LIN");
  ("NH", 1597, ["Q11"], [47; 4], "LIN");
  ("NH", 1597, ["Q12"], [47; 5], "LIN");
  ("NH", 1597, ["Q13"], [47; 6], "LIN");
  ("NH", 1597, ["Q14"], [47; 7], "LIN");
  ("NLIN28", 1597, [], [47], "");
  ("NS", 1618, ["X15"], [-112; -96], "");
  ("NS", 1620, ["X15"], [-80; -64], "");
  ("NS", 1622, ["X15"], [-48; -32], "");
  ("NS", 1624, ["X15"], [-16; 0], "");
  ("NS", 1627, ["X15"], [32; 48], "");
  ("NS", 1629, ["X15"], [64; 80], "");
  ("NS", 1631, ["X15"], [112; 128], "");
  ("NS", 1633, ["X15"], [144; 160], "");
  ("NH", 1707, ["Q0"], [48; 0], "LIN");
  ("NH", 1707, ["Q1"], [48; 1], "LIN");
  ("NH", 1707, ["Q2"], [48; 2], "LIN");
  ("NH", 1707, ["Q3"], [48; 3], "LIN");
  ("NH", 1707, ["Q4"], [48; 4], "LIN");
  ("NH", 1707, ["Q5"], [48; 5], "LIN");
  ("NH", 1707, ["Q6"], [48; 6], "LIN");
  ("NH", 1707, ["Q7"], [48; 7], "LIN");
  ("NLIN28", 1707, [], [48], "");
  ("NS", 1709, ["SP"], [128; 144], "");
  ("NS", 1711, ["SP"], [160; 176], "");
  ("NS", 1713, ["SP"], [192; 208], "");
  ("NS", 1715, ["SP"], [224; 240], "");
  ("NKEEP", 1715, [], [48; 47], "");
  ("NBEG", 1716, [], [48; 47; 0], "");
  ("NM", 1716, ["X15"], [-112], "");
  ("NM", 1733, ["X15"], [-48], "");
  ("NM", 1752, ["X15"], [0], "");
  ("NM", 1771, ["X15"], [80], "");
  ("NM", 1788, ["X15"], [-16], "");
  ("NM", 1807, ["X15"], [64], "");
  ("NM", 1820, ["X15"], [-32], "");
  ("NM", 1839, ["X15"], [48], "");
  ("NM", 1848, ["X15"], [32], "");
  ("NM", 1852, ["X15"], [-96], "");
  ("NM", 1865, ["X15"], [-80], "");
  ("NM", 1873, ["X15"], [-64], "");
  ("NCOL", 1878, ["Q8"], [0], "");
  ("NCOL", 1880, ["Q13"], [2], "");
  ("NCOL", 1882, ["Q14"], [4], "");
  ("NCOL", 1885, ["Q15"], [6], "");
  ("NM", 1886, ["X15"], [32], "");
  ("NM", 1911, ["X15"], [160], "");
  ("NM", 1928, ["X15"], [144], "");
  ("NM", 1941, ["X15"], [128], "");
  ("NM", 1949, ["X15"], [112], "");
  ("NM", 1953, ["X15"], [48], "");
  ("NM", 1966, ["X15"], [64], "");
  ("NM", 1975, ["X15"], [80], "");
  ("NCOL", 1980, ["Q9"], [8], "");
  ("NCOL", 1982, ["Q10"], [10], "");
  ("NCOL", 1984, ["Q11"], [12], "");
  ("NCOL", 1986, ["Q12"], [14], "");
  ("NM", 1987, ["X15"], [-104], "");
  ("NM", 2004, ["X15"], [-40], "");
  ("NM", 2023, ["X15"], [-120], "");
  ("NM", 2034, ["X15"], [-56], "");
  ("NM", 2046, ["X15"], [8], "");
  ("NM", 2057, ["X15"], [88], "");
  ("NM", 2065, ["X15"], [-8], "");
  ("NM", 2084, ["X15"], [72], "");
  ("NM", 2097, ["X15"], [-24], "");
  ("NM", 2116, ["X15"], [56], "");
  ("NM", 2125, ["X15"], [40], "");
  ("NM", 2129, ["X15"], [-88], "");
  ("NM", 2142, ["X15"], [-72], "");
  ("NCOL", 2151, ["Q0"], [1], "");
  ("NCOL", 2153, ["Q1"], [3], "");
  ("NCOL", 2155, ["Q2"], [5], "");
  ("NCOL", 2157, ["Q3"], [7], "");
  ("NM", 2159, ["X15"], [40], "");
  ("NM", 2175, ["X15"], [24], "");
  ("NM", 2186, ["X15"], [168], "");
  ("NM", 2194, ["X15"], [152], "");
  ("NM", 2207, ["X15"], [136], "");
  ("NM", 2216, ["X15"], [120], "");
  ("NM", 2220, ["X15"], [56], "");
  ("NM", 2233, ["X15"], [72], "");
  ("NM", 2241, ["X15"], [88], "");
  ("NCOL", 2246, ["Q4"], [9], "");
  ("NCOL", 2248, ["Q5"], [11], "");
  ("NCOL", 2250, ["Q6"], [13], "");
  ("NCOL", 2253, ["Q7"], [15], "");
  ("NCR", 2261, ["Q8"], [0], "");
  ("NCR", 2265, ["Q9"], [8], "");
  ("NCR", 2269, ["Q0"], [1], "");
  ("NCR", 2274, ["Q4"], [9], "");
  ("NCR", 2278, ["Q13"], [2], "");
  ("NCR", 2282, ["Q10"], [10], "");
  ("NCR", 2286, ["Q1"], [3], "");
  ("NCR", 2291, ["Q5"], [11], "");
  ("NCR", 2295, ["Q14"], [4], "");
  ("NCR", 2299, ["Q11"], [12], "");
  ("NCR", 2303, ["Q2"], [5], "");
  ("NCR", 2308, ["Q6"], [13], "");
  ("NCR", 2312, ["Q15"], [6], "");
  ("NCR", 2316, ["Q12"], [14], "");
  ("NCR", 2324, ["Q3"], [7], "");
  ("NCR", 2327, ["Q7"], [15], "");
  ("NCR", 2331, ["Q8"], [0], "");
  ("NCR", 2335, ["Q9"], [8], "");
  ("NEND", 2335, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [49], "");
  ("S32", 2363, ["X0"], [128; 0; 16], "");
  ("S32", 2365, ["X0"], [128; 32; 48], "");
  ("NOUT28", 2365, [], [0; 0], "X");
  ("S32", 2375, ["X0"], [128; 64; 80], "");
  ("S32", 2377, ["X0"], [128; 96; 112], "");
  ("NOUT28", 2377, [], [0; 64], "Y");
  ("NM", 2378, ["SP"], [128; 144], "");
  ("NM", 2381, ["SP"], [160; 176], "");
  ("NM", 2383, ["SP"], [192; 208], "");
  ("NM", 2385, ["SP"], [224; 240], "");
  ("NH", 2388, ["Q0"], [50; 0], "LIN");
  ("NH", 2390, ["Q1"], [50; 1], "LIN");
  ("NH", 2392, ["Q2"], [50; 2], "LIN");
  ("NH", 2394, ["Q3"], [50; 3], "LIN");
  ("NH", 2396, ["Q4"], [50; 4], "LIN");
  ("NH", 2398, ["Q5"], [50; 5], "LIN");
  ("NH", 2401, ["Q6"], [50; 6], "LIN");
  ("NH", 2403, ["Q7"], [50; 7], "LIN");
  ("NLIN28", 2403, [], [50], "");
  ("NBEG", 2404, [], [50; 47; 0], "");
  ("NM", 2404, ["X15"], [-112], "");
  ("NM", 2421, ["X15"], [-48], "");
  ("NM", 2440, ["X15"], [0], "");
  ("NM", 2459, ["X15"], [80], "");
  ("NM", 2476, ["X15"], [-16], "");
  ("NM", 2495, ["X15"], [64], "");
  ("NM", 2507, ["X15"], [-32], "");
  ("NM", 2526, ["X15"], [48], "");
  ("NM", 2535, ["X15"], [32], "");
  ("NM", 2539, ["X15"], [-96], "");
  ("NM", 2552, ["X15"], [-80], "");
  ("NM", 2560, ["X15"], [-64], "");
  ("NCOL", 2566, ["Q8"], [0], "");
  ("NCOL", 2568, ["Q13"], [2], "");
  ("NCOL", 2570, ["Q14"], [4], "");
  ("NCOL", 2572, ["Q15"], [6], "");
  ("NM", 2573, ["X15"], [32], "");
  ("NM", 2598, ["X15"], [160], "");
  ("NM", 2615, ["X15"], [144], "");
  ("NM", 2628, ["X15"], [128], "");
  ("NM", 2636, ["X15"], [112], "");
  ("NM", 2641, ["X15"], [48], "");
  ("NM", 2653, ["X15"], [64], "");
  ("NM", 2662, ["X15"], [80], "");
  ("NCOL", 2667, ["Q9"], [8], "");
  ("NCOL", 2669, ["Q10"], [10], "");
  ("NCOL", 2671, ["Q11"], [12], "");
  ("NCOL", 2673, ["Q12"], [14], "");
  ("NM", 2675, ["X15"], [-104], "");
  ("NM", 2691, ["X15"], [-40], "");
  ("NM", 2710, ["X15"], [-120], "");
  ("NM", 2721, ["X15"], [-56], "");
  ("NM", 2734, ["X15"], [8], "");
  ("NM", 2743, ["X15"], [88], "");
  ("NM", 2747, ["X15"], [-8], "");
  ("NM", 2756, ["X15"], [72], "");
  ("NM", 2762, ["X15"], [-24], "");
  ("NM", 2771, ["X15"], [56], "");
  ("NM", 2775, ["X15"], [40], "");
  ("NM", 2777, ["X15"], [-88], "");
  ("NM", 2783, ["X15"], [-72], "");
  ("NCOL", 2788, ["Q0"], [1], "");
  ("NCOL", 2789, ["Q1"], [3], "");
  ("NCOL", 2790, ["Q2"], [5], "");
  ("NCOL", 2791, ["Q3"], [7], "");
  ("NM", 2791, ["X15"], [40], "");
  ("NM", 2799, ["X15"], [24], "");
  ("NM", 2804, ["X15"], [168], "");
  ("NM", 2808, ["X15"], [152], "");
  ("NM", 2814, ["X15"], [136], "");
  ("NM", 2818, ["X15"], [120], "");
  ("NM", 2820, ["X15"], [56], "");
  ("NM", 2826, ["X15"], [72], "");
  ("NM", 2830, ["X15"], [88], "");
  ("NCOL", 2833, ["Q4"], [9], "");
  ("NCOL", 2834, ["Q5"], [11], "");
  ("NCOL", 2835, ["Q6"], [13], "");
  ("NCOL", 2836, ["Q7"], [15], "");
  ("NCR", 2840, ["Q8"], [0], "");
  ("NCR", 2842, ["Q9"], [8], "");
  ("NCR", 2844, ["Q0"], [1], "");
  ("NCR", 2846, ["Q4"], [9], "");
  ("NCR", 2848, ["Q13"], [2], "");
  ("NCR", 2850, ["Q10"], [10], "");
  ("NCR", 2852, ["Q1"], [3], "");
  ("NCR", 2854, ["Q5"], [11], "");
  ("NCR", 2856, ["Q14"], [4], "");
  ("NCR", 2858, ["Q11"], [12], "");
  ("NCR", 2860, ["Q2"], [5], "");
  ("NCR", 2862, ["Q6"], [13], "");
  ("NCR", 2864, ["Q15"], [6], "");
  ("NCR", 2866, ["Q12"], [14], "");
  ("NCR", 2870, ["Q3"], [7], "");
  ("NCR", 2871, ["Q7"], [15], "");
  ("NCR", 2873, ["Q8"], [0], "");
  ("NCR", 2875, ["Q9"], [8], "");
  ("NEND", 2875, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [51], "");
  ("S32", 2888, ["X0"], [128; 128; 144], "");
  ("S32", 2889, ["X0"], [128; 160; 176], "");
  ("NOUT28", 2889, [], [0; 128], "Z");
  ("S32", 2894, ["X0"], [128; 192; 208], "");
  ("S32", 2895, ["X0"], [128; 224; 240], "");
  ("NOUT28", 2895, [], [0; 192], "T")
];;

let c28_dbl_hints = [
  ("NM", 0, ["X0"], [0; 16], "");
  ("NM", 1, ["X0"], [32; 48], "");
  ("NM", 2, ["X0"], [64; 80], "");
  ("NM", 3, ["X0"], [96; 112], "");
  ("NH", 5, ["Q8"], [21; 0], "LIN");
  ("NH", 6, ["Q0"], [21; 1], "LIN");
  ("NH", 7, ["Q4"], [21; 2], "LIN");
  ("NH", 8, ["Q1"], [21; 3], "LIN");
  ("NH", 9, ["Q5"], [21; 4], "LIN");
  ("NH", 10, ["Q2"], [21; 5], "LIN");
  ("NH", 11, ["Q6"], [21; 6], "LIN");
  ("NH", 12, ["Q3"], [21; 7], "LIN");
  ("NLIN28", 12, [], [21], "");
  ("NBEG", 12, [], [21; 21; 1], "");
  ("NCOL", 104, ["Q12"], [0], "");
  ("NCOL", 104, ["Q13"], [8], "");
  ("NCOL", 104, ["Q14"], [2], "");
  ("NCOL", 104, ["Q15"], [10], "");
  ("NCOL", 104, ["Q16"], [4], "");
  ("NCOL", 104, ["Q17"], [12], "");
  ("NCOL", 104, ["Q19"], [6], "");
  ("NCOL", 104, ["Q18"], [14], "");
  ("NCOL", 188, ["Q0"], [1], "");
  ("NCOL", 188, ["Q1"], [9], "");
  ("NCOL", 188, ["Q2"], [3], "");
  ("NCOL", 188, ["Q3"], [11], "");
  ("NCOL", 188, ["Q4"], [5], "");
  ("NCOL", 188, ["Q5"], [13], "");
  ("NCOL", 188, ["Q7"], [7], "");
  ("NCOL", 188, ["Q6"], [15], "");
  ("NCR", 192, ["Q9"], [0], "");
  ("NCR", 194, ["Q10"], [8], "");
  ("NCR", 196, ["Q0"], [1], "");
  ("NCR", 198, ["Q1"], [9], "");
  ("NCR", 200, ["Q11"], [2], "");
  ("NCR", 202, ["Q12"], [10], "");
  ("NCR", 204, ["Q2"], [3], "");
  ("NCR", 206, ["Q3"], [11], "");
  ("NCR", 208, ["Q13"], [4], "");
  ("NCR", 210, ["Q14"], [12], "");
  ("NCR", 212, ["Q4"], [5], "");
  ("NCR", 214, ["Q5"], [13], "");
  ("NCR", 216, ["Q15"], [6], "");
  ("NCR", 218, ["Q16"], [14], "");
  ("NCR", 222, ["Q7"], [7], "");
  ("NCR", 223, ["Q6"], [15], "");
  ("NCR", 225, ["Q9"], [0], "");
  ("NCR", 227, ["Q8"], [8], "");
  ("NEND", 227, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8"; "Q1";
                 "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [22], "");
  ("NS", 236, ["SP"], [0; 16], "");
  ("NS", 237, ["SP"], [32; 48], "");
  ("NS", 238, ["SP"], [64; 80], "");
  ("NS", 239, ["SP"], [96; 112], "");
  ("NM", 239, ["X0"], [0; 16], "");
  ("NM", 240, ["X0"], [32; 48], "");
  ("NM", 241, ["X0"], [64; 80], "");
  ("NM", 242, ["X0"], [96; 112], "");
  ("NM", 243, ["X0"], [128; 144], "");
  ("NM", 244, ["X0"], [160; 176], "");
  ("NH", 250, ["Q4"], [23; 0], "LIN");
  ("NH", 251, ["Q0"], [23; 1], "LIN");
  ("NH", 252, ["Q5"], [23; 2], "LIN");
  ("NH", 253, ["Q1"], [23; 3], "LIN");
  ("NH", 254, ["Q6"], [23; 4], "LIN");
  ("NH", 255, ["Q2"], [23; 5], "LIN");
  ("NH", 256, ["Q7"], [23; 6], "LIN");
  ("NH", 257, ["Q3"], [23; 7], "LIN");
  ("NLIN28", 257, [], [23], "");
  ("NBEG", 257, [], [23; 23; 1], "");
  ("NCOL", 349, ["Q12"], [0], "");
  ("NCOL", 349, ["Q13"], [8], "");
  ("NCOL", 349, ["Q14"], [2], "");
  ("NCOL", 349, ["Q15"], [10], "");
  ("NCOL", 349, ["Q16"], [4], "");
  ("NCOL", 349, ["Q17"], [12], "");
  ("NCOL", 349, ["Q19"], [6], "");
  ("NCOL", 349, ["Q18"], [14], "");
  ("NCOL", 433, ["Q0"], [1], "");
  ("NCOL", 433, ["Q1"], [9], "");
  ("NCOL", 433, ["Q2"], [3], "");
  ("NCOL", 433, ["Q3"], [11], "");
  ("NCOL", 433, ["Q4"], [5], "");
  ("NCOL", 433, ["Q5"], [13], "");
  ("NCOL", 433, ["Q7"], [7], "");
  ("NCOL", 433, ["Q6"], [15], "");
  ("NCR", 437, ["Q9"], [0], "");
  ("NCR", 439, ["Q10"], [8], "");
  ("NCR", 441, ["Q0"], [1], "");
  ("NCR", 443, ["Q1"], [9], "");
  ("NCR", 445, ["Q11"], [2], "");
  ("NCR", 447, ["Q12"], [10], "");
  ("NCR", 449, ["Q2"], [3], "");
  ("NCR", 451, ["Q3"], [11], "");
  ("NCR", 453, ["Q13"], [4], "");
  ("NCR", 455, ["Q14"], [12], "");
  ("NCR", 457, ["Q4"], [5], "");
  ("NCR", 459, ["Q5"], [13], "");
  ("NCR", 461, ["Q15"], [6], "");
  ("NCR", 463, ["Q16"], [14], "");
  ("NCR", 467, ["Q7"], [7], "");
  ("NCR", 468, ["Q6"], [15], "");
  ("NCR", 470, ["Q9"], [0], "");
  ("NCR", 472, ["Q8"], [8], "");
  ("NEND", 472, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8"; "Q1";
                 "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [24], "");
  ("NM", 480, ["SP"], [0; 16], "");
  ("NM", 481, ["SP"], [32; 48], "");
  ("NM", 482, ["SP"], [64; 80], "");
  ("NM", 483, ["SP"], [96; 112], "");
  ("NH", 599, ["Q0"], [25; 0], "LIN");
  ("NH", 599, ["Q2"], [25; 1], "LIN");
  ("NH", 599, ["Q4"], [25; 2], "LIN");
  ("NH", 599, ["Q7"], [25; 3], "LIN");
  ("NH", 599, ["Q1"], [25; 4], "LIN");
  ("NH", 599, ["Q3"], [25; 5], "LIN");
  ("NH", 599, ["Q5"], [25; 6], "LIN");
  ("NH", 599, ["Q6"], [25; 7], "LIN");
  ("NLIN28", 599, [], [25], "");
  ("NS", 609, ["X4"], [-112; -96], "");
  ("NS", 610, ["X4"], [-80; -64], "");
  ("NS", 611, ["X4"], [-48; -32], "");
  ("NS", 612, ["X4"], [-16; 0], "");
  ("NS", 613, ["X4"], [32; 48], "");
  ("NS", 614, ["X4"], [64; 80], "");
  ("NS", 615, ["X4"], [112; 128], "");
  ("NS", 616, ["X4"], [144; 160], "");
  ("NH", 651, ["Q14"], [26; 0], "LIN");
  ("NH", 651, ["Q1"], [26; 1], "LIN");
  ("NH", 651, ["Q2"], [26; 2], "LIN");
  ("NH", 651, ["Q3"], [26; 3], "LIN");
  ("NH", 651, ["Q4"], [26; 4], "LIN");
  ("NH", 651, ["Q5"], [26; 5], "LIN");
  ("NH", 651, ["Q6"], [26; 6], "LIN");
  ("NH", 651, ["Q0"], [26; 7], "LIN");
  ("NLIN28", 651, [], [26], "");
  ("NS", 652, ["SP"], [128; 144], "");
  ("NS", 653, ["SP"], [160; 176], "");
  ("NS", 654, ["SP"], [192; 208], "");
  ("NS", 655, ["SP"], [224; 240], "");
  ("NKEEP", 655, [], [26; 25], "");
  ("NBEG", 655, [], [26; 25; 0], "");
  ("NM", 655, ["X4"], [-112], "");
  ("NM", 663, ["X4"], [-48], "");
  ("NM", 672, ["X4"], [0], "");
  ("NM", 681, ["X4"], [80], "");
  ("NM", 689, ["X4"], [-16], "");
  ("NM", 698, ["X4"], [64], "");
  ("NM", 704, ["X4"], [-32], "");
  ("NM", 713, ["X4"], [48], "");
  ("NM", 717, ["X4"], [32], "");
  ("NM", 719, ["X4"], [-96], "");
  ("NM", 725, ["X4"], [-80], "");
  ("NM", 729, ["X4"], [-64], "");
  ("NCOL", 732, ["Q7"], [0], "");
  ("NCOL", 733, ["Q12"], [2], "");
  ("NCOL", 734, ["Q13"], [4], "");
  ("NCOL", 735, ["Q15"], [6], "");
  ("NM", 735, ["X4"], [32], "");
  ("NM", 747, ["X4"], [160], "");
  ("NM", 755, ["X4"], [144], "");
  ("NM", 761, ["X4"], [128], "");
  ("NM", 765, ["X4"], [112], "");
  ("NM", 767, ["X4"], [48], "");
  ("NM", 773, ["X4"], [64], "");
  ("NM", 777, ["X4"], [80], "");
  ("NCOL", 780, ["Q8"], [8], "");
  ("NCOL", 781, ["Q9"], [10], "");
  ("NCOL", 782, ["Q10"], [12], "");
  ("NCOL", 783, ["Q11"], [14], "");
  ("NM", 783, ["X4"], [-104], "");
  ("NM", 791, ["X4"], [-40], "");
  ("NM", 800, ["X4"], [-120], "");
  ("NM", 805, ["X4"], [-56], "");
  ("NM", 811, ["X4"], [8], "");
  ("NM", 816, ["X4"], [88], "");
  ("NM", 820, ["X4"], [-8], "");
  ("NM", 829, ["X4"], [72], "");
  ("NM", 835, ["X4"], [-24], "");
  ("NM", 844, ["X4"], [56], "");
  ("NM", 848, ["X4"], [40], "");
  ("NM", 850, ["X4"], [-88], "");
  ("NM", 856, ["X4"], [-72], "");
  ("NCOL", 861, ["Q0"], [1], "");
  ("NCOL", 862, ["Q1"], [3], "");
  ("NCOL", 863, ["Q2"], [5], "");
  ("NCOL", 864, ["Q3"], [7], "");
  ("NM", 864, ["X4"], [40], "");
  ("NM", 872, ["X4"], [24], "");
  ("NM", 877, ["X4"], [168], "");
  ("NM", 881, ["X4"], [152], "");
  ("NM", 887, ["X4"], [136], "");
  ("NM", 891, ["X4"], [120], "");
  ("NM", 893, ["X4"], [56], "");
  ("NM", 899, ["X4"], [72], "");
  ("NM", 903, ["X4"], [88], "");
  ("NCOL", 906, ["Q4"], [9], "");
  ("NCOL", 907, ["Q5"], [11], "");
  ("NCOL", 908, ["Q6"], [13], "");
  ("NCOL", 909, ["Q14"], [15], "");
  ("NCR", 913, ["Q7"], [0], "");
  ("NCR", 915, ["Q8"], [8], "");
  ("NCR", 917, ["Q0"], [1], "");
  ("NCR", 919, ["Q4"], [9], "");
  ("NCR", 921, ["Q12"], [2], "");
  ("NCR", 923, ["Q9"], [10], "");
  ("NCR", 925, ["Q1"], [3], "");
  ("NCR", 927, ["Q5"], [11], "");
  ("NCR", 929, ["Q13"], [4], "");
  ("NCR", 931, ["Q10"], [12], "");
  ("NCR", 933, ["Q2"], [5], "");
  ("NCR", 935, ["Q6"], [13], "");
  ("NCR", 937, ["Q15"], [6], "");
  ("NCR", 939, ["Q11"], [14], "");
  ("NCR", 943, ["Q3"], [7], "");
  ("NCR", 944, ["Q14"], [15], "");
  ("NCR", 946, ["Q7"], [0], "");
  ("NCR", 948, ["Q8"], [8], "");
  ("NEND", 948, ["Q7"; "Q0"; "Q12"; "Q1"; "Q13"; "Q2"; "Q15"; "Q3"; "Q8"; "Q4";
                 "Q9"; "Q5"; "Q10"; "Q6"; "Q11"; "Q14"], [27], "");
  ("S32", 961, ["X0"], [128; 0; 16], "");
  ("S32", 962, ["X0"], [128; 32; 48], "");
  ("NOUT28", 962, [], [0; 0], "X");
  ("S32", 967, ["X0"], [128; 64; 80], "");
  ("S32", 968, ["X0"], [128; 96; 112], "");
  ("NOUT28", 968, [], [0; 64], "Y");
  ("NM", 968, ["SP"], [128; 144], "");
  ("NM", 969, ["SP"], [160; 176], "");
  ("NM", 970, ["SP"], [192; 208], "");
  ("NM", 971, ["SP"], [224; 240], "");
  ("NH", 973, ["Q0"], [28; 0], "LIN");
  ("NH", 974, ["Q1"], [28; 1], "LIN");
  ("NH", 975, ["Q2"], [28; 2], "LIN");
  ("NH", 976, ["Q3"], [28; 3], "LIN");
  ("NH", 977, ["Q4"], [28; 4], "LIN");
  ("NH", 978, ["Q5"], [28; 5], "LIN");
  ("NH", 979, ["Q6"], [28; 6], "LIN");
  ("NH", 980, ["Q7"], [28; 7], "LIN");
  ("NLIN28", 980, [], [28], "");
  ("NBEG", 980, [], [28; 25; 0], "");
  ("NM", 980, ["X4"], [-112], "");
  ("NM", 988, ["X4"], [-48], "");
  ("NM", 997, ["X4"], [0], "");
  ("NM", 1006, ["X4"], [80], "");
  ("NM", 1014, ["X4"], [-16], "");
  ("NM", 1023, ["X4"], [64], "");
  ("NM", 1029, ["X4"], [-32], "");
  ("NM", 1038, ["X4"], [48], "");
  ("NM", 1042, ["X4"], [32], "");
  ("NM", 1044, ["X4"], [-96], "");
  ("NM", 1050, ["X4"], [-80], "");
  ("NM", 1054, ["X4"], [-64], "");
  ("NCOL", 1057, ["Q8"], [0], "");
  ("NCOL", 1058, ["Q13"], [2], "");
  ("NCOL", 1059, ["Q14"], [4], "");
  ("NCOL", 1060, ["Q15"], [6], "");
  ("NM", 1060, ["X4"], [32], "");
  ("NM", 1072, ["X4"], [160], "");
  ("NM", 1080, ["X4"], [144], "");
  ("NM", 1086, ["X4"], [128], "");
  ("NM", 1090, ["X4"], [112], "");
  ("NM", 1092, ["X4"], [48], "");
  ("NM", 1098, ["X4"], [64], "");
  ("NM", 1102, ["X4"], [80], "");
  ("NCOL", 1105, ["Q9"], [8], "");
  ("NCOL", 1106, ["Q10"], [10], "");
  ("NCOL", 1107, ["Q11"], [12], "");
  ("NCOL", 1108, ["Q12"], [14], "");
  ("NM", 1108, ["X4"], [-104], "");
  ("NM", 1116, ["X4"], [-40], "");
  ("NM", 1125, ["X4"], [-120], "");
  ("NM", 1130, ["X4"], [-56], "");
  ("NM", 1136, ["X4"], [8], "");
  ("NM", 1141, ["X4"], [88], "");
  ("NM", 1145, ["X4"], [-8], "");
  ("NM", 1154, ["X4"], [72], "");
  ("NM", 1160, ["X4"], [-24], "");
  ("NM", 1169, ["X4"], [56], "");
  ("NM", 1173, ["X4"], [40], "");
  ("NM", 1175, ["X4"], [-88], "");
  ("NM", 1181, ["X4"], [-72], "");
  ("NCOL", 1186, ["Q0"], [1], "");
  ("NCOL", 1187, ["Q1"], [3], "");
  ("NCOL", 1188, ["Q2"], [5], "");
  ("NCOL", 1189, ["Q3"], [7], "");
  ("NM", 1189, ["X4"], [40], "");
  ("NM", 1197, ["X4"], [24], "");
  ("NM", 1202, ["X4"], [168], "");
  ("NM", 1206, ["X4"], [152], "");
  ("NM", 1212, ["X4"], [136], "");
  ("NM", 1216, ["X4"], [120], "");
  ("NM", 1218, ["X4"], [56], "");
  ("NM", 1224, ["X4"], [72], "");
  ("NM", 1228, ["X4"], [88], "");
  ("NCOL", 1231, ["Q4"], [9], "");
  ("NCOL", 1232, ["Q5"], [11], "");
  ("NCOL", 1233, ["Q6"], [13], "");
  ("NCOL", 1234, ["Q7"], [15], "");
  ("NCR", 1238, ["Q8"], [0], "");
  ("NCR", 1240, ["Q9"], [8], "");
  ("NCR", 1242, ["Q0"], [1], "");
  ("NCR", 1244, ["Q4"], [9], "");
  ("NCR", 1246, ["Q13"], [2], "");
  ("NCR", 1248, ["Q10"], [10], "");
  ("NCR", 1250, ["Q1"], [3], "");
  ("NCR", 1252, ["Q5"], [11], "");
  ("NCR", 1254, ["Q14"], [4], "");
  ("NCR", 1256, ["Q11"], [12], "");
  ("NCR", 1258, ["Q2"], [5], "");
  ("NCR", 1260, ["Q6"], [13], "");
  ("NCR", 1262, ["Q15"], [6], "");
  ("NCR", 1264, ["Q12"], [14], "");
  ("NCR", 1268, ["Q3"], [7], "");
  ("NCR", 1269, ["Q7"], [15], "");
  ("NCR", 1271, ["Q8"], [0], "");
  ("NCR", 1273, ["Q9"], [8], "");
  ("NEND", 1273, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [29], "");
  ("S32", 1286, ["X0"], [128; 128; 144], "");
  ("S32", 1287, ["X0"], [128; 160; 176], "");
  ("NOUT28", 1287, [], [0; 128], "Z");
  ("S32", 1292, ["X0"], [128; 192; 208], "");
  ("S32", 1293, ["X0"], [128; 224; 240], "");
  ("NOUT28", 1293, [], [0; 192], "T")
];;

(* ------------------------------------------------------------------------- *)
(* The hint-driven proof of the madd_scan subroutine of the non-alt comb:    *)
(* the radix-2^28 mixed addition (NEON, hint-driven) interleaved with the    *)
(* scalar scan of the next table entry (stepped by C28S_STEP_TAC). Needs     *)
(* scan28.ml, rep28.ml and the radix-2^28 hint machinery (nkeep.ml,          *)
(* linatom.ml).                                                              *)
(* ------------------------------------------------------------------------- *)

let c28_mtrace = ref false;;

(* the hints from position cur on, the instructions in between stepped by
   C28_MIXED_STEPS_TAC; stops at the last hint position *)
let C28_MHINTS_TAC execth cur hints =
  let steps a b =
    if b >= a then C28_MIXED_STEPS_TAC execth (a--b) else ALL_TAC in
  let rec go cur hs = match hs with
      [] -> ALL_TAC
    | (kind, pos, regs, ints, tag as h)::rest ->
        steps (cur + 1) pos THEN
        (fun gl -> if !c28_mtrace then
                     (Format.print_string(kind ^ " " ^ string_of_int pos);
                      Format.print_flush());
                   let t0 = Sys.time() in
                   let r = R56_HINT_TAC h gl in
                   if !c28_mtrace then
                     (Format.print_string
                        (Printf.sprintf " %.2f\n" (Sys.time() -. t0));
                      Format.print_flush());
                   r) THEN
        go pos rest in
  go cur hints;;

let c28_atoms s =
  map (fun i -> mk_var(s ^ string_of_int i, `:int32`)) (0--15);;

let C28_MS_START_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  (fun g -> c28s_bf_th := snd(find (fun (_,th) ->
      can (term_match [] `1 <= val(b:int64)`) (concl th)) (fst g));
            ALL_TAC g) THEN
  ENSURES_INIT_TAC "s0" THEN
  R28_DIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  R28_DIGITIZE_TAC "y_" `bignum_from_memory (word_add st (word 64),8) s0` THEN
  R28_DIGITIZE_TAC "z_" `bignum_from_memory (word_add st (word 128),8) s0` THEN
  R28_DIGITIZE_TAC "t_" `bignum_from_memory (word_add st (word 192),8) s0` THEN
  R28_DIGITIZE_TAC "sx_"
    `bignum_from_memory (word_add st (word 256),8) s0` THEN
  R28_DIGITIZE_TAC "sy_"
    `bignum_from_memory (word_add st (word 320),8) s0` THEN
  R28_DIGITIZE_TAC "sk_"
    `bignum_from_memory (word_add st (word 384),8) s0` THEN
  (fun g -> n28_stepcount := 0;
            r28_fes := [("X", c28_atoms "x_"); ("Y", c28_atoms "y_");
                        ("Z", c28_atoms "z_"); ("T", c28_atoms "t_");
                        ("SX", c28_atoms "sx_"); ("SY", c28_atoms "sy_");
                        ("SK", c28_atoms "sk_")];
            n28_reset(); r28_merged := []; s28_insts := []; r28_sinst := [];
            c28_keep := [];
            ALL_TAC g);;

(* the selection conjuncts first, then the bounds and congruences of the
   sum *)
let C28_MS_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let is_sel c =
    is_eq c &&
    (match rhs c with
       Comb(Comb(Comb(Const(("c28_selx"|"c28_selk"),_),_),_),_) -> true
     | Comb(Comb(Const("c448_sely",_),_),_) -> true
     | _ -> false) in
  let sels = filter is_sel (conjuncts w) in
  (SUBGOAL_THEN (list_mk_conj sels) (fun th -> REWRITE_TAC[th]) THENL
    [C28S_SEL_FINISH_TAC; R28_FINISH_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* The proofs of the subroutines madd_scan (2896 instructions, the ret       *)
(* last, hints up to 2895) and dbl (1294, hints up to 1293) from their       *)
(* hint lists.                                                               *)
(* ------------------------------------------------------------------------- *)

let C28_MADD_TAC execth hints =
  C28_MS_START_TAC THEN
  C28_MHINTS_TAC execth 0 hints THEN
  C28_MIXED_STEPS_TAC execth [2896] THEN
  ENSURES_FINAL_STATE_TAC THEN C28_MS_FINISH_TAC;;

let C28_DBL_START_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  R28_DIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  R28_DIGITIZE_TAC "y_" `bignum_from_memory (word_add st (word 64),8) s0` THEN
  R28_DIGITIZE_TAC "z_" `bignum_from_memory (word_add st (word 128),8) s0` THEN
  (fun g -> n28_stepcount := 0;
            r28_fes := [("X", c28_atoms "x_"); ("Y", c28_atoms "y_");
                        ("Z", c28_atoms "z_")];
            n28_reset(); r28_merged := []; s28_insts := []; r28_sinst := [];
            c28_keep := [];
            ALL_TAC g);;

let C28_DBL_TAC execth hints =
  C28_DBL_START_TAC THEN
  C28_MHINTS_TAC execth 0 hints THEN
  R28_STEPS_TAC execth [1294] THEN
  ENSURES_FINAL_STATE_TAC THEN R28_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The statements of the pieces of the non-alt comb proved separately (the   *)
(* code is a parameter mc) that are not in                                   *)
(* edwards448_scalarmulbase_common.ml: the neutral accumulator, the local    *)
(* subroutines select, madd_scan and dbl (radix 2^28, with the ret) and the  *)
(* conversion of X, Y, Z to radix 2^56.                                      *)
(* ------------------------------------------------------------------------- *)

let c28_neutral_goal mc = vsubst [mc,`mc:byte list`]
 `!st pc.
     nonoverlapping (word pc,68) (st,256)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st)
          (\s. read PC s = word(pc + 68) /\
               bignum_from_memory (st,8) s = 0 /\
               bignum_from_memory (word_add st (word 64),8) s = 1 /\
               bignum_from_memory (word_add st (word 128),8) s = 1 /\
               bignum_from_memory (word_add st (word 192),8) s = 0)
          (MAYCHANGE [PC; X4] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,256)])`;;

let C28_NEUTRAL_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--17) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let c28_to56_goal mc = vsubst [mc,`mc:byte list`]
 `!st x y z pc.
     nonoverlapping (word pc,384) (st,192)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
               r28_bounded 268437503 z)
          (\s. read PC s = word(pc + 384) /\
               r56_value(bignum_from_memory (st,8) s) = r28_value x /\
               r56_value(bignum_from_memory (word_add st (word 64),8) s) =
               r28_value y /\
               r56_value(bignum_from_memory (word_add st (word 128),8) s) =
               r28_value z /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,192)])`;;

let c28_select_goal mc = vsubst [mc,`mc:byte list`]
 `!st row tt bf nb pc returnaddress.
     nonoverlapping (word pc,5476) (st,512) /\
     nonoverlapping (row,6144) (st,512) /\
     1 <= val bf /\ val bf <= 32
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = row /\ read X2 s = bf /\
               read X3 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               read (memory :> bytes(row,6144)) s = tt)
          (\s. read PC s = returnaddress /\
               bignum_from_memory (word_add st (word 256),8) s =
               c28_selx tt (val bf - 1) nb /\
               bignum_from_memory (word_add st (word 320),8) s =
               c448_sely tt (val bf - 1) /\
               bignum_from_memory (word_add st (word 384),8) s =
               c28_selk tt (val bf - 1) nb)
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

let c28_madd_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer row tt bf nb x y z t sx sy sk pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,11584) (stackpointer,2144) /\
     nonoverlapping (word pc,11584) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960) /\
     nonoverlapping (row,6144) (st,512) /\
     nonoverlapping (row,6144) (stackpointer,2144) /\
     1 <= val bf /\ val bf <= 32
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X1 s = row /\ read X2 s = bf /\
               read X3 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               read (memory :> bytes(row,6144)) s = tt /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               bignum_from_memory (word_add st (word 256),8) s = sx /\
               bignum_from_memory (word_add st (word 320),8) s = sy /\
               bignum_from_memory (word_add st (word 384),8) s = sk /\
               r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
               r28_bounded 268437503 z /\ r28_bounded 268437503 t /\
               r28_bounded 536870910 sx /\ r28_bounded 268435455 sy /\
               r28_bounded 536870910 sk)
          (\s. read PC s = returnaddress /\
               r28_bounded 268437503 (bignum_from_memory (st,8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r28_value(bignum_from_memory (st,8) s)):int ==
                ((&(r28_value x) + &(r28_value y)) *
                 (&(r28_value sx) + &(r28_value sy)) -
                 (&(r28_value x) * &(r28_value sx) +
                  &(r28_value y) * &(r28_value sy))) *
                (&(r28_value z) - &(r28_value t) * &(r28_value sk)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r28_value z) + &(r28_value t) * &(r28_value sk)) *
                (&(r28_value y) * &(r28_value sy) -
                 &(r28_value x) * &(r28_value sx)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r28_value z) - &(r28_value t) * &(r28_value sk)) *
                (&(r28_value z) + &(r28_value t) * &(r28_value sk)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r28_value x) + &(r28_value y)) *
                 (&(r28_value sx) + &(r28_value sy)) -
                 (&(r28_value x) * &(r28_value sx) +
                  &(r28_value y) * &(r28_value sy))) *
                (&(r28_value y) * &(r28_value sy) -
                 &(r28_value x) * &(r28_value sx)))
               (mod &p_448) /\
               bignum_from_memory (word_add st (word 256),8) s =
               c28_selx tt (val bf - 1) nb /\
               bignum_from_memory (word_add st (word 320),8) s =
               c448_sely tt (val bf - 1) /\
               bignum_from_memory (word_add st (word 384),8) s =
               c28_selk tt (val bf - 1) nb)
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,512)])`;;

let c28_dbl_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,5176) (stackpointer,2144) /\
     nonoverlapping (word pc,5176) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
               r28_bounded 268437503 z)
          (\s. read PC s = returnaddress /\
               r28_bounded 268437503 (bignum_from_memory (st,8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r28_value(bignum_from_memory (st,8) s)):int ==
                ((&(r28_value x) + &(r28_value y)) pow 2 -
                 (&(r28_value x) pow 2 + &(r28_value y) pow 2)) *
                (&2 * &(r28_value z) pow 2 -
                 (&(r28_value x) pow 2 + &(r28_value y) pow 2)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r28_value x) pow 2 + &(r28_value y) pow 2) *
                (&(r28_value y) pow 2 - &(r28_value x) pow 2))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r28_value x) pow 2 + &(r28_value y) pow 2) *
                (&2 * &(r28_value z) pow 2 -
                 (&(r28_value x) pow 2 + &(r28_value y) pow 2)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r28_value x) + &(r28_value y)) pow 2 -
                 (&(r28_value x) pow 2 + &(r28_value y) pow 2)) *
                (&(r28_value y) pow 2 - &(r28_value x) pow 2))
               (mod &p_448))
          (MAYCHANGE [PC; X4] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,256)])`;;

(* the to56 limbs: lo + 2^28 * hi of a word with 32-bit halves lo, hi *)
let C28_TO56_LIMB = prove
 (`!x:int64.
     val(word_add (word_and x (word 4294967295))
                  (word_shl (word_ushr x 32) 28)) =
     val x MOD 2 EXP 32 + 2 EXP 28 * val x DIV 2 EXP 32`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(word_and x (word 4294967295):int64) = val x MOD 2 EXP 32 /\
                val(word_ushr x 32:int64) = val x DIV 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4294967295 = 2 EXP 32 - 1`;
                VAL_WORD_AND_MASK_WORD; VAL_WORD_USHR];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(x:int64) MOD 2 EXP 32 < 2 EXP 32 /\
                val(x:int64) DIV 2 EXP 32 < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN REWRITE_TAC[DIMINDEX_64] THEN
    SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; DIMINDEX_64] THEN
  SUBGOAL_THEN `(2 EXP 28 * val(x:int64) DIV 2 EXP 32) MOD 2 EXP 64 =
                2 EXP 28 * val x DIV 2 EXP 32`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let C28_TO56_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
    `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
    `bignum_from_memory (word_add st (word 128),8) s0` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `z:num`] THEN
  ARM_STEPS_TAC execth (1--96) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `r28_bounded k (bignum_of_wordlist l)`) (concl th)
    then CONV_RULE(REWR_CONV r28_bounded THENC
                   DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV THENC
                   DEPTH_CONV BIGDIGIT_WORDLIST_CONV) th else th) THEN
  REWRITE_TAC[r56_value; r28_value; r56_bounded] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV THENC
           DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[C28_TO56_LIMB] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    filter (fun th -> can (term_match [] `a /\ b`) (concl th) ||
                      can (term_match [] `x <= (n:num)`) (concl th))) THEN
  ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table of the non-alt comb: the points of                  *)
(* EDWARDS448_COMB_ENTRY_THM (x, y, k = d * x * y mod p_448 of each entry),  *)
(* with the 16 radix-2^28 limbs of each in the 32-bit halves of 8 words.     *)
(* ------------------------------------------------------------------------- *)

let c28_table_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,30720)) s = num_of_bytelist data
   ==> !m. m < 5
           ==> !idx. idx < 32
               ==> c28_entry
                    (group_zpow edwards448_group F_448
                       (edwards448_comb_entry m idx))
                    (read (memory :> bytes(word_add wpc
                             (word(6144 * (4 - m))),6144)) s)
                    idx`;;

let C28_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith ("C28_TABLE_TAC: read not found: " ^
                                  string_of_term tm)
    else failwith "C28_TABLE_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  REWRITE_TAC[c28_entry] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[c28_selx; c448_sely; c28_selk; c448_negw] THEN
  CONV_TAC(DEPTH_CONV C448_LIMB_READ_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[r28_value; r28_bounded; r28_digit; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(c448_table_entries ());;

(* From the table lemma, the selected entry of block m of a scalar word W
   (as C448_WIN_SEL). *)

let C28_WIN_SEL tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [t,`t:num`]
   `!s tab m W.
      read (memory :> bytes(tab,30720)) s = t /\ m < 5
      ==> c28_selrep
           (group_zpow edwards448_group F_448 (edwards448_comb_comb W m 14))
           (c28_selx (c448_win t m) (edwards448_comb_idx W m 14)
                     (edwards448_comb_neg W m 14),
            c448_sely (c448_win t m) (edwards448_comb_idx W m 14),
            c28_selk (c448_win t m) (edwards448_comb_idx W m 14)
                     (edwards448_comb_neg W m 14))` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `tab:int64`; t; `m:num`] C448_WIN_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (INST [`tab:int64`,`wpc:int64`] tableth)) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `edwards448_comb_idx W m 14`) THEN
  REWRITE_TAC[EDWARDS448_COMB_IDX_BOUND] THEN
  DISCH_THEN(MP_TAC o SPEC `edwards448_comb_neg W m 14` o
             MATCH_MP C28_SEL_LEMMA) THEN
  REWRITE_TAC[EDWARDS448_COMB_COMB_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main code of the non-alt comb (edwards448_scalarmulbase and, with the *)
(* clamping recode and the u-coordinate end, curve448_x448base), from the    *)
(* end of the prologue to the epilogue, with the radix-2^28 representations, *)
(* the neutral start (so five mixed additions in round 14) and the           *)
(* conversion of X, Y, Z to radix 2^56 before the end. The frame, relative   *)
(* to stackpointer = SP - 304, is that of edwards448_scalarmulbase_common.ml *)
(* (x0 = stackpointer + 816: ACC 816 ... 1008, SEL 1072 ... 1200, w at 1328, *)
(* res at 1400, the table pointer at 1408, the round counter at 1416, Z or X *)
(* in 7 words and its inverse at 1424) with the spills of the point          *)
(* operations at 304 ... 559 and their R-buffers at 1488 ... 2447.           *)
(* ------------------------------------------------------------------------- *)

type c28_config =
  { c28_cmc : thm;                        (* SPECL [pc; tables] mc *)
    c28_cexec : thm * thm option array;
    c28_xv : bool;                        (* the x448 variant *)
    c28_off : (string * int) list;        (* offsets in the main code *)
    c28_subs : int * int * int * int;     (* select, madd_scan, dbl, inverse *)
    c28_recode : thm * thm;
    c28_digits : (thm * thm) array;
    c28_neutral : thm * thm;
    c28_shiftw : thm * thm;
    c28_select : thm * thm;
    c28_madd : thm * thm;
    c28_dbl : thm * thm;
    c28_to56 : thm * thm;
    c28_tozinv : thm * thm;
    c28_final : thm * thm list;
    c28_winsel : thm;
    c28_endth : thm };;                   (* C448_AFFINE or C448_X448_FINAL *)

let c28_o cfg nm =
  try assoc nm cfg.c28_off with Failure _ -> failwith ("c28_o: " ^ nm);;

let c28_pco cfg nm = c448_pcp (c28_o cfg nm);;

let c28_accfact a =
  list_mk_comb(`c28_accrep`,[a;
                             c448_tuple (map c448_rd [816;880;944;1008])]);;

let c28_selfact jt m =
  list_mk_comb(`c28_selrep`,
   [c448_zpow (list_mk_comb(`edwards448_comb_comb`,
                            [c448_wt jt; mk_small_numeral m; `14`]));
    c448_tuple (map c448_rd [1072;1136;1200])]);;

let c28_table_t cfg = rand(lhand(fst(dest_imp(snd(strip_forall
                        (concl cfg.c28_winsel))))));;

let c28_mid cfg loop jj acc sel =
  mk_abs(`s:armstate`,
    list_mk_conj(c448_common loop (c28_table_t cfg) @
                 [mk_eq(c448_rd 1328,c448_wt jj)] @
                 (match acc with Some a -> [c28_accfact a] | None -> []) @
                 (match sel with Some(jt,m) -> [c28_selfact jt m]
                               | None -> [])));;

(* The loop invariant at the loop head and at the branch of iteration j,     *)
(* which does round 14 - (j + 1).                                            *)

let c28_pq cfg =
  list_mk_abs([`j:num`; `s:armstate`],
   mk_conj(list_mk_conj(c448_common true (c28_table_t cfg) @
                        [mk_eq(c448_rd 1328,c448_wt `j + 1`);
                         c28_accfact (c448_zpow (c448_accv `j:num` 0));
                         c28_selfact `j + 1` 4]),
           `read CF s <=> ~(j = 14)`));;

(* ------------------------------------------------------------------------- *)
(* The comb steps on the radix-2^28 representations.                         *)
(* ------------------------------------------------------------------------- *)

let C28_FIRST_STEP_W = prove
 (`!u x y z t sx sy sk x3 y3 z3 t3.
     c28_accrep (group_id edwards448_group) (x,y,z,t) /\
     c28_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP 0 * u) 4 14)) (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c28_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - 0) 4))
          (x3,y3,z3,t3)`,
  REWRITE_TAC[EXP; MULT_CLAUSES; SUB_0; EDWARDS448_COMB_ACC_FIRST_GROUP] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 14) =
    group_mul edwards448_group (group_id edwards448_group)
     (group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 14))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    REWRITE_TAC[C448_ZPOW_IN];
    MATCH_MP_TAC C28_ACCREP_MADD THEN
    MAP_EVERY EXISTS_TAC
     [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
    ASM_REWRITE_TAC[C448_ZPOW_IN; GROUP_ID]]);;

let C28_ADD_STEP_W = prove
 (`!u jj m x y z t sx sy sk x3 y3 z3 t3.
     jj <= 14 /\ m < 4 /\
     c28_accrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_acc u (14 - jj) (m + 1))) (x,y,z,t) /\
     c28_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP jj * u) m 14)) (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c28_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - jj) m))
          (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `14 - jj`] C448_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - jj) = jj` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  MP_TAC(SPECL [`u:num`; `14 - jj`;
                `m:num`] EDWARDS448_COMB_ACC_STEP_GROUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C28_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN]);;

let C28_ADD_TOP_W = prove
 (`!u j x y z t sx sy sk x3 y3 z3 t3.
     j < 14 /\
     c28_accrep
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0)))
      (x,y,z,t) /\
     c28_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP (j + 1) * u) 4 14)) (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c28_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - (j + 1)) 4)) (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `4`; `14 - (j + 1)`] C448_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - (j + 1)) = j + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  SUBGOAL_THEN `14 - j = (14 - (j + 1)) + 1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `14 - (j + 1)`] EDWARDS448_COMB_ACC_DOUBLE_GROUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C28_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN] THEN
  MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[C448_ZPOW_IN]);;

let C28_DOUBLE_STEP_W = prove
 (`!a x y z t x3 y3 z3 t3.
     c28_accrep (group_zpow edwards448_group F_448 a) (x,y,z,t) /\
     c28_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> c28_accrep
          (group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                      (group_zpow edwards448_group F_448 a))
          (x3,y3,z3,t3)`,
  MESON_TAC[C28_ACCREP_DBL; C448_ZPOW_IN]);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let C28_REP_BOUNDS_TAC (asl,w) =
  let ths = mapfilter (fun (_,th) ->
     let c = concl th in
     if can (term_match [] `c28_accrep P (x,y,z,w)`) c
     then GEN_REWRITE_RULE I [c28_accrep] th
     else if can (term_match [] `c28_selrep P (x,y,z)`) c
     then GEN_REWRITE_RULE I [c28_selrep] th
     else failwith "") asl in
  MAP_EVERY STRIP_ASSUME_TAC ths (asl,w);;

let c28_window_th cfg m =
  GEN `s:armstate`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`s:armstate`; `word tables:int64`; c28_table_t cfg;
               mk_small_numeral m] C448_WIN_READ)));;

let C28_WINDOW_TAC cfg m =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (c28_window_th cfg m));;

let C28_DIGIT_SIM_TAC cfg m nm wt n =
  let mc,th = cfg.c28_digits.(m) in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,c28_o cfg nm,mc,th)
   [`read SP s`; wt; `word tables:int64`; c28_pco cfg nm] n;;

let C28_SELECT_SIM_TAC cfg wt m n =
  let off,_,_,_ = cfg.c28_subs and mc,th = cfg.c28_select in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,off,mc,th)
   [`word_add stackpointer (word 816):int64`; `read X1 s`;
    `read (memory :> bytes(read X1 s,6144)) s`; `read X2 s`;
    c448_neg wt m; c448_pcp off; `read X30 s`] n;;

let C28_MADD_SIM_TAC cfg wt m n =
  let _,off,_,_ = cfg.c28_subs and mc,th = cfg.c28_madd in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,off,mc,th)
   ([`word_add stackpointer (word 816):int64`; `read SP s`; `read X1 s`;
     `read (memory :> bytes(read X1 s,6144)) s`; `read X2 s`;
     c448_neg wt m] @
    map c448_rd [816;880;944;1008;1072;1136;1200] @
    [c448_pcp off; `read X30 s`]) n;;

let C28_DBL_SIM_TAC cfg n =
  let _,_,off,_ = cfg.c28_subs and mc,th = cfg.c28_dbl in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,off,mc,th)
   ([`word_add stackpointer (word 816):int64`; `read SP s`] @
    map c448_rd [816;880;944] @
    [c448_pcp off; `read X30 s`]) n;;

(* After a selection into SEL (state sv) of block m of the scalar word wt:   *)
(* abbreviate the SEL reads as xu, yu, ku and add their representation       *)
(* (then drop the selection facts, which would rewrite xu, yu, ku back).     *)

let C28_SEL_REP_TAC cfg sv wt m =
  let mt = mk_small_numeral m in
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  C448_ABBREV_READS_TAC sv (c448_sel_names "u") THEN
  SUBGOAL_THEN
   (list_mk_comb(`c28_selrep`,
     [c448_zpow(list_mk_comb(`edwards448_comb_comb`,[wt; mt; `14`]));
      `(xu,yu,ku):num#num#num`]))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [sv; `word tables:int64`; mt; wt] cfg.c28_winsel) THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`xu:num`; `yu:num`; `ku:num`])));;

(* A selection segment: the digit code at nm, the call, the selection. *)

let C28_SEL_SEG_TAC cfg nm jsel msel =
  let wt = c448_wt jsel in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C28_DIGIT_SIM_TAC cfg msel nm wt 1 THEN
  C448_IDX_TAC wt msel THEN
  ARM_STEPS_TAC cfg.c28_cexec [2] THEN
  C28_WINDOW_TAC cfg msel THEN
  C28_SELECT_SIM_TAC cfg wt msel 3 THEN
  C28_SEL_REP_TAC cfg `s3:armstate` wt msel THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* A mixed addition segment: the digit code at nm (block msel of the word    *)
(* 2^jsel * u), the call, the addition of SEL (the lemma instance addth)     *)
(* with the scan of the next entry.                                          *)

let C28_MADD_SEG_TAC cfg nm jsel msel addth =
  let wt = c448_wt jsel in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  C28_REP_BOUNDS_TAC THEN
  C28_DIGIT_SIM_TAC cfg msel nm wt 1 THEN
  C448_IDX_TAC wt msel THEN
  ARM_STEPS_TAC cfg.c28_cexec [2] THEN
  C28_WINDOW_TAC cfg msel THEN
  C28_MADD_SIM_TAC cfg wt msel 3 THEN
  C28_SEL_REP_TAC cfg `s3:armstate` wt msel THEN
  C448_ABBREV_READS_TAC `s3:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c28_maddpost (xa,ya,za,wa) (xt,yt,kt) (xb,yb,zb,wb)`
  ASSUME_TAC THENL
   [REWRITE_TAC[c28_maddpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC addth THEN C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let c28_addth jj m =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL ([`u:num`; jj; mk_small_numeral m] @ c448_vars4 "a" @
           c448_vars3 "t" @ c448_vars4 "b") C28_ADD_STEP_W);;

let c28_topth =
  SPECL ([`u:num`; `j:num`] @ c448_vars4 "a" @ c448_vars3 "t" @
         c448_vars4 "b") C28_ADD_TOP_W;;

let c28_firstth =
  SPECL ([`u:num`] @ c448_vars4 "a" @ c448_vars3 "t" @ c448_vars4 "b")
        C28_FIRST_STEP_W;;

(* The neutral starting accumulator (0,1,1,0) (the SEL reads abbreviated so  *)
(* that the selection facts carry over).                                     *)

let C28_NEUTRAL_SEG_TAC cfg =
  let mc,th = cfg.c28_neutral in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_sel_names "t") THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,c28_o cfg "neutral",mc,th)
   [`word_add stackpointer (word 816):int64`; c28_pco cfg "neutral"] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C28_ACCREP_NEUTRAL];;

(* The doubling at the head of the loop body. *)

let C28_DBL_SEG_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  C28_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c28_cexec [1] THEN
  C28_DBL_SIM_TAC cfg 2 THEN
  C448_ABBREV_READS_TAC `s2:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c28_dblpost (xa,ya,za) (xb,yb,zb,wb)` ASSUME_TAC THENL
   [REWRITE_TAC[c28_dblpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL ([c448_accv `j:num` 0] @ c448_vars4 "a" @ c448_vars4 "b")
                C28_DOUBLE_STEP_W) THEN
  C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The doubling of the scalar word. *)

let C28_SHIFT_SEG_TAC cfg nm jj =
  let mc,th = cfg.c28_shiftw in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  MP_TAC(SPECL [jj; `u:num`] C448_SHIFT_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,c28_o cfg nm,mc,th)
   [`read SP s`; c448_wt jj; c28_pco cfg nm] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXP_ADD; EXP_1] THEN CONV_TAC NUM_RING;;

(* The scalar preparation and the table pointer (the prologue's last         *)
(* instruction, the str of the result pointer, then the recode, the adrp /   *)
(* add of the table address, its str and the add of x0).                     *)

let C28_INIT_TAC cfg =
  let mc,th = cfg.c28_recode in
  let roff = c28_o cfg "recode" in
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC cfg.c28_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,roff,mc,th)
   [`read SP s`; `scalar:int64`; `n:num`; c448_pcp roff] 2 THEN
  ARM_STEPS_TAC cfg.c28_cexec (3--4) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC cfg.c28_cexec (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES];;

let C28_COUNTER_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  MP_TAC(SPEC `j:num` C448_COUNTER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC cfg.c28_cexec (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_1] THEN
  ASM_ARITH_TAC;;

let C28_LOOPINIT_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  ARM_STEPS_TAC cfg.c28_cexec (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUB_0];;

(* Round 14 (before the loop): select block 4, the neutral accumulator,      *)
(* then five mixed additions (blocks 4, 3, 2, 1, 0 of round 14) each with    *)
(* the selection of the next entry (blocks 3, 2, 1, 0 of round 14 and block  *)
(* 4 of round 13, after the shift of w).                                     *)

let C28_ROUND14_TAC cfg =
  let z = `0` and z1 = `0 + 1` in
  let zp jj m = c448_zpow (c448_accv jj m) in
  ENSURES_SEQUENCE_TAC (c28_pco cfg "neutral")
   (c28_mid cfg false z None (Some(z,4))) THEN
  CONJ_TAC THENL [C28_SEL_SEG_TAC cfg "digit4_1" z 4; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit3_1")
   (c28_mid cfg false z (Some `group_id edwards448_group`) (Some(z,4))) THEN
  CONJ_TAC THENL [C28_NEUTRAL_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit2_1")
   (c28_mid cfg false z (Some(zp z 4)) (Some(z,3))) THEN
  CONJ_TAC THENL
   [C28_MADD_SEG_TAC cfg "digit3_1" z 3 c28_firstth; ALL_TAC] THEN
  MAP_EVERY (fun (m,nm,nxt) ->
    ENSURES_SEQUENCE_TAC (c28_pco cfg nxt)
     (c28_mid cfg false z (Some(zp z m)) (Some(z,m - 1))) THEN
    CONJ_TAC THENL
     [C28_MADD_SEG_TAC cfg nm z (m - 1) (c28_addth z m); ALL_TAC])
   [3,"digit2_1","digit1_1"; 2,"digit1_1","digit0_1";
    1,"digit0_1","shiftw_1"] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit4_2")
   (c28_mid cfg false z1 (Some(zp z 1)) (Some(z,0))) THEN
  CONJ_TAC THENL [C28_SHIFT_SEG_TAC cfg "shiftw_1" z; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "loopinit")
   (c28_mid cfg false z1 (Some(zp z 0)) (Some(z1,4))) THEN
  CONJ_TAC THENL
   [C28_MADD_SEG_TAC cfg "digit4_2" z1 4 (c28_addth z 0); ALL_TAC] THEN
  C28_LOOPINIT_TAC cfg;;

(* The loop body: iteration j does round 14 - (j + 1). *)

let C28_BODY_TAC cfg =
  let jj = `j + 1` and jj1 = `(j + 1) + 1` in
  let zp jj m = c448_zpow (c448_accv jj m) in
  let a = zp `j:num` 0 in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit3_2")
   (c28_mid cfg true jj
     (Some(list_mk_comb(`group_mul edwards448_group`,[a;a])))
       (Some(jj,4))) THEN
  CONJ_TAC THENL [C28_DBL_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit2_2")
   (c28_mid cfg true jj (Some(zp jj 4)) (Some(jj,3))) THEN
  CONJ_TAC THENL [C28_MADD_SEG_TAC cfg "digit3_2" jj 3 c28_topth; ALL_TAC] THEN
  MAP_EVERY (fun (m,nm,nxt) ->
    ENSURES_SEQUENCE_TAC (c28_pco cfg nxt)
     (c28_mid cfg true jj (Some(zp jj m)) (Some(jj,m - 1))) THEN
    CONJ_TAC THENL
     [C28_MADD_SEG_TAC cfg nm jj (m - 1) (c28_addth jj m); ALL_TAC])
   [3,"digit2_2","digit1_2"; 2,"digit1_2","digit0_2";
    1,"digit0_2","shiftw_2"] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit4_3")
   (c28_mid cfg true jj1 (Some(zp jj 1)) (Some(jj,0))) THEN
  CONJ_TAC THENL [C28_SHIFT_SEG_TAC cfg "shiftw_2" jj; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c28_pco cfg "backedge")
   (c28_mid cfg true jj1 (Some(zp jj 0)) (Some(jj1,4))) THEN
  CONJ_TAC THENL
   [C28_MADD_SEG_TAC cfg "digit4_3" jj1 4 (c28_addth jj 0); ALL_TAC] THEN
  C28_COUNTER_TAC cfg;;

let C28_BACKEDGE_TAC cfg =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC cfg.c28_cexec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The common start of the exit: X, Y, Z to radix 2^56 (as xc, yc, zc),      *)
(* then the inversion of the 7-word reduction zw of Z (X for x448) into zi   *)
(* at sp + 1424, then x0 := sp + 816.                                        *)

(* Restate the accumulator's facts on the radix-2^56 values: rewrite the     *)
(* assumptions with r28_value xa = r56_value xc (and the same for y, z).     *)

let C28_TO56_FLIP_TAC : tactic = fun (asl,w as gl) ->
  let is_flip th =
    let c = concl th in
    is_eq c &&
    (match lhs c, rhs c with
       Comb(Const("r56_value",_),Var(_,_)),
       Comb(Const("r28_value",_),Var(_,_)) -> true
     | _ -> false) in
  let eqs = map (GSYM o snd) (filter (is_flip o snd) asl) in
  if length eqs <> 3 then failwith "C28_TO56_FLIP_TAC" else
  RULE_ASSUM_TAC(REWRITE_RULE eqs) gl;;

let C28_EXIT_INV_TAC cfg =
  let _,_,_,ioff = cfg.c28_subs and mc,th = cfg.c28_tozinv
  and cmc,cth = cfg.c28_to56 in
  let zc = if cfg.c28_xv then `xc:num` else `zc:num` in
  REWRITE_TAC[ARITH_RULE `14 - 14 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C28_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c28_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,c28_o cfg "to56",cmc,cth)
   [`read X0 s`; `xa:num`; `ya:num`; `za:num`; c28_pco cfg "to56"] 2 THEN
  C448_ABBREV_READS_TAC `s2:armstate` ["xc",816; "yc",880; "zc",944] THEN
  C28_TO56_FLIP_TAC THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,c28_o cfg "tozinv",mc,th)
   [`read SP s`; `read X0 s`; zc; c28_pco cfg "tozinv"] 3 THEN
  ABBREV_TAC `zw = read (memory :> bytes
    (word_add stackpointer (word 1424),8 * 7)) s3` THEN
  ARM_STEPS_TAC cfg.c28_cexec (4--6) THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,ioff,bignum_inv_p448_mc,
    BIGNUM_INV_P448_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `zw:num`; c448_pcp ioff; `read SP s`;
    `read X30 s`] 7 THEN
  ABBREV_TAC `zi = if p_448 divides zw then 0 else inverse_mod p_448 zw` THEN
  ARM_STEPS_TAC cfg.c28_cexec [8];;

(* The ed end: (x,y) = (X / Z, Y / Z) into res and res + 56. *)

let C28_EXIT_END_TAC cfg =
  let fmc,fths = cfg.c28_final in
  let fmul = el 0 fths and fto7a = el 1 fths and fto7b = el 2 fths in
  let foff = c28_o cfg "final" in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,foff,fmc,fmul)
   [`read SP s`; `read X0 s`; `xc:num`; `yc:num`; `zi:num`; `res:int64`;
    c448_pcp foff] 9 THEN
  ABBREV_TAC `xz = read (memory :> bytes
    (word_add stackpointer (word 496),8 * 8)) s9` THEN
  ABBREV_TAC `yz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s9` THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,foff,fmc,fto7a)
   [`read SP s`; `xz:num`; `res:int64`; c448_pcp foff] 10 THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,foff,fmc,fto7b)
   [`read SP s`; `yz:num`; `res:int64`; c448_pcp foff] 11 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  C448_FINAL_GROUP_TAC `n:num` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC cfg.c28_endth THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value xc`; `r56_value yc`; `r56_value zc`; `r28_value wa`;
    `zw:num`] THEN
  ASM_REWRITE_TAC[];;

(* The x448 end: (Y / X)^2 into res. *)

let C28_XEXIT_END_TAC cfg =
  let fmc,fths = cfg.c28_final in
  let fmul = el 0 fths and fto7 = el 1 fths in
  let foff = c28_o cfg "final" in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,foff,fmc,fmul)
   [`read SP s`; `read X0 s`; `yc:num`; `zi:num`; `res:int64`;
    c448_pcp foff] 9 THEN
  ABBREV_TAC `tz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s9` THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c28_cmc,cfg.c28_cexec,foff,fmc,fto7)
   [`read SP s`; `tz:num`; `res:int64`; c448_pcp foff] 10 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  C448_FINAL_GROUP_TAC `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC cfg.c28_endth THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value xc`; `r56_value yc`; `r56_value zc`; `r28_value wa`;
    `zw:num`] THEN
  ASM_REWRITE_TAC[];;

let C28_EXIT_TAC cfg = C28_EXIT_INV_TAC cfg THEN C28_EXIT_END_TAC cfg;;

let C28_XEXIT_TAC cfg = C28_EXIT_INV_TAC cfg THEN C28_XEXIT_END_TAC cfg;;

(* The main theorem. *)

let C28_OPEN_TAC cfg =
  let k = if cfg.c28_xv then `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)`
          else `n:num` in
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; GSYM SEQ_ASSOC;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,k),`2 EXP 448`))
  ASSUME_TAC THENL
   [REWRITE_TAC[C448_CLAMP_BOUND] THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 EXP 448 = 2 EXP (64 * 7)`];
    ALL_TAC] THEN
  ABBREV_TAC (mk_eq(`u:num`,mk_comb(`edwards448_comb_u`,k))) THEN
  SUBGOAL_THEN `u < 2 EXP 450` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC EDWARDS448_COMB_U_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let C28_PRE_TAC cfg =
  ENSURES_SEQUENCE_TAC (c28_pco cfg "digit4_1")
   (c28_mid cfg false `0` None None) THEN
  CONJ_TAC THENL [C28_INIT_TAC cfg; C28_ROUND14_TAC cfg];;

let C28_DRIVER_TAC cfg bldth =
  C28_OPEN_TAC cfg THEN
  REWRITE_TAC[bldth] THEN
  ENSURES_WHILE_PUP_TAC `14` (c28_pco cfg "loop")
   (c448_pcp (c28_o cfg "backedge" + 12)) (c28_pq cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; C28_PRE_TAC cfg; C28_BODY_TAC cfg; C28_BACKEDGE_TAC cfg;
    if cfg.c28_xv then C28_XEXIT_TAC cfg else C28_EXIT_TAC cfg];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the local subroutines of the non-alt   *)
(* comb (select, madd_scan and dbl; proved by PROVE_SAFETY_SPEC_TAC). The    *)
(* point operations use the 256 bytes at SP and the R-buffers at SP + 1184   *)
(* ... SP + 2143, which are disjoint from the 512 bytes at X0 = SP + 512.    *)
(* ------------------------------------------------------------------------- *)

let c28_select_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st row pc returnaddress.
     nonoverlapping (word pc,5476) (st,512) /\
     nonoverlapping (row,6144) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = row /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st row pc returnaddress /\
                  memaccess_inbounds e2 [st,512; row,6144] [st,512]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

let c28_madd_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer row pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,11584) (stackpointer,2144) /\
     nonoverlapping (word pc,11584) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960) /\
     nonoverlapping (row,6144) (st,512) /\
     nonoverlapping (row,6144) (stackpointer,2144)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X1 s = row /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer row pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; stackpointer,2144; row,6144]
                    [st,512; stackpointer,2144]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,512)])`;;

let c28_dbl_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,5176) (stackpointer,2144) /\
     nonoverlapping (word pc,5176) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; stackpointer,2144]
                    [st,512; stackpointer,2144]))
          (MAYCHANGE [PC; X4] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,256)])`;;

(* ------------------------------------------------------------------------- *)
(* The main safety proof, with the machinery of                              *)
(* edwards448_scalarmulbase_common.ml (C448_SAFE_BODY_TAC and the callee     *)
(* simulations) on a c448_config made from the c28_config: rl and fl are the *)
(* numbers of instructions of the recoding and of the final conversion.      *)
(* Before the loop: the recoding, the table address, the first selection,    *)
(* the neutral accumulator and five mixed additions; after it: to56 (96      *)
(* instructions), tozinv (44), the inversion, the final code.                *)
(* ------------------------------------------------------------------------- *)

let c28_c448cfg cfg =
  { c448_cmc = cfg.c28_cmc; c448_cexec = cfg.c28_cexec;
    c448_xv = cfg.c28_xv; c448_sh = 0; c448_subs = cfg.c28_subs;
    c448_recode = cfg.c28_recode; c448_digits = cfg.c28_digits;
    c448_initacc = cfg.c28_neutral; c448_shiftw = cfg.c28_shiftw;
    c448_select = cfg.c28_select; c448_madd = cfg.c28_madd;
    c448_dbl = cfg.c28_dbl; c448_tozinv = cfg.c28_tozinv;
    c448_final = cfg.c28_final; c448_winsel = cfg.c28_winsel;
    c448_endth = cfg.c28_endth };;

let C28_SAFE_SETUP_TAC cfg (selsafe,maddsafe,dblsafe) bldth =
  ASSUME_CALLEE_SAFETY_TAILED_TAC selsafe "H_SELECT" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC maddsafe "H_MADD" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC dblsafe "H_DBL" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC BIGNUM_INV_P448_SUBROUTINE_SAFE "H_INV" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_post scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 14 (f_ev_body scalar res tables pc stackpointer))
            (f_ev_pre scalar res tables pc stackpointer))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ALL; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bldth] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `14` (c28_pco cfg "loop") (c28_pco cfg "to56")
    c448_safe_inv THEN
  REPEAT CONJ_TAC;;

let C28_SAFE_PRE_TAC cfg rl =
  let ccfg = c28_c448cfg cfg and ex = cfg.c28_cexec in
  let k = rl - 75 in
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--(76+k)) THEN
  ARM_STEPS_TAC ex ((77+k)--(78+k)) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC ex ((79+k)--(101+k)) THEN
  C448_SELECT_SAFETY_TAC ccfg (102+k) THEN
  ARM_STEPS_TAC ex ((103+k)--(140+k)) THEN
  C448_MADD_SAFETY_TAC ccfg (141+k) THEN
  ARM_STEPS_TAC ex ((142+k)--(162+k)) THEN
  C448_MADD_SAFETY_TAC ccfg (163+k) THEN
  ARM_STEPS_TAC ex ((164+k)--(184+k)) THEN
  C448_MADD_SAFETY_TAC ccfg (185+k) THEN
  ARM_STEPS_TAC ex ((186+k)--(206+k)) THEN
  C448_MADD_SAFETY_TAC ccfg (207+k) THEN
  ARM_STEPS_TAC ex ((208+k)--(245+k)) THEN
  C448_MADD_SAFETY_TAC ccfg (246+k) THEN
  ARM_STEPS_TAC ex ((247+k)--(248+k)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_SUB_0] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let C28_SAFE_POST_TAC cfg fl =
  let ccfg = c28_c448cfg cfg and ex = cfg.c28_cexec in
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex (1--143) THEN C448_INV_SAFETY_TAC ccfg 144 THEN
  ARM_STEPS_TAC ex (145--(145+fl)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let C28_SAFE_TAC cfg safeths bldth rl fl =
  C28_SAFE_SETUP_TAC cfg safeths bldth THENL
   [ARITH_TAC; C28_SAFE_PRE_TAC cfg rl;
    C448_SAFE_BODY_TAC (c28_c448cfg cfg); C28_SAFE_POST_TAC cfg fl];;
