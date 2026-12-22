(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof support for the ARM curve448 code doing its field arithmetic in     *)
(* radix 2^28 (16 limbs, not necessarily reduced, as 32-bit words), with     *)
(* scalar instructions on two limbs at a time in the two 32-bit halves of    *)
(* 64-bit registers and with NEON instructions on pairs of field elements,   *)
(* loaded by                                                                 *)
(*                                                                           *)
(*   arm/proofs/curve448_x448.ml                                             *)
(*                                                                           *)
(* It extends the support of arm/proofs/utils/p448_radix56.ml (the hints,    *)
(* the radix-2^56 field operations and the NEON radix-2^28 pair operations)  *)
(* with hints for the scalar radix-2^28 multiplications and squarings        *)
(* (golden-ratio Karatsuba on 16 limbs), memory at 32-bit granularity,       *)
(* the canonical forms of the packed 64-bit values, and the field elements   *)
(* in memory with their values and limb bounds.                              *)
(* ========================================================================= *)

needs "arm/proofs/utils/p448_radix56.ml";;

(* ========================================================================= *)
(* Scalar radix-2^28 kernels: golden-ratio Karatsuba on the halves (limbs    *)
(* 0..7 and 8..15) with the column values                                    *)
(*                                                                           *)
(*   z_j     = p_j + q_j + r_{j+8} - p_{j+8}                                 *)
(*   z_{j+8} = r_j - p_j + q_{j+8} + r_{j+8}          (j = 0..7)             *)
(*                                                                           *)
(* for p, q, r the column sums of X0 Y0, X1 Y1 and (X0 + X1)(Y0 + Y1).       *)
(* Column polynomials over the 16 limbs of each operand (all coefficients    *)
(* are positive after cancellation) and the kernel lemmas                    *)
(*                                                                           *)
(*   N_0 = z0 /\ ... /\ N_15 = z15 ==> (Z == X * Y) (mod &p_448).            *)
(* ========================================================================= *)

(* monomials ((i, j), c): c * x_i * y_j over 16-limb operands; for sqr the
   pairs are normalized to i <= j *)
let s28_colpolys sq =
  let add acc m c =
    let m = if sq && fst m > snd m then (snd m, fst m) else m in
    let c0 = try assoc m acc with Failure _ -> num_0 in
    (m, c0 +/ c) :: filter (fun (m', _) -> m' <> m) acc in
  let prod lo_a lo_b c sg acc =
    (* the column c of (x part a) * (y part b): part 0 = limbs 0..7, 1 = 8..15,
       2 = the sum of both halves *)
    let acc = ref acc in
    for a = 0 to 7 do
      let b = c - a in
      if 0 <= b && b <= 7 then
        let xs = if lo_a = 2 then [a; 8 + a] else [8 * lo_a + a]
        and ys = if lo_b = 2 then [b; 8 + b] else [8 * lo_b + b] in
        do_list (fun i -> do_list (fun j ->
                   acc := add !acc (i, j) (Num.num_of_int sg)) ys) xs
    done;
    !acc in
  let p c sg acc = prod 0 0 c sg acc
  and q c sg acc = prod 1 1 c sg acc
  and r c sg acc = prod 2 2 c sg acc in
  let col k =
    let j = k mod 8 in
    let acc =
      if k < 8 then r (j + 8) 1 (p (j + 8) (-1) (q j 1 (p j 1 [])))
      else r (j + 8) 1 (q (j + 8) 1 (p j (-1) (r j 1 []))) in
    sort (fun (m1, _) (m2, _) ->
          m1 < m2) (filter (fun (_, c) -> not (c =/ num_0)) acc) in
  let cols = map col (0--15) in
  if exists (exists (fun (_, c) -> c </ num_0)) cols
  then failwith "s28_colpolys: negative coefficient" else cols;;

let s28_mul_cols = s28_colpolys false;;
let s28_sqr_cols = s28_colpolys true;;

let s28_kernel_lemma sq =
  let cols = if sq then s28_sqr_cols else s28_mul_cols in
  let nv s i = mk_var(s ^ string_of_int i, `:num`) in
  let xv = map (nv "x") (0--15) and yv = map (nv "y") (0--15)
  and zv = map (nv "z") (0--15) in
  let ys = if sq then xv else yv in
  let hyps = map2 (fun p z -> mk_eq(n28_polyterm p xv ys, z)) cols zv in
  let xi = fe28_intv xv and yi = fe28_intv ys in
  let rr = if sq then mk_comb(mk_comb(`(pow):int->num->int`, xi), `2`)
           else imul xi yi in
  let cc = mk_cong448 (fe28_intv zv) rr in
  let ix = map (fun v -> mk_comb(`(&):num->int`, v)) xv
  and iy = map (fun v -> mk_comb(`(&):num->int`, v)) ys in
  let wit = n28_witness sq cols ix iy in
  let gl = list_mk_forall(xv @ (if sq then [] else yv) @ zv,
                          mk_imp(list_mk_conj hyps, cc)) in
  prove(gl,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC(map GSYM (CONJUNCTS th))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC wit THEN
    REWRITE_TAC[P448_INT] THEN CONV_TAC INT_RING);;

let S28_MUL_LEMMA = time s28_kernel_lemma false;;
let S28_SQR_LEMMA = time s28_kernel_lemma true;;

(* ========================================================================= *)
(* Memory at 32-bit granularity for radix-2^28 data (16 limbs as 32-bit      *)
(* words): every fact about radix-2^28 data in memory is a bytes32 fact.     *)
(* "M32" (before a 64- or 128-bit load) merges the bytes32 facts of the      *)
(* loaded words into a transient bytes64 / bytes128 fact (a word_join of     *)
(* the 32-bit values, missing words named by fresh variables); "S32"         *)
(* (after a 64- or 128-bit store) replaces the stored fact by its bytes32    *)
(* facts.                                                                    *)
(* ========================================================================= *)

let r28_ty32 = `:int32` and r28_ty64 = `:int64` and r28_ty128 = `:int128`;;

let r28_read32 s a =
  subst [a, `a:int64`; s, `s:armstate`] `read (memory :> bytes32 a) s`;;
let r28_readn size s a =
  let pat = if size = 64 then `read (memory :> bytes64 a) s`
            else if size = 128 then `read (memory :> bytes128 a) s`
            else failwith "r28_readn" in
  subst [a, `a:int64`; s, `s:armstate`] pat;;

(* the value v of a fact read (memory :> bytesN a) s = v (any N), by address *)
let r28_memfact asl size a =
  let ok th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const(c,_),a'))),_)),_) ->
        c = (if size = 32 then "bytes32" else if size = 64 then "bytes64"
             else "bytes128") && (a' = a || r56_norm_addr a' = a)
    | _ -> false in
  snd(find (fun (_,th) -> ok th) asl);;

let r28_slack = ref 0;;

(* name the current bytes32 value at a by a fresh variable if there is no
   fact about it (the slack words of an R-buffer) *)
let R28_NAME_SLACK32_TAC a : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let tm = r28_read32 s a in
  if n28_has_fact asl tm then ALL_TAC gl else
  (r28_slack := !r28_slack + 1;
   let v = mk_var("r28slack_" ^ string_of_int !r28_slack, r28_ty32) in
   NAME_TERM_TAC v tm gl);;

(* the (size, address) of a wide memory fact read (memory :> bytesN a) s = v *)
let r28_wide_key th =
  match concl th with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),
           Comb(Const(c,_),a))),_)),_) when c = "bytes64" || c = "bytes128" ->
      Some((if c = "bytes64" then 64 else 128), a)
  | _ -> None;;

(* transient merged facts (removed at the next merge), by size and address *)
let r28_merged = ref ([] : (int * term) list);;

let R28_M32_TAC base size offs : tactic = fun (asl,w as gl) ->
  let bv = get_reg_asl asl base in
  let addrs = map (n28_addr bv) offs in
  let n = if size = 64 then 1 else if size = 128 then 2
          else failwith "R28_M32_TAC: size" in
  let merge a : tactic = fun (asl,w as gl) ->
    let s = rand w in
    let tm = r28_readn size s a in
    let th = READ_MEMORY_MERGE_CONV n tm in
    let reads = find_terms (fun t -> match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes32",_),_))),_) -> true
      | _ -> false) (rhs(concl th)) in
    let facts = map (fun r ->
        try snd(find (fun (_,th) -> let c = concl th in
                      is_eq c && lhs c = r) asl)
        with Failure _ ->
          failwith ("R28_M32_TAC: no fact for " ^ string_of_term r))
      reads in
    let th' = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV facts)) th in
    r28_merged := (size, a) :: !r28_merged;
    ASSUME_TAC th' gl in
  let one a : tactic =
    let subs = map (fun k -> n28_addr a (4 * k)) (0--(size / 32 - 1)) in
    MAP_EVERY R28_NAME_SLACK32_TAC subs THEN merge a in
  let old = !r28_merged in
  r28_merged := [];
  (FILTER_ASSUM_TAC (fun th -> match r28_wide_key th with
                                 Some k -> not (mem k old) | None -> true) THEN
   MAP_EVERY one addrs) gl;;

(* 32-bit components of stored values: subwords of joins, of 64-bit words
   below 2^32 (the high half is 0), of zero extensions *)
let R28_HI32_ZERO = prove
 (`!(x:int64). val x < 2 EXP 32 ==> word_subword x (32,32):int32 = word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_SUBWORD] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `MIN 32 32 = 32`] THEN
  ASM_SIMP_TAC[DIV_LT; MOD_0]);;

let r28_comp_conv asl tm =
  let th1 = N28_LANE_CONV tm in
  let t1 = rhs(concl th1) in
  match t1 with
    Comb(Comb(Const("word_subword",_),x),p)
      when p = `32,32` && type_of x = r28_ty64 ->
      (try let thb, k = ubound asl x in
           if k </ pow2 32 then
             let lt = MP
               (ARITH_RULE(mk_imp(concl thb, nlt (val_tm x)
                                  (nexp2 32)))) thb in
             TRANS th1 (MP (SPEC x R28_HI32_ZERO) lt)
           else th1
       with Failure _ -> th1)
  | _ -> th1;;

let R28_S32_TAC base size offs : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let bv = get_reg_asl asl base in
  let addrs = map (n28_addr bv) offs in
  let n = if size = 64 then 1 else if size = 128 then 2
          else failwith "R28_S32_TAC: size" in
  let olds = map (fun a ->
      let th = r28_memfact asl size a in
      if rand(lhs(concl th)) <> s then failwith "R28_S32_TAC: old state"
      else th)
    addrs in
  let split th =
    let th1 = CONV_RULE (READ_MEMORY_SPLIT_CONV n) th in
    map (CONV_RULE (RAND_CONV (r28_comp_conv asl))) (CONJUNCTS th1) in
  let news = flat (map split olds) in
  let oc = map concl olds in
  (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) oc)) THEN
   MAP_EVERY ASSUME_TAC news) gl;;

(* the 16 bytes32 values of a radix-2^28 element at slot (b, off) *)
let slot28_vals asl b off =
  map (fun i -> rhs(concl(r28_memfact asl 32 (slot_addr asl b (off + 4 * i)))))
      (0--15);;

(* ========================================================================= *)
(* SWAR doublewords of the scalar radix-2^28 code: a 64-bit register value   *)
(* built from 32-bit limbs is kept in the canonical form word_join h l       *)
(* (h, l 32-bit terms), pushing additions, subtractions, conditionals, ors   *)
(* and zero extensions through the join (with the no-carry / no-borrow       *)
(* side conditions proved from limb bounds).                                 *)
(* ========================================================================= *)

let R28_SWAR_ADD = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     val b + val d < 2 EXP 32
     ==> word_add (word_join a b:int64) (word_join c d) =
         word_join (word_add a c) (word_add b d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_JOIN; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `c:int32` VAL_BOUND) THEN MP_TAC(ISPEC `d:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 4294967296 /\ y < 4294967296
      ==> 4294967296 * x + y < 18446744073709551616`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(val(b:int32) + val(d:int32)) MOD 4294967296 = val b + val d`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(4294967296 * val(a:int32) + val(b:int32)) +
    (4294967296 * val(c:int32) + val(d:int32)) =
    4294967296 * (val a + val c) + (val b + val d)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`val(a:int32) + val(c:int32)`; `4294967296`] DIVISION) THEN
  ABBREV_TAC `q = (val(a:int32) + val(c:int32)) DIV 4294967296` THEN
  ABBREV_TAC `r = (val(a:int32) + val(c:int32)) MOD 4294967296` THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE
   `4294967296 * (q * 4294967296 + r) + s =
    (4294967296 * r + s) + q * 18446744073709551616`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let R28_SWAR_SUB = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     val d <= val b
     ==> word_sub (word_join a b:int64) (word_join c d) =
         word_join (word_sub a c) (word_sub b d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `val(word_sub b d:int32) + val(d:int32) < 2 EXP 32` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_SUB_CASES] THEN
    MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_sub a c:int32`; `word_sub b d:int32`; `c:int32`;
                 `d:int32`]
                R28_SWAR_ADD) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int32 = x`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_RULE);;

let R28_COND_JOIN = prove
 (`!p (a:int32) (b:int32) (c:int32) (d:int32).
     (if p then word_join a b else word_join c d):int64 =
     word_join (if p then a else c) (if p then b else d)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let R28_OR_JOIN = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     word_or (word_join a b:int64) (word_join c d) =
     word_join (word_or a c) (word_or b d)`,
  CONV_TAC WORD_BLAST);;

let R28_ZX_JOIN = prove
 (`!(l:int32). word_zx l:int64 = word_join (word 0:int32) l`,
  CONV_TAC WORD_BLAST);;

let R28_OR0_L = prove
 (`!(x:int32). word_or (word 0) x = x`,
  CONV_TAC WORD_BLAST);;

let R28_OR0_R = prove
 (`!(x:int32). word_or x (word 0) = x`,
  CONV_TAC WORD_BLAST);;

let R28_ZX64_32 = prove
 (`!(x:int64). word_zx x:int32 = word_subword x (0,32)`,
  CONV_TAC WORD_BLAST);;

(* the 32-bit views of SWAR doublewords used by the carry code *)
let R28_ZXLO = prove
 (`!(h:int32) (l:int32). word_zx (word_join h l:int64):int32 = l`,
  CONV_TAC WORD_BLAST);;

let R28_UBFX_HI = prove
 (`!(h:int32) (l:int32).
     word_subword (word_join h l:int64) (32,28):int64 =
     word_zx (word_and h (word 268435455):int32)`,
  CONV_TAC WORD_BLAST);;

let R28_SUBWORD028 = prove
 (`!(h:int32).
   word_subword h (0,28):int64 = word_zx (word_and h (word 268435455):int32)`,
  CONV_TAC WORD_BLAST);;

let R28_USHR60 = prove
 (`!(h:int32) (l:int32).
     word_ushr (word_join h l:int64) 60 = word_zx (word_ushr h 28:int32)`,
  CONV_TAC WORD_BLAST);;

let R28_ZXZX = prove
 (`!(x:int32). word_zx (word_zx x:int64):int32 = x`,
  CONV_TAC WORD_BLAST);;

let R28_WORD_0ADD = prove
 (`!n. word(0 + n):int64 = word n`,
  REWRITE_TAC[ADD_CLAUSES]);;

let R28_ADD_LT = prove
 (`!(b:int32) (d:int32) hb hd.
     val b <= hb /\ val d <= hd /\ hb + hd < 2 EXP 32
     ==> val b + val d < 2 EXP 32`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `hb + hd:num` THEN
  ASM_SIMP_TAC[LE_ADD2]);;

let R28_SUB_LE = prove
 (`!(b:int32) (d:int32) lb hd.
     lb <= val b /\ val d <= hd /\ hd <= lb ==> val d <= val b`,
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Canonicalization of 64-bit register values: SWAR additions and            *)
(* subtractions of joins (numerals split into joins), ors of joins and zero  *)
(* extensions, conditionals of joins, and the 32-bit views of joins (low     *)
(* word, ubfx #32,#28, lsr #60).                                             *)
(* Bounds of the low words come from r28_lin (below), passed as lin.         *)
(* ------------------------------------------------------------------------- *)

let r28_is_join t =
  match t with Comb(Comb(Const("word_join",_),_),_) -> true | _ -> false;;

let r28_is_wnum t =
  match t with Comb(Const("word",_),n) -> is_numeral n | _ -> false;;

(* |- word n = word_join (word hi) (word lo) for a 64-bit numeral word n *)
let r28_num_join t =
  let n = dest_numeral (rand t) in
  let hi = quo_num n (pow2 32) and lo = mod_num n (pow2 32) in
  let j = mk_comb(mk_comb(`word_join:int32->int32->int64`,
                          mk_comb(`word:num->int32`, mk_numeral hi)),
                  mk_comb(`word:num->int32`, mk_numeral lo)) in
  let th = SYM(WORD_REDUCE_CONV j) in
  if lhs(concl th) <> t then failwith "r28_num_join" else th;;

let r28_joinable t = r28_is_join t || (r28_is_wnum t && type_of t = r28_ty64);;

let r28_to_join t = if r28_is_join t then REFL t else r28_num_join t;;

(* the operands of a SWAR or: joins, 64-bit numerals, zero extensions of
   32-bit words *)
let r28_is_zx32 t =
  match t with
    Comb(Const("word_zx",_),x) -> type_of x = r28_ty32 && type_of t = r28_ty64
  | _ -> false;;

let r28_orable t =
  r28_is_join t || r28_is_zx32 t || (r28_is_wnum t && type_of t = r28_ty64);;

let r28_or_to_join t =
  if r28_is_join t then REFL t
  else if r28_is_zx32 t then ISPEC (rand t) R28_ZX_JOIN
  else r28_num_join t;;

let R28_OR0_CONV = TRY_CONV (REWR_CONV R28_OR0_L ORELSEC REWR_CONV R28_OR0_R);;

let r28_swar_redex t =
  match t with
    Comb(Comb(Const("word_or",_),x),y) ->
      type_of t = r28_ty64 && r28_orable x && r28_orable y &&
      not (r28_is_wnum x && r28_is_wnum y)
  | Comb(Comb(Const(("word_add"|"word_sub"),_),x),y) ->
      type_of t = r28_ty64 && r28_joinable x && r28_joinable y &&
      (r28_is_join x || r28_is_join y)
  | Comb(Comb(Comb(Const("COND",_),_),x),y) ->
      type_of t = r28_ty64 && r28_is_join x && r28_is_join y
  | Comb(Const("word_zx",_),x) -> type_of t = r28_ty32 &&
      (r28_is_join x ||
       (match x with Comb(Const("word_zx",_),y) -> type_of y = r28_ty32
                   | _ -> false))
  | Comb(Comb(Const("word_subword",_),x),p) ->
      type_of t = r28_ty64 &&
      ((r28_is_join x && p = `32,28`) || (type_of x = r28_ty32 && p = `0,28`))
  | Comb(Comb(Const("word_ushr",_),x),n) -> r28_is_join x && n = `60`
  | Comb(Const("word",_),Comb(Comb(Const("+",_),z),_)) ->
      z = `0` && type_of t = r28_ty64
  | _ -> false;;

let R28_SWAR_STEP_CONV (lin : term -> thm * thm * num * num) t =
  if not (r28_swar_redex t) then failwith "R28_SWAR_STEP_CONV" else
  match t with
    Comb(Comb(Const("word_or",_),x),y) ->
      let thx = r28_or_to_join x and thy = r28_or_to_join y in
      let th1 = MK_COMB(AP_TERM (rator(rator t)) thx, thy) in
      let a, b = dest_wj (rhs(concl thx)) and c, d = dest_wj
        (rhs(concl thy)) in
      let th2 = ISPECL [a; b; c; d] R28_OR_JOIN in
      TRANS th1 (CONV_RULE (RAND_CONV (BINOP_CONV R28_OR0_CONV)) th2)
  | Comb(Comb(Const(("word_add"|"word_sub") as f,_),x),y) ->
      let thx = r28_to_join x and thy = r28_to_join y in
      let th1 = MK_COMB(AP_TERM (rator(rator t)) thx, thy) in
      let a, b = dest_wj (rhs(concl thx)) and c, d = dest_wj
        (rhs(concl thy)) in
      let _, bb, lb, hb = lin b and _, bd, ld, hd = lin d in
      let th2 =
        if f = "word_add" then
          let th0 = SPECL [b; d; mk_numeral hb; mk_numeral hd] R28_ADD_LT in
          let side = rand(rand(lhand(concl th0))) in
          let lt = MP th0 (CONJ (CONJUNCT2 bb) (CONJ (CONJUNCT2 bd)
                     (EQT_ELIM(NUM_REDUCE_CONV side)))) in
          MP (SPECL [a; b; c; d] R28_SWAR_ADD) lt
        else
          let th0 = SPECL [b; d; mk_numeral lb; mk_numeral hd] R28_SUB_LE in
          let side = rand(rand(lhand(concl th0))) in
          let le = MP th0 (CONJ (CONJUNCT1 bb) (CONJ (CONJUNCT2 bd)
                     (EQT_ELIM(NUM_REDUCE_CONV side)))) in
          MP (SPECL [a; b; c; d] R28_SWAR_SUB) le in
      TRANS th1 th2
  | Comb(Comb(Comb(Const("COND",_),p),x),y) ->
      let a, b = dest_wj x and c, d = dest_wj y in
      ISPECL [p; a; b; c; d] R28_COND_JOIN
  | Comb(Const("word_zx",_),x) ->
      if r28_is_join x then let h, l = dest_wj x in ISPECL [h; l] R28_ZXLO
      else ISPEC (rand x) R28_ZXZX
  | Comb(Const("word",_),Comb(Comb(Const("+",_),_),n)) -> SPEC n R28_WORD_0ADD
  | Comb(Comb(Const("word_subword",_),x),_) ->
      if r28_is_join x then let h, l = dest_wj x in ISPECL [h; l] R28_UBFX_HI
      else ISPEC x R28_SUBWORD028
  | Comb(Comb(Const("word_ushr",_),x),_) ->
      let h, l = dest_wj x in ISPECL [h; l] R28_USHR60
  | _ -> failwith "R28_SWAR_STEP_CONV";;

let R28_SWAR_CONV lin t =
  if not (can (find_term r28_swar_redex) t) then REFL t
  else DEPTH_CONV (R28_SWAR_STEP_CONV lin) t;;

(* ========================================================================= *)
(* Scalar radix-2^28 kernel instances (multiplication and squaring):         *)
(* "SBEG" starts an instance on the operand elements at two slots (16        *)
(* 32-bit atoms each), "SCOL" abbreviates the two column values of a         *)
(* column pair with their polynomial values, "SCR" / "SLIN" are the          *)
(* carrier's splits and sums, and "SEND" abbreviates the 16 stored limbs     *)
(* as atoms of the new element with its congruence (via the kernel           *)
(* lemma), dropping the instance's atoms.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Linear evaluation for the scalar code: n28_lin plus zero extensions,      *)
(* low 32-bit views, products by constants (umaddl with a constant operand)  *)
(* and conditionals (csel).                                                  *)
(* ------------------------------------------------------------------------- *)

let R28_LIN_ZX = prove
 (`!(x:int32) l h.
     l <= val x /\ val x <= h
     ==> &(val(word_zx x:int64)):int = &(val x) /\
         l <= val(word_zx x:int64) /\ val(word_zx x:int64) <= h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx x:int64) = val(x:int32)` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let R28_LIN_ZX32 = prove
 (`!(x:int64) l h.
     (l <= val x /\ val x <= h) /\ h < 2 EXP 32
     ==> &(val(word_zx x:int32)):int = &(val x) /\
         l <= val(word_zx x:int32) /\ val(word_zx x:int32) <= h`,
  REWRITE_TAC[R28_ZX64_32; N28_LIN_LOW32]);;

let R28_LIN_MADDK = prove
 (`!(a:int64) (n:int32) k la ha ln hn.
     (la <= val a /\ val a <= ha) /\ (ln <= val n /\ val n <= hn) /\
     ha + k * hn < 2 EXP 64
     ==> &(val(word(val a + val n * k):int64)):int =
         &(val a) + &k * &(val n) /\
         la + k * ln <= val(word(val a + val n * k):int64) /\
         val(word(val a + val n * k):int64) <= ha + k * hn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k * val(n:int32) <= k * hn /\ k * ln <= k * val n`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN
    `val(word(val(a:int64) + val(n:int32) * k):int64) = val a + val n * k`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
  [REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ARITH_TAC; ASM_ARITH_TAC]);;

let R28_LIN_COND = prove
 (`!c (a:N word) (b:N word) la ha lb hb l h.
     (la <= val a /\ val a <= ha) /\ (lb <= val b /\ val b <= hb) /\
     (l <= la /\ l <= lb /\ ha <= h /\ hb <= h)
     ==> &(val(if c then a else b)):int = (if c then &(val a) else &(val b)) /\
         l <= val(if c then a else b) /\ val(if c then a else b) <= h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let r28_mn k = mk_numeral k;;

let rec r28_lin asl t =
  match t with
    Comb(Const("word_zx",_),x)
      when type_of x = n28_ty32 && type_of t = n28_ty64 ->
      let thx, bx, lx, hx = r28_lin asl x in
      let th1 = MP (SPECL [x; r28_mn lx; r28_mn hx] R28_LIN_ZX) bx in
      (TRANS (CONJUNCT1 th1) thx, CONJUNCT2 th1, lx, hx)
  | Comb(Const("word_zx",_),x)
      when type_of x = n28_ty64 && type_of t = n28_ty32 ->
      let thx, bx, lx, hx = r28_lin asl x in
      let th0 = SPECL [x; r28_mn lx; r28_mn hx] R28_LIN_ZX32 in
      let th1 = MP th0 (CONJ bx (n28_side(rand(lhand(concl th0))))) in
      (TRANS (CONJUNCT1 th1) thx, CONJUNCT2 th1, lx, hx)
  | Comb(Comb(Const("word_subword",_),x),p)
      when p = `0,32` && type_of x = n28_ty64 && type_of t = n28_ty32 ->
      let thx, bx, lx, hx = r28_lin asl x in
      let th0 = SPECL [x; r28_mn lx; r28_mn hx] N28_LIN_LOW32 in
      let th1 = MP th0 (CONJ bx (n28_side(rand(lhand(concl th0))))) in
      (TRANS (CONJUNCT1 th1) thx, CONJUNCT2 th1, lx, hx)
  | Comb(Const("word",_),
         Comb(Comb(Const("+",_),Comb(Const("val",_),a)),
              Comb(Comb(Const("*",_),Comb(Const("val",_),n)),k)))
      when is_numeral k ->
      let tha, ba, la, ha =
        r28_lin asl a and thn, bn, ln, hn = r28_lin asl n in
      let th0 = SPECL [a; n; k; r28_mn la; r28_mn ha; r28_mn ln;
                       r28_mn hn] R28_LIN_MADDK in
      let side = rand(rand(lhand(concl th0))) in
      let th1 = MP th0 (CONJ ba (CONJ bn (n28_side side))) in
      let eq0 = CONJUNCT1 th1 and bd = NUMRED_BOUNDS(CONJUNCT2 th1) in
      let lo, hi = bounds_of bd in
      let rhs0 = rhs(concl eq0) in
      let thR = MK_COMB(AP_TERM (rator(rator rhs0)) tha,
                        AP_TERM (rator(rand rhs0)) thn) in
      (TRANS eq0 thR, bd, lo, hi)
  | Comb(Comb(Comb(Const("COND",_),c),a),b) ->
      let tha, ba, la, ha =
        r28_lin asl a and thb, bb, lb, hb = r28_lin asl b in
      let l = min_num la lb and h = max_num ha hb in
      let th0 = ISPECL [c; a; b; r28_mn la; r28_mn ha; r28_mn lb; r28_mn hb;
                        r28_mn l; r28_mn h] R28_LIN_COND in
      let side = rand(rand(lhand(concl th0))) in
      let th1 = MP th0 (CONJ ba (CONJ bb (EQT_ELIM(NUM_REDUCE_CONV side)))) in
      let eq0 = CONJUNCT1 th1 and bd = CONJUNCT2 th1 in
      let cnd = rator(rator(rhs(concl eq0))) in
      (TRANS eq0 (MK_COMB(AP_TERM cnd tha, thb)), bd, l, h)
  | Comb(Comb(Const(("word_add"|"word_sub") as f,_),a),b) ->
      let tha, ba, la, ha =
        r28_lin asl a and thb, bb, lb, hb = r28_lin asl b in
      let lemma = if f = "word_add" then N28_LIN_ADD else N28_LIN_SUB in
      let th0 = ISPECL [a; b; r28_mn la; r28_mn ha; r28_mn lb;
                        r28_mn hb] lemma in
      let side = rand(rand(lhand(concl th0))) in
      let th1 = MP th0 (CONJ ba (CONJ bb (n28_side side))) in
      let eq0 = CONJUNCT1 th1 and bd = NUMRED_BOUNDS(CONJUNCT2 th1) in
      let op = if f = "word_add" then `(+):int->int->int`
               else `(-):int->int->int` in
      let lo, hi = bounds_of bd in
      (TRANS eq0 (MK_COMB(AP_TERM op tha, thb)), bd, lo, hi)
  | _ -> n28_lin asl t;;

(* abbreviate the term t (not a variable) as the atom v with the reversed
   linear value fact L = &(val v) and its bounds (r28_lin) *)
let R28_ABBREV_LIN_TAC v t : tactic = fun (asl,w as gl) ->
  let eq, bd, lo, hi = r28_lin asl t in
  n28_inst := v :: !n28_inst;
  (ASSUME_TAC (SYM eq) THEN
   (if lo =/ num_0 then ASSUME_TAC (CONJUNCT2 bd)
    else ASSUME_TAC (CONJUNCT1 bd) THEN ASSUME_TAC (CONJUNCT2 bd)) THEN
   ABBREV_TERM_TAC v t) gl;;

let R28_ATOMIZE_TAC (get : goal -> term) : tactic = fun gl ->
  let t = get gl in
  if is_var t then ALL_TAC gl
  else R28_ABBREV_LIN_TAC (n28_var "o" (type_of t)) t gl;;

let R28_NCR_LANE_TAC (get : goal -> term) : tactic = fun gl ->
  let tt = dest_mask28 (get gl) in
  if is_var tt then N28_SPLIT_TAC tt gl else
  let u = n28_var "u" (type_of tt) in
  (R28_ABBREV_LIN_TAC u tt THEN N28_SPLIT_TAC u) gl;;

(* ------------------------------------------------------------------------- *)
(* Stepping: after every step the 64-bit register values of the new state    *)
(* are canonicalized (N28_CANON_TAC for lane subwords, R28_SWAR_CONV for     *)
(* the SWAR doublewords).                                                    *)
(* ------------------------------------------------------------------------- *)

let r28_canon_target s th =
  let c = concl th in
  is_eq c &&
  (match lhs c with
     Comb(Comb(Const("read",_),r),s') -> s' = s &&
        can (find_term r28_swar_redex) (rhs c)
   | _ -> false);;

let R28_CANON_TAC : tactic = fun (asl,w as gl) ->
  let s = rand w in
  if not (exists (fun (_,th) -> r28_canon_target s th) asl) then ALL_TAC gl
  else
    let lin = r28_lin asl in
    let asl' = map (fun (l,th as a) ->
        if r28_canon_target s th
        then l, CONV_RULE (RAND_CONV (R28_SWAR_CONV lin)) th
        else a) asl in
    ALL_TAC (asl', w);;

let R28_STEPS_TAC execth (ns : int list) : tactic =
  let compact : tactic = fun gl ->
    n28_stepcount := !n28_stepcount + 1;
    if !n28_stepcount mod !n28_compact_every = 0
    then N28_HIDE_TAC N28_COMPACT_MAYCHANGE_TAC gl else ALL_TAC gl in
  MAP_EVERY (fun n -> N28_HIDE_TAC (ARM_STEPS_TAC execth [n]) THEN
                      N28_CANON_TAC THEN R28_CANON_TAC THEN compact) ns;;

(* registered radix-2^28 field elements: tag -> 16 atoms *)
let r28_fes = ref ([] : (string * term list) list);;
let r28_add_fe tag atoms =
  r28_fes := (tag, atoms) :: filter (fun (t, _) -> t <> tag) !r28_fes;;

(* the congruences (fe28_int atoms == SEM) of registered elements in asl *)
let r28_fe_congs asl =
  let keys = map (fun (_, a) -> fe28_int a) !r28_fes in
  let pat = `(x:int == y) (mod &p_448)` in
  mapfilter (fun (_, th) ->
     let c = concl th in
     if can (term_match [] pat) c && mem (lhand(rator c)) keys
     then (lhand(rator c), th) else failwith "") asl;;

(* iword forms of the scalar product chains *)
let S28_IW_MADD = prove
 (`!(a:int64) e (n:int32) (m:int32).
     a = iword e
       ==> word(val a + val n * val m):int64 = iword(e + &(val n) * &(val m))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_MUL] THEN
  REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_INT_ADD; IWORD_INT_MUL]);;

let S28_IW_MSUB = prove
 (`!(a:int64) e (n:int32) (m:int32).
     a = iword e
     ==> iword(&(val a) - &(val n) * &(val m)):int64 =
       iword(e - &(val n) * &(val m))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_MUL] THEN
  REWRITE_TAC[GSYM WORD_IWORD; WORD_VAL]);;

let S28_IW_ZERO = prove
 (`word 0:int64 = iword(&0)`, REWRITE_TAC[WORD_IWORD]);;

let S28_IW_MUL = prove
 (`!(n:int32) (m:int32).
   word(val n * val m):int64 = iword(&(val n) * &(val m))`,
  REWRITE_TAC[WORD_IWORD; INT_OF_NUM_MUL]);;

let S28_IW_NMUL = prove
 (`!(n:int32) (m:int32). iword(--(&(val n) * &(val m))):int64 =
                          iword(&0 - &(val n) * &(val m))`,
  REWRITE_TAC[INT_SUB_LZERO]);;

(* |- t = iword E for a column term made of the product chains, word_add,
   word_sub and numerals *)
let rec s28_iword t =
  match t with
    Comb(Comb(Const("word_add",_),a),b) ->
      MATCH_MP N28_IW_ADD (CONJ (s28_iword a) (s28_iword b))
  | Comb(Comb(Const("word_sub",_),a),b) ->
      MATCH_MP N28_IW_SUB (CONJ (s28_iword a) (s28_iword b))
  | Comb(Const("word",_),
         Comb(Comb(Const("+",_),Comb(Const("val",_),a)),
              Comb(Comb(Const("*",_),Comb(Const("val",_),n)),
                   Comb(Const("val",_),m)))) ->
      MATCH_MP (ISPECL [a; rand(rand(concl(s28_iword a))); n; m] S28_IW_MADD)
               (s28_iword a)
  | Comb(Const("word",_),
         Comb(Comb(Const("*",_),Comb(Const("val",_),n)),
              Comb(Const("val",_),m))) ->
      ISPECL [n; m] S28_IW_MUL
  | Comb(Const("iword",_),
         Comb(Comb(Const("int_sub",_),
                   Comb(Const("int_of_num",_),Comb(Const("val",_),a))),
              Comb(Comb(Const("int_mul",_),
                        Comb(Const("int_of_num",_),Comb(Const("val",_),n))),
                   Comb(Const("int_of_num",_),Comb(Const("val",_),m))))) ->
      MATCH_MP (ISPECL [a; rand(rand(concl(s28_iword a))); n; m] S28_IW_MSUB)
               (s28_iword a)
  | Comb(Const("iword",_),
         Comb(Const("int_neg",_),
              Comb(Comb(Const("int_mul",_),
                        Comb(Const("int_of_num",_),Comb(Const("val",_),n))),
                   Comb(Const("int_of_num",_),Comb(Const("val",_),m))))) ->
      ISPECL [n; m] S28_IW_NMUL
  | Comb(Const("iword",_),
         Comb(Comb(Const("int_sub",_),z),
              Comb(Comb(Const("int_mul",_),
                        Comb(Const("int_of_num",_),Comb(Const("val",_),_))),
                   Comb(Const("int_of_num",_),Comb(Const("val",_),_)))))
      when z = `&0:int` -> REFL t
  | Comb(Const("word",_),n) when is_numeral n -> SPEC n N28_IW_WORD
  | _ -> failwith ("s28_iword: " ^ string_of_term t);;

(* kernel instances (possibly interleaved), by tag: sq, xs, ys, columns *)
let s28_insts =
  ref ([] : (string *
             (bool * term list * term list * (int * term) list)) list);;

let s28_inst tag =
  try assoc tag !s28_insts
  with Failure _ -> failwith ("s28: no kernel instance " ^ tag);;

let R28_SBEG_TAC ints tag : tactic = fun (asl,w as gl) ->
  let sq = el 0 ints = 1 in
  let xs = slot28_vals asl (el 1 ints) (el 2 ints)
  and ys = slot28_vals asl (el 3 ints) (el 4 ints) in
  if exists (not o is_var) (xs @ ys)
  then failwith "R28_SBEG_TAC: operand limbs are not atoms" else
  (s28_insts := (tag, (sq, xs, ys, [])) ::
                filter (fun (t, _) -> t <> tag) !s28_insts;
   ALL_TAC gl);;

(* the intermediate atoms that the atoms os depend on through their
   reversed definitions (os included) *)
let r28_closure asl os =
  let deftab = map (fun th -> rand(rand(lhs(concl th))), rhs(concl th))
                   (n28_defths asl) in
  let rec go seen todo =
    match todo with
      [] -> seen
    | v::rest ->
        if mem v seen then go seen rest else
        let l = try assoc v deftab with Failure _ -> `T` in
        let vs = filter (fun u -> mem u !n28_inst) (frees l) in
        go (v :: seen) (vs @ rest) in
  go [] os;;

(* |- N = val l /\ val l <= K for the column term l and polynomial N *)
let s28_colval asl l nk =
  let thI = s28_iword l in
  let e = rand(rand(concl thI)) in
  let els = setify (find_terms (fun u -> match u with
      Comb(Const("val",_),x) -> type_of x = n28_ty32 && not (is_var x)
    | _ -> false) e) in
  let elths =
    map (fun u -> let eq, _, _, _ = r28_lin asl (rand u) in eq) els in
  let thE = if elths = [] then REFL e else PURE_REWRITE_CONV elths e in
  let thN = REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES]
    (mk_comb(`(&):num->int`, nk)) in
  let thR = INT_RING (mk_eq(rhs(concl thE), rhs(concl thN))) in
  let thIW = TRANS thI (AP_TERM
                        `iword:int->int64`
                          (TRANS thE (TRANS thR (SYM thN)))) in
  let thb, k = n28_nle asl nk in
  let lt = EQT_ELIM(NUM_REDUCE_CONV(nlt (mk_numeral k) (nexp2 64))) in
  MP (SPECL [l; nk; mk_numeral k] N28_IWORD_VAL) (CONJ thIW (CONJ thb lt));;

let R28_SCOL_TAC regs j tag : tactic =
  let one reg k : tactic = fun (asl,w as gl) ->
    let (sq, xs, ys, cols) = s28_inst tag in
    let p = el k (if sq then s28_sqr_cols else s28_mul_cols) in
    let l = get_reg_asl asl reg in
    let nk = n28_polyterm p (map val_tm xs)
      (map val_tm (if sq then xs else ys)) in
    let th = s28_colval asl l nk in
    let z = n28_var ("sz" ^ string_of_int k) n28_ty64 in
    s28_insts := (tag, (sq, xs, ys, (k, z) :: cols)) ::
                 filter (fun (t, _) -> t <> tag) !s28_insts;
    n28_inst := z :: !n28_inst;
    (ASSUME_TAC (CONJUNCT1 th) THEN ASSUME_TAC (CONJUNCT2 th) THEN
     ABBREV_TERM_TAC z l) gl in
  one (el 0 regs) j THEN one (el 1 regs) (j + 8);;

let R28_SCR_TAC reg : tactic =
  R28_NCR_LANE_TAC (fun (asl,w) -> get_reg_asl asl reg);;

(* a 32-bit split whose masked value is zero-extended into the register *)
let r28_unzx t =
  match t with Comb(Const("word_zx",_),x) -> x | _ -> t;;

let R28_SCRW_TAC reg : tactic =
  R28_NCR_LANE_TAC (fun (asl,w) -> r28_unzx (get_reg_asl asl reg));;

let R28_SLIN_TAC reg : tactic =
  R28_ATOMIZE_TAC (fun (asl,w) -> get_reg_asl asl reg);;

(* end: the stored limbs become atoms o_k with &(val r_k) = &(val o_k), the
   new element's congruence via the kernel lemma *)
let R28_SEND_TAC ints tag : tactic = fun (asl,w as gl) ->
  let b = el 0 ints and off = el 1 ints in
  let vs = slot28_vals asl b off in
  let os = map (fun (k, v) -> if is_var v then v else
                   n28_var (tag ^ "_" ^ string_of_int k) n28_ty32)
               (zip (0--15) vs) in
  let ab (v, ov) : tactic =
    if is_var v then ALL_TAC else R28_ABBREV_LIN_TAC ov v in
  let finish : tactic = fun (asl,w as gl) ->
    let (sq, xs, ys, cols) = s28_inst tag in
    let lemma = if sq then S28_SQR_LEMMA else S28_MUL_LEMMA in
    let zs = map (fun k -> assoc k cols) (0--15) in
    let th1 = n28_lincong asl [zs] os in
    let args = map val_tm (xs @ (if sq then [] else ys) @ zs) in
    let th2 = SPECL args lemma in
    let hyps = map (fun h -> snd(find (fun (_,th) -> concl th = h) asl))
                   (conjuncts(lhand(concl th2))) in
    let th3 = MP th2 (end_itlist CONJ hyps) in
    let congs = r28_fe_congs asl in
    let th4 = n28_compose congs th3 in
    let th = MP (SPECL [`&p_448:int`; cong_lhs th1; cong_rhs th1; cong_rhs th4]
                       R56_CONG_TRANS) (CONJ th1 th4) in
    let cl = r28_closure asl os in
    let dead = subtract cl os in
    let outdefs = n28_defs_of asl os in
    r28_add_fe tag os;
    n28_inst := subtract !n28_inst cl;
    s28_insts := filter (fun (t, _) -> t <> tag) !s28_insts;
    (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
     N28_DROP_TAC dead THEN ASSUME_TAC th) gl in
  (EVERY (map ab (zip vs os)) THEN finish) gl;;

(* "SLE" (ints [b; off], tag): the 16 stored limbs of a linear operation's
   output (at slot (b, off)) become the atoms of a new element, with its
   congruence as a linear combination of the registered elements *)
let R28_SLE_TAC ints tag : tactic = fun (asl,w as gl) ->
  let b = el 0 ints and off = el 1 ints in
  let vs = slot28_vals asl b off in
  let os = map (fun (k, v) -> if is_var v then v else
                   n28_var (tag ^ "_" ^ string_of_int k) n28_ty32)
               (zip (0--15) vs) in
  let ab (v, ov) : tactic =
    if is_var v then ALL_TAC else R28_ABBREV_LIN_TAC ov v in
  let finish : tactic = fun (asl,w as gl) ->
    let groups = map snd !r28_fes in
    let congs = r28_fe_congs asl in
    let th = n28_compose congs (n28_lincong asl groups os) in
    let cl = r28_closure asl os in
    let dead = subtract cl os in
    let outdefs = n28_defs_of asl os in
    r28_add_fe tag os; n28_inst := subtract !n28_inst cl;
    (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
     N28_DROP_TAC dead THEN ASSUME_TAC th) gl in
  (EVERY (map ab (zip vs os)) THEN finish) gl;;

(* "MDROP" (ints [b; lo; hi; lo; hi; ...]): drop the bytes32 facts about the
   words at slot (b, off), lo <= off < hi (dead by the generator's memory
   liveness: the next access is a store, or there is none) *)
let R28_MDROP_TAC ints : tactic = fun (asl,w as gl) ->
  let b = hd ints in
  let rec offs l = match l with
      lo::hi::rest -> (if lo < hi then lo :: offs (lo + 4 :: hi :: rest)
                       else offs rest)
    | [] -> []
    | _ -> failwith "R28_MDROP_TAC: ranges" in
  let addrs = map (slot_addr asl b) (offs (tl ints)) in
  let dead th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes32",_),a))),_)),_) -> mem a addrs
    | _ -> false in
  FILTER_ASSUM_TAC (not o dead) gl;;

(* ------------------------------------------------------------------------- *)
(* Hint dispatch and the driver.                                             *)
(* ------------------------------------------------------------------------- *)

let r28_prev_hint = !r56_extra_hint;;
r56_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
  match kind with
    "M32" -> R28_M32_TAC (r56_reg (hd regs)) (hd ints) (tl ints)
  | "S32" -> R28_S32_TAC (r56_reg (hd regs)) (hd ints) (tl ints)
  | "SBEG" -> R28_SBEG_TAC ints tag
  | "SCOL" -> R28_SCOL_TAC (map r56_reg regs) (hd ints) tag
  | "SCR" -> R28_SCR_TAC (r56_reg (hd regs))
  | "SCRW" -> R28_SCRW_TAC (r56_reg (hd regs))
  | "SLIN" -> R28_SLIN_TAC (r56_reg (hd regs))
  | "SEND" -> R28_SEND_TAC ints tag
  | "SLE" -> R28_SLE_TAC ints tag
  | "MDROP" -> R28_MDROP_TAC ints
  | _ -> r28_prev_hint h);;

let R28_HINTS_TAC execth cur hints =
  let steps a b = if b >= a then R28_STEPS_TAC execth (a--b) else ALL_TAC in
  let rec go cur hs = match hs with
      [] -> ALL_TAC
    | h::rest ->
        let (_, pos, _, _, _) = h in
        steps (cur + 1) pos THEN R56_HINT_TAC h THEN go pos rest in
  go cur hints;;

(* ========================================================================= *)
(* Field elements in radix 2^28 as 16 32-bit words in memory: the value      *)
(* r28_value and the uniform limb bound r28_bounded of the 512-bit number    *)
(* n = bignum_from_memory (a,8) s (and r28h_value, r28h_bounded for the      *)
(* 16-word form with the limbs in the high halves), with the tactics         *)
(* turning such facts in a precondition into 16 bytes32 facts about fresh    *)
(* atoms (R28_DIGITIZE_TAC) and finishing a postcondition of r28_bounded     *)
(* facts and congruences at the final state (R28_FINISH_TAC).                *)
(* ========================================================================= *)

let r28_digit = new_definition
 `r28_digit n i = (n DIV 2 EXP (32 * i)) MOD 2 EXP 32`;;

let r28_value = new_definition
 `r28_value n =
    r28_digit n 0 + 2 EXP 28 * r28_digit n 1 + 2 EXP 56 * r28_digit n 2 +
    2 EXP 84 * r28_digit n 3 + 2 EXP 112 * r28_digit n 4 +
    2 EXP 140 * r28_digit n 5 + 2 EXP 168 * r28_digit n 6 +
    2 EXP 196 * r28_digit n 7 + 2 EXP 224 * r28_digit n 8 +
    2 EXP 252 * r28_digit n 9 + 2 EXP 280 * r28_digit n 10 +
    2 EXP 308 * r28_digit n 11 + 2 EXP 336 * r28_digit n 12 +
    2 EXP 364 * r28_digit n 13 + 2 EXP 392 * r28_digit n 14 +
    2 EXP 420 * r28_digit n 15`;;

let r28_bounded = new_definition
 `r28_bounded k n <=>
    r28_digit n 0 <= k /\ r28_digit n 1 <= k /\ r28_digit n 2 <= k /\
    r28_digit n 3 <= k /\ r28_digit n 4 <= k /\ r28_digit n 5 <= k /\
    r28_digit n 6 <= k /\ r28_digit n 7 <= k /\ r28_digit n 8 <= k /\
    r28_digit n 9 <= k /\ r28_digit n 10 <= k /\ r28_digit n 11 <= k /\
    r28_digit n 12 <= k /\ r28_digit n 13 <= k /\ r28_digit n 14 <= k /\
    r28_digit n 15 <= k`;;

let R28_DIGIT_MEMORY = prove
 (`!(a:int64) s i.
     i < 16
     ==> r28_digit (bignum_from_memory(a,8) s) i =
         val(read (memory :> bytes32 (word_add a (word(4 * i)))) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[r28_digit; BIGNUM_FROM_MEMORY_BYTES; BYTES32_WBYTES;
              VAL_READ_WBYTES; READ_COMPONENT_COMPOSE; DIMINDEX_32] THEN
  REWRITE_TAC[ARITH_RULE `32 * i = 8 * (4 * i)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 16 ==> MIN (8 * 8 - 4 * i) 4 = 4`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the address of the i-th word at a, in the normalized form of the
   stepping facts *)
let r28_word_addr a i =
  if i = 0 then a else
  r56_norm_addr (mk_comb(mk_comb(`word_add:int64->int64->int64`, a),
                         mk_comb(`word:num->int64`, mk_small_numeral
                                 (4 * i))));;

let r28_read32_at a s =
  subst [a, `x:int64`; s, `s:armstate`] `read (memory :> bytes32 x) s`;;

(* |- r28_digit (bignum_from_memory (a,8) s) i =
      val(read (memory :> bytes32 addr_i) s) *)
let r28_digit_mem a s i =
  let lt = EQT_ELIM(NUM_REDUCE_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral i) `16`)) in
  let th0 = MP (SPECL [a; s; mk_small_numeral i] R28_DIGIT_MEMORY) lt in
  let th1 = CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV NUM_MULT_CONV THENC
                                  PURE_REWRITE_CONV[WORD_ADD_0])) th0 in
  let tgt = mk_comb(`val:int32->num`, r28_read32_at (r28_word_addr a i) s) in
  if rhs(concl th1) = tgt then th1 else
  let x = rand(rand(rand(rator(rand(rhs(concl th1)))))) in
  let th2 = CONV_RULE
    (RAND_CONV (SUBS_CONV [NORMALIZE_RELATIVE_ADDRESS_CONV x])) th1 in
  if rhs(concl th2) = tgt then th2
  else failwith ("r28_digit_mem: address form " ^ string_of_term x);;

let R28_DIGIT_MEMORY_CONV tm =
  match tm with
    Comb(Comb(Const("r28_digit",_),
              Comb(Comb(Const("bignum_from_memory",_),
                        Comb(Comb(Const(",",_),a),k)),s)),i)
      when k = `8` && is_numeral i ->
      r28_digit_mem a s (dest_small_numeral i)
  | _ -> failwith "R28_DIGIT_MEMORY_CONV";;

let r28_is_read32 t =
  match t with
    Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const("bytes32",_),_))),_) -> true
  | _ -> false;;

(* the facts read (memory :> bytes32 a) s = v for the reads in tm *)
let r28_read_facts asl tm =
  map (fun r ->
      try snd(find (fun (_,th) -> let c = concl th in
                    is_eq c && lhs c = r) asl)
      with Failure _ -> failwith ("r28: no fact for " ^ string_of_term r))
    (setify (find_terms r28_is_read32 tm));;

(* precondition: bignum_from_memory (a,8) s0 = n (n a variable) becomes the
   16 facts read (memory :> bytes32 addr_i) s0 = x_i (x = pfx); n is replaced
   by its digits in the goal (&(r28_value n) as fe28_int [x_0; ...; x_15])
   and the r28_bounded facts about n are split into bounds on the x_i *)
let R28_DIGITIZE_TAC pfx (tm:term) : tactic = fun (asl,w as gl) ->
  let a = lhand(rand(rator tm)) and s = rand tm in
  let eqth = snd(find (fun (_,th) -> let c = concl th in
                         is_eq c && lhs c = tm && is_var(rhs c)) asl) in
  let n = rhs(concl eqth) in
  let xs = map (fun i -> mk_var(pfx ^ string_of_int i, `:int32`)) (0--15) in
  let reads = map (fun i -> r28_read32_at (r28_word_addr a i) s) (0--15) in
  let dths = map (fun i -> PURE_ONCE_REWRITE_RULE[eqth] (r28_digit_mem a s i))
                 (0--15) in
  let finish : tactic = fun (asl,w as gl) ->
    let rths = map (fun r -> snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && lhs c = r) asl)) reads in
    let dths' = map (CONV_RULE (RAND_CONV (PURE_REWRITE_CONV rths))) dths in
    let expand th =
      let c = concl th in
      if can (term_match [] `r28_bounded k (n:num)`) c && rand c = n then
        CONJUNCTS(PURE_REWRITE_RULE dths' (PURE_REWRITE_RULE[r28_bounded] th))
      else [th] in
    let asl' = flat (map (fun (l, th) ->
        if concl th = concl eqth then []
        else map (fun th' -> (l, th')) (expand th)) asl) in
    let thV = (RAND_CONV (REWR_CONV r28_value THENC
                          PURE_REWRITE_CONV dths') THENC
               REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES])
              (mk_comb(`(&):num->int`, mk_comb(`r28_value`, n))) in
    if rhs(concl thV) <> fe28_int xs
    then failwith "R28_DIGITIZE_TAC: unexpected value form" else
    let thN = (REWR_CONV r28_value THENC PURE_REWRITE_CONV dths')
              (mk_comb(`r28_value`, n)) in
    (GEN_REWRITE_TAC DEPTH_CONV [thV] THEN
     GEN_REWRITE_TAC DEPTH_CONV [thN]) (asl', w) in
  (EVERY (map (fun (v, r) -> NAME_TERM_TAC v r) (zip xs reads)) THEN
   finish) gl;;

(* |- &(r28_value (bignum_from_memory (a,8) s)) = fe28_int vs from the
   bytes32 facts (atoms vs) of the state s *)
let r28_value_mem_int asl tm =
  let th1 = RAND_CONV (REWR_CONV r28_value THENC
                       DEPTH_CONV R28_DIGIT_MEMORY_CONV) tm in
  let facts = r28_read_facts asl (rhs(concl th1)) in
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV facts THENC
                        REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES])) th1;;

(* r28_bounded k (bignum_from_memory (a,8) s) from the atom bounds *)
let R28_BOUNDED_TAC : tactic = fun (asl,w as gl) ->
  if not (can (term_match [] `r28_bounded k (bignum_from_memory (a,8) s)`) w)
  then failwith "R28_BOUNDED_TAC" else
  (CONV_TAC (REWR_CONV r28_bounded THENC DEPTH_CONV R28_DIGIT_MEMORY_CONV) THEN
   (fun (asl,w as gl) -> PURE_REWRITE_TAC (r28_read_facts asl w) gl) THEN
   REPEAT CONJ_TAC THEN
   (fun (asl,w as gl) ->
      let v = rand(lhand w) and k = dest_numeral(rand w) in
      let th, kv = ubound asl v in
      if kv <=/ k then ACCEPT_TAC (MP (ARITH_RULE(mk_imp(concl th, w))) th) gl
      else failwith ("R28_BOUNDED_TAC: bound " ^ string_of_num kv ^
                     " for " ^ string_of_term v))) gl;;

(* goal (fe28_int outs == T) (mod &p_448), T a polynomial in registered
   field elements: the composed congruence of outs in the assumptions and
   the polynomial identity with the field elements generalized *)
(* the 16 atoms of a term of the form fe28_int atoms *)
let r28_dest_fe28 t =
  let rec terms t = match t with
      Comb(Comb(Const("int_add",_),a),b) -> a :: terms b
    | _ -> [t] in
  let ts = terms t in
  if length ts <> 16 then failwith "r28_dest_fe28" else
  let atom k u =
    let v = if k = 0 then u else
      (match u with
         Comb(Comb(Const("int_mul",_),_),v) -> v
       | _ -> failwith "r28_dest_fe28") in
    match v with
      Comb(Const("int_of_num",_),Comb(Const("val",_),x)) when is_var x -> x
    | _ -> failwith "r28_dest_fe28" in
  let xs = map2 atom (0--15) ts in
  if fe28_int xs = t then xs else failwith "r28_dest_fe28";;

let R28_CONG_TAC : tactic = fun (asl,w as gl) ->
  let n = `&p_448:int` in
  let pat = `(x:int == y) (mod &p_448)` in
  if not (can (term_match [] pat) w) then failwith "R28_CONG_TAC" else
  let lhs = lhand(rator w) and tgt = rand(rator w) in
  let thL = snd(find (fun (_,th) -> let c = concl th in
                        can (term_match
                             [] pat) c && lhand(rator c) = lhs) asl) in
  let p = cong_rhs thL in
  let leaves = setify (find_terms (can r28_dest_fe28) p @
                       find_terms (can r28_dest_fe28) tgt) in
  let vs = map (fun i -> mk_var("r28_fv" ^ string_of_int i, `:int`))
               (1--length leaves) in
  let p' = subst (zip vs leaves) p and t' = subst (zip vs leaves) tgt in
  let thPT = INST (zip leaves vs) (r56_cond_ring (mk_eq(p', t'))) in
  let thR = CONV_RULE(RATOR_CONV(RAND_CONV(K thPT)))
                     (SPECL [n; p] R56_CONG_REFL) in
  ACCEPT_TAC (MP (SPECL [n; lhs; p; tgt] R56_CONG_TRANS) (CONJ thL thR)) gl;;

let R28_ASM_TAC : tactic = fun (asl,w as gl) ->
  ACCEPT_TAC (snd(find (fun (_,th) -> concl th = w) asl)) gl;;

(* finish a postcondition made of exact assumptions, r28_bounded facts and
   congruences over r28_value of bignum_from_memory values at the final
   state *)
let R28_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let tms = setify (find_terms (fun t -> match t with
      Comb(Const("int_of_num",_),Comb(Const("r28_value",_),
           Comb(Comb(Const("bignum_from_memory",_),_),_))) -> true
    | _ -> false) w) in
  let ths = map (r28_value_mem_int asl) tms in
  (PURE_REWRITE_TAC ths THEN REPEAT CONJ_TAC THEN
   FIRST [R28_ASM_TAC; R28_BOUNDED_TAC; R28_CONG_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* The x1 block of the loop: 16 doublewords x1_k * 2^32 (bignum_from_memory  *)
(* (a,16) s = n with the odd 32-bit digits the limbs, the even ones zero).   *)
(* ------------------------------------------------------------------------- *)

let R28_DIGIT_MEMORY_GEN = prove
 (`!(a:int64) m s i.
     i < 2 * m
     ==> r28_digit (bignum_from_memory(a,m) s) i =
         val(read (memory :> bytes32 (word_add a (word(4 * i)))) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[r28_digit; BIGNUM_FROM_MEMORY_BYTES; BYTES32_WBYTES;
              VAL_READ_WBYTES; READ_COMPONENT_COMPOSE; DIMINDEX_32] THEN
  REWRITE_TAC[ARITH_RULE `32 * i = 8 * (4 * i)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 2 * m ==> MIN (8 * m - 4 * i) 4 = 4`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let r28h_value = new_definition
 `r28h_value n =
    r28_digit n 1 + 2 EXP 28 * r28_digit n 3 + 2 EXP 56 * r28_digit n 5 +
    2 EXP 84 * r28_digit n 7 + 2 EXP 112 * r28_digit n 9 +
    2 EXP 140 * r28_digit n 11 + 2 EXP 168 * r28_digit n 13 +
    2 EXP 196 * r28_digit n 15 + 2 EXP 224 * r28_digit n 17 +
    2 EXP 252 * r28_digit n 19 + 2 EXP 280 * r28_digit n 21 +
    2 EXP 308 * r28_digit n 23 + 2 EXP 336 * r28_digit n 25 +
    2 EXP 364 * r28_digit n 27 + 2 EXP 392 * r28_digit n 29 +
    2 EXP 420 * r28_digit n 31`;;

let r28h_bounded = new_definition
 `r28h_bounded k n <=>
    r28_digit n 0 = 0 /\ r28_digit n 1 <= k /\
    r28_digit n 2 = 0 /\ r28_digit n 3 <= k /\
    r28_digit n 4 = 0 /\ r28_digit n 5 <= k /\
    r28_digit n 6 = 0 /\ r28_digit n 7 <= k /\
    r28_digit n 8 = 0 /\ r28_digit n 9 <= k /\
    r28_digit n 10 = 0 /\ r28_digit n 11 <= k /\
    r28_digit n 12 = 0 /\ r28_digit n 13 <= k /\
    r28_digit n 14 = 0 /\ r28_digit n 15 <= k /\
    r28_digit n 16 = 0 /\ r28_digit n 17 <= k /\
    r28_digit n 18 = 0 /\ r28_digit n 19 <= k /\
    r28_digit n 20 = 0 /\ r28_digit n 21 <= k /\
    r28_digit n 22 = 0 /\ r28_digit n 23 <= k /\
    r28_digit n 24 = 0 /\ r28_digit n 25 <= k /\
    r28_digit n 26 = 0 /\ r28_digit n 27 <= k /\
    r28_digit n 28 = 0 /\ r28_digit n 29 <= k /\
    r28_digit n 30 = 0 /\ r28_digit n 31 <= k`;;

(* |- r28_digit (bignum_from_memory (a,m) s) i = val(read ... addr_i s) *)
let r28_digit_memg a m s i =
  let th00 = SPECL [a; mk_small_numeral m; s; mk_small_numeral i]
                   R28_DIGIT_MEMORY_GEN in
  let th0 = MP th00 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th00)))) in
  let th1 = CONV_RULE (RAND_CONV (ONCE_DEPTH_CONV NUM_MULT_CONV THENC
                                  PURE_REWRITE_CONV[WORD_ADD_0])) th0 in
  let tgt = mk_comb(`val:int32->num`, r28_read32_at (r28_word_addr a i) s) in
  if rhs(concl th1) = tgt then th1 else
  let x = rand(rand(rand(rator(rand(rhs(concl th1)))))) in
  let th2 = CONV_RULE
    (RAND_CONV (SUBS_CONV [NORMALIZE_RELATIVE_ADDRESS_CONV x])) th1 in
  if rhs(concl th2) = tgt then th2
  else failwith ("r28_digit_memg: address form " ^ string_of_term x);;

let R28_VAL_EQ_0 = prove
 (`!(x:int32). val x = 0 ==> x = word 0`,
  REWRITE_TAC[VAL_EQ_0]);;

(* precondition: bignum_from_memory (a,16) s0 = n (n a variable) with
   r28h_bounded k n: the 16 facts read (memory :> bytes32 (a + 8 j + 4)) s0
   = x_j (x = pfx) with bounds, the even words word 0, and &(r28h_value n)
   in the goal as fe28_int [x_0; ...; x_15] *)
let R28H_DIGITIZE_TAC pfx (tm:term) : tactic = fun (asl,w as gl) ->
  let a = lhand(rand(rator tm)) and s = rand tm in
  let eqth = snd(find (fun (_,th) -> let c = concl th in
                         is_eq c && lhs c = tm && is_var(rhs c)) asl) in
  let n = rhs(concl eqth) in
  let bth = snd(find (fun (_,th) -> let c = concl th in
                   can (term_match
                        [] `r28h_bounded k (n:num)`) c && rand c = n) asl) in
  let xs = map (fun i -> mk_var(pfx ^ string_of_int i, `:int32`)) (0--15) in
  let dth i = PURE_ONCE_REWRITE_RULE[eqth] (r28_digit_memg a 16 s i) in
  let odd = map (fun j -> dth (2 * j + 1)) (0--15)
  and even = map (fun j -> dth (2 * j)) (0--15) in
  let reads = map (fun j -> rand(rhs(concl(el j odd)))) (0--15) in
  let bconj = CONJUNCTS(PURE_REWRITE_RULE[r28h_bounded] bth) in
  (* the even words: read ... = word 0 *)
  let zths = map (fun j ->
      let z = el (2 * j) bconj in
      MATCH_MP R28_VAL_EQ_0 (TRANS (SYM (el j even)) z)) (0--15) in
  let finish : tactic = fun (asl,w as gl) ->
    let rths = map (fun r -> snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && lhs c = r) asl)) reads in
    let odd' = map (CONV_RULE (RAND_CONV (PURE_REWRITE_CONV rths))) odd in
    let bds = map (fun j ->
                   PURE_REWRITE_RULE odd' (el (2 * j + 1) bconj)) (0--15) in
    let asl' = filter (fun (_,th) ->
                       concl th <> concl eqth && concl th <> concl bth) asl in
    let thV = (RAND_CONV (REWR_CONV r28h_value THENC
                          PURE_REWRITE_CONV odd') THENC
               REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES])
              (mk_comb(`(&):num->int`, mk_comb(`r28h_value`, n))) in
    if rhs(concl thV) <> fe28_int xs
    then failwith "R28H_DIGITIZE_TAC: unexpected value form" else
    (MAP_EVERY ASSUME_TAC (zths @ bds) THEN
     GEN_REWRITE_TAC DEPTH_CONV [thV]) (asl', w) in
  (EVERY (map (fun (v, r) -> NAME_TERM_TAC v r) (zip xs reads)) THEN
   finish) gl;;

(* ========================================================================= *)
(* The NEON pair code of the radix-2^28 loop body on radix-2^28 data,        *)
(* interleaved with the scalar code: separate intermediate atom lists for    *)
(* the two streams (WITH_S28), linear ends with a stride and conditionals    *)
(* (SLE, also NOUT28 for stored NEON lanes), pairs registered from           *)
(* radix-2^28 elements (NLIN28) or from a scalar-written R-buffer (RBREG),   *)
(* 128-bit loads of bytes32 data (NM), product ends composing down to the    *)
(* registered elements (NEND), and memory drops of any width.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The scalar stream's intermediate atoms are kept apart from the NEON       *)
(* stream's (n28_inst while a scalar hint runs).                             *)
(* ------------------------------------------------------------------------- *)

let r28_sinst = ref ([] : term list);;

let WITH_S28 (tac : tactic) : tactic = fun gl ->
  let saved = !n28_inst in
  n28_inst := !r28_sinst;
  try let r = tac gl in r28_sinst := !n28_inst; n28_inst := saved; r
  with e -> (r28_sinst := !n28_inst; n28_inst := saved; raise e);;

(* ------------------------------------------------------------------------- *)
(* Linear congruences with one conditional (the mux) in the definitions.     *)
(* ------------------------------------------------------------------------- *)

let r28_env_terms defs =
  itlist (fun (v, r) env -> (v, linform env r) :: env) defs [];;

(* |- (fe28 outs == SEM) (mod &p_448), SEM possibly "if c then S1 else S2" *)
let r28_lincong asl groups outs =
  let defths = n28_defths asl in
  let conds = setify (mapfilter (fun th ->
      match find_cond (rhs(concl th)) with Some c -> c | None -> failwith "")
    defths) in
  match conds with
    [] -> n28_lincong asl groups outs
  | [c] ->
      let key = fe28_int outs in
      let defs = map (fun th ->
                      rand(rand(lhs(concl th))), rhs(concl th)) defths in
      let br b = r28_env_terms (map (fun (v, r) -> v, cond_branch b r) defs) in
      let sem1, wit1 = n28_sem groups (linform (br true) key)
      and sem2, wit2 = n28_sem groups (linform (br false) key) in
      TAC_PROOF(([], mk_cong448 key (mk_cond(c, sem1, sem2))),
        REWRITE_TAC[int_congruent] THEN
        EXISTS_TAC (mk_cond(c, wit1, wit2)) THEN
        REWRITE_TAC defths THEN ASM_CASES_TAC c THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[P448_INT] THEN CONV_TAC INT_RING)
  | _ -> failwith "r28_lincong: several conditions";;

(* the atom lists of the registered elements and pair lanes, and the
   congruences of both *)
let r28_all_groups () =
  map snd !r28_fes @ flat (map (fun (_, (a, b, _, _)) -> [a; b]) !n28_pairs);;
let r28_all_congs asl = r28_fe_congs asl @ n28_lane_congs asl;;

(* the 16 bytes32 values at slot (b, off), limb k at off + stride * k *)
let slot28_vals_s asl b off stride =
  map (fun i ->
       rhs(concl(r28_memfact asl 32 (slot_addr asl b (off + stride * i)))))
      (0--15);;

(* "SLE" / "NOUT28" (ints [b; off] or [b; off; stride], tag): the 16 stored
   limbs become the atoms of a new element, with its congruence as a linear
   combination of the registered elements and pair lanes (composed) *)
let R28_SLE2_TAC ints tag : tactic = fun (asl,w as gl) ->
  let b = el 0 ints and off = el 1 ints in
  let stride = if length ints > 2 then el 2 ints else 4 in
  let vs = slot28_vals_s asl b off stride in
  let os = map (fun (k, v) -> if is_var v then v else
                   n28_var (tag ^ "_" ^ string_of_int k) n28_ty32)
               (zip (0--15) vs) in
  let ab (v, ov) : tactic =
    if is_var v then ALL_TAC else R28_ABBREV_LIN_TAC ov v in
  let finish : tactic = fun (asl,w as gl) ->
    let th = n28_compose (r28_all_congs asl)
                         (r28_lincong asl (r28_all_groups ()) os) in
    let cl = r28_closure asl os in
    let dead = subtract cl os in
    let outdefs = n28_defs_of asl os in
    r28_add_fe tag os; n28_inst := subtract !n28_inst cl;
    (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
     N28_DROP_TAC dead THEN ASSUME_TAC th) gl in
  (EVERY (map ab (zip vs os)) THEN finish) gl;;

(* ------------------------------------------------------------------------- *)
(* Pair registration.                                                        *)
(* ------------------------------------------------------------------------- *)

(* "RBREG" (ints [b; yoff; pid]): the pair pid of an R-buffer written by the
   scalar code: lane A limb k at yoff + 8 k, lane B at yoff + 8 k + 4 (both
   atoms of registered elements) *)
let R28_RBREG_TAC ints : tactic = fun (asl,w as gl) ->
  let b = el 0 ints and yoff = el 1 ints and pid = el 2 ints in
  let la = slot28_vals_s asl b yoff 8 and lb = slot28_vals_s asl b
    (yoff + 4) 8 in
  if exists (not o is_var) (la @ lb)
  then failwith "R28_RBREG_TAC: R-buffer limbs are not atoms" else
  (n28_add_pair pid la lb; ALL_TAC gl);;

(* "NLIN28" (ints [pid]): the pair pid from its 8 registered registers ("NH"
   LIN), each lane a linear combination of registered elements and lanes *)
let R28_NLIN28_TAC pid : tactic = fun (asl,w as gl) ->
  let la, lb = n28_lanes_of_elems pid in
  let groups = r28_all_groups () and congs = r28_all_congs asl in
  let known l = mem l groups in
  let one outs = if known outs then [] else
                 [n28_compose congs (r28_lincong asl groups outs)] in
  let ths = one la @ one lb in
  let cl = r28_closure asl (la @ lb) in
  let dead = subtract cl (la @ lb) in
  let outdefs = n28_defs_of asl (la @ lb) in
  n28_add_pair pid la lb; n28_inst := subtract !n28_inst cl;
  (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
   N28_DROP_TAC dead THEN MAP_EVERY ASSUME_TAC ths) gl;;

(* ------------------------------------------------------------------------- *)
(* 128-bit loads: merge bytes32 facts if there are any at the address, else  *)
(* bytes64 facts (NEON-written R-buffers).                                   *)
(* ------------------------------------------------------------------------- *)

let r28_has32 asl a =
  exists (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes32",_),a'))),_)),_) -> a' = a
    | _ -> false) asl;;

let R28_NM_TAC base offs : tactic = fun (asl,w as gl) ->
  let bv = get_reg_asl asl base in
  let a = n28_addr bv (hd offs) in
  let words = map (fun k -> n28_addr a (4 * k)) (0--3) in
  if exists (r28_has32 asl) words then R28_M32_TAC base 128 offs gl
  else N28_HNM_TAC base offs gl;;

(* ------------------------------------------------------------------------- *)
(* Product ends, composing with the registered elements' congruences too.    *)
(* ------------------------------------------------------------------------- *)

let R28_NEND_TAC regs pid : tactic =
  let lane r i (asl,w) = let lb, la = dest_wj (get_reg_asl asl r) in
                         if i = 0 then la else lb in
  let atomize = EVERY (map (fun r -> N28_ATOMIZE_TAC (lane r 0) THEN
                                     N28_ATOMIZE_TAC (lane r 1)) regs) in
  let finish : tactic = fun (asl,w as gl) ->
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
    let dead = subtract (!n28_inst @ xa @ xb @ ya @ yb) (outA @ outB) in
    let outdefs = n28_defs_of asl (outA @ outB) in
    n28_pairs := filter (fun (p, _) -> p <> xp && p <> yp) !n28_pairs;
    n28_add_pair pid outA outB;
    n28_inst := []; n28_cols := [];
    (FILTER_ASSUM_TAC (fun th -> not (mem (concl th) outdefs)) THEN
     N28_DROP_TAC dead THEN ASSUME_TAC thA THEN ASSUME_TAC thB) gl in
  atomize THEN finish;;

(* ------------------------------------------------------------------------- *)
(* Memory drops of any width: a fact at base + k of n bytes is dropped if    *)
(* all its words are dead.                                                   *)
(* ------------------------------------------------------------------------- *)

let r28_addr_parts t =
  match t with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n))
      when is_numeral n ->
      b, dest_small_numeral n
  | _ -> t, 0;;

let R28_MDROP_TAC ints : tactic = fun (asl,w as gl) ->
  let b = hd ints in
  let base = r56_norm_addr (slot_base asl b) in
  let base, boff = r28_addr_parts base in
  let rec offs l = match l with
      lo::hi::rest -> (if lo < hi then lo :: offs (lo + 4 :: hi :: rest)
                       else offs rest)
    | [] -> []
    | _ -> failwith "R28_MDROP_TAC: ranges" in
  let dead = map (fun x -> boff + x) (offs (tl ints)) in
  let size c = if c = "bytes32" then 4 else if c = "bytes64" then 8
               else if c = "bytes128" then 16 else 0 in
  let isdead th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const(c,_),a))),_)),_) ->
        let n = size c in
        n > 0 &&
        (let b', k = r28_addr_parts a in
         b' = base && forall (fun j ->
                              mem (k + j) dead)
                                (0 -- (n / 4 - 1) |> map (( * ) 4)))
    | _ -> false in
  FILTER_ASSUM_TAC (not o isdead) gl;;

(* ------------------------------------------------------------------------- *)
(* Dispatch.                                                                 *)
(* ------------------------------------------------------------------------- *)

let r28n_prev_hint = !r56_extra_hint;;
r56_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
  match kind with
    "SBEG" | "SCOL" | "SCR" | "SCRW" | "SLIN" | "SEND" ->
      WITH_S28 (r28n_prev_hint h)
  | "SLE" -> WITH_S28 (R28_SLE2_TAC ints tag)
  | "NOUT28" -> R28_SLE2_TAC ints tag
  | "NLIN28" -> R28_NLIN28_TAC (hd ints)
  | "RBREG" -> R28_RBREG_TAC ints
  | "NM" -> R28_NM_TAC (r56_reg (hd regs)) ints
  | "NEND" -> R28_NEND_TAC (map r56_reg regs) (hd ints)
  | "MDROP" -> R28_MDROP_TAC ints
  | _ -> r28n_prev_hint h);;
