(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics for the proof of p256_montjscalarmulbase_alt (four-table signed   *)
(* comb), generic in the code (the execution theorem is an argument):        *)
(*   - COMB_LET_MATCH, matching the let-chains of the column computations    *)
(*     against the facts of the simulated field operations;                  *)
(*   - the arithmetic of the scalar recoding and of the SWAR computation of  *)
(*     the index and mask records, and the tactic for the entry segment;     *)
(*   - the core tactics of the field-operation macros;                       *)
(*   - a focused symbolic step, used for the table scan;                     *)
(*   - the machinery of the safety proof.                                    *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/p256_comb4_spec.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* The let-chain matching engine COMB_LET_MATCH for the field computations   *)
(* of the P-256 four-table comb. It needs only core HOL (LET_DEF,            *)
(* LET_END_DEF) and the generated definitions it is applied to; it defines   *)
(* no constants and no theorems and sets no parser priorities (loading it    *)
(* twice is harmless).                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* COMB_LET_MATCH def args facts, for def one of the generated definitions   *)
(* p256_comb_begin, _column, _last (|- !... . f x1 .. xn = let ... in        *)
(* (...)), args the n actual int arguments in the order of x1 .. xn (the     *)
(* argument order, not the quantifier order) and facts a list of theorems    *)
(* among which the node facts |- t = p256_comb_<op> a1 .. (any order; other  *)
(* theorems are ignored, conjunctions are split, a fact                      *)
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
(* If several facts have the same right-hand side, a later lookup may miss   *)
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
   "p256_comb_half"; "p256_comb_dot"];;

let p256_comb_glue_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p256_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash   *)

let p256_comb_glue_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p256_comb_glue_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p256_comb_glue_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p256_comb_glue_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p256_comb_glue_is_opapp r && not (p256_comb_glue_is_opapp l) then
      th :: acc
    else if p256_comb_glue_is_opapp l && not (p256_comb_glue_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p256_comb_glue_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p256_comb_glue_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p256_comb_glue_op_congr" else
          TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p256_comb_glue_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p256_comb_glue_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p256_comb_glue_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p256_comb_glue_op_congr find e e0 in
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

(* number of lookups that needed the congruence closure (for diagnostics)    *)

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
    let facts = p256_comb_glue_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p256_comb_glue_op_key e) (e, th)) (rev facts);
    let cl = lazy (p256_comb_glue_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p256_comb_glue_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p256_comb_glue_canon find e) in
          let th = TRANS th0 (p256_comb_glue_op_congr find e0 e) in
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

(* ========================================================================= *)
(* Arithmetic of the scalar recoding in the entry segment of the comb: the   *)
(* reduction mod n_256, the parity flip, the odd K and its halving into      *)
(* B = K DIV 2 + 2^255.                                                      *)
(* ========================================================================= *)

let P256_COMB4_E1_MOD_REDUCE = prove
 (`!s. s < 2 EXP 256 ==> s MOD n_256 = if s < n_256 then s else s - n_256`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[n_256] THEN
  ARITH_TAC);;

(* parity of a bignum and of the test word *)

let P256_COMB4_E1_EVEN_BIGNUM = prove
 (`!(a:int64) l. EVEN(bignum_of_wordlist (CONS a l)) <=> ~bit 0 a`,
  REWRITE_TAC[bignum_of_wordlist; BIT_LSB; GSYM NOT_EVEN; EVEN_ADD; EVEN_MULT;
              EVEN_EXP; ARITH_EVEN; ARITH_EQ]);;

let P256_COMB4_E1_VAL_AND1_EQ0 = prove
 (`!a:int64. val(word_and a (word 1)) = 0 <=> ~bit 0 a`,
  REWRITE_TAC[WORD_AND_1_BITVAL; VAL_WORD_BITVAL; BITVAL_EQ_0]);;

let P256_COMB4_E1_COND_WORD01 = prove
 (`!b. (if ~b then word 0 else word 1):int64 = word(bitval b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES]);;

(* halving a 4-word bignum by the extr chain, and the top bit *)

let P256_COMB4_E1_SUBWORD1 = REWRITE_RULE[EXP_1; ARITH_RULE `64 - 1 = 63`]
  (MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`));;

let P256_COMB4_E1_HALVE = prove
 (`!a0 a1 a2 a3:int64.
        bignum_of_wordlist
         [word_subword (word_join a1 a0:int128) (1,64);
          word_subword (word_join a2 a1:int128) (1,64);
          word_subword (word_join a3 a2:int128) (1,64);
          word_ushr a3 1] =
        bignum_of_wordlist [a0;a1;a2;a3] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(a0:int64) MOD 2` THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_USHR; P256_COMB4_E1_SUBWORD1;
              EXP_1] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  (let avs = map (fun i -> mk_var("a" ^ string_of_int i,`:int64`)) (0--3) in
   MAP_EVERY (fun t -> MP_TAC(SPECL [mk_comb(`val:int64->num`,t); `2`]
                                    (CONJUNCT1 DIVISION_SIMP))) avs THEN
   MAP_EVERY (fun t ->
      let vt = mk_comb(`val:int64->num`,t) and n = name_of t in
      SPEC_TAC(mk_binop `MOD` vt `2`,mk_var("r" ^ n,`:num`)) THEN
      SPEC_TAC(mk_binop `DIV` vt `2`,mk_var("q" ^ n,`:num`))) avs THEN
   MAP_EVERY (fun t ->
      SPEC_TAC(mk_comb(`val:int64->num`,t),
               mk_var("b" ^ String.sub (name_of t) 1 1,`:num`))) avs) THEN
  ARITH_TAC);;

let P256_COMB4_E1_HALVE_TOP = prove
 (`!a0 a1 a2 a3:int64.
        bignum_of_wordlist
         [word_subword (word_join a1 a0:int128) (1,64);
          word_subword (word_join a2 a1:int128) (1,64);
          word_subword (word_join a3 a2:int128) (1,64);
          word_or (word_ushr a3 1) (word 9223372036854775808)] =
        bignum_of_wordlist [a0;a1;a2;a3] DIV 2 + 2 EXP 255`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM P256_COMB4_E1_HALVE] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr a3 1) (word 9223372036854775808):int64) =
    val(word_ushr a3 1:int64) + 2 EXP 63`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o
      lhand o snd) THEN
    ANTS_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

(* ========================================================================= *)
(* The SWAR index code of the entry segment of the comb (21 instructions per *)
(* table, from one 64-bit word w of B), as word terms, and its results: the  *)
(* index word x15 and the mask word x16 of the table's record, as the words  *)
(* of the byte sums of p256_comb_idx n j t and of the negation masks.        *)
(*                                                                           *)
(* The code transposes w as an 8 x 8 bit matrix by three delta swaps, so     *)
(* that bit 8 * j + u of the result is bit 8 * u + j of w; then byte j of    *)
(* x15 is the low 7 bits of that byte, complemented unless its top bit is    *)
(* set, and byte j of x16 is all ones iff the top bit is set (j < 7) or      *)
(* clear (j = 7).                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The terms the simulation produces for one table (input word w).           *)
(* ------------------------------------------------------------------------- *)

(* one delta swap: t = (r XOR (r >> s)) AND m; r XOR t XOR (t << s) *)

let p256_comb4_e1_round =
  let tmpl =
   `word_xor (word_xor r (word_and (word_xor r (word_ushr r s)) m))
             (word_shl (word_and (word_xor r (word_ushr r s)) m) s):int64` in
  fun r s m -> vsubst [r,`r:int64`; s,`s:num`; m,`m:int64`] tmpl;;

let p256_comb4_e1_transpose w =
  let r1 = p256_comb4_e1_round w `7` `word 47851476196393130:int64` in
  let r2 = p256_comb4_e1_round r1 `14` `word 225176545447116:int64` in
  p256_comb4_e1_round r2 `28` `word 4042322160:int64`;;

(* the index and mask words from the transposed word r *)

let p256_comb4_e1_out r =
  let x14 = vsubst [r,`r:int64`]
   `word_xor (word_and (word 72340172838076673) (word_ushr r 7))
             (word 72340172838076673):int64` in
  let x15 = vsubst [x14,`x:int64`; r,`r:int64`]
   `word_and (word_xor (word_sub (word_shl x 7) x) r)
             (word 9187201950435737471):int64` in
  let y = vsubst [x14,`x:int64`] `word_xor x (word 282578800148737):int64` in
  let x16 = vsubst [y,`y:int64`] `word_sub (word_shl y 8) y:int64` in
  x15,x16;;

let p256_comb4_e1_swar w = p256_comb4_e1_out (p256_comb4_e1_transpose w);;

(* ------------------------------------------------------------------------- *)
(* Statement helpers: conjunctions over the 64 bit positions.                *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_e1_bit i tm =
  mk_comb(mk_comb(`bit:num->int64->bool`,mk_small_numeral i),tm);;

let p256_comb4_e1_bitconj f =
  list_mk_conj (map (fun i -> let l,r = f i in mk_iff(l,r)) (0--63));;

(* ------------------------------------------------------------------------- *)
(* The delta swaps as permutations of the bits, and their composition, the   *)
(* transposition: bit i of the result is bit 8 * (i MOD 8) + i DIV 8 of w.   *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_e1_round_perm s m i =
  if (m lsr i) land 1 = 1 then i + s
  else if i >= s && (m lsr (i - s)) land 1 = 1 then i - s else i;;

let P256_COMB4_E1_ROUND_TAC =
  GEN_TAC THEN REPEAT CONJ_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV THENC
           DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[] THEN CONV_TAC TAUT;;

let p256_comb4_e1_round_lemma s m =
  let r = `r:int64` in
  let stm = mk_small_numeral s
  and mtm = mk_comb(`word:num->int64`,mk_small_numeral m) in
  let rr = p256_comb4_e1_round r stm mtm in
  let tm = mk_forall(r,p256_comb4_e1_bitconj (fun i ->
     p256_comb4_e1_bit i rr,
     p256_comb4_e1_bit (p256_comb4_e1_round_perm s m i) r)) in
  prove(tm,P256_COMB4_E1_ROUND_TAC);;

let P256_COMB4_E1_ROUND7 = p256_comb4_e1_round_lemma 7 47851476196393130;;
let P256_COMB4_E1_ROUND14 = p256_comb4_e1_round_lemma 14 225176545447116;;
let P256_COMB4_E1_ROUND28 = p256_comb4_e1_round_lemma 28 4042322160;;

let p256_comb4_e1_tr i = 8 * (i mod 8) + i / 8;;

let P256_COMB4_E1_TRANSPOSE = prove
 (let w = `w:int64` in
  mk_forall(w,p256_comb4_e1_bitconj (fun i ->
     p256_comb4_e1_bit i (p256_comb4_e1_transpose w),
     p256_comb4_e1_bit (p256_comb4_e1_tr i) w)),
  GEN_TAC THEN
  REWRITE_TAC[P256_COMB4_E1_ROUND28; P256_COMB4_E1_ROUND14;
              P256_COMB4_E1_ROUND7]);;

(* ------------------------------------------------------------------------- *)
(* The index and mask words from the transposed word: the subtractions are   *)
(* carry-free spreads of the sign bits (127 * x and 255 * y).                *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_e1_spread x k =
  let sh i = if i = 0 then x else
    mk_comb(mk_comb(`word_shl:int64->num->int64`,x),mk_small_numeral i) in
  end_itlist (fun a b -> mk_comb(mk_comb(`word_or:int64->int64->int64`,a),b))
             (map sh (0--k));;

let P256_COMB4_E1_SPREAD7 = prove
 (let r = `r:int64` in
  let x = vsubst [r,`r:int64`]
   `word_xor (word_and (word 72340172838076673) (word_ushr r 7))
             (word 72340172838076673):int64` in
  mk_forall(r,mk_eq(vsubst [x,`x:int64`] `word_sub (word_shl x 7) x:int64`,
                    p256_comb4_e1_spread x 6)),
  BITBLAST_TAC);;

let P256_COMB4_E1_SPREAD8 = prove
 (let r = `r:int64` in
  let y = vsubst [r,`r:int64`]
   `word_xor (word_xor (word_and (word 72340172838076673) (word_ushr r 7))
                       (word 72340172838076673))
             (word 282578800148737):int64` in
  mk_forall(r,mk_eq(vsubst [y,`y:int64`] `word_sub (word_shl y 8) y:int64`,
                    p256_comb4_e1_spread y 7)),
  BITBLAST_TAC);;

(* bits of the index and mask words in terms of the transposed word r *)

let P256_COMB4_E1_OUT_TAC =
  GEN_TAC THEN REWRITE_TAC[P256_COMB4_E1_SPREAD7; P256_COMB4_E1_SPREAD8] THEN
  REPEAT CONJ_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV THENC
           DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[] THEN CONV_TAC TAUT;;

let P256_COMB4_E1_OUT_IDX = prove
 (let r = `r:int64` in
  mk_forall(r,p256_comb4_e1_bitconj (fun i ->
     let q = i / 8 in
     p256_comb4_e1_bit i (fst(p256_comb4_e1_out r)),
     if i mod 8 = 7 then `F`
     else mk_iff(p256_comb4_e1_bit i r,p256_comb4_e1_bit (8 * q + 7) r))),
  P256_COMB4_E1_OUT_TAC);;

let P256_COMB4_E1_OUT_MSK = prove
 (let r = `r:int64` in
  mk_forall(r,p256_comb4_e1_bitconj (fun i ->
     let q = i / 8 in
     p256_comb4_e1_bit i (snd(p256_comb4_e1_out r)),
     if q < 7 then p256_comb4_e1_bit (8 * q + 7) r
     else mk_neg(p256_comb4_e1_bit (8 * q + 7) r))),
  P256_COMB4_E1_OUT_TAC);;

(* the bits of the code's index and mask words for the table word w *)

let P256_COMB4_E1_SWAR_IDX_BITS = prove
 (let w = `w:int64` in
  mk_forall(w,p256_comb4_e1_bitconj (fun i ->
     let q = i / 8 in
     p256_comb4_e1_bit i (fst(p256_comb4_e1_swar w)),
     if i mod 8 = 7 then `F`
     else mk_iff(p256_comb4_e1_bit (p256_comb4_e1_tr i) w,
                 p256_comb4_e1_bit (56 + q) w))),
  GEN_TAC THEN REWRITE_TAC[P256_COMB4_E1_OUT_IDX] THEN
  REWRITE_TAC[P256_COMB4_E1_TRANSPOSE]);;

let P256_COMB4_E1_SWAR_MSK_BITS = prove
 (let w = `w:int64` in
  mk_forall(w,p256_comb4_e1_bitconj (fun i ->
     let q = i / 8 in
     p256_comb4_e1_bit i (snd(p256_comb4_e1_swar w)),
     if q < 7 then p256_comb4_e1_bit (56 + q) w
     else mk_neg(p256_comb4_e1_bit (56 + q) w))),
  GEN_TAC THEN REWRITE_TAC[P256_COMB4_E1_OUT_MSK] THEN
  REWRITE_TAC[P256_COMB4_E1_TRANSPOSE]);;

(* ========================================================================= *)
(* The index and mask records of the comb (p256_comb4_idxrec, _maskrec)      *)
(* bit by bit, the bits of B = p256_comb_b n as bits of its four 64-bit      *)
(* words, and the record words of the SWAR code (above) for word t of B.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Byte sums: the word of nsum (0..7) (\j. 256^j * f j) with bytes f j.      *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_BYTESUM_LT = prove
 (`!f. (!j. j < 8 ==> f j < 256)
       ==> nsum (0..7) (\j. 256 EXP j * f j) < 2 EXP 64`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`256`; `f:num->num`; `8`] DIGITSUM_BOUND) THEN
  ASM_REWRITE_TAC[NUMSEG_LT; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB4_E1_ODD_MOD256 = prove
 (`!x r. r < 8 ==> (ODD((x MOD 256) DIV 2 EXP r) <=> ODD(x DIV 2 EXP r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IN_BITS_OF_NUM; ARITH_RULE `256 = 2 EXP 8`;
              BITS_OF_NUM_MOD; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

let P256_COMB4_E1_BYTESUM_BIT = prove
 (`!f i. (!j. j < 8 ==> f j < 256) /\ i < 64
         ==> (bit i (word(nsum (0..7) (\j. 256 EXP j * f j)):int64) <=>
              ODD(f (i DIV 8) DIV 2 EXP (i MOD 8)))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[BIT_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`i:num`; `8`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  MAP_EVERY ABBREV_TAC [`q = i DIV 8`; `r = i MOD 8`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `q <= 7` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP (q * 8 + r) = 256 EXP q * 2 EXP r` SUBST1_TAC THENL
   [SUBST1_TAC(ARITH_RULE `q * 8 + r = 8 * q + r`) THEN
    REWRITE_TAC[EXP_ADD; EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  W(fun (_,w) -> MP_TAC(SPECL [lhand(rand(lhand w)); `r:num`]
                              P256_COMB4_E1_ODD_MOD256)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) DIGITSUM_DIV_MOD o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
                  ASM_ARITH_TAC;
                  DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bits of the windows, of 127 - m and of m MOD 128.                         *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_BITSUM_BIT = prove
 (`!P k. ODD(nsum (0..7) (\u. 2 EXP u * bitval(P u)) DIV 2 EXP k) <=>
         k <= 7 /\ P k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_BITS_OF_NUM] THEN
  REWRITE_TAC[bitval; COND_RAND; MULT_CLAUSES] THEN
  REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
  SIMP_TAC[BITS_OF_NUM_NSUM; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0]);;

let P256_COMB4_E1_WIN_BIT = prove
 (`!n j s k. ODD(p256_comb_win n j s DIV 2 EXP k) <=>
             k <= 7 /\ ODD(p256_comb_b n DIV 2 EXP (64 * s + 8 * k + j))`,
  REWRITE_TAC[p256_comb_win; GSYM BITVAL_ODD; P256_COMB4_E1_BITSUM_BIT]);;

let P256_COMB4_E1_BITS_MOD128 = prove
 (`!w k. ODD((w MOD 128) DIV 2 EXP k) <=> k < 7 /\ ODD(w DIV 2 EXP k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_BITS_OF_NUM] THEN
  REWRITE_TAC[ARITH_RULE `128 = 2 EXP 7`; BITS_OF_NUM_MOD; IN_ELIM_THM] THEN
  CONV_TAC TAUT);;

let P256_COMB4_E1_BITS_127_SUB = prove
 (`!m k. m < 128
         ==> (ODD((127 - m) DIV 2 EXP k) <=> k < 7 /\ ~ODD(m DIV 2 EXP k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `127 - m = val(word_not(word m:7 word))` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_NOT; VAL_WORD; DIMINDEX_CONV `dimindex(:7)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC;
    REWRITE_TAC[GSYM BIT_VAL; BIT_WORD_NOT; BIT_WORD;
                DIMINDEX_CONV `dimindex(:7)`] THEN
    CONV_TAC TAUT]);;

(* the bits of an index byte and of a mask byte *)

let P256_COMB4_E1_IDX_ODD = prove
 (`!n j t k.
     k < 8
     ==> (ODD(p256_comb_idx n j t DIV 2 EXP k) <=>
          k < 7 /\
          (ODD(p256_comb_b n DIV 2 EXP (64 * t + 8 * k + j)) <=>
           ODD(p256_comb_b n DIV 2 EXP (64 * t + 56 + j))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_idx; p256_comb_top] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[P256_COMB4_E1_BITS_MOD128; P256_COMB4_E1_BITS_127_SUB;
               MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[P256_COMB4_E1_WIN_BIT; P256_COMB4_E1_BITS_MOD128] THEN
  ASM_CASES_TAC `k < 7` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 7 ==> k <= 7`]);;

let P256_COMB4_E1_IDX_LT = prove
 (`!n j t. p256_comb_idx n j t < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_idx] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 128 ==> x < 256`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ARITH_TAC]);;

let P256_COMB4_E1_ODD_255 = prove
 (`!k. k < 8 ==> ODD(255 DIV 2 EXP k)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* the bits of the record words *)

let P256_COMB4_E1_IDX_BIT = prove
 (`!n t i.
     i < 64
     ==> (bit i (word(nsum (0..7) (\j. 256 EXP j * p256_comb_idx n j t))
                  :int64) <=>
          i MOD 8 < 7 /\
          (ODD(p256_comb_b n DIV 2 EXP (64 * t + 8 * i MOD 8 + i DIV 8)) <=>
           ODD(p256_comb_b n DIV 2 EXP (64 * t + 56 + i DIV 8))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P256_COMB4_E1_BYTESUM_BIT o
    lhand o snd) THEN
  ASM_REWRITE_TAC[P256_COMB4_E1_IDX_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC P256_COMB4_E1_IDX_ODD THEN REWRITE_TAC[MOD_LT_EQ] THEN
  ARITH_TAC);;

let P256_COMB4_E1_MSK_BIT = prove
 (`!n t i.
     i < 64
     ==> (bit i (word(nsum (0..7) (\j. 256 EXP j *
                   (if p256_comb_neg n j t then 255 else 0))):int64) <=>
          if i DIV 8 < 7
          then ODD(p256_comb_b n DIV 2 EXP (64 * t + 56 + i DIV 8))
          else ~ODD(p256_comb_b n DIV 2 EXP (64 * t + 56 + i DIV 8)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P256_COMB4_E1_BYTESUM_BIT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `i MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p256_comb_neg; p256_comb_top] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[P256_COMB4_E1_ODD_255; DIV_0; ODD]);;

(* ------------------------------------------------------------------------- *)
(* The bits of B as the bits of its words.                                   *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_BW_CONS = prove
 (`!w ws k. k < 64
            ==> (ODD(bignum_of_wordlist (CONS w ws) DIV 2 EXP k) <=> bit k w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_VAL] THEN
  MP_TAC(SPECL [`w:int64`; `ws:int64 list`] BIGNUM_OF_WORDLIST_MOD) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM IN_BITS_OF_NUM; BITS_OF_NUM_MOD; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

let P256_COMB4_E1_BW_BITS = prove
 (`!b0 b1 b2 b3:int64 n.
     bignum_of_wordlist [b0;b1;b2;b3] = p256_comb_b n
     ==> (!k. k < 64
              ==> (bit k b0 <=> ODD(p256_comb_b n DIV 2 EXP (64 * 0 + k)))) /\
         (!k. k < 64
              ==> (bit k b1 <=> ODD(p256_comb_b n DIV 2 EXP (64 * 1 + k)))) /\
         (!k. k < 64
              ==> (bit k b2 <=> ODD(p256_comb_b n DIV 2 EXP (64 * 2 + k)))) /\
         (!k. k < 64
              ==> (bit k b3 <=> ODD(p256_comb_b n DIV 2 EXP (64 * 3 + k))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `64 * 0 + k = k`;
              ARITH_RULE `64 * 1 + k = 64 + k`;
              ARITH_RULE `64 * 2 + k = 64 + 64 + k`;
              ARITH_RULE `64 * 3 + k = 64 + 64 + 64 + k`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; BIGNUM_OF_WORDLIST_DIV] THEN
  SIMP_TAC[P256_COMB4_E1_BW_CONS]);;

(* ------------------------------------------------------------------------- *)
(* The record words of the SWAR code for a word w holding bits 64 t .. 64 t  *)
(* + 63 of B: the index word and the mask word of record t.                  *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_e1_bitinst lemma i =
  let th1 = SPEC (mk_small_numeral i) lemma in
  let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
  CONV_RULE (RAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[])) th2;;

let P256_COMB4_E1_WORD_TAC lemma swarbits : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS(CONV_RULE EXPAND_CASES_CONV th) in
    REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_64] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[swarbits] THEN
    REWRITE_TAC(map (p256_comb4_e1_bitinst (SPECL [`n:num`; `t:num`] lemma))
                    (0--63)) THEN
    REWRITE_TAC(map GSYM ths));;

let P256_COMB4_E1_IDX_WORD = prove
 (let w = `w:int64` in
  list_mk_forall([`n:num`; `t:num`; w],
   mk_imp(`!k. k < 64 ==> (bit k (w:int64) <=>
                           ODD(p256_comb_b n DIV 2 EXP (64 * t + k)))`,
          mk_eq(fst(p256_comb4_e1_swar w),
                `word(nsum (0..7) (\j. 256 EXP j * p256_comb_idx n j t))
                 :int64`))),
  P256_COMB4_E1_WORD_TAC P256_COMB4_E1_IDX_BIT P256_COMB4_E1_SWAR_IDX_BITS);;

let P256_COMB4_E1_MSK_WORD = prove
 (let w = `w:int64` in
  list_mk_forall([`n:num`; `t:num`; w],
   mk_imp(`!k. k < 64 ==> (bit k (w:int64) <=>
                           ODD(p256_comb_b n DIV 2 EXP (64 * t + k)))`,
          mk_eq(snd(p256_comb4_e1_swar w),
                `word(nsum (0..7) (\j. 256 EXP j *
                   (if p256_comb_neg n j t then 255 else 0))):int64`))),
  P256_COMB4_E1_WORD_TAC P256_COMB4_E1_MSK_BIT P256_COMB4_E1_SWAR_MSK_BITS);;

(* the 128-bit records from their two 64-bit halves *)

let P256_COMB4_E1_IDXREC = prove
 (`!n t. word_join (word 18446744073709551615:int64)
          (word(nsum (0..7) (\j. 256 EXP j * p256_comb_idx n j t)):int64) =
         (word(p256_comb4_idxrec n t):int128)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[word_join; p256_comb4_idxrec; DIMINDEX_64; VAL_WORD] THEN
  MP_TAC(ISPEC `\j. p256_comb_idx n j t` P256_COMB4_E1_BYTESUM_LT) THEN
  REWRITE_TAC[P256_COMB4_E1_IDX_LT] THEN SIMP_TAC[MOD_LT] THEN
  DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN ARITH_TAC);;

let P256_COMB4_E1_MSKREC = prove
 (`!n t. word_join (word 0:int64)
          (word(nsum (0..7) (\j. 256 EXP j *
                 (if p256_comb_neg n j t then 255 else 0))):int64) =
         (word(p256_comb4_maskrec n t):int128)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[word_join; p256_comb4_maskrec; DIMINDEX_64; VAL_WORD] THEN
  MP_TAC(ISPEC `\j. if p256_comb_neg n j t then 255 else 0`
                P256_COMB4_E1_BYTESUM_LT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

(* ========================================================================= *)
(* The proof of the ENTRY1 segment pc+0x2c .. pc+0x278 of the comb (147      *)
(* instructions, steps 1..147 from state s0), as a tactic in the EXEC        *)
(* theorem of the code: the saved result pointer, x28 = sp + 512, the scalar *)
(* reduced to k = n MOD n_256, the flip word, K = p256_comb_kodd n, the      *)
(* words b_0..b_3 of B = p256_comb_b n, and for each table t the SWAR index  *)
(* and mask words stored as the two 16-byte records at sp + 3072 + 32 t.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Assumption helpers.                                                       *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_e1_is_read_eq tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),_) -> true
  | _ -> false;;

let p256_comb4_e1_read_comp tm = rand(rator(lhs tm));;

let p256_comb4_e1_value c (asl,w) =
  rhs(concl(snd(find (fun (_,th) -> let tm = concl th in
     p256_comb4_e1_is_read_eq tm && p256_comb4_e1_read_comp tm = c) asl)));;

let P256_COMB4_E1_FILTER_ASM_TAC p : tactic = fun (asl,w) ->
  ALL_TAC (filter (fun (_,th) -> p (concl th)) asl,w);;

let P256_COMB4_E1_DROP_REGS_TAC regs : tactic =
  P256_COMB4_E1_FILTER_ASM_TAC (fun tm ->
    not(p256_comb4_e1_is_read_eq tm &&
        mem (p256_comb4_e1_read_comp tm) regs));;

(* ------------------------------------------------------------------------- *)
(* The start: arguments, scalar digits, initial state.                       *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_INIT_TAC : tactic =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL; C_ARGUMENTS; SOME_FLAGS] THEN
  STRIP_TAC THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0`;;

(* ------------------------------------------------------------------------- *)
(* Steps 1..40: k = n MOD n_256 (k_0..k_3), the flip word at sp+3200,        *)
(* K = kodd (kk_0..kk_3) and B (b_0..b_3, the table words in x9..x12).       *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_SCALAR_TAC execth : tactic =
  ARM_STEPS_TAC execth (1--16) THEN
  ARM_ACCSTEPS_TAC execth [17;18;19;20] (17--24) THEN
  SUBGOAL_THEN `carry_s20 <=> n < n_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[n_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
      [if n < n_256 then n_0 else sum_s17;
       if n < n_256 then n_1 else sum_s18;
       if n < n_256 then n_2 else sum_s19;
       if n < n_256 then n_3 else sum_s20] =
    n MOD n_256` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` P256_COMB4_E1_MOD_REDUCE) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `n < n_256` THEN ASM_REWRITE_TAC[] THENL
     [EXPAND_TAC "n" THEN REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LT]) THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; n_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  MAP_EVERY (fun (v,t) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),t)))
   [("k_0",`if n < n_256 then n_0:int64 else sum_s17`);
    ("k_1",`if n < n_256 then n_1:int64 else sum_s18`);
    ("k_2",`if n < n_256 then n_2:int64 else sum_s19`);
    ("k_3",`if n < n_256 then n_3:int64 else sum_s20`)] THEN
  ABBREV_TAC `k = n MOD n_256` THEN
  SUBGOAL_THEN `k < n_256` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC execth [25;26;27;28] (25--28) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s25;sum_s26;sum_s27;sum_s28] = n_256 - k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `k < n_256` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES; n_256] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    UNDISCH_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[bignum_of_wordlist; n_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ARM_STEPS_TAC execth (29--35) THEN
  SUBGOAL_THEN `val (word_and k_0 (word 1):int64) = 0 <=> p256_comb_flip n`
  ASSUME_TAC THENL
   [REWRITE_TAC[p256_comb_flip; P256_COMB4_E1_VAL_AND1_EQ0] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3] = k`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[P256_COMB4_E1_EVEN_BIGNUM];
    ALL_TAC] THEN
  POP_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; P256_COMB4_E1_COND_WORD01])) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [if ~p256_comb_flip n then k_0 else sum_s25;
      if ~p256_comb_flip n then k_1 else sum_s26;
      if ~p256_comb_flip n then k_2 else sum_s27;
      if ~p256_comb_flip n then k_3 else sum_s28] =
    p256_comb_kodd n` ASSUME_TAC THENL
   [REWRITE_TAC[p256_comb_kodd; GSYM p256_comb_flip] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `p256_comb_flip n` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (v,t) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),t)))
   [("kk_0",`if ~p256_comb_flip n then k_0:int64 else sum_s25`);
    ("kk_1",`if ~p256_comb_flip n then k_1:int64 else sum_s26`);
    ("kk_2",`if ~p256_comb_flip n then k_2:int64 else sum_s27`);
    ("kk_3",`if ~p256_comb_flip n then k_3:int64 else sum_s28`)] THEN
  ARM_STEPS_TAC execth (36--40) THEN
  (fun gl ->
     let bws = map (fun r -> p256_comb4_e1_value r gl)
                   [`X9`;`X10`;`X11`;`X12`] in
     (SUBGOAL_THEN
       (mk_eq(mk_comb(`bignum_of_wordlist`,mk_list(bws,`:int64`)),
              `p256_comb_b n`))
       ASSUME_TAC THENL
       [ASM_REWRITE_TAC[P256_COMB4_E1_HALVE_TOP; p256_comb_b]; ALL_TAC] THEN
      MAP_EVERY (fun (v,t) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),t)))
        (zip ["b_0";"b_1";"b_2";"b_3"] bws)) gl);;

(* ------------------------------------------------------------------------- *)
(* Steps 41..147: the SWAR constants, x3 = sp + 3072, x17 = all ones, and    *)
(* the four tables (23 instructions each, from step 56 + 23 t): after the    *)
(* 21 computing steps the index and mask words are rewritten to the record   *)
(* halves (P256_COMB4_E1_IDX_WORD, P256_COMB4_E1_MSK_WORD), then stored.     *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_SWAR_REWRITE_TAC t : tactic = fun (asl,w as gl) ->
  let bt = mk_var("b_" ^ string_of_int t,`:int64`) in
  let bth = snd(find (fun (_,th) -> let c = concl th in is_eq c &&
       rhs c = `p256_comb_b n` &&
       (try fst(dest_const(rator(lhs c))) = "bignum_of_wordlist"
        with Failure _ -> false)) asl) in
  let hyp_t = el t (CONJUNCTS(MATCH_MP P256_COMB4_E1_BW_BITS bth)) in
  let tt = mk_small_numeral t in
  let th15 = MP (SPECL [`n:num`; tt; bt] P256_COMB4_E1_IDX_WORD) hyp_t
  and th16 = MP (SPECL [`n:num`; tt; bt] P256_COMB4_E1_MSK_WORD) hyp_t in
  let x15,x16 = p256_comb4_e1_swar bt in
  if p256_comb4_e1_value `X15` gl <> x15 ||
     p256_comb4_e1_value `X16` gl <> x16
  then failwith "P256_COMB4_E1_SWAR_REWRITE_TAC: unexpected SWAR terms" else
  RULE_ASSUM_TAC(fun th -> let c = concl th in
    if is_eq c && (rhs c = x15 || rhs c = x16)
    then REWRITE_RULE[th15; th16] th else th) gl;;

let P256_COMB4_E1_TABLE_TAC execth t : tactic =
  let k0 = 56 + 23 * t in
  ARM_STEPS_TAC execth (k0--(k0+20)) THEN
  P256_COMB4_E1_SWAR_REWRITE_TAC t THEN
  ARM_STEPS_TAC execth ((k0+21)--(k0+22)) THEN
  P256_COMB4_E1_DROP_REGS_TAC
   [el t [`X9`;`X10`;`X11`;`X12`]; `X13`; `X14`];;

let P256_COMB4_E1_RECORDS_TAC execth : tactic =
  ARM_STEPS_TAC execth (41--55) THEN
  MAP_EVERY (P256_COMB4_E1_TABLE_TAC execth) (0--3);;

(* ------------------------------------------------------------------------- *)
(* The postcondition: the 16-byte records from their 8-byte halves.          *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_E1_MERGE_TAC : tactic = fun (asl,w as gl) ->
  let pcth = snd(find (fun (_,th) -> let c = concl th in
                   p256_comb4_e1_is_read_eq c &&
                   p256_comb4_e1_read_comp c = `PC`) asl) in
  let st = rand(lhs(concl pcth)) in
  let is64 tm = p256_comb4_e1_is_read_eq tm &&
    (match p256_comb4_e1_read_comp tm with
       Comb(Comb(Const(":>",_),Const("memory",_)),
            Comb(Const("bytes64",_),_)) -> true
     | _ -> false) in
  let mfacts = filter (is64 o concl) (map snd asl) in
  let mk a =
    let rtm = vsubst [mk_small_numeral a,`a:num`; st,`s:armstate`]
      `read (memory :> bytes128 (word_add stackpointer (word a))) s` in
    CONV_RULE (RAND_CONV(PURE_REWRITE_CONV mfacts THENC
                         PURE_REWRITE_CONV[P256_COMB4_E1_IDXREC;
                                           P256_COMB4_E1_MSKREC]))
      (READ_MEMORY_MERGE_CONV 1 rtm) in
  MAP_EVERY (ASSUME_TAC o mk) (map (fun k -> 3072 + 16 * k) (0--7)) gl;;

let P256_COMB4_E1_FINAL_TAC : tactic =
  P256_COMB4_E1_MERGE_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The whole segment, for the EXEC theorem execth of the code.               *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_ENTRY1_TAC execth : tactic =
  P256_COMB4_E1_INIT_TAC THEN
  P256_COMB4_E1_SCALAR_TAC execth THEN
  P256_COMB4_E1_RECORDS_TAC execth THEN
  P256_COMB4_E1_FINAL_TAC;;

(* ========================================================================= *)
(* Core tactics for the field-operation macros of the four-table comb        *)
(* p256_montjscalarmulbase_alt: for each macro kind (add, sub, mul, sqr,     *)
(* half, dot) a tactic P256_COMB4_<KIND>_CORE_GEN_TAC execth proving, with   *)
(* the execution theorem execth of the code, the instance of the template    *)
(* p256_comb4_<kind>_tmpl (in the main proof file) that                      *)
(* ARM_MACRO_SIM_ABBREV_TAC hands to its core tactic: one instance of the    *)
(* macro, from its first to its last instruction, stores p256_comb_<kind> of *)
(* its reduced inputs, itself reduced. The main proof file instantiates them *)
(* as P256_COMB4_<KIND>_CORE_TAC with the execution theorem of the code with *)
(* the table address variable `tables`.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Arithmetic lemmas: the macro results as the operations p256_comb_<op>.    *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_REM_BOUND = prove
 (`!x:num e. &x:int = e rem &p_256 ==> x < p_256 /\ &x:int = e rem &p_256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_LT_REM THEN REWRITE_TAC[INT_OF_NUM_LT; p_256] THEN
  ARITH_TAC);;

let P256_COMB4_ADD_FINISH = prove
 (`!x a b. x = (a + b) MOD p_256
           ==> x < p_256 /\ &x = p256_comb_add (&a) (&b)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_add; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_256] THEN ARITH_TAC);;

let P256_COMB4_HALF_INV2 = prove
 (`inverse_mod p_256 2 = (p_256 + 1) DIV 2`,
  MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN REWRITE_TAC[p_256] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB4_HALF_FINISH = prove
 (`!x a. x = (inverse_mod p_256 2 * a) MOD p_256
         ==> x < p_256 /\ &x = p256_comb_half (&a)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_half; P256_COMB4_HALF_INV2; INT_OF_NUM_CLAUSES;
              INT_OF_NUM_REM] THEN
  REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[MOD_LT_EQ; p_256] THEN ARITH_TAC);;

let P256_COMB4_MUL_FINISH = prove
 (`!x a b. x = (inverse_mod p_256 (2 EXP 256) * a * b) MOD p_256
           ==> x < p_256 /\ &x = p256_comb_mul (&a) (&b)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_mul; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_256] THEN ARITH_TAC);;

let P256_COMB4_SQR_FINISH = prove
 (`!x a. x = (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256
         ==> x < p_256 /\ &x = p256_comb_sqr (&a)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_sqr; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_256] THEN ARITH_TAC);;

let P256_COMB4_DOT_FINISH = prove
 (`!x a b c d.
        x = (inverse_mod p_256 (2 EXP 256) * (a * b + c * d)) MOD p_256
        ==> x < p_256 /\ &x = p256_comb_dot (&a) (&b) (&c) (&d)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_dot; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  REWRITE_TAC[MOD_LT_EQ; p_256] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Common tactics.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The core goal may still mention reads of a state variable (if the caller  *)
(* did not know some base register): generalize them to plain variables.     *)

let P256_COMB4_ABSTRACT_READS_TAC : tactic =
  fun (asl,w) ->
    let fvs = frees w in
    let isread t =
      match t with
        Comb(Comb(Const("read",_),_),s) ->
          is_var s && type_of s = `:armstate` && mem s fvs
      | _ -> false in
    let tms = setify (find_terms isread w) in
    if tms = [] then ALL_TAC (asl,w) else
    let avoid = ref (itlist (union o thm_frees o snd) asl fvs) in
    let gen tm =
      let v = variant !avoid (mk_var("p256_comb4_base",type_of tm)) in
      avoid := v :: !avoid;
      SPEC_TAC(tm,v) THEN X_GEN_TAC v in
    MAP_EVERY gen tms (asl,w);;

(* Prove the goal at once (so that the justification is done when the core   *)
(* tactic runs) and accept the theorem.                                      *)

let P256_COMB4_EAGER_TAC (tac:tactic) : tactic =
  fun g -> ACCEPT_TAC (TAC_PROOF(g,tac)) g;;

(* The components excluded from accumulation: the base registers, whose      *)
(* values may have the form of a sum.                                        *)

let p256_comb4_accexcl = [`SP`; `X26`; `X28`];;

let P256_COMB4_ACCSTEPS_TAC execth anums snums =
  ARM_XACCSTEPS_TAC execth p256_comb4_accexcl anums snums;;

let P256_COMB4_CORE_PROLOGUE_TAC : tactic =
  P256_COMB4_ABSTRACT_READS_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* sub_p256 (19 instructions): (a - b) mod p_256 for a, b < p_256.           *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_SUB_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
 (P256_COMB4_CORE_PROLOGUE_TAC THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN
  P256_COMB4_ACCSTEPS_TAC execth [3;4;7;8] (1--8) THEN
  SUBGOAL_THEN `carry_s8 <=> a < b` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC execth [9] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  P256_COMB4_ACCSTEPS_TAC execth [10;13;14;17] (10--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p256_comb_sub] THEN MATCH_MP_TAC P256_COMB4_REM_BOUND THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s19" THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(a < b))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 256` THEN
  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_256`; `b < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&a:real < &b` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["a"; "b"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* add_p256 (25 instructions): (a + b) mod p_256 for a, b < p_256.           *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_ADD_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
 (P256_COMB4_CORE_PROLOGUE_TAC THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN
  P256_COMB4_ACCSTEPS_TAC execth [3;4;7;8;9] (1--9) THEN
  SUBGOAL_THEN
   `2 EXP 256 * bitval carry_s8 +
    bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8] =
    a + b`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  P256_COMB4_ACCSTEPS_TAC execth [10;12;13;15] (10--15) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN
   `carry_s15 <=>
    bignum_of_wordlist [sum_s3; sum_s4; sum_s7; sum_s8] < p_256`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_256;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ARM_STEPS_TAC execth [16;17] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `word_neg(word(bitval(p_256 <= a + b))):int64` o
    MATCH_MP (MESON[] `read X3 s = z ==> !w. z = w ==> read X3 s = w`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[BITVAL_BOUND; MOD_LT; ADD_EQ_0; BITVAL_EQ_0;
             ARITH_RULE `a <= 1 /\ b <= 1 ==> a + b <  2 EXP 64`] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (funpow 5 RAND_CONV) [SYM th]) THEN
    BOOL_CASES_TAC `carry_s8:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; ADD_CLAUSES; COND_SWAP; MULT_CLAUSES;
                ADD_CLAUSES; WORD_MASK] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    DISCH_TAC] THEN
  P256_COMB4_ACCSTEPS_TAC execth [18;20;21;23] (18--25) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC P256_COMB4_ADD_FINISH THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s25" THEN
  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_256`; `b < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (MESON[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]
   `x:num = m + n ==> &m + &n = &x`)) THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REWRITE_TAC[WORD_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* half_p256 (17 instructions): a / 2 mod p_256 for a < p_256.               *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_HALF_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
 (P256_COMB4_CORE_PROLOGUE_TAC THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  ARM_STEPS_TAC execth (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_LZERO; WORD_AND_1_BITVAL]) THEN
  SUBGOAL_THEN `bit 0 (n_0:int64) <=> ODD a` SUBST_ALL_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[BIT_LSB; ODD_ADD; ODD_MULT; ODD_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  P256_COMB4_ACCSTEPS_TAC execth [5;7;8;10] (5--17) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC P256_COMB4_HALF_FINISH THEN
  SUBGOAL_THEN
   `(inverse_mod p_256 2 * a) MOD p_256 =
    (if ODD a then a + p_256 else a) DIV 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[MOD_UNIQUE] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN UNDISCH_TAC `a < p_256` THEN ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN MATCH_MP_TAC CONG_DIV_COPRIME THEN
    REWRITE_TAC[COPRIME_2; DIVIDES_2; GSYM NOT_ODD] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[p_256; ODD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COND_ID] THEN REWRITE_TAC[COND_RATOR; COND_RAND] THEN
    REWRITE_TAC[COND_ID; NUMBER_RULE
     `(n + p:num == m) (mod p) <=> (n == m) (mod p)`] THEN
    MATCH_MP_TAC(NUMBER_RULE
       `(x * y == 1) (mod n) ==> (a == x * y * a) (mod n)`) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_2] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 256 * bitval(carry_s10) +
    bignum_of_wordlist [sum_s5; sum_s7; sum_s8; sum_s10] =
    if ODD a then a + p_256 else a`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
    ASM_REWRITE_TAC[] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s17" THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
  REWRITE_TAC[MATCH_MP VAL_WORD_SUBWORD_JOIN_64 (ARITH_RULE `1 <= 64`)] THEN
  SIMP_TAC[VAL_WORD_BITVAL; ADD_CLAUSES; bignum_of_wordlist; MULT_CLAUSES;
           BITVAL_BOUND_ALT; MOD_LT; EXP_1] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Machinery for the Montgomery macros: stepping with the accumulator facts  *)
(* kept out of the assumptions until the end, selection of accumulator       *)
(* facts by step range, and reuse of the arithmetic proof between instances. *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_is_acc =
  let mf1 = can (term_match [] `&2 pow 64 * c + h:real = x`)
  and mf2 = can (term_match [] `--(&2 pow 64) * c + h:real = x`) in
  fun th -> let t = concl th in mf1 t || mf2 t;;

(* The step number of an accumulator fact: the largest n among the variables *)
(* sum_s<n>, carry_s<n>, mulhi_s<n>, mullo_s<n> on its left.                 *)

let p256_comb4_acc_index th =
  let idx v =
    let n = fst(dest_var v) in
    try let i = String.rindex n 's' in
        int_of_string (String.sub n (i+1) (String.length n - i - 1))
    with _ -> -1 in
  itlist (fun v m -> max (idx v) m) (frees(lhand(concl th))) (-1);;

let P256_COMB4_ACC_RANGE_LIST lo hi (ttac:thm list -> tactic) : tactic =
  ACCUMULATOR_ASSUM_LIST (fun ths ->
    ttac (filter (fun th -> let i = p256_comb4_acc_index th in
                            lo <= i && i <= hi) ths));;

(* Accumulator facts are moved out of the assumption list after each step    *)
(* (they are not needed by the stepping) and put back at the end. A fact     *)
(* still mentioning word_shl is left in place: a later lsr step rewrites it  *)
(* with its abbreviation.                                                    *)

let P256_COMB4_STASH_TAC (stash:thm list ref) : tactic =
  let isshl t = match t with
      Comb(Comb(Const("word_shl",_),_),_) -> true | _ -> false in
  let shl = can (find_term isshl) in
  POP_ASSUM_LIST (fun ths ->
    let ths1,ths2 =
      partition (fun th -> p256_comb4_is_acc th && not (shl (concl th))) ths in
    stash := ths1 @ !stash; MAP_EVERY ASSUME_TAC (rev ths2));;

let P256_COMB4_STASH_ACCSTEPS_TAC execth anums snums : tactic =
  fun g ->
    let stash = ref [] in
    (MAP_EVERY (fun n ->
       let s = "s"^string_of_int n in
       ARM_SINGLE_STEP_TAC execth s THEN
       (if mem n anums then
          TRY(ACCUMULATEX_ARITH_TAC p256_comb4_accexcl s THEN CLARIFY_TAC) THEN
          P256_COMB4_STASH_TAC stash
        else ALL_TAC)) snums THEN
     (fun g -> let ths = !stash in
               stash := []; MAP_EVERY ASSUME_TAC (rev ths) g))
    g;;

(* Every instance of a macro leaves the same arithmetic goal and the same    *)
(* arithmetic assumptions (the names come from the step numbers), so the     *)
(* theorem proved for the first instance is reused for the others when its   *)
(* conclusion and hypotheses match; otherwise the proof is redone.           *)

let P256_COMB4_CACHED_TAC (cache:thm option ref) (tac:tactic) : tactic =
  fun (asl,w) ->
    let ok th =
      aconv (concl th) w &&
      forall (fun h -> exists (fun (_,a) -> aconv (concl a) h) asl) (hyp th) in
    match !cache with
      Some th when ok th -> ACCEPT_TAC th (asl,w)
    | _ -> let th = TAC_PROOF((asl,w),tac) in
           cache := Some th; ACCEPT_TAC th (asl,w);;

(* The exact Montgomery relation of a block of four montreds steps: the      *)
(* zero carries are found by DECARRY_RULE, the sums are substituted by       *)
(* DESUM_RULE (integer forms), then the relation is linear arithmetic.       *)

let P256_COMB4_DESUM_ZERO_TAC (ths:thm list) : tactic =
  let zths = filter (is_ratconst o rand o concl) (DECARRY_RULE ths) in
  let dths = DESUM_RULE ths in
  REWRITE_TAC dths THEN REWRITE_TAC zths;;

(* ------------------------------------------------------------------------- *)
(* montmul_p256 (117 instructions): a * b / 2^256 mod p_256 for a, b < p_256 *)
(* (the product, four shift-based Montgomery steps, the high half added,     *)
(* one conditional subtraction).                                             *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_mul_anums =
  [3;5;7;9;11;12;14;15] @ (17--24) @ [26;28;30] @ (32--41) @ [43;45;47] @
  (49--58) @ [60] @ (63--69) @ [71;73;75;76] @ (78--84) @ (86--92) @
  (94--104) @ (107--111);;

let P256_COMB4_MUL_ARITH_TAC =
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s101; sum_s102; sum_s103; sum_s104;
           word(bitval carry_s104)]` THEN
  SUBGOAL_THEN
   `2 EXP 256 * t =
    a * b + p_256 * bignum_of_wordlist [mullo_s3; sum_s66; sum_s81; sum_s89]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "t"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256;
                VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 0 105 P256_COMB4_DESUM_ZERO_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t < 2 * p_256 /\ (2 EXP 256 * t == a * b) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `a * b < p_256 * p_256 /\
        bignum_of_wordlist [mullo_s3; sum_s66; sum_s81; sum_s89] < 2 EXP 256`
      MP_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPEC `[mullo_s3:int64; sum_s66; sum_s81; sum_s89]`
            BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
          REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
        UNDISCH_TAC
         `2 EXP 256 * t =
          a * b +
          p_256 * bignum_of_wordlist [mullo_s3; sum_s66; sum_s81; sum_s89]` THEN
        REWRITE_TAC[p_256] THEN ARITH_TAC];
      UNDISCH_TAC
       `2 EXP 256 * t =
        a * b +
        p_256 * bignum_of_wordlist [mullo_s3; sum_s66; sum_s81; sum_s89]` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  TRANS_TAC EQ_TRANS `t MOD p_256` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t < p_256 then &t:real else &t - &p_256`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s111 <=> t < p_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 106 117
     (MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
  P256_COMB4_ACC_RANGE_LIST 106 117 (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let p256_comb4_mul_cache = ref (None:thm option);;

let P256_COMB4_MUL_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
   (P256_COMB4_CORE_PROLOGUE_TAC THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
    P256_COMB4_STASH_ACCSTEPS_TAC execth p256_comb4_mul_anums (1--117) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC P256_COMB4_MUL_FINISH THEN
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s117" THEN
    P256_COMB4_CACHED_TAC p256_comb4_mul_cache P256_COMB4_MUL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* montsqr_p256 (95 instructions): a^2 / 2^256 mod p_256 for a < p_256.      *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_sqr_anums =
  [2;5;7] @ (9--11) @ (13--15) @ (17--18) @ (20--29) @ [31] @ (33--35) @
  (37--39) @ (41--43) @ [45] @ (47--53) @ (55--61) @ (63--69) @ (71--81) @
  (85--89);;

let P256_COMB4_SQR_ARITH_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[COND_SWAP; GSYM WORD_BITVAL]) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s78; sum_s79; sum_s80; sum_s81; word(bitval carry_s81)]` THEN
  SUBGOAL_THEN
   `2 EXP 256 * t =
    a EXP 2 + p_256 * bignum_of_wordlist [mullo_s31; sum_s50; sum_s58; sum_s66]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "t"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256;
                VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 0 82 P256_COMB4_DESUM_ZERO_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t < 2 * p_256 /\ (2 EXP 256 * t == a EXP 2) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `a EXP 2 < p_256 * p_256 /\
        bignum_of_wordlist [mullo_s31; sum_s50; sum_s58; sum_s66] < 2 EXP 256`
      MP_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPEC `[mullo_s31:int64; sum_s50; sum_s58; sum_s66]`
            BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
          REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
        UNDISCH_TAC
         `2 EXP 256 * t =
          a EXP 2 +
          p_256 *
          bignum_of_wordlist [mullo_s31; sum_s50; sum_s58; sum_s66]` THEN
        REWRITE_TAC[p_256] THEN ARITH_TAC];
      UNDISCH_TAC
       `2 EXP 256 * t =
        a EXP 2 +
        p_256 * bignum_of_wordlist [mullo_s31; sum_s50; sum_s58; sum_s66]` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  TRANS_TAC EQ_TRANS `t MOD p_256` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a EXP 2) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a EXP 2) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t < p_256 then &t:real else &t - &p_256`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s89 <=> t < p_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 83 95
     (MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
  P256_COMB4_ACC_RANGE_LIST 83 95 (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let p256_comb4_sqr_cache = ref (None:thm option);;

let P256_COMB4_SQR_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
   (P256_COMB4_CORE_PROLOGUE_TAC THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
    P256_COMB4_STASH_ACCSTEPS_TAC execth p256_comb4_sqr_anums (1--95) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC P256_COMB4_SQR_FINISH THEN
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s95" THEN
    P256_COMB4_CACHED_TAC p256_comb4_sqr_cache P256_COMB4_SQR_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* montdot_p256 (203 instructions): (a * b + c * d) / 2^256 mod p_256 for    *)
(* a, b, c, d < p_256 (the two products and their sum, four Montgomery       *)
(* steps, the high half added giving t < 3 * p_256, two conditional          *)
(* subtractions).                                                            *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_dot_anums =
  [5;7;9;10;12;13] @ (15--24) @ [26;28;30] @ (32--41) @ [43;45;47] @
  (49--58) @ [60;62;64;66;67;72;74;76;77;79;80] @ (82--91) @ [93;95;97] @
  (99--108) @ [110;112;114] @ (116--125) @ [127;129;131] @ (133--142) @
  (145--151) @ (153--159) @ (161--167) @ (169--180) @ (183--187) @
  (193--197);;

let P256_COMB4_DOT_ID_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s176; sum_s177; sum_s178; sum_s179; sum_s180]` THEN
  SUBGOAL_THEN
   `2 EXP 256 * t =
    (a * b + c * d) +
    p_256 * bignum_of_wordlist [sum_s135; sum_s148; sum_s156; sum_s164]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"; "t"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256;
                VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 0 180 P256_COMB4_DESUM_ZERO_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC];;

let P256_COMB4_DOT_BOUND_TAC =
  SUBGOAL_THEN `t < 3 * p_256 /\ (2 EXP 256 * t == a * b + c * d) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `a * b < p_256 * p_256 /\ c * d < p_256 * p_256 /\
        bignum_of_wordlist [sum_s135; sum_s148; sum_s156; sum_s164] < 2 EXP 256`
      MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPEC `[sum_s135:int64; sum_s148; sum_s156; sum_s164]`
            BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
          REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
        UNDISCH_TAC
         `2 EXP 256 * t =
          (a * b + c * d) +
          p_256 *
          bignum_of_wordlist [sum_s135; sum_s148; sum_s156; sum_s164]` THEN
        REWRITE_TAC[p_256] THEN ARITH_TAC];
      UNDISCH_TAC
       `2 EXP 256 * t =
        (a * b + c * d) +
        p_256 *
        bignum_of_wordlist [sum_s135; sum_s148; sum_s156; sum_s164]` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC];;

let P256_COMB4_DOT_STAGE1_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [if carry_s187 then sum_s176 else sum_s183;
      if carry_s187 then sum_s177 else sum_s184;
      if carry_s187 then sum_s178 else sum_s185;
      if carry_s187 then sum_s179 else sum_s186;
      if carry_s187 then sum_s180 else sum_s187] < 2 * p_256 /\
    (bignum_of_wordlist
     [if carry_s187 then sum_s176 else sum_s183;
      if carry_s187 then sum_s177 else sum_s184;
      if carry_s187 then sum_s178 else sum_s185;
      if carry_s187 then sum_s179 else sum_s186;
      if carry_s187 then sum_s180 else sum_s187] == t) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `carry_s187 <=> t < p_256` ASSUME_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
      EXPAND_TAC "t" THEN
      REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
      P256_COMB4_ACC_RANGE_LIST 181 187
       (MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (is_iff o concl)) THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[CONG_REFL] THEN UNDISCH_TAC `t < p_256` THEN ARITH_TAC;
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist [sum_s183; sum_s184; sum_s185; sum_s186; sum_s187] +
      p_256 = t`
    MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
      EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_256] THEN
      P256_COMB4_ACC_RANGE_LIST 181 187
       (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_BITVAL_NOT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      UNDISCH_TAC `t < 3 * p_256` THEN
      SPEC_TAC(`bignum_of_wordlist
                 [sum_s183; sum_s184; sum_s185; sum_s186; sum_s187]`,
               `x:num`) THEN
      GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUMBER_RULE]];
    ALL_TAC];;

let P256_COMB4_DOT_STAGE2_TAC =
  ABBREV_TAC
   `t1 = bignum_of_wordlist
     [if carry_s187 then sum_s176 else sum_s183;
      if carry_s187 then sum_s177 else sum_s184;
      if carry_s187 then sum_s178 else sum_s185;
      if carry_s187 then sum_s179 else sum_s186;
      if carry_s187 then sum_s180 else sum_s187]` THEN
  TRANS_TAC EQ_TRANS `t1 MOD p_256` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!e t1 t x i p:num.
        (t1 == t) (mod p) /\ (e * t == x) (mod p) /\ (e * i == 1) (mod p)
        ==> (t1 == i * x) (mod p)`) THEN
    MAP_EVERY EXISTS_TAC [`2 EXP 256`; `t:num`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t1 < p_256 then &t1:real else &t1 - &p_256`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s197 <=> t1 < p_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t1" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    P256_COMB4_ACC_RANGE_LIST 188 203
     (MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t1" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
  P256_COMB4_ACC_RANGE_LIST 188 203 (MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P256_COMB4_DOT_ARITH_TAC =
  P256_COMB4_DOT_ID_TAC THEN P256_COMB4_DOT_BOUND_TAC THEN
  P256_COMB4_DOT_STAGE1_TAC THEN P256_COMB4_DOT_STAGE2_TAC;;

let p256_comb4_dot_cache = ref (None:thm option);;

let P256_COMB4_DOT_CORE_GEN_TAC execth =
  P256_COMB4_EAGER_TAC
   (P256_COMB4_CORE_PROLOGUE_TAC THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "w_" o lhand o concl) THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "z_" o lhand o concl) THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
    FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
    P256_COMB4_STASH_ACCSTEPS_TAC execth p256_comb4_dot_anums (1--203) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC P256_COMB4_DOT_FINISH THEN
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s203" THEN
    P256_COMB4_CACHED_TAC p256_comb4_dot_cache P256_COMB4_DOT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The core tactics for the code of p256_montjscalarmulbase_alt.             *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The focused step P256_SCAN_STEP_TAC execth n: the symbolic execution of   *)
(* instruction n of a straight-line stretch of code (from state s<n-1> to    *)
(* state s<n>; execth is the execution theorem of the code). It is used for  *)
(* every instruction of the table scan of p256_montjscalarmulbase_alt.       *)
(*                                                                           *)
(* The standard step (as in ARM_STEPS_TAC) costs time proportional to the    *)
(* number of assumptions: it rewrites with all of them and transports every  *)
(* state fact to the new state. With the many live facts of the scan this    *)
(* dominates, so here the same step (with a memoized MAYCHANGE update) runs  *)
(* on a goal with only:                                                      *)
(*                                                                           *)
(*   - the PC, SP and flag facts and the facts of the registers occurring    *)
(*     in the decoded instruction (W<n> counts as X<n>, D/S/H/B<n> as Q<n>); *)
(*   - the memory facts overlapping the range the instruction loads (from    *)
(*     the decoded instruction: LDR/LDP with an immediate offset, LDP with   *)
(*     pre- or post-indexing; any other load keeps every memory fact);       *)
(*   - the other state facts (code, MAYCHANGE), the nonoverlapping and       *)
(*     aligned facts, and the mul/umulh pairing abbreviations.               *)
(*                                                                           *)
(* The other state facts are transported to the new state afterwards: memory *)
(* facts by one generic frame theorem per step when nothing is stored, else  *)
(* by cached orthogonality lemmas per (fact, store) pair; register facts by  *)
(* cached lemmas read R (write c y t) = read R t; odd cases by               *)
(* STATE_UPDATE_RULE. Facts not mentioning the state are put back unchanged. *)
(* The transported facts enter the new goal as ASSUMEd theorems, one by one, *)
(* and their proofs are used (PROVE_HYP) in the justification only for the   *)
(* hypotheses that the rest of the proof actually used. (Assuming them as    *)
(* one conjunction would be slower: rewriting with a theorem computes the    *)
(* free variables of its hypotheses.)                                        *)
(*                                                                           *)
(* If a load leaves a loaded register without a fact (a load range that      *)
(* missed a fact), the step is redone with every memory fact kept.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Term constants (a backquote inside a function body is parsed on every     *)
(* call, so all of them are hoisted).                                        *)
(* ------------------------------------------------------------------------- *)

let p256fs_read_gen = `read`;;
let p256fs_read_poly = `read:(A,B)component->A->B`;;
let p256fs_write_poly = `write:(A,B)component->B->A->A`;;
let p256fs_mem_tm = `memory:(armstate,int64->byte)component`;;
let p256fs_rdmem_tm =
  `read:(armstate,int64->byte)component->armstate->int64->byte`;;
let p256fs_n0 = `0` and p256fs_n8 = `8` and p256fs_n16 = `16`;;
let p256fs_val64_tm = `val:int64->num`;;
let p256fs_word_tm = `word:num->int64`
and p256fs_wadd_tm = `word_add:int64->int64->int64`;;
let p256fs_tv = `p256fst:armstate`;;
let p256fs_ty64 = `:(armstate,int64)component`
and p256fs_ty128 = `:(armstate,int128)component`
and p256fs_ty32 = `:(armstate,int32)component`;;
let p256fs_always_regs = [`PC`; `SP`; `NF`; `ZF`; `CF`; `VF`];;

(* ------------------------------------------------------------------------- *)
(* Addresses and memory facts.                                               *)
(* ------------------------------------------------------------------------- *)

(* address terms: word_add b (word k) -> (b, k) *)
let rec p256fs_dest_addr t =
  match t with
    Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when
      is_numeral k ->
      let b', k' = p256fs_dest_addr b in b', (k' + dest_small_numeral k)
  | _ -> t, 0;;

let p256fs_mk_addr (b, k) =
  if k = 0 then b else
  mk_comb(mk_comb(p256fs_wadd_tm, b),
    mk_comb(p256fs_word_tm, mk_small_numeral k));;

(* memory facts: read (memory :> bytesN A) s = t *)
let p256fs_dest_memfact c =
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
      Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const(sz,_),a))),s)),t) ->
        Some (sz, a, s, t)
  | _ -> None;;

(* small numeral expressions such as 8 * 6 *)
let rec p256fs_eval_num t =
  if is_numeral t then dest_small_numeral t else
  match t with
    Comb(Comb(Const("*",_),x),y) -> p256fs_eval_num x * p256fs_eval_num y
  | Comb(Comb(Const("+",_),x),y) -> p256fs_eval_num x + p256fs_eval_num y
  | _ -> dest_small_numeral(rhs(concl(NUM_REDUCE_CONV t)));;

(* the range of a memory fact: Some (base, offset, bytes, state) *)
let p256fs_memfact_range c =
  match p256fs_dest_memfact c with
    Some (sz, a, s, _) ->
      (try
         let a, n =
           if sz = "bytes" then
             let x, y = dest_pair a in x, p256fs_eval_num y else
           a, (match sz with
                 "bytes64" -> 8 | "bytes128" -> 16 | "bytes32" -> 4
               | "bytes16" -> 2 | "bytes8" -> 1 | _ -> failwith "") in
         let b, k = p256fs_dest_addr a in Some (b, k, n, s)
       with Failure _ -> None)
  | None -> None;;

(* non-state facts the step needs (code/stack nonoverlapping, SP alignment)  *)
let p256fs_nonstate_keep c =
  can (find_term (fun t -> match t with
      Const(("nonoverlapping_modulo" | "nonoverlapping" | "aligned"),_) -> true
    | _ -> false)) c;;

(* the mul/umulh pairing abbreviations word_zx (...) = mulhi_sN / mullo_sN   *)
(* of the step: ASSEMBLER_SIMPLIFY_TAC must see them so that the second      *)
(* instruction of a pair gets the first one's name                           *)
let p256fs_is_mulabbrev c =
  match c with
    Comb(Comb(Const("=",_),_),Var(n,_)) ->
      String.length n > 6 &&
      (let p = String.sub n 0 6 in p = "mulhi_" || p = "mullo_")
  | _ -> false;;

let rec p256fs_getwrites tm =
  match tm with
    Comb(Comb(Comb(Const("write",_),c),_),t) -> c :: p256fs_getwrites t
  | _ -> [];;

let p256fs_is_memcomp c =
  can (find_term
    (fun t -> match t with Const("memory",_) -> true | _ -> false)) c;;

(* ------------------------------------------------------------------------- *)
(* The decoded instruction, its registers and its load range.                *)
(* ------------------------------------------------------------------------- *)

let p256fs_instr_at (execth: thm * thm option array) ofs =
  match (snd execth).(ofs) with
    Some th -> rand(snd(dest_imp(snd(strip_forall(concl th)))))
  | None -> failwith "p256fs_instr_at";;

(* the code offset of state s: read PC s = word (pc + n) or word pc *)
let p256fs_pc_ofs asl s =
  let th = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("PC",_)),s')),_) ->
        s' = s
    | _ -> false) asl) in
  match rand(rhs(concl th)) with
    Comb(Comb(Const("+",_),_),n) -> dest_small_numeral n
  | _ -> 0;;

let p256fs_is_comp_ty ty =
  match ty with
    Tyapp("component",[Tyapp("armstate",[]); _]) -> true
  | _ -> false;;

(* "X12" -> Some ('X', 12) *)
let p256fs_regnum n =
  if String.length n < 2 then None else
  try Some (n.[0], int_of_string (String.sub n 1 (String.length n - 1)))
  with Failure _ -> None;;

(* the registers a register component stands for: W<n> also X<n>,            *)
(* D/S/H/B<n> also Q<n>                                                      *)
let p256fs_reg_aliases c =
  match c with
    Const(n,_) ->
      (try match p256fs_regnum n with
             Some ('W', k) -> [c; mk_const("X" ^ string_of_int k, [])]
           | Some (('D'|'S'|'H'|'B'), k) ->
             [c; mk_const("Q" ^ string_of_int k, [])]
           | _ -> [c]
       with Failure _ -> [c])
  | _ -> [c];;

(* the register components occurring in an instruction term *)
let p256fs_ins_regs ins =
  let cs = find_terms (fun t -> match t with
      Const(_,ty) -> p256fs_is_comp_ty ty | _ -> false) ins in
  setify (flat (map p256fs_reg_aliases cs));;

(* Some R for a fact read R s = v with R a constant component *)
let p256fs_regfact_comp c =
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),(Const(_,ty) as r)),_)),_)
      when p256fs_is_comp_ty ty -> Some r
  | _ -> None;;

(* the value of register r in state s *)
let p256fs_reg_value asl s r =
  rhs(concl(snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),r'),s')),_) ->
        r' = r && s' = s
    | _ -> false) asl)));;

let p256fs_reg_bytes r =
  let ty = type_of r in
  if ty = p256fs_ty64 then 8 else if ty = p256fs_ty128 then 16
  else if ty = p256fs_ty32 then 4 else failwith "p256fs_reg_bytes";;

let p256fs_imm_ofs t =
  match t with
    Comb(Const("iword",_),Comb(Const("int_of_num",_),n)) -> dest_small_numeral n
  | Comb(Const("iword",_),
         Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n))) ->
      - (dest_small_numeral n)
  | Comb(Const("word",_),n) when is_numeral n -> dest_small_numeral n
  | _ -> failwith "p256fs_imm_ofs";;

type p256fsrng = Pfsall | Pfsnone | Pfsrng of term * int * int;;

(* the memory an instruction may load (base, offset, bytes), and the         *)
(* registers it loads                                                        *)
let p256fs_load_range asl s ins =
  match strip_comb ins with
    Const("arm_LDR",_), [r; base; Comb(Const("Immediate_Offset",_),off)] ->
      (try let b, k = p256fs_dest_addr (p256fs_reg_value asl s base) in
           Pfsrng (b, k + p256fs_imm_ofs off, p256fs_reg_bytes r), [r]
       with Failure _ -> Pfsall, [])
  | Const("arm_LDP",_), [r1; r2; base; Comb(Const("Immediate_Offset",_),off)] ->
      (try let b, k = p256fs_dest_addr (p256fs_reg_value asl s base) in
           Pfsrng (b, k + p256fs_imm_ofs off, 2 * p256fs_reg_bytes r1), [r1; r2]
       with Failure _ -> Pfsall, [])
  | Const("arm_LDP",_),
    [r1; r2; base; Comb(Const("Postimmediate_Offset",_),_)] ->
      (try let b, k = p256fs_dest_addr (p256fs_reg_value asl s base) in
           Pfsrng (b, k, 2 * p256fs_reg_bytes r1), [r1; r2]
       with Failure _ -> Pfsall, [])
  | Const("arm_LDP",_),
    [r1; r2; base; Comb(Const("Preimmediate_Offset",_),off)] ->
      (try let b, k = p256fs_dest_addr (p256fs_reg_value asl s base) in
           Pfsrng (b, k + p256fs_imm_ofs off, 2 * p256fs_reg_bytes r1), [r1; r2]
       with Failure _ -> Pfsall, [])
  | Const(n,_), _ when String.length n >= 6 && String.sub n 0 6 = "arm_LD" ->
      Pfsall, []
  | _ -> Pfsnone, [];;

(* ------------------------------------------------------------------------- *)
(* Memory transport without stores: from uth: write ... s = s' writing no    *)
(* memory component, |- !d. read (memory :> d) s' = read (memory :> d) s     *)
(* ------------------------------------------------------------------------- *)

let p256fs_mem_frame =
  let rd = p256fs_rdmem_tm and mem = p256fs_mem_tm
  and d = `p256fsd:(int64->byte,A)component` in
  fun uth ->
    let utm, s' = dest_eq (concl uth) in
    let s = repeat rand utm in
    let th1 = AP_TERM (mk_comb(rd, mem)) (SYM uth) in
    let mth = TRANS th1
      (COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV ([],[]) (rand(concl th1))) in
    let lth = ISPECL [mem; d; s'] READ_COMPONENT_COMPOSE
    and rth = ISPECL [mem; d; s] READ_COMPONENT_COMPOSE in
    GEN d (TRANS lth
      (TRANS (AP_TERM (mk_icomb(p256fs_read_gen, d)) mth) (SYM rth)));;

(* ------------------------------------------------------------------------- *)
(* Stores: read memory s' = write E1 y1 (... (read memory s)) once per step, *)
(* then per fact the orthogonality of its component with each Ei by cheap    *)
(* lemma instances (same base: numeric offsets; different bases: a           *)
(* nonoverlapping fact), cached.                                             *)
(* ------------------------------------------------------------------------- *)

let P256FS_READ_MEMORY_WRITE_SUB = prove
 (`!(d:(int64->byte,A)component) y (s:armstate).
     read memory (write (memory :> d) y s) = write d y (read memory s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN
  CONV_TAC(LAND_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC);;

let P256FS_READ_WRITE_ORTH = prove
 (`!(c:(A,B)component) (d:(A,C)component) y s.
     orthogonal_components c d ==> read c (write d y s) = read c s`,
  SIMP_TAC[orthogonal_components]);;

let P256FS_ORTH_LIFTS = CONJUNCTS(prove
 (`(!(a:int64) (c:(int64->byte,A)component).
       orthogonal_components (bytes(a,8)) c
       ==> orthogonal_components (bytes64 a) c) /\
   (!(a:int64) (d:(int64->byte,A)component).
       orthogonal_components d (bytes(a,8))
       ==> orthogonal_components d (bytes64 a)) /\
   (!(a:int64) (c:(int64->byte,A)component).
       orthogonal_components (bytes(a,16)) c
       ==> orthogonal_components (bytes128 a) c) /\
   (!(a:int64) (d:(int64->byte,A)component).
       orthogonal_components d (bytes(a,16))
       ==> orthogonal_components d (bytes128 a))`,
  REWRITE_TAC[bytes128; bytes64; COMPONENT_COMPOSE_ASSOC] THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_SUB_LEFT;
    ORTHOGONAL_COMPONENTS_SUB_RIGHT]));;

let P256FS_ORTH_LT = prove
 (`!(b:int64) k1 n1 k2 n2.
     k1 + n1 <= k2 /\ k2 + n2 < 65536
     ==> orthogonal_components (bytes(word_add b (word k1),n1))
                               (bytes(word_add b (word k2),n2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
    DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_BOTH THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let P256FS_ORTH_GT = prove
 (`!(b:int64) k1 n1 k2 n2.
     k2 + n2 <= k1 /\ k1 + n1 < 65536
     ==> orthogonal_components (bytes(word_add b (word k1),n1))
                               (bytes(word_add b (word k2),n2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
    DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_BOTH THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let P256FS_ORTH_BYTES2 = prove
 (`!(b1:int64) (b2:int64) m1 m2 k1 n1 k2 n2.
     nonoverlapping_modulo (2 EXP 64) (val b1,m1) (val b2,m2) /\
     k1 + n1 <= m1 /\ k2 + n2 <= m2 /\ k1 < 65536 /\ k2 < 65536
     ==> orthogonal_components (bytes(word_add b1 (word k1),n1))
                               (bytes(word_add b2 (word k2),n2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; VAL_WORD_ADD; VAL_WORD;
    DIMINDEX_64] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_MOD2] THEN
  SUBGOAL_THEN `k1 MOD 2 EXP 64 = k1 /\ k2 MOD 2 EXP 64 = k2`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC
    [`val(b1:int64)`; `m1:num`; `val(b2:int64)`; `m2:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC);;

(* the same with a nonoverlapping fact whose addresses are b_i or            *)
(* word_add b_i (word o_i)                                                   *)
let P256FS_ORTH_BYTES2O = prove
 (`!(a1:int64) (a2:int64) (b1:int64) (b2:int64) o1 o2 m1 m2 k1 n1 k2 n2.
     nonoverlapping_modulo (2 EXP 64) (val a1,m1) (val a2,m2) /\
     a1 = word_add b1 (word o1) /\ a2 = word_add b2 (word o2) /\
     o1 <= k1 /\ k1 + n1 <= o1 + m1 /\ o2 <= k2 /\ k2 + n2 <= o2 + m2 /\
     k1 < 65536 /\ k2 < 65536
     ==> orthogonal_components (bytes(word_add b1 (word k1),n1))
                               (bytes(word_add b2 (word k2),n2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `word_add b1 (word k1):int64 =
     word_add (word_add b1 (word o1)) (word (k1 - o1)) /\
    word_add b2 (word k2):int64 =
      word_add (word_add b2 (word o2)) (word (k2 - o2))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC P256FS_ORTH_BYTES2 THEN
    MAP_EVERY EXISTS_TAC [`m1:num`; `m2:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the lemma bodies with their variables, for INST (much cheaper than SPECL) *)
let p256fs_orth_lt = SPEC_ALL P256FS_ORTH_LT
and p256fs_orth_gt = SPEC_ALL P256FS_ORTH_GT
and p256fs_orth_b2 = SPEC_ALL P256FS_ORTH_BYTES2
and p256fs_orth_b2o = SPEC_ALL P256FS_ORTH_BYTES2O;;
let [p256fsv_b; p256fsv_k1; p256fsv_n1; p256fsv_k2; p256fsv_n2] =
  [`b:int64`; `k1:num`; `n1:num`; `k2:num`; `n2:num`];;
let [p256fsv_b1; p256fsv_b2; p256fsv_m1; p256fsv_m2] =
  [`b1:int64`; `b2:int64`; `m1:num`; `m2:num`];;
let [p256fsv_a1; p256fsv_a2; p256fsv_o1; p256fsv_o2] =
  [`a1:int64`; `a2:int64`; `o1:num`; `o2:num`];;

(* a memory sub-component: (kind, address, size term, size) *)
let p256fs_dest_memcomp d =
  match d with
    Comb(Const("bytes64",_),a) -> "64", a, p256fs_n8, 8
  | Comb(Const("bytes128",_),a) -> "128", a, p256fs_n16, 16
  | Comb(Const("bytes",_),p) ->
      let a, n = dest_pair p in "b", a, n, p256fs_eval_num n
  | _ -> failwith "p256fs_dest_memcomp";;

let p256fs_nonov_facts = ref ([] : thm list);;

(* the nonoverlapping facts for bases (b1, b2), either way round, as         *)
(* (fact, a1, o1, m1, a2, o2, m2): the fact is nonoverlapping (a1,m1)        *)
(* (a2,m2) with a_i = b_i (o_i = 0) or a_i = word_add b_i (word o_i)         *)
let p256fs_nonov_cands b1 b2 =
  let dest c = match c with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),
            Comb(Comb(Const(",",_),Comb(Const("val",_),x)),m)),
           Comb(Comb(Const(",",_),Comb(Const("val",_),y)),n)) -> x, m, y, n
    | _ -> failwith "" in
  let ok b a =
    let b', off = p256fs_dest_addr a in
    b' = b && p256fs_mk_addr (b', off) = a in
  let get th = let x, m, y, n = dest(concl th) in
    th, x, snd(p256fs_dest_addr x), m, y, snd(p256fs_dest_addr y), n in
  let fwd =
    filter (fun th -> try let x,_,y,_ = dest(concl th) in ok b1 x && ok b2 y
                              with Failure _ -> false) !p256fs_nonov_facts
  and bwd =
    filter (fun th -> try let x,_,y,_ = dest(concl th) in ok b2 x && ok b1 y
                              with Failure _ -> false) !p256fs_nonov_facts in
  map get fwd @ map (get o ONCE_REWRITE_RULE[NONOVERLAPPING_MODULO_SYM]) bwd;;

(* the signature of the nonoverlapping facts the cache below was made with   *)
let p256fs_nonov_sig = ref ([] : term list);;

(* cache of orthogonality theorems (they do not mention the state) *)
let p256fs_orth_cache = (Hashtbl.create 20000 : (string, thm) Hashtbl.t);;

let p256fs_orth_key d e =
  let kd, ad, nd, _ = p256fs_dest_memcomp d
  and ke, ae, ne, _ = p256fs_dest_memcomp e in
  let (bd, kd0) = p256fs_dest_addr ad and (be, ke0) = p256fs_dest_addr ae in
  let nm t = if is_var t then fst(dest_var t) else string_of_term t in
  let rec sz t =
    if is_numeral t then string_of_int(dest_small_numeral t) else
    match t with
      Comb(Comb(Const("*",_),x),y) -> sz x ^ "*" ^ sz y
    | _ -> string_of_term t in
  String.concat "|" [kd; nm bd; string_of_int kd0; sz nd;
                     ke; nm be; string_of_int ke0; sz ne];;

(* orthogonal_components D E for memory sub-components *)
let p256fs_orth_rule_raw d e =
  let kd, ad, ndt, nd = p256fs_dest_memcomp d
  and ke, ae, net, ne = p256fs_dest_memcomp e in
  let (bd, kd0) = p256fs_dest_addr ad and (be, ke0) = p256fs_dest_addr ae in
  if p256fs_mk_addr (bd, kd0) <> ad || p256fs_mk_addr (be, ke0) <> ae then
    failwith "p256fs_orth_rule: address form" else
  let nk = mk_small_numeral in
  let base =
    if bd = be then
      let lem = if kd0 + nd <= ke0 then p256fs_orth_lt
                else if ke0 + ne <= kd0 then p256fs_orth_gt
                else failwith "p256fs_orth_rule: overlap" in
      let th = INST [bd, p256fsv_b; nk kd0, p256fsv_k1; ndt, p256fsv_n1;
                     nk ke0, p256fsv_k2; net, p256fsv_n2] lem in
      MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))))
    else
      let one (nth, a1, o1, m1, a2, o2, m2) =
        if o1 = 0 && o2 = 0 then
          let th = INST [bd, p256fsv_b1; be, p256fsv_b2; m1, p256fsv_m1;
                         m2, p256fsv_m2; nk kd0, p256fsv_k1; ndt, p256fsv_n1;
                         nk ke0, p256fsv_k2; net, p256fsv_n2]
                        p256fs_orth_b2 in
          let side = rand(lhand(concl th)) in
          MP th (CONJ nth (EQT_ELIM(NUM_REDUCE_CONV side)))
        else
          let th = INST [a1, p256fsv_a1; a2, p256fsv_a2; bd, p256fsv_b1;
                         be, p256fsv_b2; nk o1, p256fsv_o1; nk o2, p256fsv_o2;
                         m1, p256fsv_m1; m2, p256fsv_m2; nk kd0, p256fsv_k1;
                         ndt, p256fsv_n1; nk ke0, p256fsv_k2; net, p256fsv_n2]
                        p256fs_orth_b2o in
          let eq b a off =
            if off = 0 then SYM(ISPEC b (CONJUNCT1 WORD_ADD_0)) else REFL a in
          let arith = rand(rand(rand(lhand(concl th)))) in
          MP th (CONJ nth (CONJ (eq bd a1 o1)
                   (CONJ (eq be a2 o2) (EQT_ELIM(NUM_REDUCE_CONV arith))))) in
      tryfind one (p256fs_nonov_cands bd be) in
  let base = if kd0 = 0 || ke0 = 0 then
      CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV (CONJUNCT1 WORD_ADD_0))) base
    else base in
  let th1 = match kd with
      "64" -> MATCH_MP (el 0 P256FS_ORTH_LIFTS) base
    | "128" -> MATCH_MP (el 2 P256FS_ORTH_LIFTS) base
    | _ -> base in
  match ke with
    "64" -> MATCH_MP (el 1 P256FS_ORTH_LIFTS) th1
  | "128" -> MATCH_MP (el 3 P256FS_ORTH_LIFTS) th1
  | _ -> th1;;

let p256fs_orth_rule d e =
  let key = p256fs_orth_key d e in
  try Hashtbl.find p256fs_orth_cache key with Not_found ->
    let th = p256fs_orth_rule_raw d e in
    Hashtbl.add p256fs_orth_cache key th; th;;

(* uth: write c1 y1 (... s) = s'  |->
     read memory s' = write E1 y1 (... (read memory s)) *)
let p256fs_mem_store_frame =
  let rd = p256fs_rdmem_tm and mem = p256fs_mem_tm in
  let rec walk tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),c),y),t)) ->
        (match c with
           Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
             let th = ISPECL [d; y; t] P256FS_READ_MEMORY_WRITE_SUB in
             CONV_RULE (RAND_CONV (RAND_CONV walk)) th
         | _ ->
             let th = COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV tm in
             CONV_RULE (RAND_CONV walk) th)
    | _ -> REFL tm in
  fun uth ->
    let th0 = AP_TERM (mk_comb(rd, mem)) (SYM uth) in
    TRANS th0 (walk (rand(concl th0)));;

(* transport th: read (memory :> D) s = t over the store frame mth *)
let p256fs_row_conv = PART_MATCH (lhand o rand) P256FS_READ_WRITE_ORTH;;

let p256fs_store_transport mth th =
  let c = concl th in
  let dd = rand(lhand(lhand c)) and s = rand(lhand c) in
  let s' = rand(lhand(concl mth)) in
  let l1 = ISPECL [p256fs_mem_tm; dd; s'] READ_COMPONENT_COMPOSE in
  let l2 = AP_TERM (mk_icomb(p256fs_read_gen, dd)) mth in
  let rec peel tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),e),_),_)) ->
        let th1 = MP (p256fs_row_conv tm) (p256fs_orth_rule dd e) in
        TRANS th1 (peel (rand(concl th1)))
    | _ -> REFL tm in
  let l3 = peel (rand(concl l2)) in
  let l4 = SYM(ISPECL [p256fs_mem_tm; dd; s] READ_COMPONENT_COMPOSE) in
  TRANS l1 (TRANS l2 (TRANS l3 (TRANS l4 th)));;

(* ------------------------------------------------------------------------- *)
(* Register transport: |- read R (write c y t) = read R t, cached by         *)
(* register and written component (memory writes by sub-component kind).     *)
(* ------------------------------------------------------------------------- *)

let p256fs_rw_cache = (Hashtbl.create 4096 : (string, thm) Hashtbl.t);;

let p256fs_rw_lemma r c =
  let rn = fst(dest_const r) in
  let key, cg, inst = match c with
      Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
        let dv = mk_var("p256fsd", type_of d) in
        let kind = match d with
            Comb(Const(k,_),_) -> k
          | _ -> string_of_type (type_of d) in
        rn ^ "|memory|" ^ kind, mk_comb(rator c, dv), [d, dv]
    | Const(n,_) -> rn ^ "|" ^ n, c, []
    | _ -> failwith "p256fs_rw_lemma: component" in
  let gth =
    try Hashtbl.find p256fs_rw_cache key with Not_found ->
      let ty = hd(tl(snd(dest_type(type_of cg)))) in
      let y = mk_var("p256fsy", ty) in
      let lhs = mk_icomb(mk_icomb(p256fs_read_poly, r),
                  mk_icomb(mk_icomb(mk_icomb(p256fs_write_poly, cg), y),
                    p256fs_tv)) in
      let th = COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV lhs in
      if rhs(concl th) <> mk_icomb(mk_icomb(p256fs_read_poly, r), p256fs_tv)
      then failwith ("p256fs_rw_lemma: " ^ key) else
      (Hashtbl.add p256fs_rw_cache key th; th) in
  INST inst gth;;

(* |- read R s' = read R s from uth: write c1 y1 (... s) = s' *)
let p256fs_reg_frame r uth =
  let l = mk_icomb(p256fs_read_poly, r) in
  let th0 = SYM(AP_TERM l uth) in
  let rec peel tm =
    match tm with
      Comb(Comb(Const("read",_),_),Comb(Comb(Comb(Const("write",_),c),y),t)) ->
        let th1 =
          try let gth = p256fs_rw_lemma r c in
              INST [y, mk_var("p256fsy", type_of y); t, p256fs_tv] gth
          with Failure _ -> COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV tm in
        if rand(concl th1) <> mk_comb(rator tm, t) then
          failwith "p256fs_reg_frame" else
        TRANS th1 (peel (rand(concl th1)))
    | _ -> REFL tm in
  TRANS th0 (peel (rand(concl th0)));;

(* ------------------------------------------------------------------------- *)
(* MAYCHANGE update. The MAYCHANGE assumption is kept equal to the frame F   *)
(* of the goal's postcondition (P256_SCAN_COMPACT_MAYCHANGE_TAC makes it so  *)
(* at the start of a quarter): a write to a component of F is absorbed by a  *)
(* cached |- F ,, MAYCHANGE [c] = F, a write to a component only contained   *)
(* in F (a store into a bytes(...) region of F) by a cached                  *)
(* |- MAYCHANGE [c] subsumed F and |- F ,, F = F, all computed once per      *)
(* frame (and component). So the assumption stays F and no compaction is     *)
(* needed. Writes outside F, or any write while the assumption is not F,     *)
(* take the generic path (absorb if literally present, else append).         *)
(* ------------------------------------------------------------------------- *)

let P256FS_SUBSUMED_STEP = prove
 (`!(R:A->A->bool) C s0 s1.
     R ,, R = R /\ C subsumed R /\ (R ,, C) s0 s1 ==> R s0 s1`,
  REWRITE_TAC[FUN_EQ_THM; seq; subsumed] THEN MESON_TAC[]);;

let p256fs_absorb_cache = (Hashtbl.create 4096 : (term, thm) Hashtbl.t);;

(* the frame the per-component table is for, its idempotence theorem, and    *)
(* per component c: absorbed (|- F ,, MAYCHANGE [c] = F), subsumed           *)
(* (|- MAYCHANGE [c] subsumed F) or neither                                  *)
type p256fsmc = Pfsmceq of thm | Pfsmcsub of thm | Pfsmcnone;;
let p256fs_seq_tm = `(,,):(A->A->bool)->(A->A->bool)->(A->A->bool)`;;
let p256fs_subsumed_tm = `(subsumed):(A->A->bool)->(A->A->bool)->bool`;;
let p256fs_true_tm = `T`;;
let p256fs_mc_frame = ref p256fs_true_tm;;
let p256fs_mc_frame_on = ref true;;     (* false: always the generic path *)
let p256fs_mc_idem = ref TRUTH;;
let p256fs_mc_tbl = (Hashtbl.create 1024 : (term, p256fsmc) Hashtbl.t);;
(* counts: absorbed, subsumed, generic path, new subsumption proofs *)
let p256fs_mc_stats = [|0; 0; 0; 0|];;

(* the frame of a goal eventually arm (\s'. ... /\ F s0 s' /\ ...) sn *)
let p256fs_goal_frame w =
  try let post = rand(rator w) in
      let _, bod = dest_abs post in
      Some(rator(rator(find maychange_term (conjuncts bod))))
  with Failure _ -> None;;

let p256fs_mc_set_frame f =
  if f == !p256fs_mc_frame || f = !p256fs_mc_frame then () else begin
    let ff = mk_icomb(mk_icomb(p256fs_seq_tm, f), f) in
    p256fs_mc_idem := prove(mk_eq(ff, f), MAYCHANGE_IDEMPOT_TAC);
    Hashtbl.clear p256fs_mc_tbl;
    p256fs_mc_frame := f
  end;;

let P256FS_MAYCHANGE_UPDATE_RULE =
  let JUSTADD_CONV =
    GEN_REWRITE_CONV I [MAYCHANGE_LID] ORELSEC
    GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM SEQ_ASSOC] in
  let ABSORB_RAW tm =
    match tm with
      Comb(Comb(Const(",,",_) as cop,ltm),rtm) ->
          let lth = MAYCHANGE_CANON_CONV ltm
          and rth = MAYCHANGE_CANON_CONV rtm in
          let tm' = mk_comb(mk_comb(cop,rand(concl lth)),rand(concl rth)) in
          let n,eth = ASSIGNS_MOVE_BACK_CONV ASSIGNS_IDEMPOT_CONV tm' in
          if n <> 1 then JUSTADD_CONV tm else
          let th' = MK_COMB(AP_TERM cop lth,rth) in
          TRANS (TRANS th' eth) (SYM lth)
    | _ -> failwith "P256FS_MAYCHANGE_UPDATE_RULE" in
  let ABSORB tm =
    try Hashtbl.find p256fs_absorb_cache tm with Not_found ->
      let th = ABSORB_RAW tm in Hashtbl.add p256fs_absorb_cache tm th; th in
  (* rel = F ,, MAYCHANGE [c] for the current frame F *)
  let entry rel =
    let c = rand rel in
    try Hashtbl.find p256fs_mc_tbl c with Not_found ->
      let e =
        try let th = ABSORB_RAW rel in
            if rand(concl th) = lhand rel then Pfsmceq th else failwith "add"
        with Failure _ ->
        try p256fs_mc_stats.(3) <- p256fs_mc_stats.(3) + 1;
            Pfsmcsub(prove(mk_icomb(mk_icomb(p256fs_subsumed_tm, c), lhand rel),
                          SUBSUMED_MAYCHANGE_TAC))
        with Failure _ -> Pfsmcnone in
      Hashtbl.add p256fs_mc_tbl c e; e in
  let OLD th2 = CONV_RULE(RATOR_CONV(RATOR_CONV ABSORB)) th2 in
  let rec BASIC tm th =
    match tm with
      Comb(Comb(Comb(Const("write",_),c),y),s) ->
         let th1 = BASIC s th in
         let th2 = ISPECL [c;y] (MATCH_MP MAYCHANGE_WRITE th1) in
         let rel = rator(rator(concl th2)) in
         let r = lhand rel in
         if r == !p256fs_mc_frame || r = !p256fs_mc_frame then
           (match entry rel with
              Pfsmceq eth ->
                p256fs_mc_stats.(0) <- p256fs_mc_stats.(0) + 1;
                let s0 = rand(rator(concl th2)) and s1 = rand(concl th2) in
                EQ_MP (AP_THM (AP_THM eth s0) s1) th2
            | Pfsmcsub sth ->
                p256fs_mc_stats.(1) <- p256fs_mc_stats.(1) + 1;
                let s0 = rand(rator(concl th2)) and s1 = rand(concl th2) in
                MP (ISPECL [r; rand rel; s0; s1] P256FS_SUBSUMED_STEP)
                   (CONJ !p256fs_mc_idem (CONJ sth th2))
            | Pfsmcnone ->
                p256fs_mc_stats.(2) <- p256fs_mc_stats.(2) + 1; OLD th2)
         else OLD th2
    | _ -> th in
  fun uth th ->
    let th' = BASIC (lhand(concl uth)) th in
    EQ_MP (AP_TERM (rator(concl th')) uth) th';;

let P256FS_MAYCHANGE_STATE_UPDATE_TAC =
  DISCH_THEN(fun uth ->
    MP_TAC uth THEN
    FIRST_X_ASSUM(ASSUME_TAC o P256FS_MAYCHANGE_UPDATE_RULE uth o
           check(maychange_term o concl)));;

(* the standard step (GEN_STEP_TAC with ARM_BASIC_STEP_TAC, without          *)
(* printing) with the memoized MAYCHANGE update; the state update theorem is *)
(* saved in p256fs_last_uth                                                  *)
let p256fs_last_uth = ref TRUTH;;

let P256FS_RAW_STEP_TAC (mc_length_th, decode_ths) sname : tactic =
  ARM_BASIC_STEP_TAC decode_ths sname None THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  P256FS_MAYCHANGE_STATE_UPDATE_TAC THEN
  DISCH_THEN(fun th ->
    p256fs_last_uth := th;
    let thl = STATE_UPDATE_NEW_RULE th in
    if thl = [] then ALL_TAC else
    MP_TAC(end_itlist CONJ thl) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN STRIP_TAC) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The focused step.                                                         *)
(* ------------------------------------------------------------------------- *)

(* a cheap structural hash of terms *)
let rec p256fs_fhash t =
  match t with
    Var(n,_) -> Hashtbl.hash n
  | Const(n,_) -> Hashtbl.hash n + 7
  | Comb(f,x) -> (p256fs_fhash f * 31 + p256fs_fhash x) land 0x3FFFFFFF
  | Abs(_,b) -> (p256fs_fhash b * 17 + 5) land 0x3FFFFFFF;;

(* statistics: steps, kept, hidden, transported by the slow path, redone     *)
let p256fs_step_stats = ref (0, 0, 0, 0, 0);;

let P256_SCAN_STEP_TAC execth n : tactic = fun ((asl, w) as gl) ->
  (if !p256fs_mc_frame_on then
     match p256fs_goal_frame w with Some f -> p256fs_mc_set_frame f | None -> ()
   else p256fs_mc_frame := p256fs_true_tm);
  let s = rand w in
  let sname = "s" ^ string_of_int n in
  let ins = p256fs_instr_at execth (p256fs_pc_ofs asl s) in
  let regs = p256fs_always_regs @ p256fs_ins_regs ins in
  let rng0, loaded = p256fs_load_range asl s ins in
  let attempt rng =
    let keep (_, th) =
      let c = concl th in
      match p256fs_memfact_range c with
        Some (b, k, sz, s') when s' = s ->
          (match rng with
             Pfsall -> true
           | Pfsnone -> false
           | Pfsrng (b0, k0, sz0) -> b = b0 && k < k0 + sz0 && k0 < k + sz)
      | _ ->
        (match p256fs_regfact_comp c with
           Some r -> mem r regs
         | None -> vfree_in s c || p256fs_nonstate_keep c ||
                   p256fs_is_mulabbrev c) in
    let kept, hidden = partition keep asl in
    let m, gls, j = P256FS_RAW_STEP_TAC execth sname (kept, w) in
    kept, hidden, m, gls, j in
  let loads_ok gls =
    match gls with
      [asl1, _] ->
        forall (fun r ->
            let rs = p256fs_reg_aliases r in
            exists (fun (_, th) -> match p256fs_regfact_comp (concl th) with
                        Some r' -> mem r' rs | None -> false) asl1) loaded
    | _ -> true in
  let (kept, hidden, m, gls, j), redo =
    let res = attempt rng0 in
    let _, _, _, gls0, _ = res in
    match rng0 with
      Pfsrng _ when not (loads_ok gls0) -> attempt Pfsall, 1
    | _ -> res, 0 in
  match gls with
    [asl1, w1] ->
      let uth = !p256fs_last_uth in
      let writes = p256fs_getwrites (lhand(concl uth)) in
      let memw = exists p256fs_is_memcomp writes in
      let fr = if memw then None else Some (p256fs_mem_frame uth) in
      (* the frame instantiated per value type (int64, int128, num) *)
      let frtys = ref [] in
      let frame_at d =
        match fr with
          None -> failwith "frame_at"
        | Some gth ->
            let ty = hd(tl(snd(dest_type(type_of d)))) in
            let gty = try assoc ty !frtys with Failure _ ->
              let g = INST_TYPE [ty, aty] gth in
              (frtys := (ty, g) :: !frtys; g) in
            SPEC d gty in
      let sfr =
        if memw then
          (try Some (p256fs_mem_store_frame uth) with Failure _ -> None)
        else None in
      let nf =
        filter (fun th -> p256fs_nonstate_keep (concl th)) (map snd kept) in
      let sg = map concl nf in
      if not (List.length sg = List.length !p256fs_nonov_sig &&
              List.for_all2 (fun a b -> a == b || a = b) sg
                !p256fs_nonov_sig) then
        (Hashtbl.clear p256fs_orth_cache; p256fs_nonov_sig := sg);
      p256fs_nonov_facts := nf;
      let ctx = lazy
        (let thn =
          filter (fun th -> not (vfree_in s (concl th))) (map snd kept) in
         NONOVERLAPPING_DRIVERS thn, FILTER_CANONIZE_ASSUMPTIONS thn) in
      let slow = ref 0 in
      let transport th =
        let c = concl th in
        match p256fs_regfact_comp c with
          Some r ->
            if mem r writes then failwith "written" else
            (try TRANS (p256fs_reg_frame r uth) th with Failure _ ->
               (incr slow; STATE_UPDATE_RULE (Lazy.force ctx) uth th))
        | None ->
          match fr, p256fs_dest_memfact c with
            Some _, Some _ -> TRANS (frame_at (rand(lhand(lhand c)))) th
          | _ ->
             (match sfr with
                Some mth -> (try p256fs_store_transport mth th with Failure _ ->
                               (incr slow;
                                STATE_UPDATE_RULE (Lazy.force ctx) uth th))
              | None ->
                (incr slow; STATE_UPDATE_RULE (Lazy.force ctx) uth th)) in
      (* the hidden facts in order: Some (l, th) unchanged, None moved (the *)
      (* facts that cannot be transported are dropped by mapfilter)        *)
      let moved = ref [] in
      let slots = mapfilter (fun (l, th) ->
          if not (vfree_in s (concl th)) then Some (l, th) else
          let th' = transport th in
          moved := (l, th') :: !moved; None) hidden in
      let moved = rev !moved in
      let nm = length moved in
      let newths = map (fun (_, p) -> ASSUME(concl p)) moved in
      let rec fill sl ms ths =
        match sl with
          [] -> []
        | Some x :: r -> x :: fill r ms ths
        | None :: r -> (match ms, ths with
                          (l, _) :: ms', th :: ths' ->
                            (l, th) :: fill r ms' ths'
                        | _ -> failwith "P256_SCAN_STEP_TAC: fill") in
      let hidden1 = fill slots moved newths in
      let (a1, a2, a3, a4, a5) = !p256fs_step_stats in
      p256fs_step_stats :=
        (a1 + 1, a2 + length kept, a3 + length hidden, a4 + !slow, a5 + redo);
      (* PROVE_HYP only for the moved facts among the hypotheses (a hash    *)
      (* filter first when the products are big)                          *)
      let just i ths =
        match ths with
          [th] ->
            let hs = hyp th in
            let th' =
              if nm * length hs < 4000 then
                itlist (PROVE_HYP o snd) moved th else
              let tbl = Hashtbl.create (2 * length hs + 1) in
              List.iter (fun h -> Hashtbl.replace tbl (p256fs_fhash h) ()) hs;
              itlist (fun (_, p) th ->
                  if Hashtbl.mem tbl (p256fs_fhash (concl p)) then
                    PROVE_HYP p th else th)
                moved th in
            j i [th']
        | _ -> failwith "P256_SCAN_STEP_TAC: justification" in
      m, [asl1 @ hidden1, w1], just
  | _ -> failwith "P256_SCAN_STEP_TAC: step gave not one subgoal";;

(* ========================================================================= *)
(* Generic machinery for the safety proof of p256_montjscalarmulbase_alt     *)
(* (long straight-line stepping with only address facts kept):               *)
(*   - COMB4_SAFE_MEMACC_RULE: linear-time memaccess_inbounds proofs;        *)
(*   - COMB4_SAFE_FRAME_*: fixed-frame MAYCHANGE tracking;                   *)
(*   - COMB4_SAFE_ABBREV_EVENTS_TAC, COMB4_SAFE_PRUNE_MEM_TAC: event-trace   *)
(*     abbreviation and memory-fact pruning;                                 *)
(*   - COMB4_SAFE_STEP_TAC, COMB4_SAFE_STEP2_TAC: the step tactics, the      *)
(*     latter with a cheap step for pure data instructions.                  *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Fast memaccess_inbounds proofs for long concrete event traces.            *)
(*                                                                           *)
(* COMB4_SAFE_MEMACC_RULE inst rr wr arith hyps tm,                          *)
(* with inst = comb4_safe_memacc_instances rr wr, proves                     *)
(* |- memaccess_inbounds tm rr wr for a list tm built from CONS and APPEND   *)
(* over events whose addresses are of the form base, word_add base (word k)  *)
(* or word_add (word_add base (word j)) (word k), with base one of the FST   *)
(* components of rr (for loads) or wr (for stores), and over other lists l   *)
(* for which a theorem |- memaccess_inbounds l rr wr is among hyps.          *)
(* The side conditions k + n <= len are proved by NUM_REDUCE_CONV when       *)
(* closed, else by the arithmetic prover arith (e.g. with a loop bound).     *)
(* Each event costs a few instantiations of lemmas specialized once per      *)
(* region, so the time is linear in the length of the trace.                 *)
(* ========================================================================= *)

let COMB4_SAFE_CONTAINED_OFFSET = prove
 (`!(a:int64) k n l.
        k + n <= l
        ==> contained_modulo (2 EXP 64) (val (word_add a (word k)),n)
                                        (val a,l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64; CONTAINED_MODULO_LMOD] THEN
  REWRITE_TAC[contained_modulo] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `k MOD 2 EXP 64 + i` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC;
    REWRITE_TAC[ADD_ASSOC; CONG_REFL]]);;

let COMB4_SAFE_CONTAINED_BASE = prove
 (`!(a:int64) n l.
        n <= l ==> contained_modulo (2 EXP 64) (val a,n) (val a,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN
  ASM_ARITH_TAC);;

let COMB4_SAFE_MEMACC_LOAD_OFF = prove
 (`!(a:int64) k n l rr wr.
        k + n <= l /\ MEM (a,l) rr
        ==> memaccess_inbounds [EventLoad (word_add a (word k),n)] rr wr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[memaccess_inbounds; ALL] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(a:int64,l:num)` THEN
  ASM_SIMP_TAC[COMB4_SAFE_CONTAINED_OFFSET]);;

let COMB4_SAFE_MEMACC_LOAD_BASE = prove
 (`!(a:int64) n l rr wr.
        n <= l /\ MEM (a,l) rr
        ==> memaccess_inbounds [EventLoad (a,n)] rr wr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[memaccess_inbounds; ALL] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(a:int64,l:num)` THEN
  ASM_SIMP_TAC[COMB4_SAFE_CONTAINED_BASE]);;

let COMB4_SAFE_MEMACC_STORE_OFF = prove
 (`!(a:int64) k n l rr wr.
        k + n <= l /\ MEM (a,l) wr
        ==> memaccess_inbounds [EventStore (word_add a (word k),n)] rr wr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[memaccess_inbounds; ALL] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(a:int64,l:num)` THEN
  ASM_SIMP_TAC[COMB4_SAFE_CONTAINED_OFFSET]);;

let COMB4_SAFE_MEMACC_STORE_BASE = prove
 (`!(a:int64) n l rr wr.
        n <= l /\ MEM (a,l) wr
        ==> memaccess_inbounds [EventStore (a,n)] rr wr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[memaccess_inbounds; ALL] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(a:int64,l:num)` THEN
  ASM_SIMP_TAC[COMB4_SAFE_CONTAINED_BASE]);;

let COMB4_SAFE_MEMACC_LOAD_OFF2 = prove
 (`!(a:int64) j k n l rr wr.
        (j + k) + n <= l /\ MEM (a,l) rr
        ==> memaccess_inbounds
             [EventLoad (word_add (word_add a (word j)) (word k),n)] rr wr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MATCH_ACCEPT_TAC COMB4_SAFE_MEMACC_LOAD_OFF);;

let COMB4_SAFE_MEMACC_STORE_OFF2 = prove
 (`!(a:int64) j k n l rr wr.
        (j + k) + n <= l /\ MEM (a,l) wr
        ==> memaccess_inbounds
             [EventStore (word_add (word_add a (word j)) (word k),n)] rr wr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MATCH_ACCEPT_TAC COMB4_SAFE_MEMACC_STORE_OFF);;

let COMB4_SAFE_MEMACC_JUMP = prove
 (`!(a:int64) b c rr wr. memaccess_inbounds [EventJump (a,b,c)] rr wr`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

let COMB4_SAFE_MEMACC_NIL = prove
 (`!rr wr. memaccess_inbounds ([]:uarch_event list) rr wr`,
  REWRITE_TAC[memaccess_inbounds; ALL]);;

let COMB4_SAFE_MEMACC_CONS = prove
 (`!h t rr wr. memaccess_inbounds [h] rr wr /\ memaccess_inbounds t rr wr
               ==> memaccess_inbounds (CONS h t) rr wr`,
  MESON_TAC[MEMACCESS_INBOUNDS_CONS]);;

let COMB4_SAFE_MEMACC_APPEND = prove
 (`!l1 l2 rr wr. memaccess_inbounds l1 rr wr /\ memaccess_inbounds l2 rr wr
                 ==> memaccess_inbounds (APPEND l1 l2) rr wr`,
  MESON_TAC[MEMACCESS_INBOUNDS_APPEND]);;

(* The per-region instances: for each (base,len) in rr (loads) or wr         *)
(* (stores), |- k + n <= len ==> memaccess_inbounds [ev] rr wr, the base     *)
(* version |- n <= len ==> ... and the nested-offset version                 *)
(* |- (j + k) + n <= len ==> ... (MEM discharged once here).                 *)

let comb4_safe_memacc_instances rr wr =
  let regions l =
    map (fun p -> let a,b = dest_pair p in (a,b)) (dest_list l) in
  let memth r l =
    EQT_ELIM(REWRITE_CONV[MEM; PAIR_EQ]
      (mk_icomb(mk_icomb(`MEM:int64#num->(int64#num)list->bool`,
                         mk_pair r), l))) in
  let j = `j:num` and k = `k:num` and n = `n:num` in
  let mk vs lem (a,len) l =
    let th = SPECL ([a] @ vs @ [len; rr; wr]) lem in
    GENL vs (REWRITE_RULE[memth (a,len) l] th) in
  let mk3 (ol,bl,o2l) l r =
    (fst r, (mk [k; n] ol r l, mk [n] bl r l, mk [j; k; n] o2l r l)) in
  let lds = map (mk3 (COMB4_SAFE_MEMACC_LOAD_OFF,COMB4_SAFE_MEMACC_LOAD_BASE,
                      COMB4_SAFE_MEMACC_LOAD_OFF2) rr) (regions rr)
  and sts = map (mk3 (COMB4_SAFE_MEMACC_STORE_OFF,COMB4_SAFE_MEMACC_STORE_BASE,
                      COMB4_SAFE_MEMACC_STORE_OFF2) wr) (regions wr) in
  lds,sts;;

(* Prove |- memaccess_inbounds [ev] rr wr for one event. arith proves the    *)
(* side condition when it is not closed.                                     *)

let comb4_safe_side_cache = (Hashtbl.create 1024 : (term,thm) Hashtbl.t);;

let comb4_safe_memacc_event (lds,sts) rr wr arith ev =
  let side th =
    let c = lhand(concl th) in
    let sth =
      try Hashtbl.find comb4_safe_side_cache c with Not_found ->
      let sth = if frees c = [] then EQT_ELIM(NUM_REDUCE_CONV c)
                else arith c in
      Hashtbl.add comb4_safe_side_cache c sth; sth in
    MP th sth in
  let c,args = strip_comb ev in
  let cn = fst(dest_const c) in
  if cn = "EventJump" then
    let a,bc = dest_pair(hd args) in
    let b,cc = dest_pair bc in
    SPECL [a; b; cc; rr; wr] COMB4_SAFE_MEMACC_JUMP
  else
    let tab = if cn = "EventLoad" then lds
              else if cn = "EventStore" then sts
              else failwith ("comb4_safe_memacc_event: " ^ cn) in
    let adr,n = dest_pair(hd args) in
    if can (assoc adr) tab then
      let _,baseth,_ = assoc adr tab in side (SPEC n baseth)
    else
    let wadd = `word_add:int64->int64->int64` in
    let a,wk = try dest_binop wadd adr
               with Failure _ ->
                 failwith ("comb4_safe_memacc_event: address " ^
                                           string_of_term adr) in
    let k = rand wk in
    if can (assoc a) tab then
      let offth,_,_ = assoc a tab in side (SPECL [k; n] offth)
    else
    let a',wj = try dest_binop wadd a with Failure _ ->
      failwith ("comb4_safe_memacc_event: base " ^ string_of_term a) in
    let _,_,off2th = try assoc a' tab with Failure _ ->
      failwith ("comb4_safe_memacc_event: base " ^ string_of_term a) in
    side (SPECL [rand wj; k; n] off2th);;

(* The whole list. hyps: theorems |- memaccess_inbounds l rr wr usable for   *)
(* non-literal sublists l.                                                   *)

let COMB4_SAFE_MEMACC_RULE (lds,sts) rr wr arith hyps =
  Hashtbl.reset comb4_safe_side_cache;
  let rec prove_list tm =
    try find (fun th -> rand(rator(rator(concl th))) = tm) hyps
    with Failure _ ->
    match tm with
      Comb(Comb(Const("CONS",_),h),t) ->
        let hth = comb4_safe_memacc_event (lds,sts) rr wr arith h
        and tth = prove_list t in
        MATCH_MP COMB4_SAFE_MEMACC_CONS (CONJ hth tth)
    | Comb(Comb(Const("APPEND",_),l1),l2) ->
        MATCH_MP COMB4_SAFE_MEMACC_APPEND
          (CONJ (prove_list l1) (prove_list l2))
    | Const("NIL",_) -> ISPECL [rr; wr] COMB4_SAFE_MEMACC_NIL
    | _ -> failwith ("COMB4_SAFE_MEMACC_RULE: " ^ string_of_term tm) in
  prove_list;;

(* ========================================================================= *)
(* Cheap frame tracking for long straight-line stepping.                     *)
(*                                                                           *)
(* The standard step tactic accumulates the written components in the        *)
(* MAYCHANGE assumption and absorbs each new one by commuting it back        *)
(* through the whole chain (one orthogonality proof per swap), which is      *)
(* expensive with a frame of about 70 components. Here the MAYCHANGE         *)
(* assumption is kept as `C s0 sn` for the FIXED frame C of the goal, and a  *)
(* step writing c1..ck is absorbed by k instances of                         *)
(*   COMB4_SAFE_FRAME_WRITE: C ,, C = C /\ MAYCHANGE [c] subsumed C          *)
(*                   /\ C s0 s                                               *)
(*                   ==> C s0 (write c y s)                                  *)
(* with |- MAYCHANGE [c] subsumed C cached per register component and        *)
(* instantiated from a parametric lemma for memory components (address base  *)
(* + k with k + size <= len).                                                *)
(* ========================================================================= *)

let COMB4_SAFE_SUBSUMED_TRANS = prove
 (`!(R:A->B->bool) S T. R subsumed S /\ S subsumed T ==> R subsumed T`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let COMB4_SAFE_FRAME_WRITE = prove
 (`!(C:S->S->bool) (c:(S,V)component) s0 s y.
     C ,, C = C /\ MAYCHANGE [c] subsumed C /\ C s0 s
     ==> C s0 (write c y s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:(S,V)component`; `y:V`] o
    MATCH_MP MAYCHANGE_WRITE) THEN
  SUBGOAL_THEN `(C ,, MAYCHANGE [c:(S,V)component]) subsumed (C ,, C)`
  MP_TAC THENL
   [MATCH_MP_TAC SUBSUMED_SEQ THEN ASM_REWRITE_TAC[SUBSUMED_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let COMB4_SAFE_FRAME_REFL = prove
 (`!(C:S->S->bool) s. (=) subsumed C ==> C s s`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let COMB4_SAFE_MEM64_OFF_SUB = prove
 (`!(a:int64) k l.
     k + 8 <= l
     ==> MAYCHANGE [memory :> bytes64 (word_add a (word k))] subsumed
         MAYCHANGE [memory :> bytes(a,l)]`,
  REWRITE_TAC[MAYCHANGE_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  REWRITE_TAC[ASSIGNS_BYTES64] THEN MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC COMB4_SAFE_CONTAINED_OFFSET THEN
  ASM_REWRITE_TAC[]);;

let COMB4_SAFE_MEM128_OFF_SUB = prove
 (`!(a:int64) k l.
     k + 16 <= l
     ==> MAYCHANGE [memory :> bytes128 (word_add a (word k))] subsumed
         MAYCHANGE [memory :> bytes(a,l)]`,
  REWRITE_TAC[MAYCHANGE_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  REWRITE_TAC[ASSIGNS_BYTES128] THEN MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC COMB4_SAFE_CONTAINED_OFFSET THEN
  ASM_REWRITE_TAC[]);;

let COMB4_SAFE_MEM64_BASE_SUB = prove
 (`!(a:int64) l.
     8 <= l
     ==> MAYCHANGE [memory :> bytes64 a] subsumed
         MAYCHANGE [memory :> bytes(a,l)]`,
  REWRITE_TAC[MAYCHANGE_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  REWRITE_TAC[ASSIGNS_BYTES64] THEN MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC COMB4_SAFE_CONTAINED_BASE THEN
  ASM_REWRITE_TAC[]);;

let COMB4_SAFE_MEM128_BASE_SUB = prove
 (`!(a:int64) l.
     16 <= l
     ==> MAYCHANGE [memory :> bytes128 a] subsumed
         MAYCHANGE [memory :> bytes(a,l)]`,
  REWRITE_TAC[MAYCHANGE_SING] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  REWRITE_TAC[ASSIGNS_BYTES128] THEN MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC COMB4_SAFE_CONTAINED_BASE THEN
  ASM_REWRITE_TAC[]);;

(* The frame data for the current goal frame C:                              *)
(*   comb4_safe_fr_write : |- !c s0 s y. MAYCHANGE [c] subsumed C /\ C s0 s  *)
(*                               ==> C s0 (write c y s)   (type-generic)     *)
(*   comb4_safe_fr_refl  : |- !s. C s s                                      *)
(*   comb4_safe_fr_regions : (base, (len,                                    *)
(*                   |- MAYCHANGE [memory :> bytes(base,len)] subsumed C))   *)
(*   comb4_safe_fr_cache : component -> |- MAYCHANGE [c] subsumed C          *)

let comb4_safe_fr_C = ref `T`;;
let comb4_safe_fr_write = ref TRUTH;;
let comb4_safe_fr_refl = ref TRUTH;;
let comb4_safe_fr_regions = ref ([]:(term * (term * thm)) list);;
let comb4_safe_fr_cache = (Hashtbl.create 512 : (term,thm) Hashtbl.t);;

let comb4_safe_subsumed_tm c ctm =
  let mc = mk_icomb(`MAYCHANGE:((armstate,V)component)list->
                               armstate->armstate->bool`,
                    mk_list([c],type_of c)) in
  mk_icomb(mk_icomb(`(subsumed):(armstate->armstate->bool)->
                                (armstate->armstate->bool)->bool`,
                    mc),ctm);;

let comb4_safe_frame_setup ctm regions =
  comb4_safe_fr_C := ctm;
  Hashtbl.reset comb4_safe_fr_cache;
  let cv = `C:armstate->armstate->bool` in
  let idem = prove(vsubst [ctm,cv] `C ,, C = (C:armstate->armstate->bool)`,
                   MAYCHANGE_IDEMPOT_TAC) in
  let c = `c:(armstate,V)component` and s0 = `s0:armstate`
  and s = `s:armstate` and y = `y:V` in
  let a1 = comb4_safe_subsumed_tm c ctm
  and a2 = mk_comb(mk_comb(ctm,s0),s) in
  let th0 = ISPECL [ctm; c; s0; s; y] COMB4_SAFE_FRAME_WRITE in
  let th1 = MP th0 (CONJ idem (CONJ (ASSUME a1) (ASSUME a2))) in
  comb4_safe_fr_write := GENL [c; s0; s; y] (DISCH a1 (DISCH a2 th1));
  let idth = prove(vsubst [ctm,cv] `(=) subsumed (C:armstate->armstate->bool)`,
                   SUBSUMED_ID_MAYCHANGE_TAC) in
  comb4_safe_fr_refl := GEN s
    (MP (ISPECL [ctm; s] COMB4_SAFE_FRAME_REFL) idth);
  comb4_safe_fr_regions :=
    map (fun (b,l) ->
      let tm = vsubst [ctm,cv; b,`b:int64`; l,`l:num`]
        `MAYCHANGE [memory :> bytes(b:int64,l:num)] subsumed
         (C:armstate->armstate->bool)` in
      (b,(l,prove(tm,SUBSUMED_MAYCHANGE_TAC)))) regions;;

let comb4_safe_component_subsumed c =
  try Hashtbl.find comb4_safe_fr_cache c with Not_found ->
  let th =
    match c with
      Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const(bn,_),adr))
        when bn = "bytes64" || bn = "bytes128" ->
        let sz = if bn = "bytes64" then 8 else 16 in
        let base,koff =
          try let a,wk = dest_binop `word_add:int64->int64->int64` adr in
              if can (assoc a) !comb4_safe_fr_regions then a,Some(rand wk)
              else adr,None
          with Failure _ -> adr,None in
        let len,rth = try assoc base !comb4_safe_fr_regions with Failure _ ->
          failwith ("comb4_safe_component_subsumed: no region for " ^
                    string_of_term c) in
        let lem = match koff with
            Some k ->
              let l = if sz = 8 then COMB4_SAFE_MEM64_OFF_SUB else
                COMB4_SAFE_MEM128_OFF_SUB in
              let th0 = SPECL [base; k; len] l in
              MP th0 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th0))))
          | None ->
              let l = if sz = 8 then COMB4_SAFE_MEM64_BASE_SUB
                      else COMB4_SAFE_MEM128_BASE_SUB in
              let th0 = SPECL [base; len] l in
              MP th0 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th0)))) in
        MATCH_MP COMB4_SAFE_SUBSUMED_TRANS (CONJ lem rth)
    | _ -> prove(comb4_safe_subsumed_tm c !comb4_safe_fr_C,
                 SUBSUMED_MAYCHANGE_TAC) in
  Hashtbl.add comb4_safe_fr_cache c th; th;;

(* th = |- C s0 sn, uth = |- write c1 y1 (... (write ck yk sn)) = sn'        *)

let COMB4_SAFE_FRAME_UPDATE_RULE uth th =
  let s0 = rand(rator(concl th)) in
  let rec build tm =
    match tm with
      Comb(Comb(Comb(Const("write",_),c),y),s) ->
        let th1 = build s in
        let sth = comb4_safe_component_subsumed c in
        MP (MP (ISPECL [c; s0; s; y] (!comb4_safe_fr_write)) sth) th1
    | _ -> th in
  let th' = build (lhand(concl uth)) in
  EQ_MP (AP_TERM (rator(concl th')) uth) th';;

let COMB4_SAFE_FRAME_UPDATE_TAC =
  DISCH_THEN(fun uth ->
    MP_TAC uth THEN
    FIRST_X_ASSUM(ASSUME_TAC o COMB4_SAFE_FRAME_UPDATE_RULE uth o
           check(fun th -> let c = concl th in
                           is_comb c && is_comb(rator c) &&
                           aconv (rator(rator c)) (!comb4_safe_fr_C))));;

(* The step tactic: as ARM_SINGLE_STEP_TAC (GEN_STEP_TAC with the            *)
(* ARM backend, verbose, discarding old states), but with                    *)
(* COMB4_SAFE_FRAME_UPDATE_TAC in place of MAYCHANGE_STATE_UPDATE_TAC.       *)

let COMB4_SAFE_STEP_TAC (mc_length_th,decode_ths) sname =
  ARM_BASIC_STEP_TAC decode_ths sname None THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  COMB4_SAFE_FRAME_UPDATE_TAC THEN
  DISCH_THEN(fun th ->
    let thl = STATE_UPDATE_NEW_RULE th in
    if thl = [] then ALL_TAC else
    MP_TAC(end_itlist CONJ thl) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN STRIP_TAC) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

(* Replace the MAYCHANGE assumption of ENSURES_INIT_TAC (MAYCHANGE [] s0 s0  *)
(* or similar) by C s0 s0, where C is the frame in the goal.                 *)

let COMB4_SAFE_FRAME_INIT_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let s0 = rand(concl mth) in
  (UNDISCH_THEN (concl mth) (K ALL_TAC) THEN
   ASSUME_TAC (SPEC s0 (!comb4_safe_fr_refl))) gl;;

(* Set up (if needed) the frame data from the goal's frame and replace the   *)
(* initial MAYCHANGE assumption. regions: [(base,len)] for memory writes.    *)

let COMB4_SAFE_FRAME_SETUP_TAC regions : tactic = fun (asl,w as gl) ->
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let ctm = rator(rator fr) in
  (if not (aconv ctm !comb4_safe_fr_C) then comb4_safe_frame_setup ctm
   regions);
  COMB4_SAFE_FRAME_INIT_TAC gl;;

(* ========================================================================= *)
(* Event-trace abbreviation and memory-fact pruning for long stepping.       *)
(*                                                                           *)
(* Data values come from memory reads with no known value, so their facts    *)
(* mention old states and are dropped by DISCARD_OLDSTATE_TAC after one      *)
(* step: only address and counter facts survive. The event list in           *)
(* `read events s = ...` would still grow with the number of steps (and      *)
(* ASSEMBLER_SIMPLIFY_TAC substitutes the old list into the new events fact  *)
(* and traverses it at every load/store). It is cut by abbreviating the      *)
(* event list every comb4_safe_abbrev_every steps by a fresh variable        *)
(* comb4_safe_tr<n> (introduced by CHOOSE, so nothing is added to the        *)
(* assumptions; the defining theorems |- L = comb4_safe_tr<n> with           *)
(* themselves as hypothesis are kept in comb4_safe_trace_defs and used to    *)
(* expand the trace at the end of the segment). The MAYCHANGE assumption is  *)
(* handled by COMB4_SAFE_FRAME_UPDATE_TAC.                                   *)
(* ========================================================================= *)

let comb4_safe_trace_defs = ref ([]:thm list);;
let comb4_safe_trace_count = ref 0;;
let comb4_safe_abbrev_every = ref 40;;

let comb4_safe_events_fact asl =
  snd(find (fun (_,th) -> let c = concl th in
                          is_eq c && is_read_events (lhs c)) asl);;

let COMB4_SAFE_ABBREV_EVENTS_TAC : tactic = fun (asl,w as gl) ->
  let evth = comb4_safe_events_fact asl in
  let l = rhs(concl evth) in
  if is_var l then ALL_TAC gl else
  let n = !comb4_safe_trace_count in
  comb4_safe_trace_count := n + 1;
  let v = mk_var("comb4_safe_tr" ^ string_of_int n, type_of l) in
  let exth = EXISTS (mk_exists(v,mk_eq(l,v)),l) (REFL l) in
  X_CHOOSE_THEN v
   (fun eqth ->
      comb4_safe_trace_defs := eqth :: !comb4_safe_trace_defs;
      UNDISCH_THEN (concl evth) (fun evth' -> ASSUME_TAC(TRANS evth' eqth)))
   exth gl;;

(* Expand the trace variables in the goal again. The definitions form a      *)
(* chain (each abbreviated list ends in the previous variable), so they are  *)
(* first composed into one theorem |- FULL = comb4_safe_trN (each SUBS only  *)
(* traverses one short definition), then comb4_safe_trN is replaced in the   *)
(* goal.                                                                     *)

let COMB4_SAFE_EXPAND_TRACE_TAC : tactic = fun gl ->
  let defs = rev (!comb4_safe_trace_defs) in
  if defs = [] then ALL_TAC gl else
  let full = rev_itlist (fun d acc -> SUBS [SYM acc] d) (tl defs) (hd defs) in
  SUBST1_TAC (SYM full) gl;;

let COMB4_SAFE_TRACE_RESET_TAC : tactic = fun gl ->
  comb4_safe_trace_defs := []; ALL_TAC gl;;

(* Drop memory facts whose value is not address-like (mentions none of the   *)
(* base variables). Addresses never depend on data (constant-time code),     *)
(* so only pointer-valued memory facts (records, saved x0) are needed; the   *)
(* others would only make every later store slower (each memory fact is      *)
(* carried over a store by an orthogonality proof).                          *)

let comb4_safe_base_vars = ref ([]:term list);;

let comb4_safe_is_memread_eq c =
  is_eq c &&
  match lhs c with
    Comb(Comb(Const("read",_),
              Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
  | _ -> false;;

let COMB4_SAFE_PRUNE_MEM_TAC : tactic =
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> let c = concl th in
              comb4_safe_is_memread_eq c &&
              not (exists (fun v ->
                           vfree_in v (rhs c)) !comb4_safe_base_vars));;

(* Keep only the memory facts whose address is one of adrs (int64 terms).    *)

let COMB4_SAFE_KEEP_MEM_TAC adrs =
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> let c = concl th in
      comb4_safe_is_memread_eq c &&
      not (exists (fun a -> can (find_term (aconv a)) (lhs c)) adrs));;

(* ========================================================================= *)
(* Cheap steps for pure data instructions.                                   *)
(*                                                                           *)
(* An instruction that writes only registers and flags, each with a value    *)
(* depending on some register or flag it reads, produces facts that all      *)
(* mention the old state when none of the components it reads has a known    *)
(* value: DISCARD_OLDSTATE_TAC would drop them all. For such a step the      *)
(* new-fact derivation and simplification are skipped (only the PC fact is   *)
(* derived), and the semantics of the instruction is computed once per       *)
(* distinct instruction term (generic in the state and the new PC):          *)
(*   |- !a s s'. (PC := a ,, INSTR) s s' <=>                                 *)
(*              write c1 E1 (...(write PC a s)) = s'                         *)
(* Everything else (code preservation, carrying the other facts, the frame)  *)
(* is as in COMB4_SAFE_STEP_TAC. Other instructions take                     *)
(* COMB4_SAFE_STEP_TAC.                                                      *)
(* ========================================================================= *)

let comb4_safe_sem_conv =
  ONCE_DEPTH_CONV ARM_EXEC_CONV THENC
  REWRITE_CONV[XREG_NE_SP; SEQ; condition_semantics] THENC
  ALIGNED_WORD_CONV [] THENC
  REWRITE_CONV[SEQ; condition_semantics] THENC
  GEN_REWRITE_CONV ONCE_DEPTH_CONV [assign] THENC
  REWRITE_CONV[] THENC
  TOP_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [WRITE_RVALUE] THENC
  TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV;;

let comb4_safe_abs_a = `a:int64` and comb4_safe_abs_s = `s:armstate`
and comb4_safe_abs_s' = `s':armstate`;;

let comb4_safe_abs_seq_tm ins =
  let pcass = mk_icomb(mk_icomb(
    `(:=):(armstate,int64)component->int64->armstate->armstate->bool`,
    `PC`), comb4_safe_abs_a) in
  let sq = mk_icomb(mk_icomb(
    `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
           armstate->armstate->bool`, pcass), ins) in
  mk_comb(mk_comb(sq,comb4_safe_abs_s),comb4_safe_abs_s');;

let comb4_safe_abs_regname n =
  let l = String.length n in
  l >= 2 && (n.[0] = 'X' || n.[0] = 'Q') &&
  (try ignore(int_of_string (String.sub n 1 (l - 1))); true
   with Failure _ -> false);;

let comb4_safe_abs_okcomp c =
  is_const c &&
  (let n = fst(dest_const c) in
   comb4_safe_abs_regname n || mem n ["NF"; "ZF"; "CF"; "VF"]);;

let comb4_safe_is_read_of s t =
  match t with
    Comb(Comb(Const("read",_),_),s') -> s' = s
  | _ -> false;;

(* Cache: instruction term -> Some(generic semantics, components read)       *)
(* when the instruction qualifies, else None.                                *)

let comb4_safe_sem_cache =
  (Hashtbl.create 4096 : (term,(thm * term list) option) Hashtbl.t);;

let comb4_safe_instr_sem ins =
  try Hashtbl.find comb4_safe_sem_cache ins with Not_found ->
  let res =
    try let th = comb4_safe_sem_conv (comb4_safe_abs_seq_tm ins) in
        let l,r = dest_eq(rand(concl th)) in
        if r <> comb4_safe_abs_s' then failwith "shape" else
        let rec writes t =
          match t with
            Comb(Comb(Comb(Const("write",_),c),y),t') -> (c,y)::writes t'
          | _ -> if t = comb4_safe_abs_s then [] else failwith "shape" in
        let ws = writes l in
        let cpc,ypc = last ws and ws' = butlast ws in
        if cpc <> `PC` || ypc <> comb4_safe_abs_a || ws' =
          [] then failwith "pc" else
        if not (forall
                (comb4_safe_abs_okcomp o fst) ws') then failwith "comp" else
        let rds y = find_terms (comb4_safe_is_read_of comb4_safe_abs_s) y in
        if exists (fun (_,y) -> rds y = []) ws' then failwith "const" else
        let srcs = setify (map (fun t -> rand(rator t))
                               (itlist (fun (_,y) a -> rds y @ a) ws' [])) in
        if exists (fun c ->
                   not (comb4_safe_abs_okcomp c)) srcs then failwith "src"
        else Some(GENL [comb4_safe_abs_a; comb4_safe_abs_s;
                        comb4_safe_abs_s'] th, srcs)
    with Failure _ -> None in
  Hashtbl.add comb4_safe_sem_cache ins res; res;;

(* The instruction at the current PC (pc + k) from the decode theorems.      *)

let comb4_safe_pc_fact asl =
  snd(find (fun (_,th) -> let c = concl th in
                          is_eq c && is_read_pc (lhs c)) asl);;

let comb4_safe_pc_offset pcth =
  let e = rand(rhs(concl pcth)) in
  let _,k = dest_binary "+" e in
  dest_small_numeral k;;

let comb4_safe_instr_at decode_ths k =
  let th = option_get decode_ths.(k) in
  let _,b = strip_forall (concl th) in
  rand(rand b);;

(* Step conversion for a qualifying instruction (as ARM_CONV, but with the   *)
(* cached semantics).                                                        *)

let COMB4_SAFE_ABS_CONV semth decode_ths (ths:thm list) tm =
  let pc_th = find (fun th -> let c = concl th in
                     is_eq c && is_read_pc (lhs c)) ths in
  let loaded = find (fun th -> let c = concl th in is_comb c &&
     (let f,_ = strip_comb c in is_const f &&
      fst(dest_const f) = "aligned_bytes_loaded")) ths in
  let eth0 = GEN_REWRITE_CONV I [ARM_THM decode_ths loaded pc_th] tm in
  let r0 = rand(concl eth0) in
  let pcass = lhand(rator(rator r0)) in
  let a0 = rand pcass in
  let ath = (RAND_CONV (REWR_CONV (GSYM ADD_ASSOC) THENC
                        RAND_CONV NUM_REDUCE_CONV)) a0 in
  let eth1 = CONV_RULE (RAND_CONV (SUBS_CONV [ath])) eth0 in
  let r1 = rand(concl eth1) in
  let s = rand(rator r1) and s' = rand r1 in
  let semi = SPECL [rand(concl ath); s; s'] semth in
  TRANS eth1 semi;;

let COMB4_SAFE_ABS_BASIC_STEP_TAC semth =
  GEN_BASIC_STEP_TAC "ARM" `arm` `:armstate`
    (COMB4_SAFE_ABS_CONV semth) ALL_TAC;;

let COMB4_SAFE_ABS_STEP_TAC (mc_length_th,decode_ths) semth sname =
  COMB4_SAFE_ABS_BASIC_STEP_TAC semth decode_ths sname None THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  COMB4_SAFE_FRAME_UPDATE_TAC THEN
  DISCH_THEN(fun uth ->
    let th' = SYM(AP_TERM `read PC:armstate->int64` uth) in
    ASSUME_TAC
     (CONV_RULE(RAND_CONV(REPEATC COMPONENT_READ_OVER_WRITE_CONV)) th')) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

(* Dispatch: the cheap step when the instruction qualifies and none of the   *)
(* components it reads has a known value in the current state.               *)

let COMB4_SAFE_STEP2_TAC (mc_length_th,decode_ths as execth) sname : tactic =
  fun (asl,w as gl) ->
    let pcth = comb4_safe_pc_fact asl in
    let s = rand(lhs(concl pcth)) in
    let qual =
      try let k = comb4_safe_pc_offset pcth in
          match comb4_safe_instr_sem (comb4_safe_instr_at decode_ths k) with
            Some(semth,srcs) ->
              let isread c t =
                match t with
                  Comb(Comb(Const("read",_),c'),s') -> c' = c && s' = s
                | _ -> false in
              let known c =
                exists (fun (_,th) ->
                  let t = concl th in
                  let t = if is_neg t then rand t else t in
                  isread c t || (is_eq t && isread c (lhs t))) asl in
              if exists known srcs then None else Some semth
          | None -> None
      with Failure _ -> None in
    match qual with
      Some semth -> COMB4_SAFE_ABS_STEP_TAC execth semth sname gl
    | None -> COMB4_SAFE_STEP_TAC execth sname gl;;
