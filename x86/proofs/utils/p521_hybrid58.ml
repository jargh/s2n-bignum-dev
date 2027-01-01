(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The hybrid MULX / AVX2 field kernels of x86 p521_jscalarmul: the proof    *)
(* layer on top of x86/proofs/utils/p521_radix58.ml, hint-driven as the      *)
(* integer layer is. An element in the vector form (the H-form) is 12 words  *)
(* at an address: word 4 i + l is limb i + 3 l of the radix-2^58 element     *)
(* (i, l = 0, 1, 2; words 3, 7 and 11 unused), so that the three 256-bit     *)
(* vectors hold the limbs grouped mod 3. A product is 6 Karatsuba products   *)
(* of sums of the vectors in Z[u]/(u^3 - 2) (u = 2^174, u^3 == 2 mod p_521), *)
(* each by 9 (or 6) MULX with 128-bit column sums, recombined with linear    *)
(* terms, a multiple of 2 p_521 and one carry pass by AVX2 operations.       *)
(* The hints of the generator drive the proof at instruction positions:      *)
(*   HFAC  a factor (sums of limbs of an element, scaled) stored as vectors; *)
(*   HSP   a small product's columns (JOIN_IWORD_RULE, bounds < 2^128);      *)
(*   HL    the low 58 bits of a column (val L + 2^58 val H = S);             *)
(*   HQ    the recombined lanes before the carry, with ranges by pieces      *)
(*         (the Karatsuba pieces with the refined bounds of T_t >= 0);       *)
(*   HOUT  the carried result: its value congruent to the linear form of     *)
(*         products and terms of the chain (H58_KARA_IDENTITY, proved once   *)
(*         for generic limbs);                                               *)
(*   HHALF, HCONST, HMERGE  halvings, the constants, merged vector facts.    *)
(* The routine goals and their start and end tactics (the chain of the       *)
(* routine by R58_CHAIN_FINAL_TAC) are at the end.                           *)
(* ========================================================================= *)

needs "x86/proofs/utils/p521_radix58.ml";;

(* ------------------------------------------------------------------------- *)
(* The Karatsuba recombination identity of the hybrid products (generic).    *)
(* Limbs a_0..a_8, b_0..b_8; vector i of an element: lanes a_i, a_(i+3),     *)
(* a_(i+6) (powers u^0, u^1, u^2, u = 2^174); small products k over the      *)
(* sums KS(k) of vectors; columns col_c (coefficients of u^c mod u^3 - 2);   *)
(* the column halves h_k_c with L = S - 2^58 h; the recombination Q_i of     *)
(* the code; total = sum_(i,l) 2^(58(i+3l)) Q_i[l] = s A B - 2 p_521 W.      *)
(* ------------------------------------------------------------------------- *)

let h58_ks = [[0]; [1]; [2]; [0;1]; [0;2]; [1;2]];;
let h58_tdef = [[1,0]; [1,3; -1,0; -1,1]; [1,4; -1,0; -1,2; 1,1]; [1,5; -1,1; -1,2]; [1,2]];;

let h58_iadd = mk_binop `(+):int->int->int` and h58_isub = mk_binop `(-):int->int->int`
and h58_imul = mk_binop `( * ):int->int->int`;;
let h58_ipow2 n = if n = 0 then `&1:int` else
  mk_binop `(pow):int->num->int` `&2:int` (mk_small_numeral n);;
let h58_isum l = match l with [] -> `&0:int` | _ -> end_itlist h58_iadd l;;
let h58_icmul c t = if c = 1 then t else h58_imul (mk_intconst (num c)) t;;
let h58_scomb l = (* signed combination [(sigma, t)] *)
  match l with
    [] -> `&0:int`
  | (s0, t0)::r ->
      itlist (fun (s, t) acc -> if s > 0 then h58_iadd acc t else h58_isub acc t) (rev r)
        (if s0 > 0 then t0 else mk_comb(`(--):int->int`, t0));;

(* the column c of (x0 + x1 u + x2 u^2)(y0 + y1 u + y2 u^2) mod u^3 - 2 *)
let h58_col xs ys c =
  let x i = el i xs and y j = el j ys in
  let terms = List.concat (map (fun i -> map (fun j -> i, j) (0--2)) (0--2)) in
  let ts = filter (fun (i, j) -> (i + j) mod 3 = c) terms in
  h58_isum (map (fun (i, j) -> h58_icmul (if i + j >= 3 then 2 else 1) (h58_imul (x i) (y j))) ts);;

(* x1 y2 + x2 y1 + x2 y2 u (the quotient by u^3 - 2) *)
let h58_rquo xs ys =
  let x i = el i xs and y j = el j ys in
  h58_isum [h58_imul (x 1) (y 2); h58_imul (x 2) (y 1);
            h58_imul (h58_imul (x 2) (y 2)) (h58_ipow2 174)];;

let h58_vec avs i = [el i avs; el (i + 3) avs; el (i + 6) avs];;
let h58_vsum avs ks =
  map (fun l -> h58_isum (map (fun i -> el l (h58_vec avs i)) ks)) (0--2);;

(* S_k_c = s * col_c(X_k, Y_k) *)
let h58_sterm s avs bvs k c =
  let ks = el k h58_ks in
  h58_imul s (h58_col (h58_vsum avs ks) (h58_vsum bvs ks) c);;

(* the vector t of L or H combinations *)
let h58_tvec f t = map (fun c -> h58_scomb (map (fun (sg, k) -> sg, f k c) (el t h58_tdef))) (0--2);;
let h58_vadd u v = map2 h58_iadd u v;;
let h58_up v = [h58_imul `&2:int` (el 2 v); el 0 v; el 1 v];;

(* the recombined lanes Q_i[l] from functions lv k c, hv k c *)
let h58_qlanes lv hv =
  let lt = h58_tvec lv and ht = h58_tvec hv in
  let q0 = h58_vadd (lt 0) (h58_up (h58_vadd (lt 3) (ht 2)))
  and q1 = h58_vadd (h58_vadd (lt 1) (ht 0)) (h58_up (h58_vadd (lt 4) (ht 3)))
  and q2 = h58_vadd (h58_vadd (lt 2) (ht 1)) (h58_up (ht 4)) in
  [q0; q1; q2];;

let h58_lanesum qs =
  h58_isum (List.concat (map (fun i -> map (fun l ->
     h58_icmul 1 (h58_imul (h58_ipow2 (58 * (i + 3 * l))) (el l (el i qs)))) (0--2)) (0--2)));;

(* the shape of fe_int (x86/proofs/utils/p521_radix58.ml): a0 + 2^58 a1 + ... *)
let h58_fe9 avs = h58_isum (map (fun k -> if k = 0 then el 0 avs
                                          else h58_imul (h58_ipow2 (58 * k)) (el k avs)) (0--8));;

(* the generic theorem, for variables a_k, b_k, h_k_c, s *)
let H58_KARA_IDENTITY =
  let avs = map (fun i -> mk_var("a" ^ string_of_int i, `:int`)) (0--8)
  and bvs = map (fun i -> mk_var("b" ^ string_of_int i, `:int`)) (0--8)
  and s = `s:int` in
  let hv k c = mk_var("h" ^ string_of_int k ^ "_" ^ string_of_int c, `:int`) in
  let lv k c = h58_isub (h58_sterm s avs bvs k c) (h58_imul (h58_ipow2 58) (hv k c)) in
  let qs = h58_qlanes lv hv in
  let total = h58_lanesum qs in
  let lt = h58_tvec lv and ht = h58_tvec hv in
  let t1 = h58_ipow2 58 and t2 = h58_ipow2 116 in
  let w1 = h58_iadd (el 2 (lt 3)) (el 2 (ht 2))
  and w2 = h58_imul t1 (h58_iadd (el 2 (lt 4)) (el 2 (ht 3)))
  and w3 = h58_imul t2 (el 2 (ht 4)) in
  let rsum = h58_isum (List.concat (map (fun i -> map (fun j ->
      h58_imul (h58_ipow2 (58 * (i + j))) (h58_rquo (h58_vec avs i) (h58_vec bvs j)))
      (0--2)) (0--2))) in
  let w = h58_isum [w1; w2; w3; h58_imul s rsum] in
  let goal = mk_eq(total, h58_isub (h58_imul s (h58_imul (h58_fe9 avs) (h58_fe9 bvs)))
                                   (h58_imul (h58_imul `&2:int` `&p_521:int`) w)) in
  let gl = list_mk_forall(avs @ bvs @ [s] @
                          List.concat (map (fun k -> map (hv k) (0--2)) (0--5)), goal) in
  time prove(gl, REPEAT GEN_TAC THEN REWRITE_TAC[P521_INT] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* H-form: 12 words, word 4 i + l = limb i + 3 l (l < 3), words 3, 7, 11     *)
(* junk.                                                                     *)
(* ------------------------------------------------------------------------- *)

let r58h_value = new_definition
 `r58h_value n =
    bigdigit n 0 + 2 EXP 58 * bigdigit n 4 + 2 EXP 116 * bigdigit n 8 +
    2 EXP 174 * bigdigit n 1 + 2 EXP 232 * bigdigit n 5 +
    2 EXP 290 * bigdigit n 9 + 2 EXP 348 * bigdigit n 2 +
    2 EXP 406 * bigdigit n 6 + 2 EXP 464 * bigdigit n 10`;;

let r58h_bounded = define
 `r58h_bounded [h0;h1;h2;h3;h4;h5;h6;h7;h8] n <=>
    bigdigit n 0 <= h0 /\ bigdigit n 4 <= h1 /\ bigdigit n 8 <= h2 /\
    bigdigit n 1 <= h3 /\ bigdigit n 5 <= h4 /\ bigdigit n 9 <= h5 /\
    bigdigit n 2 <= h6 /\ bigdigit n 6 <= h7 /\ bigdigit n 10 <= h8`;;

(* the word index of limb k *)
let h58_wix k = 4 * (k mod 3) + k / 3;;

(* ------------------------------------------------------------------------- *)
(* Stepping: SIMD lanes simplified after every step.                         *)
(* ------------------------------------------------------------------------- *)

(* types and terms used in the per-step and per-assumption tests (quotations
   inside functions are parsed at every call) *)
let h58_x86state_ty = `:x86state`;;
let h58_int128_ty = `:int128`;;
let h58_comp64_ty = `:(x86state,int64)component`;;
let h58_deadflags = [`PF`; `AF`; `ZF`; `SF`; `OF`];;

(* diagnostic output of the range computations *)
let h58_debug = ref false;;

(* the offset of V5J's r15 (the constants + 128) from the frame: set by the
   data of the function *)
let h58_r15 = ref 0;;

(* val and &val terms with their constants built once (the same terms as
   p521_radix58.ml's val_tm and ival_tm, which parse them at every call) *)
let h58_valc = `val:int64->num` and h58_injc = `(&):num->int`;;
let val_tm t = mk_comb(h58_valc, t);;
let ival_tm t = mk_comb(h58_injc, mk_comb(h58_valc, t));;

(* ABBREV_TERM_TAC and R58_ABBREV_LIN_TAC of p521_radix58.ml with the
   substitution only in the assumptions (and the goal) where the term occurs
   (the same result; SUBST_ALL_TAC rebuilds every assumption) *)
let h58_time = ref false;;

(* X_CHOOSE_THEN with v itself: the names are fresh by construction, and
   CHOOSE_THEN's variant against the free variables of all assumptions
   (list unions) grows quadratically with the number of atoms *)
let ABBREV_TERM_TAC v tm : tactic =
  SUBGOAL_THEN (mk_exists(v, mk_eq(tm, v)))
    (X_CHOOSE_THEN v (fun th ->
       RULE_ASSUM_TAC (fun a -> if free_in tm (concl a) then SUBS [th] a else a) THEN
       (fun (asl,w as g) -> if free_in tm w then SUBST1_TAC th g else ALL_TAC g))) THENL
  [EXISTS_TAC tm THEN REFL_TAC; ALL_TAC];;

let R58_ABBREV_LIN_TAC t name (k : term -> unit) : tactic =
  fun (asl,w as gl) ->
  if is_var t then (k t; ALL_TAC gl) else
  let eq, bd, bl, lo, _ = lin_eval_lo asl t in
  let v = mk_var(name, `:int64`) in
  k v;
  (ASSUME_TAC eq THEN ASSUME_TAC bd THEN
   (if lo >/ num_0 then ASSUME_TAC bl else ALL_TAC) THEN ABBREV_TERM_TAC v t) gl;;


let h58_is_subjoin t = match t with
    Comb(Comb(Const("word_subword",_),Comb(Comb(Const("word_join",_),_),_)),_) -> true
  | Comb(Comb(Const("word_subword",_),Comb(Const("word",_),n)),_) -> is_numeral n
  | Comb(Comb(Const("MIN",_),_),_) -> true
  | Comb(Comb(Const("word_shl",_),_),Comb(Comb(Const("MIN",_),_),_)) -> true
  | _ -> false;;

let H58_SIMD_CONV =
  TOP_DEPTH_CONV (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  DEPTH_CONV (CHANGED_CONV (REWRITE_CONV[VAL_WORD; DIMINDEX_64]) THENC NUM_REDUCE_CONV) THENC
  PURE_REWRITE_CONV[WORD_SHL_ZERO];;

let H58_SIMD_TAC : tactic =
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if is_eq c && can (find_term h58_is_subjoin) (rhs c) then
      CONV_RULE (RAND_CONV H58_SIMD_CONV) th
    else th);;

(* MULX results: lo = word_zx (word (val x * val y)), hi = word_zx (word_ushr
   (word (val x * val y)) 64), abbreviated as a pair (ph, pl) with the fact
   word_join ph pl = iword(&(val x) * &(val y)) (the form of JOIN_IWORD_RULE's
   extra facts) *)
let H58_MULX_PAIR = prove
 (`!(x:int64) (y:int64). word_join (word_zx (word_ushr (word (val x * val y):int128) 64):int64)
                         (word_zx (word (val x * val y):int128):int64):int128 =
               iword(&(val x) * &(val y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[JOIN_UMULX] THEN
  REWRITE_TAC[GSYM WORD_IWORD; INT_OF_NUM_CLAUSES]);;

let h58_pn = ref 0;;
let h58_pairs = ref ([] : term list);;

let h58_mulx_lo t = match t with
    Comb(Const("word_zx",_),(Comb(Const("word",_),Comb(Comb(Const("*",_),
         Comb(Const("val",_),x)),Comb(Const("val",_),y))) as z)) when
       type_of z = h58_int128_ty -> Some (x, y)
  | _ -> None;;

let H58_MULX_TAC : tactic = fun (asl,w as gl) ->
  let regfacts = filter (fun (_,th) -> let c = concl th in is_eq c &&
      (match lhs c with Comb(Comb(Const("read",_),r),Var(_,_)) ->
         type_of r = h58_comp64_ty && is_const r | _ -> false)) asl in
  let los = mapfilter (fun (_,th) -> match h58_mulx_lo (rhs(concl th)) with
      Some(x, y) -> (rhs(concl th), x, y) | None -> fail()) regfacts in
  if los = [] then ALL_TAC gl else
  MAP_EVERY (fun (lo, x, y) ->
     let th = SPECL [x; y] H58_MULX_PAIR in
     let hi = lhand(lhand(concl th)) in
     h58_pn := !h58_pn + 1;
     let n = string_of_int !h58_pn in
     let ph = mk_var("ph" ^ n, `:int64`) and pl = mk_var("pl" ^ n, `:int64`) in
     h58_pairs := ph :: pl :: !h58_pairs;
     ASSUME_TAC th THEN ABBREV_TERM_TAC ph hi THEN ABBREV_TERM_TAC pl lo) los gl;;

(* every flag but CF is dead in the hybrid code *)
let H58_DEADFLAGS_TAC : tactic =
  FILTER_ASSUM_TAC (fun th -> let c = concl th in
    let isfl r = mem r h58_deadflags in
    not (match c with
           Comb(Comb(Const("read",_),r),_) -> isfl r
         | Comb(Const("~",_),Comb(Comb(Const("read",_),r),_)) -> isfl r
         | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),r),_)),_) -> isfl r
         | _ -> false));;

(* run tac with the pure facts (arithmetic facts that mention no state) hidden *)
let H58_HIDE_PURE_TAC =
  let has_state th = exists (fun v -> type_of v = h58_x86state_ty) (frees (concl th)) in
  let keep th = has_state th ||
                can (find_term (fun t -> match t with
                   Const(("nonoverlapping_modulo"|"nonoverlapping"|"aligned"|"bytes_loaded"),_)
                     -> true | _ -> false)) (concl th) in
  fun (tac : tactic) : tactic -> fun (asl,w as gl) ->
  let hidden = filter (fun th -> not (keep th)) (map snd asl) in
  (FILTER_ASSUM_TAC keep THEN tac THEN MAP_EVERY ASSUME_TAC hidden) gl;;

let H58_STEP_TAC execth n =
  H58_HIDE_PURE_TAC (X86_STEPS_TAC execth [n]) THEN H58_SIMD_TAC THEN
  H58_MULX_TAC THEN H58_DEADFLAGS_TAC THEN R58_RSP_NORM_TAC;;

(* the lanes [l0; l1; l2; l3] of word_join (word_join l3 l2) (word_join l1 l0) *)
let h58_lanes t =
  match t with
    Comb(Comb(Const("word_join",_),Comb(Comb(Const("word_join",_),l3),l2)),
         Comb(Comb(Const("word_join",_),l1),l0)) -> [l0; l1; l2; l3]
  | _ -> failwith "h58_lanes";;

let h58_get_ymm asl r = get_reg_asl asl r;;

let h58_addr hb off = addr_plus hb off;;

(* the bytes256 fact at address a *)
let h58_mem256_th asl a =
  let ok th = let c = concl th in is_eq c &&
     (match lhs c with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes256",_),a'))),Var(_,_)) -> aconv a' a
      | _ -> false) in
  snd(find (fun (_,th) -> ok th) asl);;

(* ------------------------------------------------------------------------- *)
(* Tables of the jobs (reset per routine).                                   *)
(* ------------------------------------------------------------------------- *)

let h58_hb = ref `hb:int64`;;
let h58_facs = ref ([] : (int * (string * int * term list list)) list);;
let h58_muls = ref ([] : (int * (int * int * bool * int)) list);;
let h58_cols = ref ([] : ((int * int * int) * (term * term * term)) list);;
let h58_sfacts = ref ([] : ((int * int * int) * thm) list);;
let h58_lats = ref ([] : ((int * int * int) * term) list);;
let h58_qats = ref ([] : ((int * int) * term) list);;
let h58_jn = ref 0;;
let h58_internal = ref ([] : term list);;

let h58_reset () =
  h58_facs := []; h58_muls := []; h58_cols := []; h58_sfacts := []; h58_lats := [];
  h58_qats := []; h58_jn := 0; h58_internal := [];;

(* a fresh name for junk *)
let h58_junk_var () =
  h58_jn := !h58_jn + 1; mk_var("hj" ^ string_of_int !h58_jn, `:int64`);;

(* the limb atoms of a registered element (limb order) *)
let h58_limbs tag = assoc tag !r58_fe;;

(* introduce v = t as an abbreviation (t any term), without facts *)
let H58_ABBREV_TAC v t : tactic = ABBREV_TERM_TAC v t;;

(* drop the assumptions that mention any of the given variables *)
let H58_DROP_TAC vs : tactic =
  if vs = [] then ALL_TAC else
  let tbl = Hashtbl.create 64 in
  List.iter (fun v -> Hashtbl.replace tbl (fst(dest_var v)) ()) vs;
  let hit t = match t with Var(n,_) -> Hashtbl.mem tbl n | _ -> false in
  FILTER_ASSUM_TAC (fun th -> not (can (find_term hit) (concl th)));;

(* ------------------------------------------------------------------------- *)
(* Memory helpers: split a bytes256 fact into its lanes, merge four words    *)
(* (with a junk abbreviation for an unknown word).                           *)
(* ------------------------------------------------------------------------- *)

let H58_NORM_ADDR_CONV = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV;;

(* |- read bytes64 (a + 8 j) s = lane_j, j = 0..3, from the bytes256 fact at a *)
let h58_split256 th =
  let th1 = CONV_RULE (READ_MEMORY_SPLIT_CONV 2) th in
  let ths = CONJUNCTS th1 in
  map (CONV_RULE (BINOP_CONV (H58_NORM_ADDR_CONV THENC H58_SIMD_CONV))) ths;;

(* merge the 4 words at a (state s) into a bytes256 fact; a word without a
   fact gets a junk variable *)
let h58_rip_pat = `read RIP s = a:int64`;;
let h58_rd64_tm = `read (memory :> bytes64 a) s`
and h58_rd256_tm = `read (memory :> bytes256 a) s`
and h58_a_var = `a:int64` and h58_s_var = `s:x86state`;;

let H58_MERGE_TAC a s : tactic = fun (asl,w as gl) ->
  let words = Array.of_list (map (fun j -> subst [addr_plus a (8 * j), h58_a_var; s, h58_s_var]
                                             h58_rd64_tm) (0--3)) in
  let wordtm j = words.(j) in
  let missing = filter (fun j ->
      let wt = wordtm j in
      not (exists (fun (_,th) -> let c = concl th in is_eq c && aconv (lhs c) wt) asl))
      (0--3) in
  let abbrevs = map (fun j -> let v = h58_junk_var() in
                       h58_internal := v :: !h58_internal; (j, v)) missing in
  (MAP_EVERY (fun (j, v) ->
     SUBGOAL_THEN (mk_exists(v, mk_eq(wordtm j, v))) (X_CHOOSE_THEN v ASSUME_TAC) THENL
      [EXISTS_TAC (wordtm j) THEN REFL_TAC; ALL_TAC]) abbrevs THEN
   (fun (asl,w as gl) ->
      let tm = subst [a, h58_a_var; s, h58_s_var] h58_rd256_tm in
      let th = CONV_RULE (RAND_CONV H58_NORM_ADDR_CONV) (READ_MEMORY_MERGE_CONV 2 tm) in
      let facts = mapfilter (fun j -> let wt = wordtm j in
                     snd(find (fun (_,th) -> let c = concl th in
                       is_eq c && aconv (lhs c) wt) asl)) (0--3) in
      ASSUME_TAC (REWRITE_RULE facts th) gl)) gl;;

(* ------------------------------------------------------------------------- *)
(* HFAC: the factor area at hb + fac (6 vectors, written by vmovdqu) to      *)
(* bytes64 facts with factor atoms F<fid>_<k>_<l> (lin facts and bounds).    *)
(* ------------------------------------------------------------------------- *)

let H58_HFAC_TAC fac sh fid srctag : tactic = fun (asl,w as gl) ->
  let atoms = ref [] in
  let one k = fun (asl,w as gl) ->
    let a = h58_addr !h58_hb (fac + 32 * k) in
    let th = h58_mem256_th asl a in
    let parts = h58_split256 th in
    let lanes = map (fun p -> rhs(concl p)) parts in
    let row = ref [] in
    (FILTER_ASSUM_TAC (fun th' -> not (concl th' = concl th)) THEN
     MAP_EVERY ASSUME_TAC (butlast parts) THEN
     MAP_EVERY (fun l ->
        R58_ABBREV_LIN_TAC (el l lanes)
          ("F" ^ string_of_int fid ^ "_" ^ string_of_int k ^ "_" ^ string_of_int l)
          (fun v -> row := !row @ [v])) (0--2) THEN
     (fun g -> atoms := !atoms @ [!row]; ALL_TAC g)) gl in
  (MAP_EVERY one (0--5) THEN
   (fun g -> h58_facs := (fid, (srctag, sh, !atoms)) :: !h58_facs; ALL_TAC g)) gl;;

(* ------------------------------------------------------------------------- *)
(* HSP: small product k of multiplication mid: the three columns of the      *)
(* registers lo = R8, R9, R10, hi = R11, R12, R13 (2^64 val hi + val lo = N, *)
(* N the column in the factor atoms), abbreviated CL / CH; then the lo and   *)
(* hi vectors at hb + col + 64 k (+ 32) merged into bytes256 facts.          *)
(* ------------------------------------------------------------------------- *)

(* the flags are dead after a small product: their facts (big terms) go *)
let H58_DROP_FLAGS_TAC : tactic =
  let p1 = `read (fl:(x86state,bool)component) s <=> b`
  and p2 = `read (fl:(x86state,bool)component) s`
  and p3 = `~read (fl:(x86state,bool)component) s` in
  FILTER_ASSUM_TAC (fun th -> let c = concl th in
    not (can (term_match [] p1) c || can (term_match [] p2) c || can (term_match [] p3) c));;

let h58_ncol xs ys sq c =
  let v t = val_tm t in
  let x i = v (el i xs) and y j = v (el j ys) in
  let pr a b = nmul a b and m2 t = nmul `2` t and m4 t = nmul `4` t in
  if not sq then
    (match c with
       0 -> nadd (pr (x 0) (y 0)) (nadd (m2 (pr (x 1) (y 2))) (m2 (pr (x 2) (y 1))))
     | 1 -> nadd (pr (x 0) (y 1)) (nadd (pr (x 1) (y 0)) (m2 (pr (x 2) (y 2))))
     | _ -> nadd (pr (x 0) (y 2)) (nadd (pr (x 1) (y 1)) (pr (x 2) (y 0))))
  else
    (match c with
       0 -> nadd (pr (x 0) (x 0)) (m4 (pr (x 1) (x 2)))
     | 1 -> nadd (m2 (pr (x 0) (x 1))) (m2 (pr (x 2) (x 2)))
     | _ -> nadd (pr (x 1) (x 1)) (m2 (pr (x 0) (x 2))));;

let H58_HSP_TAC mid k col sq fida fidb : tactic = fun (asl,w as gl) ->
  (if k = 0 then h58_muls := (mid, (fida, fidb, sq, col)) :: !h58_muls else ());
  let _, _, xa = assoc fida !h58_facs and _, _, xb = assoc fidb !h58_facs in
  let xs = el k xa and ys = el k xb in
  let regs = [`R8`, `R11`; `R9`, `R12`; `R10`, `R13`] in
  let colfacts c = fun (asl,w as gl) ->
    let lr, hr = el c regs in
    let lo = get_reg_asl asl lr and hi = get_reg_asl asl hr in
    let thJ = JOIN_IWORD_RULE (tfacts_asl asl) hi lo in
    let e = rand(rhs(concl thJ)) in
    let thE1 = PURE_REWRITE_CONV (lin_rewrites asl e) e in
    let n = h58_ncol xs ys sq c in
    let thN = REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES] (mk_comb(`(&):num->int`, n)) in
    let thR = INT_RING (mk_eq(rhs(concl thE1), rhs(concl thN))) in
    let thEn = TRANS (TRANS thE1 thR) (SYM thN) in
    let thB, nmax = PROVE_LE asl n in
    let th128 = lt_of_le thB 128 in
    let thV = MP (SPECL [hi; lo; e; n] JOIN_VAL_LEMMA) (CONJ thJ (CONJ thEn th128)) in
    let nm s = mk_var("C" ^ s ^ string_of_int mid ^ "_" ^ string_of_int k ^ "_" ^ string_of_int c, `:int64`) in
    let vl = nm "L" and vh = nm "H" in
    let hb_th = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
       (MP (SPECL [val_tm hi; val_tm lo; n; `64`; mk_numeral nmax] CARRY_LE_LEMMA)
           (CONJ thV thB)) in
    h58_cols := ((mid, k, c), (vl, vh, n)) :: !h58_cols;
    h58_internal := vl :: vh :: !h58_internal;
    (ASSUME_TAC thV THEN ASSUME_TAC hb_th THEN
     ABBREV_TERM_TAC vh hi THEN ABBREV_TERM_TAC vl lo) gl in
  (MAP_EVERY colfacts (0--2) THEN
   (fun (asl,w as gl) ->
      let s = rand(lhand(concl(snd(find (fun (_,th) ->
                 can (term_match [] h58_rip_pat) (concl th)) asl)))) in
      (H58_MERGE_TAC (h58_addr !h58_hb (col + 64 * k)) s THEN
       H58_MERGE_TAC (h58_addr !h58_hb (col + 64 * k + 32)) s THEN
       H58_DROP_FLAGS_TAC THEN
       (fun g -> let ps = !h58_pairs in h58_pairs := []; H58_DROP_TAC ps g) THEN
       (* the column words are only read as vectors now *)
       (fun g ->
          let addrs = map (fun j -> h58_addr !h58_hb (col + 64 * k + 8 * j)) (0--7) in
          FILTER_ASSUM_TAC (fun th -> let c = concl th in not (is_eq c &&
            (match lhs c with
               Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                    Comb(Const("bytes64",_),a))),_) ->
                 exists (fun a' -> aconv a a') addrs
             | _ -> false))) g)) gl)) gl;;

(* ------------------------------------------------------------------------- *)
(* HL: after vpsrlq reg, reg, 6 of the lo vector of small product k of mid:  *)
(* the lanes word_ushr CL 6 as atoms L<mid>_<k>_<c> with                     *)
(*   &(val L) + &2 pow 58 * &(val CH) = S,  S = s * col_c(X_k, Y_k)          *)
(* (X_k, Y_k the element vectors' sums, s the scale), val L <= 2^58 - 1.     *)
(* ------------------------------------------------------------------------- *)

let H58_L_LEMMA = prove
 (`!(wl:int64) (wh:int64) n s.
     2 EXP 64 * val wh + val wl = n /\ &n:int = &64 * s
     ==> &(val(word_ushr wl 6)) + &2 pow 58 * &(val wh):int = s /\
         val(word_ushr wl 6) <= 288230376151711743`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(val(wl:int64)):int = (s - &2 pow 58 * &(val(wh:int64))) * &64`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&n:int = &64 * s` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_DIV] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[INT_DIV_MUL; INT_ARITH `~(&64:int = &0)`] THEN INT_ARITH_TAC;
    MP_TAC(ISPEC `wl:int64` VAL_BOUND_64) THEN
    SIMP_TAC[LE_LDIV_EQ; ARITH_EQ] THEN ARITH_TAC]);;

(* the element limbs (int terms &(val limb)) of the factor fid, and its shift *)
let h58_fac_limbs fid =
  let tag, sh, _ = assoc fid !h58_facs in
  map (fun v -> ival_tm v) (h58_limbs tag), sh;;

let H58_HL_TAC reg mid k : tactic = fun (asl,w as gl) ->
  let fida, fidb, sq, _ = assoc mid !h58_muls in
  let avs, sha = h58_fac_limbs fida and bvs, shb = h58_fac_limbs fidb in
  let scale = 1 lsl (sha + shb - 6) in
  let s = mk_intconst (num scale) in
  let lanes = h58_lanes (get_reg_asl asl reg) in
  let one c = fun (asl,w as gl) ->
    let cl, ch, n = assoc (mid, k, c) !h58_cols in
    let colth = snd(find (fun (_,th) -> let cc = concl th in is_eq cc &&
                   rhs cc = n && can (find_term ((=) cl)) (lhs cc)) asl) in
    let sint = h58_sterm s avs bvs k c in
    let nint = mk_comb(`(&):num->int`, n) in
    let th1 = REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES] nint in
    let facts = r58_lin_closure asl (rhs(concl th1)) in
    let th2 = CONV_RULE(RAND_CONV(REWRITE_CONV facts)) th1 in
    let thNS = TRANS th2 (INT_RING (mk_eq(rhs(concl th2), h58_imul `&64:int` sint))) in
    let thL = MP (SPECL [cl; ch; n; sint] H58_L_LEMMA) (CONJ colth thNS) in
    let lv = mk_var("L" ^ string_of_int mid ^ "_" ^ string_of_int k ^ "_" ^ string_of_int c, `:int64`) in
    h58_internal := lv :: !h58_internal;
    h58_lats := ((mid, k, c), lv) :: !h58_lats;
    (ASSUME_TAC (CONJUNCT1 thL) THEN ASSUME_TAC (CONJUNCT2 thL) THEN
     ABBREV_TERM_TAC lv (el c lanes) THEN
     (fun (asl,w as gl) ->
        let th = snd(find (fun (_,th) -> let cc = concl th in is_eq cc && rhs cc = sint &&
                   can (find_term ((=) lv)) (lhs cc)) asl) in
        h58_sfacts := ((mid, k, c), th) :: !h58_sfacts; ALL_TAC gl)) gl in
  let jv = h58_junk_var () in
  h58_internal := jv :: !h58_internal;
  (MAP_EVERY one (0--2) THEN ABBREV_TERM_TAC jv (el 3 lanes)) gl;;

(* ------------------------------------------------------------------------- *)
(* The dispatcher and the stepping loop.                                     *)
(* ------------------------------------------------------------------------- *)

let h58_extra_hint : (string * int * term list * int list * string -> tactic) ref =
  ref (fun (kind, _, _, _, _) -> failwith ("H58_HINT_TAC: " ^ kind));;

let H58_HINT_TAC (kind, pos, regs, ints, tag as h) : tactic =
  match kind with
    "HFAC" -> H58_HFAC_TAC (el 0 ints) (el 1 ints) (el 2 ints) tag
  | "HSP" -> H58_HSP_TAC (el 0 ints) (el 1 ints) (el 2 ints) (el 3 ints = 1) (el 4 ints) (el 5 ints)
  | "HL" -> H58_HL_TAC (hd regs) (el 0 ints) (el 1 ints)
  | _ -> !h58_extra_hint h;;

(* the assumptions as theorems with only their own conclusions as hypotheses
   (ASSUME), each derived one's proof moved into a subgoal: the rewritings of
   the abbreviations and the state updates otherwise accumulate hypotheses in
   the assumption theorems, and every later inference on them gets slower *)
let h58_clean_th th = match hyp th with
    [] -> true
  | [h] -> aconv h (concl th)
  | _ -> false;;

let H58_CLEAN_HYPS_TAC : tactic = fun (asl,w as gl) ->
  if forall (fun (_,th) -> h58_clean_th th) asl then ALL_TAC gl else
  (POP_ASSUM_LIST(K ALL_TAC) THEN
   MAP_EVERY (fun (l,th) ->
      if h58_clean_th th then LABEL_TAC l th else
      SUBGOAL_THEN (concl th) (LABEL_TAC l) THENL [ACCEPT_TAC th; ALL_TAC]) (rev asl)) gl;;

let H58_HINTS_TAC execth cur hints =
  let rec go cur hs = match hs with
      [] -> ALL_TAC
    | (kind, pos, regs, ints, tag as h)::rest ->
        MAP_EVERY (H58_STEP_TAC execth) ((cur + 1)--pos) THEN
        (fun g -> if !h58_time then
                    (let t0 = Sys.time() in
                     let r = H58_HINT_TAC h g in
                     Printf.printf "H58 hint %s at %d: %.2f s\n%!" kind pos (Sys.time() -. t0); r)
                  else H58_HINT_TAC h g) THEN
        H58_CLEAN_HYPS_TAC THEN
        go (max cur pos) rest in
  go cur hints;;

(* ------------------------------------------------------------------------- *)
(* Integer linear forms of word terms with ranges by pieces.                 *)
(* ------------------------------------------------------------------------- *)

(* the linear form of an int term as (atom -> coefficient), constant *)
let h58_lform t = linform (rhs(concl(INT_POLY_CONV t)));;

(* box bounds of a linear int term over atoms &(val v) *)
let h58_box asl itm = let _, lo, hi = LIN_BOUND_RULE asl itm in lo, hi;;

(* |- &lo <= t /\ t <= &hi from the assumption list (box) *)
let h58_box_th asl itm = let th, lo, hi = LIN_BOUND_RULE asl itm in th, lo, hi;;

let h58_ival_of_pow2 n = mk_binop `(pow):int->num->int` `&2:int` (mk_small_numeral n);;

(* the num term of s * sum_(i+j=t) col_c(A_i, B_j) in the limb atoms (non-negative) *)
let h58_stnum scale alimbs blimbs t c =
  let av i l = val_tm (el (i + 3 * l) alimbs) and bv j l = val_tm (el (j + 3 * l) blimbs) in
  let ps = List.concat (map (fun i -> let j = t - i in
      if j < 0 || j > 2 then [] else
      List.concat (map (fun x -> map (fun y -> i, j, x, y) (0--2)) (0--2))) (0--2)) in
  let ps = filter (fun (_, _, x, y) -> (x + y) mod 3 = c) ps in
  let tms = map (fun (i, j, x, y) ->
      let m = scale * (if x + y >= 3 then 2 else 1) in
      let p = nmul (av i x) (bv j y) in
      if m = 1 then p else nmul (mk_small_numeral m) p) ps in
  end_itlist nadd tms;;

(* the refined bounds of the H combination HT_t[c] of multiplication mid:
   |- &lo <= Hform /\ Hform <= &hi *)
let h58_ht_bound asl mid t c =
  let fida, fidb, sq, _ = assoc mid !h58_muls in
  let atag, sha, _ = assoc fida !h58_facs and btag, shb, _ = assoc fidb !h58_facs in
  let scale = 1 lsl (sha + shb - 6) in
  let alimbs = h58_limbs atag and blimbs = h58_limbs btag in
  let sgl = el t h58_tdef in
  let lv k = ival_tm (assoc (mid, k, c) !h58_lats)
  and hv k = let _, ch, _ = assoc (mid, k, c) !h58_cols in ival_tm ch in
  let hform = h58_scomb (map (fun (sg, k) -> sg, hv k) sgl)
  and lform = h58_scomb (map (fun (sg, k) -> sg, lv k) sgl) in
  let sths = map (fun (_, k) -> assoc (mid, k, c) !h58_sfacts) sgl in
  let sform = h58_scomb (map (fun (sg, k) -> sg, rhs(concl(assoc (mid, k, c) !h58_sfacts))) sgl) in
  let nst = h58_stnum scale alimbs blimbs t c in
  let nsti = mk_comb(`(&):num->int`, nst) in
  let thST = INT_RING (mk_eq(sform,
               rhs(concl(REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES] nsti)))) in
  let thST = TRANS thST (SYM(REWRITE_CONV[GSYM INT_OF_NUM_CLAUSES] nsti)) in
  let thB, stmax = PROVE_LE asl nst in
  let llo, lhi = h58_box asl lform in
  let p58 = pow2 58 in
  (* T = L + 2^58 H with 0 <= T <= stmax: -ceil(lhi / 2^58) <= H <= ceil((stmax - llo) / 2^58),
     intersected with the box of H (as the generator's bias choice) *)
  let bth, blo, bhi = LIN_BOUND_RULE asl hform in
  let lo = max_num blo (minus_num (quo_num (lhi +/ p58 -/ num_1) p58))
  and hi = min_num bhi (quo_num (stmax -/ llo +/ p58 -/ num_1) p58) in
  let lbth, _, _ = LIN_BOUND_RULE asl lform in
  if !h58_debug then
    Printf.printf "HT mid %d t %d c %d: llo %s lhi %s stmax %s -> [%s, %s]\n%!" mid t c
      (string_of_num llo) (string_of_num lhi) (string_of_num stmax)
      (string_of_num lo) (string_of_num hi) else ();
  let goal = mk_conj(mk_binop `(<=):int->int->bool` (mk_iconst lo) hform,
                     mk_binop `(<=):int->int->bool` hform (mk_iconst hi)) in
  let ithB = EQ_MP (SYM(SPECL [nst; mk_numeral stmax] INT_OF_NUM_LE)) thB in
  let hyps = end_itlist CONJ (sths @ [thST; ithB; lbth; bth; SPEC nst INT_POS]) in
  let th = MP (INT_ARITH (mk_imp(concl hyps, goal))) hyps in
  th, hform, lo, hi;;

(* the Karatsuba part of lane l of vector i: [(coef, `HT` t c | `S` atom)] *)
let h58_lane_pieces i l =
  let w, l' = if l = 0 then 2, 2 else 1, l - 1 in
  match i with
    0 -> [w, 2, l']
  | 1 -> [1, 0, l; w, 3, l']
  | _ -> [1, 1, l; w, 4, l'];;

(* ------------------------------------------------------------------------- *)
(* HQ: the lanes 0..2 of YMM0..YMM2 before the carry as atoms Q<j>_<i>_<l>.  *)
(* Product tails: ranges by pieces (H combinations refined); lins and        *)
(* conversions: box.                                                         *)
(* ------------------------------------------------------------------------- *)

let INT_VAL_IWORD_64' = INT_VAL_IWORD_64;;

let h58_qjob = ref 0;;
let h58_qnbias = ref 0;;
let h58_qinfo = ref ("", [] : string * string list);;

let H58_HQ_TAC ints tag : tactic = fun (asl,w as gl) ->
  let mid = el 0 ints in
  let words = r58_tags tag in
  let kind = hd words in
  h58_qinfo := (if kind = "C" then
                  ("L", map (fun w -> match String.split_on_char ':' w with
                                [_; t] -> "1:" ^ t | _ -> failwith "H58_HQ_TAC: C") (tl words))
                else (kind, tl words));
  h58_qnbias := el 1 ints;
  h58_qjob := (if kind = "P" then mid else (h58_jn := !h58_jn + 1; 100000 + !h58_jn));
  let qid = !h58_qjob in
  let one (i, l) = fun (asl,w as gl) ->
    let ymm = el i [`YMM0`; `YMM1`; `YMM2`] in
    let t = el l (h58_lanes (get_reg_asl asl ymm)) in
    if is_var t then (h58_qats := ((i, l), t) :: !h58_qats; ALL_TAC gl) else
    (* the only constants of the lanes are the bias words, nonnegative and
       possibly 2^63 or more: read unsigned *)
    let thw, itm =
      let old = !r58_unsigned_consts in
      r58_unsigned_consts := true;
      let r = try lin_iword t with e -> (r58_unsigned_consts := old; raise e) in
      r58_unsigned_consts := old; r in
    let qv = mk_var("Q" ^ string_of_int qid ^ "_" ^ string_of_int i ^ "_" ^ string_of_int l, `:int64`) in
    h58_internal := qv :: !h58_internal;
    h58_qats := ((i, l), qv) :: !h58_qats;
    let rng_th, lo, hi =
      if kind <> "P" then
        let thb, lo, hi = LIN_BOUND_RULE asl itm in thb, lo, hi
      else
        (* the H pieces: refined combinations replace their atoms *)
        let pieces = h58_lane_pieces i l in
        let refined = filter (fun (_, t, _) -> t >= 1 && t <= 3) pieces in
        let pths = map (fun (cf, t, c) -> cf, h58_ht_bound asl mid t c) refined in
        (* rest = itm - sum cf * hform: box *)
        let rest = itlist (fun (cf, (_, hform, _, _)) acc ->
                             h58_isub acc (h58_icmul cf hform)) pths itm in
        let rth, rlo, rhi = LIN_BOUND_RULE asl rest in
        let lo = itlist (fun (cf, (_, _, plo, _)) acc -> acc +/ num cf */ plo) pths rlo
        and hi = itlist (fun (cf, (_, _, _, phi)) acc -> acc +/ num cf */ phi) pths rhi in
        let goal = mk_conj(mk_binop `(<=):int->int->bool` (mk_iconst lo) itm,
                           mk_binop `(<=):int->int->bool` itm (mk_iconst hi)) in
        let hyps = end_itlist CONJ (rth :: map (fun (_, (th, _, _, _)) -> th) pths) in
        MP (INT_ARITH (mk_imp(concl hyps, goal))) hyps, lo, hi in
    if !h58_debug then
      Printf.printf "HQ %d lane %d %d: lo %s hi %s\n%!" qid i l
        (string_of_num lo) (string_of_num hi) else ();
    if lo </ num_0 || hi >=/ pow2 64 then
      failwith ("H58_HQ_TAC: lane out of range " ^ string_of_int i ^ " " ^ string_of_int l) else
    let rng = mk_conj(mk_binop `(<=):int->int->bool` `&0:int` itm,
                      mk_binop `(<):int->int->bool` itm `(&2:int) pow 64`) in
    let thr = MP (INT_ARITH(mk_imp(concl rng_th, rng))) rng_th in
    let th1 = MP (SPEC itm INT_VAL_IWORD_64) thr in
    let th2 = CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV(K thw)))) th1 in
    let th3 = CONV_RULE(LAND_CONV(K(SYM th2))) (CONJUNCT2 rng_th) in
    let thu = EQ_MP (SPECL [val_tm t; mk_numeral hi] INT_OF_NUM_LE) th3 in
    (ASSUME_TAC th2 THEN ASSUME_TAC thu THEN ABBREV_TERM_TAC qv t) gl in
  let jun i = fun (asl,w as gl) ->
    let ymm = el i [`YMM0`; `YMM1`; `YMM2`] in
    let t = el 3 (h58_lanes (get_reg_asl asl ymm)) in
    if is_var t then ALL_TAC gl else
    let jv = h58_junk_var () in
    h58_internal := jv :: !h58_internal;
    ABBREV_TERM_TAC jv t gl in
  h58_qats := [];
  (MAP_EVERY one (List.concat (map (fun i -> map (fun l -> i, l) (0--2)) (0--2))) THEN
   MAP_EVERY jun (0--2)) gl;;

(* ------------------------------------------------------------------------- *)
(* HOUT: after the carry and the stores at hb + dst: the Q atoms split       *)
(* (mask 2^58 - 1 and ushr 58), the output lanes as atoms O<tag>_<limb>      *)
(* (bounds), and the congruence of the job:                                  *)
(*   product: (fe(O) == s * fe(A) * fe(B) + sum c fe(T)) (mod p_521)         *)
(*   lin:     (fe(O) == sum c fe(T)) (mod p_521)                             *)
(* ------------------------------------------------------------------------- *)

let H58_SPLIT58_LEMMA = prove
 (`!x:int64. &(val x):int = &2 pow 58 * &(val(word_ushr x 58)) +
                           &(val(word_and x (word 288230376151711743))) /\
             val(word_and x (word 288230376151711743)) <= 288230376151711743 /\
             val(word_ushr x 58) = val x DIV 2 EXP 58`,
  GEN_TAC THEN
  SUBGOAL_THEN `val(word_and x (word 288230376151711743):int64) = val x MOD 2 EXP 58`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`x:int64`; `58`] VAL_WORD_AND_MASK_WORD) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR; GSYM INT_OF_NUM_CLAUSES] THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 58`] DIVISION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC);;

let h58_mask58 = `word 288230376151711743:int64`;;

(* split every Q atom q: qh = word_ushr q 58, ql = word_and q mask *)
let H58_QSPLIT_TAC : tactic = fun (asl,w as gl) ->
  let tacs = map (fun ((i, l), q) ->
      let th = SPEC q H58_SPLIT58_LEMMA in
      let [thsum; thl; thh] = CONJUNCTS th in
      let thub, ub = ubound asl q in
      let thhb = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
        (MP (ARITH_RULE(mk_imp(mk_conj(concl thh, concl thub),
               mk_binop `(<=):num->num->bool` (lhs(concl thh))
                 (mk_binop `(DIV)` (mk_numeral ub) `2 EXP 58`))))
            (CONJ thh thub)) in
      let nm = fst(dest_var q) in
      let qh = mk_var(nm ^ "h", `:int64`) and ql = mk_var(nm ^ "l", `:int64`) in
      h58_internal := qh :: ql :: !h58_internal;
      ASSUME_TAC thsum THEN ASSUME_TAC thl THEN ASSUME_TAC thhb THEN
      ABBREV_TERM_TAC qh (mk_comb(mk_comb(`word_ushr:int64->num->int64`, q), `58`)) THEN
      ABBREV_TERM_TAC ql (mk_comb(mk_comb(`word_and:int64->int64->int64`, q), h58_mask58)))
    !h58_qats in
  EVERY tacs gl;;

let H58_OUT_CONG = prove
 (`!x q k ab t b p w:int.
     x = q - p * w /\ q = k + t + b /\ (k == ab) (mod p) /\ (b == &0) (mod p)
     ==> (x == ab + t) (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let H58_LIN_OUT_CONG = prove
 (`!x q t b p w:int.
     x = q - p * w /\ q = t + b /\ (b == &0) (mod p) ==> (x == t) (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

(* the int value of the H-form lanes of a list of 9 limb-order atoms *)
let h58_fe atoms = fe_int atoms;;

(* the generic identity instantiated: |- total = s * (A * B) - &2 * &p_521 * W
   for the limb atoms of the two factors and the column halves CH of mid *)
let h58_kara_inst mid =
  let fida, fidb, sq, _ = assoc mid !h58_muls in
  let atag, sha, _ = assoc fida !h58_facs and btag, shb, _ = assoc fidb !h58_facs in
  let scale = 1 lsl (sha + shb - 6) in
  let avs = map ival_tm (h58_limbs atag) and bvs = map ival_tm (h58_limbs btag) in
  let hs = List.concat (map (fun k -> map (fun c ->
             let _, ch, _ = assoc (mid, k, c) !h58_cols in ival_tm ch) (0--2)) (0--5)) in
  let th = SPECL (avs @ bvs @ [mk_intconst (num scale)] @ hs) H58_KARA_IDENTITY in
  th, avs, bvs, scale;;

let h58_ctx name f x = try f x with Failure m -> failwith (name ^ ": " ^ m);;

let H58_KCONG = prove
 (`!x y p w:int. x = y - (&2 * p) * w ==> (x == y) (mod p)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

let H58_BCONG = prove
 (`!k p:int. (k * p == &0) (mod p)`, CONV_TAC INTEGER_RULE);;

let H58_HOUT_TAC ints tag : tactic = fun (asl0,w0 as gl0) ->
  let mid = el 0 ints and dst = el 1 ints in
  let kind, words = !h58_qinfo in
  let outs = ref [] in
  (H58_QSPLIT_TAC THEN
   (fun (asl,w as gl) ->
      let vecs = map (fun i -> h58_lanes (rhs(concl(h58_mem256_th asl
                    (h58_addr !h58_hb (dst + 32 * i)))))) (0--2) in
      let lanes = Array.make 9 `T` in
      do_list (fun i -> do_list (fun l -> lanes.(i + 3 * l) <- el l (el i vecs)) (0--2)) (0--2);
      let junks = map (fun i -> el 3 (el i vecs)) (0--2) in
      (MAP_EVERY (fun k ->
          fun g -> R58_ABBREV_LIN_TAC lanes.(k) ("O" ^ tag ^ "_" ^ string_of_int k)
            (fun v -> outs := !outs @ [v]) g) (0--8) THEN
       MAP_EVERY (fun t -> fun (asl,w as g) ->
                    (* the junk lane term, abbreviated if still a compound term *)
                    if is_var t then ALL_TAC g else
                    let jv = h58_junk_var () in
                    h58_internal := jv :: !h58_internal; ABBREV_TERM_TAC jv t g) junks) gl) THEN
   (fun (asl,w as gl) ->
      let ov = !outs in
      let qa i l = assoc (i, l) !h58_qats in
      let qatoms = map (fun k -> qa (k mod 3) (k / 3)) (0--8) in
      let fo = h58_fe ov and fq = h58_fe qatoms in
      let q22h = mk_var(fst(dest_var (qa 2 2)) ^ "h", `:int64`) in
      let wv = h58_imul `&2:int` (ival_tm q22h) in
      let ofacts = mapfilter (ifact asl) ov in
      let sfs = mapfilter (fun ((i, l), q) ->
          let qh = mk_var(fst(dest_var q) ^ "h", `:int64`) and iq = ival_tm q in
          snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = iq &&
                      vfree_in qh (rhs c)) asl))
        !h58_qats in
      let thO = h58_ctx "HOUT thO" TAC_PROOF(([], mk_eq(fo, h58_isub fq (h58_imul `&p_521:int` wv))),
                  REWRITE_TAC ofacts THEN REWRITE_TAC sfs THEN REWRITE_TAC[P521_INT] THEN
                  INT_ARITH_TAC) in
      let qfacts = mapfilter (fun q ->
          let qh = mk_var(fst(dest_var q) ^ "h", `:int64`) and iq = ival_tm q in
          snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = iq &&
                      not (vfree_in qh (rhs c))) asl)) qatoms in
      let termsl = mapfilter (fun s -> match String.split_on_char ':' s with
                                [c; t] -> (int_of_string c, t) | _ -> fail()) words in
      let tsum = match termsl with
          [] -> `&0:int`
        | _ -> end_itlist h58_iadd (map (fun (c, t) ->
                 if c > 0 then h58_icmul c (h58_fe (h58_limbs t))
                 else h58_imul (mk_iconst (num c)) (h58_fe (h58_limbs t))) termsl) in
      let nbias = !h58_qnbias in
      let bterm = h58_imul (mk_iconst (num (2 * nbias))) `&p_521:int` in
      let thB = SPECL [mk_iconst (num (2 * nbias)); `&p_521:int`] H58_BCONG in
      let th =
        if kind = "P" then
          let thI, avs, bvs, scale = h58_kara_inst mid in
          let lvf k c = ival_tm (assoc (mid, k, c) !h58_lats)
          and hvf k c = let _, ch, _ = assoc (mid, k, c) !h58_cols in ival_tm ch in
          let kinst = h58_lanesum (h58_qlanes lvf hvf) in
          let sths = map (fun k -> assoc k !h58_sfacts)
                       (List.concat (map (fun k -> map (fun c -> mid, k, c) (0--2)) (0--5))) in
          let thKt = h58_ctx "HOUT thKt" TAC_PROOF(([], mk_eq(kinst, lhs(concl thI))),
                       MP_TAC (end_itlist CONJ sths) THEN INT_ARITH_TAC) in
          let thK = MATCH_MP H58_KCONG (TRANS thKt thI) in
          let thQ = h58_ctx "HOUT thQ" TAC_PROOF(([], mk_eq(fq, h58_iadd kinst (h58_iadd tsum bterm))),
                      REWRITE_TAC qfacts THEN REWRITE_TAC[P521_INT] THEN INT_ARITH_TAC) in
          MATCH_MP H58_OUT_CONG (CONJ thO (CONJ thQ (CONJ thK thB)))
        else
          let thQ = h58_ctx "HOUT thQl" TAC_PROOF(([], mk_eq(fq, h58_iadd tsum bterm)),
                      REWRITE_TAC qfacts THEN REWRITE_TAC[P521_INT] THEN INT_ARITH_TAC) in
          MATCH_MP H58_LIN_OUT_CONG (CONJ thO (CONJ thQ thB)) in
      r58_fe := !r58_fe @ [tag, ov];
      (* the job's internal atoms go (pure facts and dead registers or column words) *)
      let pref = ["L" ^ string_of_int mid ^ "_"; "CL" ^ string_of_int mid ^ "_";
                  "CH" ^ string_of_int mid ^ "_"; "Q" ^ string_of_int !h58_qjob ^ "_"] in
      let isint v = match v with Var(n,_) ->
          exists (fun p -> String.length n > String.length p &&
                           String.sub n 0 (String.length p) = p) pref | _ -> false in
      let dropf = map (fun i -> "F" ^ string_of_int i ^ "_") (tl (tl ints)) in
      let isfac v = match v with Var(n,_) ->
          exists (fun p -> String.length n > String.length p &&
                           String.sub n 0 (String.length p) = p) dropf | _ -> false in
      let drop thm = exists (fun v -> isint v || isfac v) (frees (concl thm)) in
      let ofacts' = map concl ofacts in
      (ASSUME_TAC th THEN
       FILTER_ASSUM_TAC (fun thm -> not (drop thm) && not (mem (concl thm) ofacts'))) gl)) gl0;;

let () =
  let old = !h58_extra_hint in
  h58_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
    match kind with
      "HQ" -> H58_HQ_TAC ints tag
    | "HOUT" -> H58_HOUT_TAC ints tag
    | _ -> old h);;

(* ========================================================================= *)
(* Routines: goals, start and final tactics.                                 *)
(* ========================================================================= *)

(* the 256-bit constant vectors of the H-area: (offset, packed value) *)
let h58_cvecs consts =
  let rec go l = match l with
      (a0, w0)::(_, w1)::(_, w2)::(_, w3)::rest ->
        let n = itlist (fun w acc -> dest_numeral w +/ pow2 64 */ acc) [w0; w1; w2; w3] num_0 in
        (a0, n) :: go rest
    | [] -> []
    | _ -> failwith "h58_cvecs" in
  go consts;;

(* h58_hconst_ok hb s: the constant vectors of the H-area (bytes256 facts) *)
let h58_mk_hconst_def consts =
  let hb = `hb:int64` and s = `s:x86state` in
  let facts = map (fun (off, n) ->
      mk_eq(mk_comb(mk_comb(`read:(x86state,int256)component->x86state->int256`,
              mk_comb(mk_comb(`(:>):(x86state,int64->byte)component->(int64->byte,int256)component->(x86state,int256)component`,
                `memory`), mk_comb(`bytes256`, addr_plus hb off))), s),
            mk_comb(`word:num->int256`, mk_numeral n))) (h58_cvecs consts) in
  new_definition(mk_eq(list_mk_comb(mk_var("h58_hconst_ok", `:int64->x86state->bool`), [hb; s]),
                       list_mk_conj facts));;

(* frame-relative helpers (the same as V5J's in the p521_jscalarmul proof) *)
let h58_fslot k = if k = 0 then `frame:int64` else
  mk_comb(mk_comb(`word_add:int64->int64->int64`, `frame:int64`),
          mk_comb(`word:num->int64`, mk_small_numeral k));;
let h58_fbfm addr = mk_comb(mk_comb(`bignum_from_memory`, mk_pair(addr, `9`)), `s:x86state`);;
let h58_ensures pre post frm =
  list_mk_comb(`ensures:(x86state->x86state->bool)->(x86state->bool)->(x86state->bool)->(x86state->x86state->bool)->bool`,
               [`x86`; mk_abs(`s:x86state`, list_mk_conj pre); mk_abs(`s:x86state`, list_mk_conj post); frm]);;
let h58_wsub k = if k = 0 then `frame:int64` else
  mk_comb(mk_comb(`word_sub:int64->int64->int64`, `frame:int64`),
          mk_comb(`word:num->int64`, mk_small_numeral k));;
let h58_hl l = mk_list(l, `:num`);;

(* the hb of a frame *)
let h58_hb_of f0 frame =
  subst [frame, `frame:int64`; mk_small_numeral (f0 + 63), `k:num`]
    `word_and (word_add frame (word k)) (word 18446744073709551552):int64`;;

let h58_hslot off = addr_plus `hb:int64` off;;
let h58_hbfm addr = mk_comb(mk_comb(`bignum_from_memory`, mk_pair(addr, `12`)), `s:x86state`);;

(* The goal of a hybrid routine of the blob (entered by a call at depth
   [depth] below the frame, two registers saved: 16 bytes of stack).
   inputs: (name, `H | `V, offset, class); outputs: (kind, offset, class);
   regions: (kind, offset, length) written; the chain is applied to the
   inputs' values rem p and gives the outputs' values rem p. *)
(* Goals of the hybrid routines (entered by a call at depth below the frame, left by their
   ret): nstack stack slots below the return address written (by calls), R14 and R15 set at
   the end to V5J's values 58 and frame + h58_r15 (r1415) *)
let h58_rgoal ?(depth=24) ?(nstack=0) ?(r1415=true) ?(pre=[]) ?(post=[]) ?(xvars=[])
              ?(xhyps=[]) ?(consts=true)
              f0 hsize mcname rel len codelen chainname inputs outputs regions regs =
  let mc = mk_const(mcname, []) in
  let vars = map (fun (n, _, _, _) -> mk_var(n ^ "v", `:num`)) inputs in
  let pcrel k = if k = 0 then `word pc:int64` else
    mk_comb(`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k)) in
  let bl = subst [mc, `mc:byte list`] `bytes_loaded s (word pc) mc` in
  let slot kind off = if kind = "H" then h58_hslot off else h58_fslot off in
  let bfm kind off = if kind = "H" then h58_hbfm (slot kind off) else h58_fbfm (slot kind off) in
  let bnd kind = if kind = "H" then `r58h_bounded` else `r58_bounded` in
  let value kind t = if kind = "H" then mk_comb(`r58h_value`, t) else mk_comb(`r58_value`, t) in
  let pre0 = [bl; mk_eq(`read RIP s`, pcrel rel);
              mk_eq(`read RSP s`, h58_wsub depth);
              subst [h58_wsub depth, `a:int64`] `read (memory :> bytes64 a) s = returnaddress`;
              `read RBP s = frame`] @
             (if consts then [`h58_hconst_ok hb s`] else []) @
             map2 (fun (n, kind, off, _) v -> mk_eq(bfm kind off, v)) inputs vars @
             map2 (fun (_, kind, _, cls) v -> mk_comb(mk_comb(bnd kind, h58_hl cls), v)) inputs vars @
             pre in
  let outbnds = map (fun (kind, off, cls) -> mk_comb(mk_comb(bnd kind, h58_hl cls), bfm kind off)) outputs in
  let remp t = mk_binop `(rem):int->int->int` t `&p_521:int` in
  let rv kind t = mk_comb(`(&):num->int`, value kind t) in
  let chainpost =
    if chainname = "" then [] else
    let chainapp = list_mk_comb(mk_const(chainname, []),
                     map2 (fun (_, kind, _, _) v -> remp (rv kind v)) inputs vars) in
    let outtup = end_itlist (fun a b -> mk_pair(a, b))
        (map (fun (kind, off, _) -> remp (rv kind (bfm kind off))) outputs) in
    [mk_eq(chainapp, outtup)] in
  let r1415post = if not r1415 then [] else
    [`read R14 s = word 58`;
     mk_eq(`read R15 s`, mk_comb(mk_comb(`word_add:int64->int64->int64`, `frame:int64`),
                                 mk_comb(`word:num->int64`, mk_small_numeral !h58_r15)))] in
  let post = [`read RIP s = returnaddress`; mk_eq(`read RSP s`, h58_wsub (depth - 8))] @
             r1415post @ outbnds @ chainpost @ post in
  let memreg (kind, off, l) = subst [slot kind off, `a:int64`; mk_small_numeral l, `n:num`]
                          `memory :> bytes(a,n)` in
  let mems = map memreg regions @
             map (fun i -> subst [h58_wsub (depth + 8 * i), `a:int64`]
                             `memory :> bytes(a,8)`) (1--nstack) in
  let frm = list_mk_binop `(,,):(x86state->x86state->bool)->(x86state->x86state->bool)->(x86state->x86state->bool)`
     [mk_comb(`MAYCHANGE:((x86state,int64)component)list->x86state->x86state->bool`,
              mk_list(`RIP` :: `RSP` :: regs @ (if r1415 then [`R14`; `R15`] else []),
                      `:(x86state,int64)component`));
      `MAYCHANGE [CF; PF; AF; ZF; SF; OF]`; `MAYCHANGE [events]`;
      `MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8;
                  ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15]`;
      mk_icomb(`MAYCHANGE:((x86state,num)component)list->x86state->x86state->bool`,
               mk_list(mems, type_of (hd mems)))] in
  let code = mk_pair(`word pc:int64`, mk_small_numeral codelen) in
  let nonov a b = mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`, a), b) in
  let hbdef = mk_eq(h58_hb_of f0 `frame:int64`, `hb:int64`) in
  (* the H-area apart from the frame and the 32 bytes below it (the stack of
     the routines' calls) *)
  let sep = nonov (mk_pair(h58_wsub 32, mk_small_numeral (f0 + 32)))
                  (mk_pair(`hb:int64`, mk_small_numeral hsize)) in
  let hyp = list_mk_conj ([hbdef; sep] @
              map (fun (rk, roff, rl) -> nonov code (mk_pair(slot rk roff, mk_small_numeral rl))) regions @
              [nonov code (mk_pair(h58_wsub (depth + 8 * nstack),
                                   mk_small_numeral (8 * (nstack + 1))))] @ xhyps) in
  let gl = list_mk_forall(vars @ xvars @ [`frame:int64`; `hb:int64`; `pc:num`; `returnaddress:int64`],
    mk_imp(hyp, h58_ensures pre0 post frm)) in
  if type_vars_in_term gl <> [] then failwith "h58_rgoal: type variables" else
  if frees gl <> [] then failwith ("h58_rgoal: free variables " ^ string_of_term (hd (frees gl))) else gl;;

(* HMERGE: merge the 4 words at each hb + off (the current state) *)
let H58_HMERGE_TAC offs : tactic = fun (asl,w as gl) ->
  let s = rand(lhand(concl(snd(find (fun (_,th) ->
             can (term_match [] h58_rip_pat) (concl th)) asl)))) in
  let addrs = List.concat (map (fun off -> map (fun j -> h58_addr !h58_hb (off + 8 * j)) (0--3))
                                offs) in
  (MAP_EVERY (fun off -> H58_MERGE_TAC (h58_addr !h58_hb off) s) offs THEN
   FILTER_ASSUM_TAC (fun th -> let c = concl th in not (is_eq c &&
      (match lhs c with
         Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
              Comb(Const("bytes64",_),a))),_) ->
           exists (fun a' -> aconv a a') addrs
       | _ -> false)))) gl;;

let () =
  let old = !h58_extra_hint in
  h58_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
    match kind with
      "HMERGE" -> H58_HMERGE_TAC ints
    | _ -> old h);;

(* ------------------------------------------------------------------------- *)
(* Routine start: inputs digitized (H-form: 12 words, the limb atoms and     *)
(* bounds; merged into bytes256 facts unless keep64; V5J form: 9 words),     *)
(* registered as tag "<name>_0"; the constants' facts; after the prologue    *)
(* (push, push, lea, and) RDI = hb.                                          *)
(* ------------------------------------------------------------------------- *)

let h58_val_tm = `val:int64->num`;;

let H58_INPUTS_TAC ?(keep64=false) inputs : tactic =
  MAP_EVERY (fun (v, kind, addr, nm) ->
     let n = if kind = "H" then 12 else 9 in
     BIGNUM_LDIGITIZE_TAC (nm ^ "_")
       (subst [addr, `p:int64`; mk_small_numeral n, `n:num`] `bignum_from_memory (p,n) s0`) THEN
     FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) && rand(concl th) = v)))
   inputs THEN
  RULE_ASSUM_TAC(REWRITE_RULE[r58_bounded; r58h_bounded]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BIGDIGIT_WORDLIST_CONV)) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
           can (find_term (fun t -> t = h58_val_tm)) (concl th) &&
           not (has_read (concl th))))) THEN
  (fun g ->
     r58_reset_fe (map (fun (_, kind, _, nm) ->
        nm ^ "_0", map (fun k -> mk_var(nm ^ "_" ^ string_of_int
                          (if kind = "H" then h58_wix k else k), `:int64`)) (0--8)) inputs);
     ALL_TAC g) THEN
  (if keep64 then ALL_TAC else
   MAP_EVERY (fun (_, kind, addr, _) ->
      if kind <> "H" then ALL_TAC else
      fun (asl,w as gl) ->
        (MAP_EVERY (fun k -> H58_MERGE_TAC (addr_plus addr (32 * k)) `s0:x86state`) (0--2) THEN
         FILTER_ASSUM_TAC (fun th -> let c = concl th in not (is_eq c &&
           (match lhs c with
              Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                   Comb(Const("bytes64",_),a))),_) ->
                exists (fun j -> aconv a (addr_plus addr (8 * j))) (0--11)
            | _ -> false)))) gl) inputs);;

(* the routine: generalize, the hypotheses, ensures init, inputs; the
   prologue (h58_prologue instructions: rdi = hb) stepped and RDI rewritten
   to hb *)
let h58_prologue = 2;;
let H58_ROUTINE_START_TAC ?(keep64=false) hconst_def execth vars inputs : tactic =
  MAP_EVERY X_GEN_TAC (vars @ [`frame:int64`; `hb:int64`; `pc:num`; `returnaddress:int64`]) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  REWRITE_TAC[hconst_def] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  (fun g -> h58_reset(); h58_hb := `hb:int64`; ALL_TAC g) THEN
  H58_INPUTS_TAC ~keep64 inputs THEN
  (* the hb equation (word_and ... = hb) out of the way while stepping the
     prologue, then RDI rewritten to hb *)
  FIRST_X_ASSUM(fun hbth ->
    if is_eq(concl hbth) && rhs(concl hbth) = `hb:int64` then
      X86_STEPS_TAC execth (1--h58_prologue) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[hbth]) THEN R58_NESTED_ADDR_TAC
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Routine end: the output H slots split into words; RIP, RSP, the output    *)
(* bounds and the chain (R58_CHAIN_FINAL_TAC of p521_radix58.ml).            *)
(* ------------------------------------------------------------------------- *)

let H58_SPLIT_SLOTS_TAC offs : tactic = fun (asl,w as gl) ->
  let ths = List.concat (map (fun off -> map (fun i ->
      h58_mem256_th asl (h58_addr !h58_hb (off + 32 * i))) (0--2)) offs) in
  let parts = List.concat (map h58_split256 ths) in
  (FILTER_ASSUM_TAC (fun th -> not (exists (fun th' -> concl th' = concl th) ths)) THEN
   MAP_EVERY ASSUME_TAC parts) gl;;

let H58_ROUTINE_FINAL_TAC houts def insts intags outtags outvars : tactic =
  H58_SPLIT_SLOTS_TAC houts THEN
  R58_NESTED_ADDR_TAC THEN R58X_COMPACT_MAYCHANGE_TAC THEN
  R58_NESTED_ADDR_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   (replicate (REWRITE_TAC[r58_bounded; r58h_bounded] THEN
               CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
               REPEAT CONJ_TAC THEN R58X_UBOUND_TAC) (length outtags) @
    [REWRITE_TAC[r58_value; r58h_value] THEN CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
     REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
     R58_VALUE_ABBREV_TAC THEN
     R58_CHAIN_FINAL_TAC def insts intags outtags outvars]);;

(* HCONST: the constant words just written merged into the 256-bit vectors
   of h58_hconst_ok (packed numerals), their word facts dropped *)
let h58_consts_ref = ref ([] : (int * term) list);;

let H58_HCONST_TAC : tactic = fun (asl,w as gl) ->
  let s = rand(lhand(concl(snd(find (fun (_,th) ->
             can (term_match [] h58_rip_pat) (concl th)) asl)))) in
  let vecs = h58_cvecs !h58_consts_ref in
  let offs = map fst vecs in
  (MAP_EVERY (fun off -> H58_MERGE_TAC (h58_addr !h58_hb off) s) offs THEN
   RULE_ASSUM_TAC(fun th -> let c = concl th in
     if is_eq c && (match lhs c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes256",_),a))),_) ->
            exists (fun off -> aconv a (h58_addr !h58_hb off)) offs
        | _ -> false)
     then CONV_RULE(RAND_CONV(DEPTH_CONV WORD_JOIN_CONV)) th else th) THEN
   FILTER_ASSUM_TAC (fun th -> let c = concl th in not (is_eq c &&
      (match lhs c with
         Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
              Comb(Const("bytes64",_),a))),_) ->
           exists (fun off -> exists (fun j -> aconv a (h58_addr !h58_hb (off + 8 * j))) (0--3)) offs
       | _ -> false)))) gl;;

let () =
  let old = !h58_extra_hint in
  h58_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
    match kind with
      "HCONST" -> H58_HCONST_TAC
    | _ -> old h);;

(* the outputs of plain copies: out tags registered with the source atoms, and
   the reflexive congruences that R58_INST_TAC takes for them *)
let H58_COPY_OUTS_TAC pairs : tactic = fun (asl,w as gl) ->
  let ths = map (fun (outtag, srctag) ->
      let ls = h58_limbs srctag in
      r58_fe := !r58_fe @ [outtag, ls];
      let fe = h58_fe ls in
      SPECL [fe; `&p_521:int`] (INTEGER_RULE `!x p:int. (x == x) (mod p)`)) pairs in
  MAP_EVERY ASSUME_TAC ths gl;;

(* ------------------------------------------------------------------------- *)
(* HHALF: after the stores of a halving at hb + dst from the element srctag: *)
(* limb k -> (z_k >> 1) + (z_(k+1) AND 1) 2^57, limb 8 gets (z_0 AND 1) 2^56; *)
(* 2 fe(O) = fe(z) + p (z_0 AND 1), so (&2 * fe(O) == fe(z)) (mod p).        *)
(* ------------------------------------------------------------------------- *)

let H58_HHALF_TAC ints tag : tactic = fun (asl0,w0 as gl0) ->
  let dst = el 1 ints in
  let outtag, srctag = match r58_tags tag with [a; b] -> a, b | _ -> failwith "HHALF tag" in
  let sv = h58_limbs srctag in
  let outs = ref [] in
  R58X_HLIN_START outtag;
  (R58X_SPLIT_TAC THEN
   (fun (asl,w as gl) ->
      let vecs = map (fun i -> h58_lanes (rhs(concl(h58_mem256_th asl
                    (h58_addr !h58_hb (dst + 32 * i)))))) (0--2) in
      let lanes = Array.make 9 `T` in
      do_list (fun i -> do_list (fun l -> lanes.(i + 3 * l) <- el l (el i vecs)) (0--2)) (0--2);
      let junks = map (fun i -> el 3 (el i vecs)) (0--2) in
      (MAP_EVERY (fun k ->
          fun g -> R58_ABBREV_LIN_TAC lanes.(k) ("O" ^ outtag ^ "_" ^ string_of_int k)
            (fun v -> outs := !outs @ [v]) g) (0--8) THEN
       MAP_EVERY (fun t -> fun (asl,w as g) ->
                    if is_var t then ALL_TAC g else
                    let jv = h58_junk_var () in
                    h58_internal := jv :: !h58_internal; ABBREV_TERM_TAC jv t g) junks) gl) THEN
   (fun (asl,w as gl) ->
      let ov = !outs in
      let _, _, _, r0 = find (fun (x, k, _, _) -> x = hd sv && k = 1) !r58_splits in
      let fo = h58_fe ov and fs = h58_fe sv in
      let facts = r58_lin_facts asl ov in
      let th1 = h58_ctx "HHALF" TAC_PROOF(([], mk_eq(imul `&2:int` fo,
                                     iadd fs (imul `&p_521:int` (ival_tm r0)))),
                  MP_TAC(end_itlist CONJ facts) THEN REWRITE_TAC[P521_INT] THEN
                  INT_ARITH_TAC) in
      let th = MATCH_MP R58_MULP_CONG th1 in
      r58_fe := !r58_fe @ [outtag, ov];
      let spl = List.concat (map (fun (_, _, q, r) -> [q; r]) !r58_splits) in
      let linf = mapfilter (fun v -> concl(ifact asl v)) ov in
      (ASSUME_TAC th THEN
       FILTER_ASSUM_TAC (fun th -> not (mem (concl th) linf) &&
                                   not (exists (fun v -> vfree_in v (concl th)) spl))) gl)) gl0;;

let () =
  let old = !h58_extra_hint in
  h58_extra_hint := (fun (kind, pos, regs, ints, tag as h) ->
    match kind with
      "HHALF" -> H58_HHALF_TAC ints tag
    | _ -> old h);;

(* the steps after the last hint up to the end of a routine *)
let H58_TAIL_STEPS_TAC execth hints nsteps : tactic =
  let st = (match hints with [] -> h58_prologue
                           | _ -> let (_, p, _, _, _) = last hints in max p h58_prologue) + 1 in
  if st > nsteps then ALL_TAC else MAP_EVERY (H58_STEP_TAC execth) (st--nsteps);;

(* ------------------------------------------------------------------------- *)
(* The equality of two let-chains (each binding reduced mod p_521) step by   *)
(* step: the same bindings identified, the extra bindings of either side     *)
(* (by name) kept as hypotheses, different bindings by INTEGER_RULE from     *)
(* the congruences of the extra bindings.                                    *)
(* ------------------------------------------------------------------------- *)

let H58_LET_SAME = prove
 (`!f g (e:A). (!z. f z = (g z:B)) ==> LET f e = LET g e`,
  REWRITE_TAC[LET_DEF] THEN MESON_TAC[]);;

let H58_LET_DIFF = prove
 (`!f g (e1:A) e2. e1 = e2 /\ (!z. f z = (g z:B)) ==> LET f e1 = LET g e2`,
  REWRITE_TAC[LET_DEF] THEN MESON_TAC[]);;

let H58_LET_XL = prove
 (`!f (e:A) (t:B). (!z. z = e ==> f z = t) ==> LET f e = t`,
  REWRITE_TAC[LET_DEF] THEN MESON_TAC[]);;

let H58_LET_XR = prove
 (`!g (e:A) (t:B). (!z. z = e ==> t = g z) ==> t = LET g e`,
  REWRITE_TAC[LET_DEF] THEN MESON_TAC[]);;

let H58_REM_CONG = prove
 (`!v e p:int. v = e rem p ==> (v == e) (mod p)`,
  SIMP_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let h58_dest_let t =
  match t with
    Comb(Comb(Const("LET",_),f),e) -> f, e
  | _ -> failwith "h58_dest_let";;

let H58_CHAIN_EQ_TAC extral extrar : tactic =
  let bvar f = fst(dest_var(bndvar f)) in
  let rec step (asl,w as gl) =
    let l, r = dest_eq w in
    let isl = can h58_dest_let l and isr = can h58_dest_let r in
    if not isl && not isr then REFL_TAC gl else
    if isl && mem (bvar (fst(h58_dest_let l))) extral then
      let f, e = h58_dest_let l in
      (MATCH_MP_TAC H58_LET_XL THEN
       X_GEN_TAC (mk_var(bvar f, type_of e)) THEN DISCH_TAC THEN
       CONV_TAC(LAND_CONV BETA_CONV) THEN step) gl
    else if isr && mem (bvar (fst(h58_dest_let r))) extrar then
      let g, e = h58_dest_let r in
      (MATCH_MP_TAC H58_LET_XR THEN
       X_GEN_TAC (mk_var(bvar g, type_of e)) THEN DISCH_TAC THEN
       CONV_TAC(RAND_CONV BETA_CONV) THEN step) gl
    else
      let f, e1 = h58_dest_let l and _, e2 = h58_dest_let r in
      let z = mk_var(bvar f, type_of e1) in
      if aconv e1 e2 then
        (MATCH_MP_TAC H58_LET_SAME THEN X_GEN_TAC z THEN
         CONV_TAC(BINOP_CONV BETA_CONV) THEN step) gl
      else
        let congs = mapfilter (fun (_,th) -> MATCH_MP H58_REM_CONG th) asl in
        (MATCH_MP_TAC H58_LET_DIFF THEN CONJ_TAC THENL
          [REWRITE_TAC[INT_REM_EQ] THEN MAP_EVERY MP_TAC congs THEN CONV_TAC INTEGER_RULE;
           X_GEN_TAC z THEN CONV_TAC(BINOP_CONV BETA_CONV) THEN step]) gl in
  step;;

(* ------------------------------------------------------------------------- *)
(* Calls of routines (of the blob, or leaves) on bytes facts                 *)
(* read (memory :> bytes (p,8 * k)) s = v (k = 9 for the integer form, 12    *)
(* for the H-form): ins (p, k) the inputs (their values from the facts),     *)
(* mk_ilist the instantiation (from the values, the state after the call     *)
(* instruction and the pc of the callee), outs (p, k, name) the outputs      *)
(* named as variables after the call. The constants of the kernels           *)
(* (h58_hconst_ok, !h58_hconst_th its definition) are given to the callee    *)
(* from their expanded facts (when present), and expanded again after the    *)
(* call when the callee gives them (hstart).                                 *)
(* ------------------------------------------------------------------------- *)

let h58_hconst_th = ref TRUTH;;

let h58_bytesn k p s = subst [p, `p:int64`; s, `s:x86state`; mk_small_numeral k, `k:num`]
  `read (memory :> bytes (p,8 * k)) s`;;

let h58_bytes_val asl k p s =
  let t = h58_bytesn k p s in
  try rhs(concl(snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c = t) asl)))
  with Failure _ ->
    (List.iter (fun (_,th) -> let c = concl th in
        if is_eq c && can (find_term (fun u -> u = s)) (lhs c) &&
           can (find_term (fun u -> match u with Const("bytes",_) -> true | _ -> false)) (lhs c)
        then Printf.printf "  BYTESFACT: %s\n%!" (string_of_term (lhs c))) asl;
     failwith ("h58_bytes_val: " ^ string_of_term t));;

let h58_bounded_tms = [`r58_bounded`; `r58h_bounded`];;

let H58_HCONST_FOLD_TAC : tactic = fun (asl,w as gl) ->
  try
    let n = r58_state_num (asl,w) in
    let s = r58_svar n in
    let def = !h58_hconst_th in
    let c = fst(strip_comb(lhs(snd(strip_forall(concl def))))) in
    (* hb as the callee's instantiated precondition has it (normalized) *)
    let hbt = rhs(concl(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV !h58_hb)) in
    let tm = list_mk_comb(c, [hbt; s]) in
    let th = TAC_PROOF((asl, tm),
               REWRITE_TAC[def] THEN
               CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
               ASM_REWRITE_TAC[]) in
    ASSUME_TAC th gl
  with Failure _ -> ALL_TAC gl;;

let H58_HCONST_EXPAND_TAC : tactic = fun (asl,w as gl) ->
  let def = !h58_hconst_th in
  if not (is_eq(snd(strip_forall(concl def)))) then ALL_TAC gl else
  let c = fst(strip_comb(lhs(snd(strip_forall(concl def))))) in
  (REPEAT(FIRST_X_ASSUM(fun th ->
     if (try fst(strip_comb(concl th)) = c with Failure _ -> false) then
       STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                          (REWRITE_RULE[def] th))
     else NO_TAC))) gl;;

let H58_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  try R58X_COMPACT_MAYCHANGE_TAC gl with Failure msg ->
    (Printf.printf "H58_COMPACT_MAYCHANGE_TAC failed (%s); goal %s\n%!" msg
       (string_of_term (rator w));
     List.iter (fun (_,th) -> let c = concl th in
        if not (has_read c) then Printf.printf "  CASM: %s\n%!" (string_of_term c)) asl;
     failwith ("H58_COMPACT_MAYCHANGE_TAC: " ^ msg));;

let H58_RCALL_TAC (off, submc, subth) ins mk_ilist outs : tactic =
  fun (asl,w as gl) ->
  let n = r58_state_num (asl,w) in
  let s1 = r58_svar (n + 1) and s2 = r58_svar (n + 2) in
  let mcdef, execth = !r58_blob in
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  (R58_HIDE_BOUNDS_TAC (X86_STEPS_TAC execth [n + 1]) THEN R58_NESTED_ADDR_TAC THEN
   (fun (asl1,w1 as g1) ->
      let vals = map (fun (p, k) -> h58_bytes_val asl1 k p s1) ins in
      let ilist = mk_ilist vals s1 pcoff in
      (H58_HCONST_FOLD_TAC THEN
       R58_HIDE_BOUNDS_TAC
        (X86_SUBROUTINE_SIM_TAC (mcdef, execth, off, submc, subth) ilist (n + 2)) THEN
       FILTER_ASSUM_TAC (fun th -> not (vfree_in s1 (concl th))) THEN
       R58_NESTED_ADDR_TAC THEN
       RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
       REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
         is_conj(concl th) && not (has_read (concl th)) &&
         can (find_term (fun t -> mem t h58_bounded_tms)) (concl th)))) THEN
       H58_HCONST_EXPAND_TAC THEN
       MAP_EVERY (fun (p, k, nm) ->
         ABBREV_TAC (mk_eq(mk_var(nm, `:num`), h58_bytesn k p s2))) outs THEN
       H58_COMPACT_MAYCHANGE_TAC) g1)) gl;;
