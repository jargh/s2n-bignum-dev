(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared definitions and local routines of the ARM P-521 functions          *)
(* p521_jscalarmul_alt, p521_jscalarmulbase_alt and                          *)
(* p521_jscalarmuldouble_VARIABLE_TIME_alt, whose field arithmetic is done   *)
(* in radix 2^58 with the integer products on the general-purpose registers  *)
(* and the sums and carries on NEON.                                         *)
(*                                                                           *)
(* A field element is held as an R-form (80 bytes, nine limbs scaled by 8;   *)
(* p521_hyb_val, p521_hyb_carried). The local routines proved here, each     *)
(* about its own literal machine code at any pc, are the linear combinations *)
(* (the "lins": kp_lin_uv, kp_linA, kp_linB, kp_vlin_sub / add / neg / uv0 / *)
(* 24, cb_lin_bf and cb_lin1) and the constant-time table lookup kp_lookup,  *)
(* with their correctness (P521_HYB_*_CORRECT) and safety (P521_HYB_*_SAFE)  *)
(* theorems, and the tools for the safety proofs of the leaves (the field    *)
(* multiplications) shared by arm/proofs/utils/p521_hybrid_kp.ml and         *)
(* arm/proofs/utils/p521_hybrid_comb.ml.                                     *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* R-forms.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* An R-form is 80 bytes = 10 64-bit words w_0 .. w_9, as the number m with  *)
(* bigdigit m i = w_i (i.e. read (memory :> bytes(p,80)) s = m):             *)
(*   w_{2j} = 8 * z_j and w_{2j+1} = 8 * z_{j+5} for j < 4, w_8 = 8 * z_4,   *)
(* and w_9 is junk (not part of the value). As NEON vectors: vector j        *)
(* (bytes 16j .. 16j+15) = (8 z_j, 8 z_{j+5}) for j < 4, vector 4 =          *)
(* (8 z_4, junk). The value is sum_k z_k * 2^(58 k) (limb k has weight      *)
(* 2^(58 k); 2^522 = 2 mod p_521). p521_hyb_rword k = word index of limb k. *)

let p521_hyb_rword = new_definition
 `p521_hyb_rword k = if k < 4 then 2 * k else if k = 4 then 8 else 2 * k - 9`;;

let p521_hyb_limb = new_definition
 `p521_hyb_limb (m:num) k = bigdigit m (p521_hyb_rword k) DIV 8`;;

let p521_hyb_val = new_definition
 `p521_hyb_val (m:num) =
    p521_hyb_limb m 0 + 2 EXP 58 * p521_hyb_limb m 1 +
    2 EXP 116 * p521_hyb_limb m 2 + 2 EXP 174 * p521_hyb_limb m 3 +
    2 EXP 232 * p521_hyb_limb m 4 + 2 EXP 290 * p521_hyb_limb m 5 +
    2 EXP 348 * p521_hyb_limb m 6 + 2 EXP 406 * p521_hyb_limb m 7 +
    2 EXP 464 * p521_hyb_limb m 8`;;

(* "Carried": the bounds that every carry (the leaves' NEON finish and the   *)
(* lins' carry8) produces for ANY 64-bit column values, since a carry into   *)
(* a limb is a column shifted right by 58 (< 64), or by 57 (< 128) for the   *)
(* wrap from the top limb into limb 0; and every word a multiple of 8.       *)
(* Every R-form input of a leaf or lin in the three functions is carried.    *)

let p521_hyb_carried = new_definition
 `p521_hyb_carried (m:num) <=>
    (!k. k <= 8 ==> bigdigit m (p521_hyb_rword k) MOD 8 = 0) /\
    p521_hyb_limb m 0 < 2 EXP 58 + 128 /\
    (!k. 1 <= k /\ k <= 7 ==> p521_hyb_limb m k < 2 EXP 58 + 64) /\
    p521_hyb_limb m 8 < 2 EXP 57 + 64`;;

(* ------------------------------------------------------------------------- *)
(* The lins and kp_lookup.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Machine code from a literal list of 32-bit instruction words.            *)

let p521_lins_define_mc name (ops:int list) =
  let n = List.length ops in
  let bs = Bytes.create (4 * n) in
  List.iteri
   (fun i op ->
      Bytes.set bs (4 * i) (Char.chr (op land 255));
      Bytes.set bs (4 * i + 1) (Char.chr ((op lsr 8) land 255));
      Bytes.set bs (4 * i + 2) (Char.chr ((op lsr 16) land 255));
      Bytes.set bs (4 * i + 3) (Char.chr ((op lsr 24) land 255)))
   ops;
  define_word_list name (term_of_bytes bs);;

(* Inputs: the fact read (memory :> bytes(p,80)) s0 = a becomes             *)
(* bignum_of_wordlist [pfx0; ...; pfx9] = a, with the bytes64 facts of the   *)
(* words and the bytes128 facts of the five vectors (as word_join).          *)

let P521_LIN_INPUT_AT_TAC pfx ptm st : tactic =
  let pv = `p:int64` and sv = `s0:armstate` in
  let t80 = vsubst [ptm,pv; st,sv] `read (memory :> bytes (p,80)) s0`
  and t810 = vsubst [ptm,pv; st,sv] `read (memory :> bytes (p,8 * 10)) s0` in
  let eq = REWRITE_CONV[ARITH_RULE `8 * 10 = 80`] t810 in
  let addr j =
    if j = 0 then ptm else
    let t = mk_comb(mk_comb(`word_add:int64->int64->int64`,ptm),
                    mk_comb(`word:num->int64`,mk_small_numeral(16 * j))) in
    rhs(concl(TRY_CONV NORMALIZE_RELATIVE_ADDRESS_CONV t)) in
  let b128 j =
    mk_comb(mk_comb(`read:(armstate,int128)component->armstate->int128`,
                    mk_comb(mk_comb(`(:>):(armstate,(int64->byte))component->
                                       ((int64->byte),int128)component->
                                       (armstate,int128)component`,
                                    `memory`),
                            mk_comb(`bytes128`,addr j))),
            st) in
  FIRST_X_ASSUM(fun th ->
    if lhs(concl th) = t80 then ASSUME_TAC(TRANS eq th) else NO_TAC) THEN
  BIGNUM_LDIGITIZE_TAC pfx t810 THEN
  (fun (asl,w) ->
     let ths = filter (fun th -> let c = concl th in
                        is_eq c && can (find_term ((=) `bytes64`)) (lhs c) &&
                        rand(lhs c) = st)
               (map snd asl) in
     let mk j = GEN_REWRITE_RULE (RAND_CONV o DEPTH_CONV) ths
                  (READ_MEMORY_MERGE_CONV 1 (b128 j)) in
     MAP_EVERY (ASSUME_TAC o mk) (0--4) (asl,w));;

let P521_LIN_INPUT_TAC pfx ptm = P521_LIN_INPUT_AT_TAC pfx ptm `s0:armstate`;;

(* Remove the facts read (memory :> bytes128 (p + 16 j)) st = .. (j < 5).   *)

let P521_LIN_DROP_TAC ptm st : tactic = fun (asl,w) ->
  let addr j =
    if j = 0 then ptm else
    let t = mk_comb(mk_comb(`word_add:int64->int64->int64`,ptm),
                    mk_comb(`word:num->int64`,mk_small_numeral(16 * j))) in
    rhs(concl(TRY_CONV NORMALIZE_RELATIVE_ADDRESS_CONV t)) in
  let lhss = map (fun j -> subst [addr j,`a:int64`; st,`s:armstate`]
                             `read (memory :> bytes128 a) s`) (0--4) in
  let keep (_,th) = let c = concl th in not(is_eq c && mem (lhs c) lhss) in
  ALL_TAC (filter keep asl,w);;

(* ------------------------------------------------------------------------- *)
(* Canonical forms of 128-bit values: word_join of two 64-bit lane terms     *)
(* with no reducible subwords.                                               *)
(* ------------------------------------------------------------------------- *)

let P521_LIN_SPLIT128 = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64)
                            (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let P521_LIN_ZX128 = prove
 (`!x:int128. (word_zx x:int64) = word_subword x (0,64)`,
  CONV_TAC WORD_BLAST);;

let P521_LIN_XOR_ONES = prove
 (`(!x:int64. word_xor x (word 18446744073709551615) = word_not x) /\
   (!x:int64. word_xor (word 18446744073709551615) x = word_not x)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let P521_LIN_XOR_CONV =
  GEN_REWRITE_CONV TOP_DEPTH_CONV [WORD_XOR_0; P521_LIN_XOR_ONES];;

let P521_LIN_LANE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV P521_LIN_ZX128 ORELSEC
    REWR_CONV WORD_SUBWORD_AND ORELSEC REWR_CONV WORD_SUBWORD_OR ORELSEC
    REWR_CONV WORD_SUBWORD_XOR ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC P521_LIN_XOR_CONV;;

let P521_LIN_CANON_CONV t =
  match t with
    Comb(Comb(Const("word_join",_),_),l) when type_of l = `:int64` ->
      BINOP_CONV P521_LIN_LANE_CONV t
  | Comb(Const("word",_),n) when is_numeral n -> REFL t
  | _ -> (REWR_CONV P521_LIN_SPLIT128 THENC
          BINOP_CONV P521_LIN_LANE_CONV) t;;

(* Canonicalize the 128-bit facts read c s = t of the current state s.      *)

let P521_LIN_CANON_TAC : tactic = fun (asl,w) ->
  let s = rand w in
  let target th =
    let c = concl th in
    is_eq c && type_of(rhs c) = `:int128` &&
    (match lhs c with
       Comb(Comb(Const("read",_),_),s') -> s' = s
     | _ -> false) in
  let asl' = map (fun (l,th as a) ->
      if target th then l,CONV_RULE(RAND_CONV P521_LIN_CANON_CONV) th
      else a) asl in
  ALL_TAC (asl',w);;

(* Machine code of the lins and kp_lookup (each routine from its entry to *)
(* its ret).                                                              *)

let p521_hyb_kp_lin_uv_mc = p521_lins_define_mc "p521_hyb_kp_lin_uv_mc" [
  0xad401805;      (* ldp q5, q6, [x0] *)
  0xad412007;      (* ldp q7, q8, [x0, #32] *)
  0x3dc01009;      (* ldr q9, [x0, #64] *)
  0xad402c2a;      (* ldp q10, q11, [x1] *)
  0xad41342c;      (* ldp q12, q13, [x1, #32] *)
  0x3dc0102e;      (* ldr q14, [x1, #64] *)
  0xad40406f;      (* ldp q15, q16, [x3] *)
  0xad414871;      (* ldp q17, q18, [x3, #32] *)
  0x3dc01073;      (* ldr q19, [x3, #64] *)
  0x4f4457f4;      (* shl v20.2d, v31.2d, #4 *)
  0x4f4457d5;      (* shl v21.2d, v30.2d, #4 *)
  0x4eef84af;      (* add v15.2d, v5.2d, v15.2d *)
  0x6eea85ef;      (* sub v15.2d, v15.2d, v10.2d *)
  0x4ef485ef;      (* add v15.2d, v15.2d, v20.2d *)
  0x4ef084d0;      (* add v16.2d, v6.2d, v16.2d *)
  0x6eeb8610;      (* sub v16.2d, v16.2d, v11.2d *)
  0x4ef48610;      (* add v16.2d, v16.2d, v20.2d *)
  0x4ef184f1;      (* add v17.2d, v7.2d, v17.2d *)
  0x6eec8631;      (* sub v17.2d, v17.2d, v12.2d *)
  0x4ef48631;      (* add v17.2d, v17.2d, v20.2d *)
  0x4ef28512;      (* add v18.2d, v8.2d, v18.2d *)
  0x6eed8652;      (* sub v18.2d, v18.2d, v13.2d *)
  0x4ef58652;      (* add v18.2d, v18.2d, v21.2d *)
  0x4ef38533;      (* add v19.2d, v9.2d, v19.2d *)
  0x6eee8673;      (* sub v19.2d, v19.2d, v14.2d *)
  0x4ef48673;      (* add v19.2d, v19.2d, v20.2d *)
  0x4eea84a5;      (* add v5.2d, v5.2d, v10.2d *)
  0x4eeb84c6;      (* add v6.2d, v6.2d, v11.2d *)
  0x4eec84e7;      (* add v7.2d, v7.2d, v12.2d *)
  0x4eed8508;      (* add v8.2d, v8.2d, v13.2d *)
  0x4eee8529;      (* add v9.2d, v9.2d, v14.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1dec;      (* and v12.16b, v15.16b, v10.16b *)
  0x4e2a1e0d;      (* and v13.16b, v16.16b, v10.16b *)
  0x4e2a1e2e;      (* and v14.16b, v17.16b, v10.16b *)
  0x4e2b1e54;      (* and v20.16b, v18.16b, v11.16b *)
  0x4e2a1e75;      (* and v21.16b, v19.16b, v10.16b *)
  0x6eec85ef;      (* sub v15.2d, v15.2d, v12.2d *)
  0x6eed8610;      (* sub v16.2d, v16.2d, v13.2d *)
  0x6eee8631;      (* sub v17.2d, v17.2d, v14.2d *)
  0x6ef48652;      (* sub v18.2d, v18.2d, v20.2d *)
  0x6ef58673;      (* sub v19.2d, v19.2d, v21.2d *)
  0x6f4615ed;      (* usra v13.2d, v15.2d, #58 *)
  0x6f46160e;      (* usra v14.2d, v16.2d, #58 *)
  0x6f461634;      (* usra v20.2d, v17.2d, #58 *)
  0x6efc464f;      (* ushl v15.2d, v18.2d, v28.2d *)
  0x6f460670;      (* ushr v16.2d, v19.2d, #58 *)
  0x4eef86b1;      (* add v17.2d, v21.2d, v15.2d *)
  0x6e1041ef;      (* ext v15.16b, v15.16b, v16.16b, #8 *)
  0x4eef858c;      (* add v12.2d, v12.2d, v15.2d *)
  0xad0034ac;      (* stp q12, q13, [x5] *)
  0xad0150ae;      (* stp q14, q20, [x5, #32] *)
  0x3d8010b1;      (* str q17, [x5, #64] *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_linA_mc = p521_lins_define_mc "p521_hyb_kp_linA_mc" [
  0x913083e9;      (* add x9, sp, #0xc20 *)
  0x9131c3ea;      (* add x10, sp, #0xc70 *)
  0x913303eb;      (* add x11, sp, #0xcc0 *)
  0x4f4357e5;      (* shl v5.2d, v31.2d, #3 *)
  0x4f4557e6;      (* shl v6.2d, v31.2d, #5 *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x4f4357c6;      (* shl v6.2d, v30.2d, #3 *)
  0x4f4557c7;      (* shl v7.2d, v30.2d, #5 *)
  0x4ee784c6;      (* add v6.2d, v6.2d, v7.2d *)
  0x3dc00127;      (* ldr q7, [x9] *)
  0x3dc00148;      (* ldr q8, [x10] *)
  0x3dc00169;      (* ldr q9, [x11] *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x4f415528;      (* shl v8.2d, v9.2d, #1 *)
  0x4ee98508;      (* add v8.2d, v8.2d, v9.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;      (* ldr q8, [x9, #16] *)
  0x3dc00549;      (* ldr q9, [x10, #16] *)
  0x3dc0056a;      (* ldr q10, [x11, #16] *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x4f415549;      (* shl v9.2d, v10.2d, #1 *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;      (* ldr q9, [x9, #32] *)
  0x3dc0094a;      (* ldr q10, [x10, #32] *)
  0x3dc0096b;      (* ldr q11, [x11, #32] *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x4f41556a;      (* shl v10.2d, v11.2d, #1 *)
  0x4eeb854a;      (* add v10.2d, v10.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;      (* ldr q10, [x9, #48] *)
  0x3dc00d4b;      (* ldr q11, [x10, #48] *)
  0x3dc00d6c;      (* ldr q12, [x11, #48] *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x4f41558a;      (* shl v10.2d, v12.2d, #1 *)
  0x4eec854a;      (* add v10.2d, v10.2d, v12.2d *)
  0x6eea84c6;      (* sub v6.2d, v6.2d, v10.2d *)
  0x3dc0112a;      (* ldr q10, [x9, #64] *)
  0x3dc0114b;      (* ldr q11, [x10, #64] *)
  0x3dc0116c;      (* ldr q12, [x11, #64] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;      (* sub v5.2d, v5.2d, v11.2d *)
  0x4f41558a;      (* shl v10.2d, v12.2d, #1 *)
  0x4eec854a;      (* add v10.2d, v10.2d, v12.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0x913583e9;      (* add x9, sp, #0xd60 *)
  0xad003525;      (* stp q5, q13, [x9] *)
  0xad012d2e;      (* stp q14, q11, [x9, #32] *)
  0x3d801127;      (* str q7, [x9, #64] *)
  0x9131c3e9;      (* add x9, sp, #0xc70 *)
  0x912e03ea;      (* add x10, sp, #0xb80 *)
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00127;      (* ldr q7, [x9] *)
  0x3dc00148;      (* ldr q8, [x10] *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;      (* ldr q8, [x9, #16] *)
  0x3dc00549;      (* ldr q9, [x10, #16] *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;      (* ldr q9, [x9, #32] *)
  0x3dc0094a;      (* ldr q10, [x10, #32] *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;      (* ldr q10, [x9, #48] *)
  0x3dc00d4b;      (* ldr q11, [x10, #48] *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x3dc0112a;      (* ldr q10, [x9, #64] *)
  0x3dc0114b;      (* ldr q11, [x10, #64] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;      (* sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0x913803e9;      (* add x9, sp, #0xe00 *)
  0xad003525;      (* stp q5, q13, [x9] *)
  0xad012d2e;      (* stp q14, q11, [x9, #32] *)
  0x3d801127;      (* str q7, [x9, #64] *)
  0x913583e9;      (* add x9, sp, #0xd60 *)
  0x913303ea;      (* add x10, sp, #0xcc0 *)
  0x3dc00125;      (* ldr q5, [x9] *)
  0x3dc00146;      (* ldr q6, [x10] *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x3dc00526;      (* ldr q6, [x9, #16] *)
  0x3dc00547;      (* ldr q7, [x10, #16] *)
  0x4ee784c6;      (* add v6.2d, v6.2d, v7.2d *)
  0x3dc00927;      (* ldr q7, [x9, #32] *)
  0x3dc00948;      (* ldr q8, [x10, #32] *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x3dc00d28;      (* ldr q8, [x9, #48] *)
  0x3dc00d49;      (* ldr q9, [x10, #48] *)
  0x4ee98508;      (* add v8.2d, v8.2d, v9.2d *)
  0x3dc01129;      (* ldr q9, [x9, #64] *)
  0x3dc0114a;      (* ldr q10, [x10, #64] *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0x911b43e9;      (* add x9, sp, #0x6d0 *)
  0xad003525;      (* stp q5, q13, [x9] *)
  0xad012d2e;      (* stp q14, q11, [x9, #32] *)
  0x3d801127;      (* str q7, [x9, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_linB_mc = p521_lins_define_mc "p521_hyb_kp_linB_mc" [
  0x913583e9;      (* add x9, sp, #0xd60 *)
  0x911dc3ea;      (* add x10, sp, #0x770 *)
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00127;      (* ldr q7, [x9] *)
  0x3dc00148;      (* ldr q8, [x10] *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x3dc00528;      (* ldr q8, [x9, #16] *)
  0x3dc00549;      (* ldr q9, [x10, #16] *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x3dc00929;      (* ldr q9, [x9, #32] *)
  0x3dc0094a;      (* ldr q10, [x10, #32] *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x3dc00d2a;      (* ldr q10, [x9, #48] *)
  0x3dc00d4b;      (* ldr q11, [x10, #48] *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x3dc0112a;      (* ldr q10, [x9, #64] *)
  0x3dc0114b;      (* ldr q11, [x10, #64] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;      (* sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0x912043e9;      (* add x9, sp, #0x810 *)
  0xad003525;      (* stp q5, q13, [x9] *)
  0xad012d2e;      (* stp q14, q11, [x9, #32] *)
  0x3d801127;      (* str q7, [x9, #64] *)
  0x913583e9;      (* add x9, sp, #0xd60 *)
  0x911dc3ea;      (* add x10, sp, #0x770 *)
  0x912e03eb;      (* add x11, sp, #0xb80 *)
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00127;      (* ldr q7, [x9] *)
  0x3dc00148;      (* ldr q8, [x10] *)
  0x3dc00169;      (* ldr q9, [x11] *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee984e7;      (* sub v7.2d, v7.2d, v9.2d *)
  0x3dc00528;      (* ldr q8, [x9, #16] *)
  0x3dc00549;      (* ldr q9, [x10, #16] *)
  0x3dc0056a;      (* ldr q10, [x11, #16] *)
  0x4ee98508;      (* add v8.2d, v8.2d, v9.2d *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6eea8508;      (* sub v8.2d, v8.2d, v10.2d *)
  0x3dc00929;      (* ldr q9, [x9, #32] *)
  0x3dc0094a;      (* ldr q10, [x10, #32] *)
  0x3dc0096b;      (* ldr q11, [x11, #32] *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eeb8529;      (* sub v9.2d, v9.2d, v11.2d *)
  0x3dc00d2a;      (* ldr q10, [x9, #48] *)
  0x3dc00d4b;      (* ldr q11, [x10, #48] *)
  0x3dc00d6c;      (* ldr q12, [x11, #48] *)
  0x4eeb854a;      (* add v10.2d, v10.2d, v11.2d *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eec84c6;      (* sub v6.2d, v6.2d, v12.2d *)
  0x3dc0112a;      (* ldr q10, [x9, #64] *)
  0x3dc0114b;      (* ldr q11, [x10, #64] *)
  0x3dc0116c;      (* ldr q12, [x11, #64] *)
  0x4eeb854a;      (* add v10.2d, v10.2d, v11.2d *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0x912183e9;      (* add x9, sp, #0x860 *)
  0xad003525;      (* stp q5, q13, [x9] *)
  0xad012d2e;      (* stp q14, q11, [x9, #32] *)
  0x3d801127;      (* str q7, [x9, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_vlin_sub_mc = p521_lins_define_mc "p521_hyb_kp_vlin_sub_mc" [
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00007;      (* ldr q7, [x0] *)
  0x3dc00028;      (* ldr q8, [x1] *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x3dc00408;      (* ldr q8, [x0, #16] *)
  0x3dc00429;      (* ldr q9, [x1, #16] *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x3dc00809;      (* ldr q9, [x0, #32] *)
  0x3dc0082a;      (* ldr q10, [x1, #32] *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x3dc00c0a;      (* ldr q10, [x0, #48] *)
  0x3dc00c2b;      (* ldr q11, [x1, #48] *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x3dc0100a;      (* ldr q10, [x0, #64] *)
  0x3dc0102b;      (* ldr q11, [x1, #64] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;      (* sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_vlin_add_mc = p521_lins_define_mc "p521_hyb_kp_vlin_add_mc" [
  0x3dc00005;      (* ldr q5, [x0] *)
  0x3dc00026;      (* ldr q6, [x1] *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x3dc00406;      (* ldr q6, [x0, #16] *)
  0x3dc00427;      (* ldr q7, [x1, #16] *)
  0x4ee784c6;      (* add v6.2d, v6.2d, v7.2d *)
  0x3dc00807;      (* ldr q7, [x0, #32] *)
  0x3dc00828;      (* ldr q8, [x1, #32] *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x3dc00c08;      (* ldr q8, [x0, #48] *)
  0x3dc00c29;      (* ldr q9, [x1, #48] *)
  0x4ee98508;      (* add v8.2d, v8.2d, v9.2d *)
  0x3dc01009;      (* ldr q9, [x0, #64] *)
  0x3dc0102a;      (* ldr q10, [x1, #64] *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_vlin_uv0_mc = p521_lins_define_mc "p521_hyb_kp_vlin_uv0_mc" [
  0x3dc00005;      (* ldr q5, [x0] *)
  0x3dc00026;      (* ldr q6, [x1] *)
  0x4f4154a7;      (* shl v7.2d, v5.2d, #1 *)
  0x4ee584e5;      (* add v5.2d, v7.2d, v5.2d *)
  0x4f4154c7;      (* shl v7.2d, v6.2d, #1 *)
  0x4ee684e6;      (* add v6.2d, v7.2d, v6.2d *)
  0x4ee684a5;      (* add v5.2d, v5.2d, v6.2d *)
  0x3dc00406;      (* ldr q6, [x0, #16] *)
  0x3dc00427;      (* ldr q7, [x1, #16] *)
  0x4f4154c8;      (* shl v8.2d, v6.2d, #1 *)
  0x4ee68506;      (* add v6.2d, v8.2d, v6.2d *)
  0x4f4154e8;      (* shl v8.2d, v7.2d, #1 *)
  0x4ee78507;      (* add v7.2d, v8.2d, v7.2d *)
  0x4ee784c6;      (* add v6.2d, v6.2d, v7.2d *)
  0x3dc00807;      (* ldr q7, [x0, #32] *)
  0x3dc00828;      (* ldr q8, [x1, #32] *)
  0x4f4154e9;      (* shl v9.2d, v7.2d, #1 *)
  0x4ee78527;      (* add v7.2d, v9.2d, v7.2d *)
  0x4f415509;      (* shl v9.2d, v8.2d, #1 *)
  0x4ee88528;      (* add v8.2d, v9.2d, v8.2d *)
  0x4ee884e7;      (* add v7.2d, v7.2d, v8.2d *)
  0x3dc00c08;      (* ldr q8, [x0, #48] *)
  0x3dc00c29;      (* ldr q9, [x1, #48] *)
  0x4f41550a;      (* shl v10.2d, v8.2d, #1 *)
  0x4ee88548;      (* add v8.2d, v10.2d, v8.2d *)
  0x4f41552a;      (* shl v10.2d, v9.2d, #1 *)
  0x4ee98549;      (* add v9.2d, v10.2d, v9.2d *)
  0x4ee98508;      (* add v8.2d, v8.2d, v9.2d *)
  0x3dc01009;      (* ldr q9, [x0, #64] *)
  0x3dc0102a;      (* ldr q10, [x1, #64] *)
  0x4f41552b;      (* shl v11.2d, v9.2d, #1 *)
  0x4ee98569;      (* add v9.2d, v11.2d, v9.2d *)
  0x4f41554b;      (* shl v11.2d, v10.2d, #1 *)
  0x4eea856a;      (* add v10.2d, v11.2d, v10.2d *)
  0x4eea8529;      (* add v9.2d, v9.2d, v10.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00007;      (* ldr q7, [x0] *)
  0x3dc00028;      (* ldr q8, [x1] *)
  0x4ee584e7;      (* add v7.2d, v7.2d, v5.2d *)
  0x6ee884e7;      (* sub v7.2d, v7.2d, v8.2d *)
  0x3dc00408;      (* ldr q8, [x0, #16] *)
  0x3dc00429;      (* ldr q9, [x1, #16] *)
  0x4ee58508;      (* add v8.2d, v8.2d, v5.2d *)
  0x6ee98508;      (* sub v8.2d, v8.2d, v9.2d *)
  0x3dc00809;      (* ldr q9, [x0, #32] *)
  0x3dc0082a;      (* ldr q10, [x1, #32] *)
  0x4ee58529;      (* add v9.2d, v9.2d, v5.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x3dc00c0a;      (* ldr q10, [x0, #48] *)
  0x3dc00c2b;      (* ldr q11, [x1, #48] *)
  0x4ee68546;      (* add v6.2d, v10.2d, v6.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x3dc0100a;      (* ldr q10, [x0, #64] *)
  0x3dc0102b;      (* ldr q11, [x1, #64] *)
  0x4ee58545;      (* add v5.2d, v10.2d, v5.2d *)
  0x6eeb84a5;      (* sub v5.2d, v5.2d, v11.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad0034a5;      (* stp q5, q13, [x5] *)
  0xad012cae;      (* stp q14, q11, [x5, #32] *)
  0x3d8010a7;      (* str q7, [x5, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_vlin_24_mc = p521_lins_define_mc "p521_hyb_kp_vlin_24_mc" [
  0x3dc00005;      (* ldr q5, [x0] *)
  0x4f4154a5;      (* shl v5.2d, v5.2d, #1 *)
  0x3dc00406;      (* ldr q6, [x0, #16] *)
  0x4f4154c6;      (* shl v6.2d, v6.2d, #1 *)
  0x3dc00807;      (* ldr q7, [x0, #32] *)
  0x4f4154e7;      (* shl v7.2d, v7.2d, #1 *)
  0x3dc00c08;      (* ldr q8, [x0, #48] *)
  0x4f415508;      (* shl v8.2d, v8.2d, #1 *)
  0x3dc01009;      (* ldr q9, [x0, #64] *)
  0x4f415529;      (* shl v9.2d, v9.2d, #1 *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0x3dc00005;      (* ldr q5, [x0] *)
  0x4f4254a5;      (* shl v5.2d, v5.2d, #2 *)
  0x3dc00406;      (* ldr q6, [x0, #16] *)
  0x4f4254c6;      (* shl v6.2d, v6.2d, #2 *)
  0x3dc00807;      (* ldr q7, [x0, #32] *)
  0x4f4254e7;      (* shl v7.2d, v7.2d, #2 *)
  0x3dc00c08;      (* ldr q8, [x0, #48] *)
  0x4f425508;      (* shl v8.2d, v8.2d, #2 *)
  0x3dc01009;      (* ldr q9, [x0, #64] *)
  0x4f425529;      (* shl v9.2d, v9.2d, #2 *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cac;      (* and v12.16b, v5.16b, v10.16b *)
  0x4e2a1ccd;      (* and v13.16b, v6.16b, v10.16b *)
  0x4e2a1cee;      (* and v14.16b, v7.16b, v10.16b *)
  0x4e2b1d0b;      (* and v11.16b, v8.16b, v11.16b *)
  0x4e2a1d2a;      (* and v10.16b, v9.16b, v10.16b *)
  0x6eec84a5;      (* sub v5.2d, v5.2d, v12.2d *)
  0x6eed84c6;      (* sub v6.2d, v6.2d, v13.2d *)
  0x6eee84e7;      (* sub v7.2d, v7.2d, v14.2d *)
  0x6eeb8508;      (* sub v8.2d, v8.2d, v11.2d *)
  0x6eea8529;      (* sub v9.2d, v9.2d, v10.2d *)
  0x6f4614ad;      (* usra v13.2d, v5.2d, #58 *)
  0x6f4614ce;      (* usra v14.2d, v6.2d, #58 *)
  0x6f4614eb;      (* usra v11.2d, v7.2d, #58 *)
  0x6efc4505;      (* ushl v5.2d, v8.2d, v28.2d *)
  0x6f460526;      (* ushr v6.2d, v9.2d, #58 *)
  0x4ee58547;      (* add v7.2d, v10.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad02b485;      (* stp q5, q13, [x4, #80] *)
  0xad03ac8e;      (* stp q14, q11, [x4, #112] *)
  0x3d802487;      (* str q7, [x4, #144] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_vlin_neg_mc = p521_lins_define_mc "p521_hyb_kp_vlin_neg_mc" [
  0x4f4457e5;      (* shl v5.2d, v31.2d, #4 *)
  0x4f4457c6;      (* shl v6.2d, v30.2d, #4 *)
  0x3dc00007;      (* ldr q7, [x0] *)
  0x6ee784a7;      (* sub v7.2d, v5.2d, v7.2d *)
  0x3dc00408;      (* ldr q8, [x0, #16] *)
  0x6ee884a8;      (* sub v8.2d, v5.2d, v8.2d *)
  0x3dc00809;      (* ldr q9, [x0, #32] *)
  0x6ee984a9;      (* sub v9.2d, v5.2d, v9.2d *)
  0x3dc00c0a;      (* ldr q10, [x0, #48] *)
  0x6eea84c6;      (* sub v6.2d, v6.2d, v10.2d *)
  0x3dc0100a;      (* ldr q10, [x0, #64] *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x4f4357ea;      (* shl v10.2d, v31.2d, #3 *)
  0x4f4357cb;      (* shl v11.2d, v30.2d, #3 *)
  0x4e2a1cec;      (* and v12.16b, v7.16b, v10.16b *)
  0x4e2a1d0d;      (* and v13.16b, v8.16b, v10.16b *)
  0x4e2a1d2e;      (* and v14.16b, v9.16b, v10.16b *)
  0x4e2b1ccb;      (* and v11.16b, v6.16b, v11.16b *)
  0x4e2a1caa;      (* and v10.16b, v5.16b, v10.16b *)
  0x6eec84e7;      (* sub v7.2d, v7.2d, v12.2d *)
  0x6eed8508;      (* sub v8.2d, v8.2d, v13.2d *)
  0x6eee8529;      (* sub v9.2d, v9.2d, v14.2d *)
  0x6eeb84c6;      (* sub v6.2d, v6.2d, v11.2d *)
  0x6eea84a5;      (* sub v5.2d, v5.2d, v10.2d *)
  0x6f4614ed;      (* usra v13.2d, v7.2d, #58 *)
  0x6f46150e;      (* usra v14.2d, v8.2d, #58 *)
  0x6f46152b;      (* usra v11.2d, v9.2d, #58 *)
  0x6efc44c6;      (* ushl v6.2d, v6.2d, v28.2d *)
  0x6f4604a5;      (* ushr v5.2d, v5.2d, #58 *)
  0x4ee68547;      (* add v7.2d, v10.2d, v6.2d *)
  0x6e0540c5;      (* ext v5.16b, v6.16b, v5.16b, #8 *)
  0x4ee58585;      (* add v5.2d, v12.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad012c8e;      (* stp q14, q11, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_cb_lin_bf_mc = p521_lins_define_mc "p521_hyb_cb_lin_bf_mc" [
  0xad400400;      (* ldp q0, q1, [x0] *)
  0xad410c02;      (* ldp q2, q3, [x0, #32] *)
  0x3dc01004;      (* ldr q4, [x0, #64] *)
  0xad401825;      (* ldp q5, q6, [x1] *)
  0xad412027;      (* ldp q7, q8, [x1, #32] *)
  0x3dc01029;      (* ldr q9, [x1, #64] *)
  0x4f4457ea;      (* shl v10.2d, v31.2d, #4 *)
  0x4f4457cb;      (* shl v11.2d, v30.2d, #4 *)
  0x4ee5840c;      (* add v12.2d, v0.2d, v5.2d *)
  0x6ee58400;      (* sub v0.2d, v0.2d, v5.2d *)
  0x4eea8400;      (* add v0.2d, v0.2d, v10.2d *)
  0x4ee68425;      (* add v5.2d, v1.2d, v6.2d *)
  0x6ee68421;      (* sub v1.2d, v1.2d, v6.2d *)
  0x4eea8421;      (* add v1.2d, v1.2d, v10.2d *)
  0x4ee78446;      (* add v6.2d, v2.2d, v7.2d *)
  0x6ee78442;      (* sub v2.2d, v2.2d, v7.2d *)
  0x4eea8442;      (* add v2.2d, v2.2d, v10.2d *)
  0x4ee88467;      (* add v7.2d, v3.2d, v8.2d *)
  0x6ee88463;      (* sub v3.2d, v3.2d, v8.2d *)
  0x4eeb8463;      (* add v3.2d, v3.2d, v11.2d *)
  0x4ee98488;      (* add v8.2d, v4.2d, v9.2d *)
  0x6ee98484;      (* sub v4.2d, v4.2d, v9.2d *)
  0x4eea8484;      (* add v4.2d, v4.2d, v10.2d *)
  0x4f4357e9;      (* shl v9.2d, v31.2d, #3 *)
  0x4f4357ca;      (* shl v10.2d, v30.2d, #3 *)
  0x4e291d8b;      (* and v11.16b, v12.16b, v9.16b *)
  0x4e291cad;      (* and v13.16b, v5.16b, v9.16b *)
  0x4e291cce;      (* and v14.16b, v6.16b, v9.16b *)
  0x4e2a1cef;      (* and v15.16b, v7.16b, v10.16b *)
  0x4e291d10;      (* and v16.16b, v8.16b, v9.16b *)
  0x6eeb858c;      (* sub v12.2d, v12.2d, v11.2d *)
  0x6eed84a5;      (* sub v5.2d, v5.2d, v13.2d *)
  0x6eee84c6;      (* sub v6.2d, v6.2d, v14.2d *)
  0x6eef84e7;      (* sub v7.2d, v7.2d, v15.2d *)
  0x6ef08508;      (* sub v8.2d, v8.2d, v16.2d *)
  0x6f46158d;      (* usra v13.2d, v12.2d, #58 *)
  0x6f4614ae;      (* usra v14.2d, v5.2d, #58 *)
  0x6f4614cf;      (* usra v15.2d, v6.2d, #58 *)
  0x6efc44e5;      (* ushl v5.2d, v7.2d, v28.2d *)
  0x6f460506;      (* ushr v6.2d, v8.2d, #58 *)
  0x4ee58607;      (* add v7.2d, v16.2d, v5.2d *)
  0x6e0640a5;      (* ext v5.16b, v5.16b, v6.16b, #8 *)
  0x4ee58565;      (* add v5.2d, v11.2d, v5.2d *)
  0xad003485;      (* stp q5, q13, [x4] *)
  0xad013c8e;      (* stp q14, q15, [x4, #32] *)
  0x3d801087;      (* str q7, [x4, #64] *)
  0x4e291c05;      (* and v5.16b, v0.16b, v9.16b *)
  0x4e291c26;      (* and v6.16b, v1.16b, v9.16b *)
  0x4e291c47;      (* and v7.16b, v2.16b, v9.16b *)
  0x4e2a1c68;      (* and v8.16b, v3.16b, v10.16b *)
  0x4e291c89;      (* and v9.16b, v4.16b, v9.16b *)
  0x6ee58400;      (* sub v0.2d, v0.2d, v5.2d *)
  0x6ee68421;      (* sub v1.2d, v1.2d, v6.2d *)
  0x6ee78442;      (* sub v2.2d, v2.2d, v7.2d *)
  0x6ee88463;      (* sub v3.2d, v3.2d, v8.2d *)
  0x6ee98484;      (* sub v4.2d, v4.2d, v9.2d *)
  0x6f461406;      (* usra v6.2d, v0.2d, #58 *)
  0x6f461427;      (* usra v7.2d, v1.2d, #58 *)
  0x6f461448;      (* usra v8.2d, v2.2d, #58 *)
  0x6efc4460;      (* ushl v0.2d, v3.2d, v28.2d *)
  0x6f460481;      (* ushr v1.2d, v4.2d, #58 *)
  0x4ee08522;      (* add v2.2d, v9.2d, v0.2d *)
  0x6e014000;      (* ext v0.16b, v0.16b, v1.16b, #8 *)
  0x4ee084a0;      (* add v0.2d, v5.2d, v0.2d *)
  0xad0018a0;      (* stp q0, q6, [x5] *)
  0xad0120a7;      (* stp q7, q8, [x5, #32] *)
  0x3d8010a2;      (* str q2, [x5, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_cb_lin1_mc = p521_lins_define_mc "p521_hyb_cb_lin1_mc" [
  0xad400460;      (* ldp q0, q1, [x3] *)
  0xad410c62;      (* ldp q2, q3, [x3, #32] *)
  0xad401404;      (* ldp q4, q5, [x0] *)
  0xad411c06;      (* ldp q6, q7, [x0, #32] *)
  0x3dc01008;      (* ldr q8, [x0, #64] *)
  0xad402829;      (* ldp q9, q10, [x1] *)
  0xad41302b;      (* ldp q11, q12, [x1, #32] *)
  0x3dc0102d;      (* ldr q13, [x1, #64] *)
  0x6ee04484;      (* ushl v4.2d, v4.2d, v0.2d *)
  0x6e211d29;      (* eor v9.16b, v9.16b, v1.16b *)
  0x4ee98484;      (* add v4.2d, v4.2d, v9.2d *)
  0x4ee28484;      (* add v4.2d, v4.2d, v2.2d *)
  0x6ee044a5;      (* ushl v5.2d, v5.2d, v0.2d *)
  0x6e211d49;      (* eor v9.16b, v10.16b, v1.16b *)
  0x4ee984a5;      (* add v5.2d, v5.2d, v9.2d *)
  0x4ee284a5;      (* add v5.2d, v5.2d, v2.2d *)
  0x6ee044c6;      (* ushl v6.2d, v6.2d, v0.2d *)
  0x6e211d69;      (* eor v9.16b, v11.16b, v1.16b *)
  0x4ee984c6;      (* add v6.2d, v6.2d, v9.2d *)
  0x4ee284c6;      (* add v6.2d, v6.2d, v2.2d *)
  0x6ee044e7;      (* ushl v7.2d, v7.2d, v0.2d *)
  0x6e211d89;      (* eor v9.16b, v12.16b, v1.16b *)
  0x4ee984e7;      (* add v7.2d, v7.2d, v9.2d *)
  0x4ee384e3;      (* add v3.2d, v7.2d, v3.2d *)
  0x6ee04500;      (* ushl v0.2d, v8.2d, v0.2d *)
  0x6e211da1;      (* eor v1.16b, v13.16b, v1.16b *)
  0x4ee18400;      (* add v0.2d, v0.2d, v1.2d *)
  0x4ee28400;      (* add v0.2d, v0.2d, v2.2d *)
  0x4f4357e1;      (* shl v1.2d, v31.2d, #3 *)
  0x4f4357c2;      (* shl v2.2d, v30.2d, #3 *)
  0x4e211c87;      (* and v7.16b, v4.16b, v1.16b *)
  0x4e211ca8;      (* and v8.16b, v5.16b, v1.16b *)
  0x4e211cc9;      (* and v9.16b, v6.16b, v1.16b *)
  0x4e221c62;      (* and v2.16b, v3.16b, v2.16b *)
  0x4e211c01;      (* and v1.16b, v0.16b, v1.16b *)
  0x6ee78484;      (* sub v4.2d, v4.2d, v7.2d *)
  0x6ee884a5;      (* sub v5.2d, v5.2d, v8.2d *)
  0x6ee984c6;      (* sub v6.2d, v6.2d, v9.2d *)
  0x6ee28463;      (* sub v3.2d, v3.2d, v2.2d *)
  0x6ee18400;      (* sub v0.2d, v0.2d, v1.2d *)
  0x6f461488;      (* usra v8.2d, v4.2d, #58 *)
  0x6f4614a9;      (* usra v9.2d, v5.2d, #58 *)
  0x6f4614c2;      (* usra v2.2d, v6.2d, #58 *)
  0x6efc4463;      (* ushl v3.2d, v3.2d, v28.2d *)
  0x6f460400;      (* ushr v0.2d, v0.2d, #58 *)
  0x4ee38421;      (* add v1.2d, v1.2d, v3.2d *)
  0x6e004060;      (* ext v0.16b, v3.16b, v0.16b, #8 *)
  0x4ee084e0;      (* add v0.2d, v7.2d, v0.2d *)
  0xad002080;      (* stp q0, q8, [x4] *)
  0xad010889;      (* stp q9, q2, [x4, #32] *)
  0x3d801081;      (* str q1, [x4, #64] *)
  0xd65f03c0       (* ret *)
];;

let p521_hyb_kp_lookup_mc = p521_lins_define_mc "p521_hyb_kp_lookup_mc" [
  0x4e080d90;      (* dup v16.2d, x12 *)
  0x6f00e411;      (* movi v17.2d, #0x0 *)
  0x6f07e7f2;      (* movi v18.2d, #0xffffffffffffffff *)
  0x6f00e405;      (* movi v5.2d, #0x0 *)
  0x6f00e406;      (* movi v6.2d, #0x0 *)
  0x6f00e407;      (* movi v7.2d, #0x0 *)
  0x6f00e408;      (* movi v8.2d, #0x0 *)
  0x6f00e409;      (* movi v9.2d, #0x0 *)
  0x6f00e40a;      (* movi v10.2d, #0x0 *)
  0x6f00e40b;      (* movi v11.2d, #0x0 *)
  0x6f00e40c;      (* movi v12.2d, #0x0 *)
  0x6f00e40d;      (* movi v13.2d, #0x0 *)
  0x6f00e40e;      (* movi v14.2d, #0x0 *)
  0xd280040f;      (* mov x15, #0x20 *)
  0x6ef18e13;      (* cmeq v19.2d, v16.2d, v17.2d *)
  0xad400520;      (* ldp q0, q1, [x9] *)
  0xad410d22;      (* ldp q2, q3, [x9, #32] *)
  0x3dc01124;      (* ldr q4, [x9, #64] *)
  0x6eb31c05;      (* bit v5.16b, v0.16b, v19.16b *)
  0x6eb31c26;      (* bit v6.16b, v1.16b, v19.16b *)
  0x6eb31c47;      (* bit v7.16b, v2.16b, v19.16b *)
  0x6eb31c68;      (* bit v8.16b, v3.16b, v19.16b *)
  0x6eb31c89;      (* bit v9.16b, v4.16b, v19.16b *)
  0xad428520;      (* ldp q0, q1, [x9, #80] *)
  0xad438d22;      (* ldp q2, q3, [x9, #112] *)
  0x3dc02524;      (* ldr q4, [x9, #144] *)
  0x6eb31c0a;      (* bit v10.16b, v0.16b, v19.16b *)
  0x6eb31c2b;      (* bit v11.16b, v1.16b, v19.16b *)
  0x6eb31c4c;      (* bit v12.16b, v2.16b, v19.16b *)
  0x6eb31c6d;      (* bit v13.16b, v3.16b, v19.16b *)
  0x6eb31c8e;      (* bit v14.16b, v4.16b, v19.16b *)
  0x6ef28631;      (* sub v17.2d, v17.2d, v18.2d *)
  0x91050129;      (* add x9, x9, #0x140 *)
  0xf10005ef;      (* subs x15, x15, #0x1 *)
  0x54fffd81;      (* b.ne pc-80 (routine offset 56) *)
  0x4f4457e0;      (* shl v0.2d, v31.2d, #4 *)
  0x4f4457c1;      (* shl v1.2d, v30.2d, #4 *)
  0x6eea840f;      (* sub v15.2d, v0.2d, v10.2d *)
  0x6eeb8410;      (* sub v16.2d, v0.2d, v11.2d *)
  0x6eec8411;      (* sub v17.2d, v0.2d, v12.2d *)
  0x6eed8432;      (* sub v18.2d, v1.2d, v13.2d *)
  0x6eee8413;      (* sub v19.2d, v0.2d, v14.2d *)
  0x4f4357f4;      (* shl v20.2d, v31.2d, #3 *)
  0x4f4357d5;      (* shl v21.2d, v30.2d, #3 *)
  0x4e341de0;      (* and v0.16b, v15.16b, v20.16b *)
  0x4e341e01;      (* and v1.16b, v16.16b, v20.16b *)
  0x4e341e22;      (* and v2.16b, v17.16b, v20.16b *)
  0x4e351e43;      (* and v3.16b, v18.16b, v21.16b *)
  0x4e341e64;      (* and v4.16b, v19.16b, v20.16b *)
  0x6ee085ef;      (* sub v15.2d, v15.2d, v0.2d *)
  0x6ee18610;      (* sub v16.2d, v16.2d, v1.2d *)
  0x6ee28631;      (* sub v17.2d, v17.2d, v2.2d *)
  0x6ee38652;      (* sub v18.2d, v18.2d, v3.2d *)
  0x6ee48673;      (* sub v19.2d, v19.2d, v4.2d *)
  0x6f4615e1;      (* usra v1.2d, v15.2d, #58 *)
  0x6f461602;      (* usra v2.2d, v16.2d, #58 *)
  0x6f461623;      (* usra v3.2d, v17.2d, #58 *)
  0x6efc4652;      (* ushl v18.2d, v18.2d, v28.2d *)
  0x6f460673;      (* ushr v19.2d, v19.2d, #58 *)
  0x4ef28484;      (* add v4.2d, v4.2d, v18.2d *)
  0x6e134253;      (* ext v19.16b, v18.16b, v19.16b, #8 *)
  0x4ef38400;      (* add v0.2d, v0.2d, v19.2d *)
  0xcb0d03ed;      (* neg x13, x13 *)
  0x4e080db4;      (* dup v20.2d, x13 *)
  0x6eb41c0a;      (* bit v10.16b, v0.16b, v20.16b *)
  0x6eb41c2b;      (* bit v11.16b, v1.16b, v20.16b *)
  0x6eb41c4c;      (* bit v12.16b, v2.16b, v20.16b *)
  0x6eb41c6d;      (* bit v13.16b, v3.16b, v20.16b *)
  0x6eb41c8e;      (* bit v14.16b, v4.16b, v20.16b *)
  0xad0019c5;      (* stp q5, q6, [x14] *)
  0xad0121c7;      (* stp q7, q8, [x14, #32] *)
  0x3d8011c9;      (* str q9, [x14, #64] *)
  0xad02adca;      (* stp q10, q11, [x14, #80] *)
  0xad03b5cc;      (* stp q12, q13, [x14, #112] *)
  0x3d8025ce;      (* str q14, [x14, #144] *)
  0xd65f03c0       (* ret *)
];;

(* ========================================================================= *)
(* The carry8 step shared by all the lins (and kp_lookup's negation).        *)
(* In word-index lanes x0..x9 (x_{2j}, x_{2j+1} = vector j) it computes      *)
(*   lo(x) = x AND (2^61 - 8)      (2^60 - 8 for limb 8 = x7)               *)
(*   hi(y) = (y - lo(y)) >> 58     (>> 57 for limb 8)                        *)
(*   out_k = lo(x_k) + hi(x of the previous limb), limb 0 getting limb 8's.  *)
(* For any 64-bit lanes the output is carried, and its value is congruent    *)
(* to sum_k 2^(58 k) * (lane of limb k) / 8 when those lanes are multiples   *)
(* of 8 (here given as &(val x) = &8 * v).                                   *)
(* ========================================================================= *)

let P521_LIN_LO58 = prove
 (`!x:int64. val(word_and (word 2305843009213693944) x:int64) =
             8 * ((val x DIV 8) MOD 2 EXP 58)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `word_and (word 2305843009213693944) x:int64 =
    word_shl (word_ushr (word_and x (word(2 EXP 61 - 1))) 3) 3`
  SUBST1_TAC THENL
   [CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN CONV_TAC BITBLAST_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; VAL_WORD_AND_MASK_WORD;
              DIMINDEX_64; DIV_MOD; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64)`; `2305843009213693952`] MOD_LT_EQ) THEN
  ARITH_TAC);;

let P521_LIN_LO57 = prove
 (`!x:int64. val(word_and (word 1152921504606846968) x:int64) =
             8 * ((val x DIV 8) MOD 2 EXP 57)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `word_and (word 1152921504606846968) x:int64 =
    word_shl (word_ushr (word_and x (word(2 EXP 60 - 1))) 3) 3`
  SUBST1_TAC THENL
   [CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN CONV_TAC BITBLAST_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; VAL_WORD_AND_MASK_WORD;
              DIMINDEX_64; DIV_MOD; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64)`; `1152921504606846976`] MOD_LT_EQ) THEN
  ARITH_TAC);;

let P521_LIN_HI58 = prove
 (`!x:int64.
     val(word_ushr (word_sub x (word_and (word 2305843009213693944) x)) 58) =
     8 * (val x DIV 2 EXP 61)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SUB_CASES] THEN
  REWRITE_TAC[VAL_WORD_AND_LE; P521_LIN_LO58] THEN
  MP_TAC(SPECL [`val(x:int64)`; `8`] (CONJUNCT1 DIVISION_SIMP)) THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 58`]
    (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`val(x:int64)`; `8`] MOD_LT_EQ) THEN
  SPEC_TAC(`val(x:int64) MOD 8`,`r:num`) THEN
  SPEC_TAC(`(val(x:int64) DIV 8) MOD 288230376151711744`,`l:num`) THEN
  SPEC_TAC(`val(x:int64) DIV 2305843009213693952`,`h:num`) THEN
  SPEC_TAC(`val(x:int64) DIV 8`,`q:num`) THEN
  SPEC_TAC(`val(x:int64)`,`n:num`) THEN REPEAT GEN_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n - 8 * l = 288230376151711744 * (8 * h) + r`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; ARITH_RULE `r < 8 ==> r < 288230376151711744`] THEN
  ARITH_TAC);;

let P521_LIN_HI57 = prove
 (`!x:int64.
     val(word_ushr (word_sub x (word_and (word 1152921504606846968) x)) 57) =
     8 * (val x DIV 2 EXP 60)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SUB_CASES] THEN
  REWRITE_TAC[VAL_WORD_AND_LE; P521_LIN_LO57] THEN
  MP_TAC(SPECL [`val(x:int64)`; `8`] (CONJUNCT1 DIVISION_SIMP)) THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 57`]
    (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`val(x:int64)`; `8`] MOD_LT_EQ) THEN
  SPEC_TAC(`val(x:int64) MOD 8`,`r:num`) THEN
  SPEC_TAC(`(val(x:int64) DIV 8) MOD 144115188075855872`,`l:num`) THEN
  SPEC_TAC(`val(x:int64) DIV 1152921504606846976`,`h:num`) THEN
  SPEC_TAC(`val(x:int64) DIV 8`,`q:num`) THEN
  SPEC_TAC(`val(x:int64)`,`n:num`) THEN REPEAT GEN_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n - 8 * l = 144115188075855872 * (8 * h) + r`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; ARITH_RULE `r < 8 ==> r < 144115188075855872`] THEN
  ARITH_TAC);;

let P521_LIN_W58 = prove
 (`!(x:int64) (y:int64).
     val(word_add (word_and (word 2305843009213693944) x)
                  (word_ushr (word_sub y (word_and (word 2305843009213693944) y))
                             58)) =
     8 * ((val x DIV 8) MOD 2 EXP 58) + 8 * (val y DIV 2 EXP 61)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; P521_LIN_LO58; P521_LIN_HI58; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 58`] MOD_LT_EQ) THEN
  MP_TAC(SPEC `y:int64` VAL_BOUND_64) THEN
  SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let P521_LIN_W57A = prove
 (`!(x:int64) (y:int64).
     val(word_add (word_and (word 2305843009213693944) x)
                  (word_ushr (word_sub y (word_and (word 1152921504606846968) y))
                             57)) =
     8 * ((val x DIV 8) MOD 2 EXP 58) + 8 * (val y DIV 2 EXP 60)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; P521_LIN_LO58; P521_LIN_HI57; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 58`] MOD_LT_EQ) THEN
  MP_TAC(SPEC `y:int64` VAL_BOUND_64) THEN
  SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let P521_LIN_W57B = prove
 (`!(x:int64) (y:int64).
     val(word_add (word_and (word 1152921504606846968) x)
                  (word_ushr (word_sub y (word_and (word 2305843009213693944) y))
                             58)) =
     8 * ((val x DIV 8) MOD 2 EXP 57) + 8 * (val y DIV 2 EXP 61)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; P521_LIN_LO57; P521_LIN_HI58; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 57`] MOD_LT_EQ) THEN
  MP_TAC(SPEC `y:int64` VAL_BOUND_64) THEN
  SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let P521_LIN_BD = prove
 (`!(x:int64) (y:int64).
       (val x DIV 8) MOD 2 EXP 58 + val y DIV 2 EXP 61 < 2 EXP 58 + 64 /\
       (val x DIV 8) MOD 2 EXP 58 + val y DIV 2 EXP 60 < 2 EXP 58 + 128 /\
       (val x DIV 8) MOD 2 EXP 57 + val y DIV 2 EXP 61 < 2 EXP 57 + 64`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 58`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`val(x:int64) DIV 8`; `2 EXP 57`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`val(y:int64)`; `2 EXP 61`; `8`] RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`val(y:int64)`; `2 EXP 60`; `16`] RDIV_LT_EQ) THEN
  MP_TAC(ISPEC `y:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_LIN_8DIV = prove
 (`!a b. (8 * a + 8 * b) MOD 8 = 0 /\ (8 * a + 8 * b) DIV 8 = a + b`,
  REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN
  SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ]);;

let P521_LIN_DIV8 = prove
 (`!n v. &n:int = &8 * v ==> &(n DIV 8):int = v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_DIV] THEN
  MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit forms of p521_hyb_carried and p521_hyb_val.                      *)
(* ------------------------------------------------------------------------- *)

let P521_LIN_RWORD_CONV =
  let pat = `p521_hyb_rword` in
  fun t -> if is_comb t && rator t = pat && is_numeral(rand t)
           then (REWR_CONV p521_hyb_rword THENC NUM_REDUCE_CONV) t
           else failwith "P521_LIN_RWORD_CONV";;

let P521_LIN_CARRIED_EXPAND = prove
 (`!m. p521_hyb_carried m <=>
       bigdigit m 0 MOD 8 = 0 /\ bigdigit m 2 MOD 8 = 0 /\
       bigdigit m 4 MOD 8 = 0 /\ bigdigit m 6 MOD 8 = 0 /\
       bigdigit m 8 MOD 8 = 0 /\ bigdigit m 1 MOD 8 = 0 /\
       bigdigit m 3 MOD 8 = 0 /\ bigdigit m 5 MOD 8 = 0 /\
       bigdigit m 7 MOD 8 = 0 /\
       bigdigit m 0 DIV 8 < 2 EXP 58 + 128 /\
       bigdigit m 2 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 4 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 6 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 8 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 1 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 3 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 5 DIV 8 < 2 EXP 58 + 64 /\
       bigdigit m 7 DIV 8 < 2 EXP 57 + 64`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_carried; p521_hyb_limb] THEN
  REWRITE_TAC[ARITH_RULE `k <= 8 <=> k < 9`;
              ARITH_RULE `1 <= k /\ k <= 7 <=>
                k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV P521_LIN_RWORD_CONV) THEN
  CONV_TAC TAUT);;

let P521_LIN_VAL_EXPAND = prove
 (`!m. p521_hyb_val m =
       bigdigit m 0 DIV 8 + 2 EXP 58 * bigdigit m 2 DIV 8 +
       2 EXP 116 * bigdigit m 4 DIV 8 + 2 EXP 174 * bigdigit m 6 DIV 8 +
       2 EXP 232 * bigdigit m 8 DIV 8 + 2 EXP 290 * bigdigit m 1 DIV 8 +
       2 EXP 348 * bigdigit m 3 DIV 8 + 2 EXP 406 * bigdigit m 5 DIV 8 +
       2 EXP 464 * bigdigit m 7 DIV 8`,
  GEN_TAC THEN REWRITE_TAC[p521_hyb_val; p521_hyb_limb] THEN
  CONV_TAC(ONCE_DEPTH_CONV P521_LIN_RWORD_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The carry8 lemma itself.                                                  *)
(* ------------------------------------------------------------------------- *)

let p521_lin_m58 = `word 2305843009213693944:int64`
and p521_lin_m57 = `word 1152921504606846968:int64`;;

let p521_lin_lo m x =
  mk_comb(mk_comb(`word_and:int64->int64->int64`,m),x);;

let p521_lin_hi m s y =
  mk_comb(mk_comb(`word_ushr:int64->num->int64`,
                  mk_comb(mk_comb(`word_sub:int64->int64->int64`,y),
                          p521_lin_lo m y)),
          mk_small_numeral s);;

let p521_lin_carry8_words xs =
  let x i = el i xs in
  let src = [7,p521_lin_m57,57; 8,p521_lin_m58,58; 0,p521_lin_m58,58;
             1,p521_lin_m58,58; 2,p521_lin_m58,58; 3,p521_lin_m58,58;
             4,p521_lin_m58,58; 5,p521_lin_m58,58; 6,p521_lin_m58,58;
             7,p521_lin_m57,57] in
  map (fun k ->
         let j,m,s = el k src in
         mk_comb(mk_comb(`word_add:int64->int64->int64`,
                         p521_lin_lo (if k = 7 then p521_lin_m57
                                      else p521_lin_m58) (x k)),
                 p521_lin_hi m s (x j)))
      (0--9);;

let p521_lin_rword k =
  if k < 4 then 2 * k else if k = 4 then 8 else 2 * k - 9;;

let p521_lin_carry8_xs = map (fun i -> mk_var("x"^string_of_int i,`:int64`)) (0--9)
and p521_lin_carry8_vs = map (fun i -> mk_var("v"^string_of_int i,`:int`)) (0--8);;

let p521_lin_carry8_tm =
  let xs = p521_lin_carry8_xs and vs = p521_lin_carry8_vs in
  let z = mk_comb(`bignum_of_wordlist`,
                  mk_list(p521_lin_carry8_words xs,`:int64`)) in
  let hyp k =
    let x = el (p521_lin_rword k) xs and v = el k vs in
    subst [x,`x:int64`; v,`v:int`] `&(val(x:int64)):int = &8 * v` in
  let sum =
   `v0 + &2 pow 58 * v1 + &2 pow 116 * v2 + &2 pow 174 * v3 +
    &2 pow 232 * v4 + &2 pow 290 * v5 + &2 pow 348 * v6 +
    &2 pow 406 * v7 + &2 pow 464 * v8:int` in
  let concl = subst [z,`z:num`; sum,`e:int`]
   `p521_hyb_carried z /\ (&(p521_hyb_val z):int == e) (mod &p_521)` in
  list_mk_forall(xs @ vs, mk_imp(list_mk_conj(map hyp (0--8)), concl));;

let P521_LIN_CARRY8 = prove
 (p521_lin_carry8_tm,
  let qs = map (fun i -> mk_var("q"^string_of_int i,`:num`)) (0--8) in
  let dv i = subst [mk_var("x"^string_of_int i,`:int64`),`x:int64`]
                   `val(x:int64) DIV 8` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[P521_LIN_CARRIED_EXPAND; P521_LIN_VAL_EXPAND] THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[P521_LIN_W58; P521_LIN_W57A; P521_LIN_W57B; P521_LIN_8DIV] THEN
  CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV P521_LIN_BD];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 61 = 8 * 2 EXP 58`;
              ARITH_RULE `2 EXP 60 = 8 * 2 EXP 57`; GSYM DIV_DIV] THEN
  RULE_ASSUM_TAC(GSYM o MATCH_MP P521_LIN_DIV8) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun i -> SPEC_TAC(dv i,el i qs)) (0--8) THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [q; `2 EXP 58`] (CONJUNCT1 DIVISION_SIMP)))
            (subtract qs [`q7:num`]) THEN
  MP_TAC(SPECL [`q7:num`; `2 EXP 57`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521; int_congruent] THEN
  REPEAT DISCH_TAC THEN EXISTS_TAC `--(&(q7 DIV 2 EXP 57)):int` THEN
  POP_ASSUM_LIST(MAP_EVERY MP_TAC) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Lane values and the closing tactic for an R-form output of a lin.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lane values modulo 2^64: |- (&(val t) == e) (mod (&2 pow 64)) for a lane  *)
(* term t built from word_add, word_sub, word_shl, word_not, numerals and    *)
(* atoms; then the exact value from bounds (P521_LIN_MC_EQ).                 *)
(* ------------------------------------------------------------------------- *)

let P521_LIN_MC_ATOM = prove
 (`!x:int64. (&(val x):int == &(val x)) (mod (&2 pow 64))`,
  REWRITE_TAC[INT_CONG_REFL]);;

let P521_LIN_MC_WORD = prove
 (`!n. (&(val(word n:int64)):int == &n) (mod (&2 pow 64))`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_CLAUSES; INT_REM_MOD_SELF]);;

let P521_LIN_MC_ADD = prove
 (`!(x:int64) (y:int64) ex ey.
     (&(val x):int == ex) (mod (&2 pow 64)) /\
     (&(val y):int == ey) (mod (&2 pow 64))
     ==> (&(val(word_add x y)):int == ex + ey) (mod (&2 pow 64))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_CLAUSES; INT_CONG_LREM; INT_CONG_ADD]);;

let P521_LIN_MC_SUB = prove
 (`!(x:int64) (y:int64) ex ey.
     (&(val x):int == ex) (mod (&2 pow 64)) /\
     (&(val y):int == ey) (mod (&2 pow 64))
     ==> (&(val(word_sub x y)):int == ex - ey) (mod (&2 pow 64))`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `y:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; INT_CONG_SUB] THEN
  SUBGOAL_THEN `&(val(x:int64) + 2 EXP 64 - val(y:int64)):int =
                &(val x) + (&2 pow 64 - &(val y))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    MP_TAC(SPECL [`val(y:int64)`; `2 EXP 64`] INT_OF_NUM_SUB) THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW];
    ALL_TAC] THEN
  MATCH_ACCEPT_TAC(INTEGER_RULE
   `!a b c d n:int. (a == c) (mod n) /\ (b == d) (mod n)
                    ==> (a + (n - b) == c - d) (mod n)`));;

let P521_LIN_MC_SHL = prove
 (`!(x:int64) n ex.
     (&(val x):int == ex) (mod (&2 pow 64))
     ==> (&(val(word_shl x n)):int == &2 pow n * ex) (mod (&2 pow 64))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_CLAUSES; INT_CONG_LREM; INT_CONG_LMUL]);;

let P521_LIN_MC_NOT = prove
 (`!(x:int64) ex.
     (&(val x):int == ex) (mod (&2 pow 64))
     ==> (&(val(word_not x)):int == --ex - &1) (mod (&2 pow 64))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_NOT; DIMINDEX_64] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!b c n:int. (b == c) (mod n) ==> (n - &1 - b == --c - &1) (mod n)`) THEN
  ASM_REWRITE_TAC[]);;

let P521_LIN_MC_EQ = prove
 (`!(x:int64) e.
     (&(val x):int == e) (mod (&2 pow 64)) /\ &0 <= e /\ e < &2 pow 64
     ==> &(val x) = e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `(&2 pow 64):int` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
  ASM_INT_ARITH_TAC);;

(* Terms in stops are taken as atoms (they have limb facts of their own).   *)

let rec p521_lin_mc_stop stops t =
  if mem t stops then SPEC t P521_LIN_MC_ATOM else
  let mc = p521_lin_mc_stop stops in
  match t with
    Comb(Comb(Const("word_add",_),x),y) ->
      MATCH_MP P521_LIN_MC_ADD (CONJ (mc x) (mc y))
  | Comb(Comb(Const("word_sub",_),x),y) ->
      MATCH_MP P521_LIN_MC_SUB (CONJ (mc x) (mc y))
  | Comb(Comb(Const("word_shl",_),x),n) when is_numeral n ->
      MATCH_MP (SPECL [x;n] P521_LIN_MC_SHL) (mc x)
  | Comb(Const("word_not",_),x) ->
      MATCH_MP P521_LIN_MC_NOT (mc x)
  | Comb(Const("word",_),n) when is_numeral n ->
      SPEC n P521_LIN_MC_WORD
  | _ -> SPEC t P521_LIN_MC_ATOM;;

let p521_lin_mc = p521_lin_mc_stop [];;

(* ------------------------------------------------------------------------- *)
(* The output memory as a word list, from the five 128-bit store facts.      *)
(* ------------------------------------------------------------------------- *)

let P521_LIN_SUB64 = prove
 (`!x:int64. word_subword x (0,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let P521_LIN_BYTES80 = prove
 (`!p s (h0:int64) (l0:int64) (h1:int64) (l1:int64) (h2:int64) (l2:int64)
        (h3:int64) (l3:int64) (h4:int64) (l4:int64).
     read (memory :> bytes128 p) s = word_join h0 l0 /\
     read (memory :> bytes128 (word_add p (word 16))) s = word_join h1 l1 /\
     read (memory :> bytes128 (word_add p (word 32))) s = word_join h2 l2 /\
     read (memory :> bytes128 (word_add p (word 48))) s = word_join h3 l3 /\
     read (memory :> bytes128 (word_add p (word 64))) s = word_join h4 l4
     ==> read (memory :> bytes(p,80)) s =
         bignum_of_wordlist [l0;h0;l1;h1;l2;h2;l3;h3;l4;h4]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(READ_MEMORY_SPLIT_CONV 1)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_LIN_SUB64]) THEN
  REWRITE_TAC[ARITH_RULE `80 = 8 * 10`] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  POP_ASSUM_LIST(MAP_EVERY STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The limb facts of a carried input given by its ten words.                 *)
(* ------------------------------------------------------------------------- *)

let P521_LIN_MOD8 = prove
 (`!n. n MOD 8 = 0 ==> n = 8 * n DIV 8`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `8`] (CONJUNCT2 DIVISION_SIMP)) THEN
  ARITH_TAC);;

let P521_LIN_LIMBS = prove
 (`!a (x0:int64) (x1:int64) (x2:int64) (x3:int64) (x4:int64)
      (x5:int64) (x6:int64) (x7:int64) (x8:int64) (x9:int64).
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9] = a /\
     p521_hyb_carried a
     ==> &(val x0):int = &8 * &(p521_hyb_limb a 0) /\
         &(val x2):int = &8 * &(p521_hyb_limb a 1) /\
         &(val x4):int = &8 * &(p521_hyb_limb a 2) /\
         &(val x6):int = &8 * &(p521_hyb_limb a 3) /\
         &(val x8):int = &8 * &(p521_hyb_limb a 4) /\
         &(val x1):int = &8 * &(p521_hyb_limb a 5) /\
         &(val x3):int = &8 * &(p521_hyb_limb a 6) /\
         &(val x5):int = &8 * &(p521_hyb_limb a 7) /\
         &(val x7):int = &8 * &(p521_hyb_limb a 8) /\
         &(p521_hyb_limb a 0):int < &288230376151711872 /\
         &(p521_hyb_limb a 1):int < &288230376151711808 /\
         &(p521_hyb_limb a 2):int < &288230376151711808 /\
         &(p521_hyb_limb a 3):int < &288230376151711808 /\
         &(p521_hyb_limb a 4):int < &288230376151711808 /\
         &(p521_hyb_limb a 5):int < &288230376151711808 /\
         &(p521_hyb_limb a 6):int < &288230376151711808 /\
         &(p521_hyb_limb a 7):int < &288230376151711808 /\
         &(p521_hyb_limb a 8):int < &144115188075855936`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P521_LIN_CARRIED_EXPAND; p521_hyb_limb] THEN
  CONV_TAC(ONCE_DEPTH_CONV P521_LIN_RWORD_CONV) THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MATCH_MP_TAC P521_LIN_MOD8 THEN FIRST_ASSUM ACCEPT_TAC)));;

let P521_LIN_VAL_INT = prove
 (`!m. &(p521_hyb_val m):int =
       &(p521_hyb_limb m 0) + &2 pow 58 * &(p521_hyb_limb m 1) +
       &2 pow 116 * &(p521_hyb_limb m 2) + &2 pow 174 * &(p521_hyb_limb m 3) +
       &2 pow 232 * &(p521_hyb_limb m 4) + &2 pow 290 * &(p521_hyb_limb m 5) +
       &2 pow 348 * &(p521_hyb_limb m 6) + &2 pow 406 * &(p521_hyb_limb m 7) +
       &2 pow 464 * &(p521_hyb_limb m 8)`,
  REWRITE_TAC[p521_hyb_val; GSYM INT_OF_NUM_CLAUSES]);;

let P521_LIN_CONG_ADJ = INTEGER_RULE
 `!x s t c n:int. (x == s) (mod n) /\ s = t + c * n ==> (x == t) (mod n)`;;

(* ------------------------------------------------------------------------- *)
(* Templates. An output limb k is &8 * v_k, v_k given by a pattern in       *)
(* variables la, lb, ... (bound by ms to the input numbers: limb k of each)  *)
(* and bk (limb k of p_521: 2^58 - 1, or 2^57 - 1 for k = 8).                *)
(* ------------------------------------------------------------------------- *)

let p521_lin_limb m k =
  mk_comb(`(&):num->int`,
          list_mk_comb(`p521_hyb_limb`,[m; mk_small_numeral k]));;

let p521_lin_bias k =
  if k = 8 then `&2 pow 57 - &1:int` else `&2 pow 58 - &1:int`;;

let p521_lin_tmpl pat (ms:(term*term) list) k =
  subst ((p521_lin_bias k,`bk:int`) ::
         map (fun (v,m) -> (p521_lin_limb m k,v)) ms) pat;;

let p521_lin_atoms v =
  find_terms
   (fun t -> match t with
      Comb(Const("int_of_num",_),Comb(Comb(Const("p521_hyb_limb",_),_),_)) ->
        true
    | _ -> false) v;;

let p521_lin_int_of_term t =
  match t with
    Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
      minus_num(dest_numeral n)
  | Comb(Const("int_of_num",_),n) -> dest_numeral n
  | _ -> failwith "p521_lin_int_of_term";;

let p521_lin_mk_int n =
  if n >=/ num 0 then mk_comb(`(&):num->int`,mk_numeral n)
  else mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)));;

(* The multiple c of p_521 in sum_k 2^(58 k) v_k - target (the bias terms). *)

let p521_lin_bias_count vs =
  let p = dest_numeral(rhs(concl p_521)) in
  let value t =
    let z = subst (map (fun a -> (`&0:int`,a)) (p521_lin_atoms t)) t in
    p521_lin_int_of_term(rhs(concl(INT_REDUCE_CONV z))) in
  let tot = itlist2 (fun k v acc -> power_num (num 2) (num(58 * k)) */ value v +/ acc)
                    (0--8) vs (num 0) in
  if mod_num tot p <>/ num 0 then failwith "p521_lin_bias_count: not a multiple"
  else quo_num tot p;;

(* ------------------------------------------------------------------------- *)
(* The closing tactic for one output, applied to a goal                      *)
(*   ?z. read (memory :> bytes(p,80)) s = z /\ p521_hyb_carried z /\        *)
(*       (&(p521_hyb_val z) == target) (mod &p_521)                         *)
(* in a state s with the five bytes128 store facts at p (canonical forms)    *)
(* and, for each input m, bignum_of_wordlist [..] = m and p521_hyb_carried m *)
(* in the assumptions. tmpl k = v_k.                                         *)
(* ------------------------------------------------------------------------- *)

let p521_lin_limb_facts asl =
  let ths = map snd asl in
  let iscar th = match concl th with
      Comb(Const("p521_hyb_carried",_),_) -> true | _ -> false in
  let eqfor m =
    find (fun th -> let c = concl th in
            is_eq c && rhs c = m &&
            (match lhs c with
               Comb(Const("bignum_of_wordlist",_),l) ->
                 length(dest_list l) = 10
             | _ -> false)) ths in
  let facts car =
    CONJUNCTS(MATCH_MP P521_LIN_LIMBS (CONJ (eqfor(rand(concl car))) car)) in
  let all = List.concat(mapfilter facts (filter iscar ths)) in
  partition (is_eq o concl) all;;

let p521_lin_arith tm =
  prove(tm, CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let P521_LIN_LANE_RULE (eqs,bnds) v x =
  let stops = map (fun th -> rand(rand(lhs(concl th)))) eqs in
  let th1 = p521_lin_mc_stop stops x in
  let th2 = CONV_RULE(RATOR_CONV(RAND_CONV(PURE_REWRITE_CONV eqs))) th1 in
  let e = rand(rator(concl th2)) in
  let v8 = mk_comb(mk_comb(`( * ):int->int->int`,`&8:int`),v) in
  let eqv = p521_lin_arith(mk_eq(e,v8)) in
  let th3 = CONV_RULE(RATOR_CONV(RAND_CONV(K eqv))) th2 in
  let atoms = p521_lin_atoms v in
  let hyps = filter (fun th -> mem (lhand(concl th)) atoms) bnds @
             map (fun a -> SPEC (rand a) INT_POS) atoms in
  let bgoal = subst [v8,`w:int`] `&0 <= (w:int) /\ (w:int) < &2 pow 64` in
  let bth =
    if hyps = [] then p521_lin_arith bgoal else
    MP (p521_lin_arith(mk_imp(list_mk_conj(map concl hyps),bgoal)))
       (end_itlist CONJ hyps) in
  MATCH_MP P521_LIN_MC_EQ (CONJ th3 bth);;

let p521_lin_mem_th asl p s =
  let lem = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                     (SPECL [p;s] P521_LIN_BYTES80) in
  let hs = conjuncts(lhand(snd(strip_forall(concl lem)))) in
  let fact h =
    let l = lhs h in
    try find (fun th -> let c = concl th in is_eq c && lhs c = l) (map snd asl)
    with Failure _ -> failwith ("p521_lin_mem_th: no fact for " ^
                                string_of_term l) in
  MATCH_MP lem (end_itlist CONJ (map fact hs));;

(* The rule: from the store facts of output p in state s (in asl), the     *)
(* limb facts of the inputs (from asl, plus extra = (eqs,bounds)), the       *)
(* template and the target, the pair of theorems                             *)
(*   |- read (memory :> bytes(p,80)) s = z                                   *)
(*   |- p521_hyb_carried z /\ (&(p521_hyb_val z) == target) (mod &p_521)     *)

let P521_LIN_OUT_RULE (asl,(xeqs,xbnds)) p s tmpl tgt =
  let mth = p521_lin_mem_th asl p s in
  let zt = rand(concl mth) in
  let pat = mk_list(p521_lin_carry8_words p521_lin_carry8_xs,`:int64`) in
  let _,tinst,_ = term_match [] pat (rand zt) in
  let xvals = map (fun v -> rev_assoc v tinst) p521_lin_carry8_xs in
  let eqs,bnds = p521_lin_limb_facts asl in
  let facts = (xeqs @ eqs, xbnds @ bnds) in
  let vs = map tmpl (0--8) in
  let lanes = map (fun k -> P521_LIN_LANE_RULE facts (el k vs)
                              (el (p521_lin_rword k) xvals)) (0--8) in
  let cth = MP (SPECL (xvals @ vs) P521_LIN_CARRY8) (end_itlist CONJ lanes) in
  let sum = rand(rator(rand(concl cth))) in
  let c = p521_lin_mk_int(p521_lin_bias_count vs) in
  let rhs_tm = mk_comb(mk_comb(`(+):int->int->int`,tgt),
                       mk_comb(mk_comb(`( * ):int->int->int`,c),`&p_521:int`)) in
  let eqst = prove(mk_eq(sum,rhs_tm),
                   REWRITE_TAC[P521_LIN_VAL_INT; p_521] THEN
                   CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC) in
  let fth = MATCH_MP P521_LIN_CONG_ADJ (CONJ (CONJUNCT2 cth) eqst) in
  mth,CONJ (CONJUNCT1 cth) fth;;

(* The parts p, s, target of an output goal                                  *)
(*   ?z. read (memory :> bytes(p,80)) s = z /\ p521_hyb_carried z /\        *)
(*       (&(p521_hyb_val z) == target) (mod &p_521)                          *)

let p521_lin_out_parts w =
  let _,bod = dest_exists w in
  let rd = lhs(lhand bod) in
  lhand(rand(rand(rand(rator rd)))),rand rd,rand(rator(rand(rand bod)));;

let P521_LIN_OUT_TAC tmpl : tactic = fun (asl,w) ->
  let p,s,tgt = p521_lin_out_parts w in
  let mth,th = P521_LIN_OUT_RULE (asl,([],[])) p s tmpl tgt in
  (EXISTS_TAC (rand(concl mth)) THEN CONJ_TAC THENL
    [ACCEPT_TAC mth; ACCEPT_TAC th]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Several outputs: (?u. ..) /\ (?v. ..) /\ ...                               *)
(* ------------------------------------------------------------------------- *)

let rec P521_LIN_OUTS_TAC tmpls =
  match tmpls with
    [] -> ALL_TAC
  | [t] -> P521_LIN_OUT_TAC t
  | t::ts -> CONJ_TAC THENL [P521_LIN_OUT_TAC t; P521_LIN_OUTS_TAC ts];;

(* The whole proof of a straight-line lin with register-addressed inputs.   *)

let P521_LIN_PROOF_TAC execth (inputs:(string*term) list) n tmpls =
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (pfx,p) -> P521_LIN_INPUT_TAC pfx p) inputs THEN
  ARM_STEPS_TAC execth (1--n) THEN
  P521_LIN_CANON_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P521_LIN_OUTS_TAC tmpls;;

(* ========================================================================= *)
(* The kp_vlin_* routines (register-addressed R-form inputs and outputs).    *)
(* ========================================================================= *)

let P521_HYB_KP_VLIN_ADD_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_vlin_add_mc;;
let P521_HYB_KP_VLIN_SUB_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_vlin_sub_mc;;
let P521_HYB_KP_VLIN_NEG_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_vlin_neg_mc;;
let P521_HYB_KP_VLIN_UV0_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_vlin_uv0_mc;;
let P521_HYB_KP_VLIN_24_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_vlin_24_mc;;

(* [X4] := [X0] + [X1] *)

let P521_HYB_KP_VLIN_ADD_CORRECT = prove
 (`!pa pb pz a b pc returnaddress.
     nonoverlapping (word pc,156) (pz,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_add_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X1 s = pb /\ read X4 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               read (memory :> bytes(pb,80)) s = b /\
               p521_hyb_carried a /\ p521_hyb_carried b)
          (\s. read PC s = returnaddress /\
               ?z. read (memory :> bytes(pz,80)) s = z /\
                   p521_hyb_carried z /\
                   (&(p521_hyb_val z):int ==
                    &(p521_hyb_val a) + &(p521_hyb_val b)) (mod &p_521))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_VLIN_ADD_EXEC
   ["a_",`pa:int64`; "b_",`pb:int64`] 39
   [p521_lin_tmpl `la + lb:int` [`la:int`,`a:num`; `lb:int`,`b:num`]]);;

(* [X4] := [X0] - [X1] + 2 * p_521 *)

let P521_HYB_KP_VLIN_SUB_CORRECT = prove
 (`!pa pb pz a b pc returnaddress.
     nonoverlapping (word pc,184) (pz,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_sub_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X1 s = pb /\ read X4 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               read (memory :> bytes(pb,80)) s = b /\
               p521_hyb_carried a /\ p521_hyb_carried b)
          (\s. read PC s = returnaddress /\
               ?z. read (memory :> bytes(pz,80)) s = z /\
                   p521_hyb_carried z /\
                   (&(p521_hyb_val z):int ==
                    &(p521_hyb_val a) - &(p521_hyb_val b)) (mod &p_521))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_VLIN_SUB_EXEC
   ["a_",`pa:int64`; "b_",`pb:int64`] 46
   [p521_lin_tmpl `la - lb + &2 * bk:int` [`la:int`,`a:num`; `lb:int`,`b:num`]]);;

(* [X4] := 2 * p_521 - [X0] *)

let P521_HYB_KP_VLIN_NEG_CORRECT = prove
 (`!pa pz a pc returnaddress.
     nonoverlapping (word pc,144) (pz,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_neg_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X4 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               p521_hyb_carried a)
          (\s. read PC s = returnaddress /\
               ?z. read (memory :> bytes(pz,80)) s = z /\
                   p521_hyb_carried z /\
                   (&(p521_hyb_val z):int == -- &(p521_hyb_val a)) (mod &p_521))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_VLIN_NEG_EXEC ["a_",`pa:int64`] 36
   [p521_lin_tmpl `&2 * bk - la:int` [`la:int`,`a:num`]]);;

(* [X4] := 3 * [X0] + 3 * [X1], then [X5] := [X0] - [X1] + 2 * p_521 *)

let P521_HYB_KP_VLIN_UV0_CORRECT = prove
 (`!pa pb pu pv a b pc returnaddress.
     nonoverlapping (word pc,416) (pu,80) /\
     nonoverlapping (word pc,416) (pv,80) /\
     nonoverlapping (pu,80) (pa,80) /\ nonoverlapping (pu,80) (pb,80) /\
     nonoverlapping (pu,80) (pv,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_uv0_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X1 s = pb /\
               read X4 s = pu /\ read X5 s = pv /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               read (memory :> bytes(pb,80)) s = b /\
               p521_hyb_carried a /\ p521_hyb_carried b)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(pu,80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int ==
                     &3 * &(p521_hyb_val a) + &3 * &(p521_hyb_val b)) (mod &p_521)) /\
               (?v. read (memory :> bytes(pv,80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int ==
                     &(p521_hyb_val a) - &(p521_hyb_val b)) (mod &p_521)))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_VLIN_UV0_EXEC
   ["a_",`pa:int64`; "b_",`pb:int64`] 104
   [p521_lin_tmpl `&3 * la + &3 * lb:int` [`la:int`,`a:num`; `lb:int`,`b:num`];
    p521_lin_tmpl `la - lb + &2 * bk:int` [`la:int`,`a:num`; `lb:int`,`b:num`]]);;

(* [X4] := 2 * [X0], then [X4 + 80] := 4 * [X0] *)

let P521_HYB_KP_VLIN_24_CORRECT = prove
 (`!pa pz a pc returnaddress.
     nonoverlapping (word pc,268) (pz,160) /\ nonoverlapping (pz,80) (pa,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_24_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X4 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               p521_hyb_carried a)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(pz,80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int == &2 * &(p521_hyb_val a)) (mod &p_521)) /\
               (?v. read (memory :> bytes(word_add pz (word 80),80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int == &4 * &(p521_hyb_val a)) (mod &p_521)))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,160)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_VLIN_24_EXEC ["a_",`pa:int64`] 67
   [p521_lin_tmpl `&2 * la:int` [`la:int`,`a:num`];
    p521_lin_tmpl `&4 * la:int` [`la:int`,`a:num`]]);;

(* ========================================================================= *)
(* kp_lin_uv and cb_lin_bf (two register-addressed outputs).                 *)
(* ========================================================================= *)

let P521_HYB_KP_LIN_UV_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_lin_uv_mc;;
let P521_HYB_CB_LIN_BF_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_lin_bf_mc;;

(* [X4] := [X0] + [X1], [X5] := [X0] + [X3] - [X1] + 2 * p_521 (all loads   *)
(* first, then the stores to X5 and X4).                                     *)

let P521_HYB_KP_LIN_UV_CORRECT = prove
 (`!pd pn pl pu pv d n l pc returnaddress.
     nonoverlapping (word pc,304) (pu,80) /\
     nonoverlapping (word pc,304) (pv,80) /\
     nonoverlapping (pu,80) (pv,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_lin_uv_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pd /\ read X1 s = pn /\ read X3 s = pl /\
               read X4 s = pu /\ read X5 s = pv /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pd,80)) s = d /\
               read (memory :> bytes(pn,80)) s = n /\
               read (memory :> bytes(pl,80)) s = l /\
               p521_hyb_carried d /\ p521_hyb_carried n /\ p521_hyb_carried l)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(pu,80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int ==
                     &(p521_hyb_val d) + &(p521_hyb_val n)) (mod &p_521)) /\
               (?v. read (memory :> bytes(pv,80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int ==
                     &(p521_hyb_val d) + &(p521_hyb_val l) - &(p521_hyb_val n))
                    (mod &p_521)))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                      Q17; Q18; Q19; Q20; Q21] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_KP_LIN_UV_EXEC
   ["d_",`pd:int64`; "n_",`pn:int64`; "l_",`pl:int64`] 76
   [p521_lin_tmpl `ld + ln:int` [`ld:int`,`d:num`; `ln:int`,`n:num`];
    p521_lin_tmpl `ld + ll - ln + &2 * bk:int`
     [`ld:int`,`d:num`; `ln:int`,`n:num`; `ll:int`,`l:num`]]);;

(* [X4] := [X0] + [X1], [X5] := [X0] - [X1] + 2 * p_521 (all loads first,   *)
(* then the stores to X4 and X5).                                            *)

let P521_HYB_CB_LIN_BF_CORRECT = prove
 (`!pa pb pu pv a b pc returnaddress.
     nonoverlapping (word pc,272) (pu,80) /\
     nonoverlapping (word pc,272) (pv,80) /\
     nonoverlapping (pu,80) (pv,80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lin_bf_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X1 s = pb /\
               read X4 s = pu /\ read X5 s = pv /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pa,80)) s = a /\
               read (memory :> bytes(pb,80)) s = b /\
               p521_hyb_carried a /\ p521_hyb_carried b)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(pu,80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int ==
                     &(p521_hyb_val a) + &(p521_hyb_val b)) (mod &p_521)) /\
               (?v. read (memory :> bytes(pv,80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int ==
                     &(p521_hyb_val a) - &(p521_hyb_val b)) (mod &p_521)))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  P521_LIN_PROOF_TAC P521_HYB_CB_LIN_BF_EXEC
   ["a_",`pa:int64`; "b_",`pb:int64`] 68
   [p521_lin_tmpl `la + lb:int` [`la:int`,`a:num`; `lb:int`,`b:num`];
    p521_lin_tmpl `la - lb + &2 * bk:int` [`la:int`,`a:num`; `lb:int`,`b:num`]]);;

(* ========================================================================= *)
(* cb_lin1: [X4] := ([X0] ushl SA) + ([X1] xor MB) + K, driven by a         *)
(* 64-byte coefficient record at X3 (lane pairs SA, MB, K, K3).              *)
(* ========================================================================= *)

let P521_HYB_CB_LIN1_EXEC = ARM_MK_EXEC_RULE p521_hyb_cb_lin1_mc;;

(* The records: shift sh (<= 2) and negate flag ng. K and K3 are 8 * 2p     *)
(* plus 1 (the +1 completes the "xor all ones" negation).                     *)

let p521_lins_cb_lin1_record = new_definition
 `p521_lins_cb_lin1_record sh ng =
    bignum_of_wordlist
     [word sh:int64; word sh;
      word(if ng then 18446744073709551615 else 0);
      word(if ng then 18446744073709551615 else 0);
      word(if ng then 4611686018427387889 else 0);
      word(if ng then 4611686018427387889 else 0);
      word(if ng then 4611686018427387889 else 0);
      word(if ng then 2305843009213693937 else 0)]`;;

(* The five records in the rodata (add, sub, dsub, dbl, quad) as numerals.  *)

let P521_LINS_CB_LIN1_RECORDS = prove
 (`p521_lins_cb_lin1_record 0 F = 0 /\
   p521_lins_cb_lin1_record 0 T =
     bignum_of_wordlist
      [word 0; word 0; word 18446744073709551615; word 18446744073709551615;
       word 4611686018427387889; word 4611686018427387889;
       word 4611686018427387889; word 2305843009213693937] /\
   p521_lins_cb_lin1_record 1 T =
     bignum_of_wordlist
      [word 1; word 1; word 18446744073709551615; word 18446744073709551615;
       word 4611686018427387889; word 4611686018427387889;
       word 4611686018427387889; word 2305843009213693937] /\
   p521_lins_cb_lin1_record 1 F = bignum_of_wordlist [word 1:int64; word 1] /\
   p521_lins_cb_lin1_record 2 F = bignum_of_wordlist [word 2:int64; word 2]`,
  REWRITE_TAC[p521_lins_cb_lin1_record; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* The four vectors of a 64-byte record.                                     *)

let P521_LIN_REC64 = prove
 (`!p s (w0:int64) (w1:int64) (w2:int64) (w3:int64) (w4:int64) (w5:int64)
        (w6:int64) (w7:int64).
     read (memory :> bytes(p,64)) s =
       bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7]
     ==> read (memory :> bytes128 p) s = word_join w1 w0 /\
         read (memory :> bytes128 (word_add p (word 16))) s = word_join w3 w2 /\
         read (memory :> bytes128 (word_add p (word 32))) s = word_join w5 w4 /\
         read (memory :> bytes128 (word_add p (word 48))) s = word_join w7 w6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `64 = 8 * 8`] THEN
  CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV(READ_MEMORY_MERGE_CONV 1)) THEN
  ASM_REWRITE_TAC[]);;

let P521_HYB_CB_LIN1_CORRECT = prove
 (`!pr pa pb pz sh ng a b pc returnaddress.
     nonoverlapping (word pc,208) (pz,80) /\ sh <= 2
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lin1_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X0 s = pa /\ read X1 s = pb /\ read X3 s = pr /\
               read X4 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(pr,64)) s = p521_lins_cb_lin1_record sh ng /\
               read (memory :> bytes(pa,80)) s = a /\
               read (memory :> bytes(pb,80)) s = b /\
               p521_hyb_carried a /\ p521_hyb_carried b)
          (\s. read PC s = returnaddress /\
               ?z. read (memory :> bytes(pz,80)) s = z /\
                   p521_hyb_carried z /\
                   (&(p521_hyb_val z):int ==
                    &2 pow sh * &(p521_hyb_val a) +
                    (if ng then -- &(p521_hyb_val b) else &(p521_hyb_val b)))
                   (mod &p_521))
          (MAYCHANGE [PC] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13] ,,
           MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  REWRITE_TAC[ARITH_RULE `sh <= 2 <=> sh = 0 \/ sh = 1 \/ sh = 2`] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  BOOL_CASES_TAC `ng:bool` THEN
  REWRITE_TAC[p521_lins_cb_lin1_record] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_POW_CONV) THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term ((=) `bytes(pr:int64,64)`)) (concl th)
    then STRIP_ASSUME_TAC
          (CONV_RULE WORD_REDUCE_CONV (MATCH_MP P521_LIN_REC64 th))
    else NO_TAC) THEN
  P521_LIN_INPUT_TAC "a_" `pa:int64` THEN
  P521_LIN_INPUT_TAC "b_" `pb:int64` THEN
  ARM_STEPS_TAC P521_HYB_CB_LIN1_EXEC (1--52) THEN
  P521_LIN_CANON_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) ->
    let tgt = rand(rator(rand(rand(snd(dest_exists w))))) in
    let neg = can (find_term ((=) `(--):int->int`)) tgt in
    let sh = if can (find_term ((=) `&4:int`)) tgt then `&4:int`
             else if can (find_term ((=) `&2:int`)) tgt then `&2:int`
             else `&1:int` in
    let pat = if neg then `sa * la + &2 * bk - lb:int` else `sa * la + lb:int` in
    P521_LIN_OUT_TAC
     (p521_lin_tmpl (subst [sh,`sa:int`] pat)
       [`la:int`,`a:num`; `lb:int`,`b:num`])));;

(* ========================================================================= *)
(* kp_linA and kp_linB: inputs and outputs at fixed offsets from SP (the     *)
(* frames of the CT kP and the dmul agree there).                            *)
(* ========================================================================= *)

let P521_HYB_KP_LINA_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_linA_mc;;
let P521_HYB_KP_LINB_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_linB_mc;;

let P521_LIN_CONG_CHAIN = INTEGER_RULE
 `!x y c t u n:int.
    (x == y + c) (mod n) /\ (y == t) (mod n) /\ t + c = u ==> (x == u) (mod n)`;;

(* E := [sp+3104] - [sp+3184] - 3 * [sp+3264] + 5p -> [sp+3424];            *)
(* [sp+3184] - [sp+2944] + 2p -> [sp+3584]; E (reloaded) + [sp+3264] ->     *)
(* [sp+1744]. (E = rr - J - 3W, P2 = J - r, X = E + W.)                     *)

let P521_HYB_KP_LINA_CORRECT = prove
 (`!stackpointer a b c e pc returnaddress.
     nonoverlapping (word pc,652) (word_add stackpointer (word 3424),80) /\
     nonoverlapping (word pc,652) (word_add stackpointer (word 3584),80) /\
     nonoverlapping (word pc,652) (word_add stackpointer (word 1744),80)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_linA_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(word_add stackpointer (word 3104),80)) s = a /\
               read (memory :> bytes(word_add stackpointer (word 3184),80)) s = b /\
               read (memory :> bytes(word_add stackpointer (word 3264),80)) s = c /\
               read (memory :> bytes(word_add stackpointer (word 2944),80)) s = e /\
               p521_hyb_carried a /\ p521_hyb_carried b /\
               p521_hyb_carried c /\ p521_hyb_carried e)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(word_add stackpointer (word 3424),80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int ==
                     &(p521_hyb_val a) - &(p521_hyb_val b) - &3 * &(p521_hyb_val c))
                    (mod &p_521)) /\
               (?v. read (memory :> bytes(word_add stackpointer (word 3584),80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int ==
                     &(p521_hyb_val b) - &(p521_hyb_val e)) (mod &p_521)) /\
               (?w. read (memory :> bytes(word_add stackpointer (word 1744),80)) s = w /\
                    p521_hyb_carried w /\
                    (&(p521_hyb_val w):int ==
                     &(p521_hyb_val a) - &(p521_hyb_val b) - &2 * &(p521_hyb_val c))
                    (mod &p_521)))
          (MAYCHANGE [PC; X9; X10; X11] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 3424),80);
                      memory :> bytes(word_add stackpointer (word 3584),80);
                      memory :> bytes(word_add stackpointer (word 1744),80)])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  P521_LIN_INPUT_TAC "a_" `word_add stackpointer (word 3104):int64` THEN
  P521_LIN_INPUT_TAC "b_" `word_add stackpointer (word 3184):int64` THEN
  P521_LIN_INPUT_TAC "c_" `word_add stackpointer (word 3264):int64` THEN
  P521_LIN_INPUT_TAC "e_" `word_add stackpointer (word 2944):int64` THEN
  (* E is stored by step 73; settle it and replace its words by atoms t_i *)
  ARM_STEPS_TAC P521_HYB_KP_LINA_EXEC (1--73) THEN
  P521_LIN_CANON_TAC THEN
  SUBGOAL_THEN
   `?t. read (memory :> bytes(word_add stackpointer (word 3424),80)) s73 = t /\
        p521_hyb_carried t /\
        (&(p521_hyb_val t):int ==
         &(p521_hyb_val a) - &(p521_hyb_val b) - &3 * &(p521_hyb_val c))
        (mod &p_521)`
  (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THENL
   [P521_LIN_OUT_TAC
     (p521_lin_tmpl `la - lb - &3 * lc + &5 * bk:int`
        [`la:int`,`a:num`; `lb:int`,`b:num`; `lc:int`,`c:num`]);
    ALL_TAC] THEN
  P521_LIN_DROP_TAC `word_add stackpointer (word 3424):int64` `s73:armstate` THEN
  P521_LIN_INPUT_AT_TAC "t_" `word_add stackpointer (word 3424):int64`
   `s73:armstate` THEN
  ARM_STEPS_TAC P521_HYB_KP_LINA_EXEC (74--163) THEN
  P521_LIN_CANON_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      let rd = lhs w in
      let p = lhand(rand(rand(rand(rator rd)))) and s = rand rd in
      let mth = p521_lin_mem_th asl p s in
      ACCEPT_TAC(TRANS mth (find (fun th -> let c = concl th in
          is_eq c && lhs c = rand(concl mth) && rhs c = `t:num`)
          (map snd asl))));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [P521_LIN_OUT_TAC
     (p521_lin_tmpl `lb - le + &2 * bk:int` [`lb:int`,`b:num`; `le:int`,`e:num`]);
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let p,s,tgt = p521_lin_out_parts w in
    let mth,th' = P521_LIN_OUT_RULE (asl,([],[])) p s
      (p521_lin_tmpl `lt + lc:int` [`lt:int`,`t:num`; `lc:int`,`c:num`])
      `&(p521_hyb_val t) + &(p521_hyb_val c):int` in
    let cth = find (fun th -> try lhand(rator(concl th)) =
                                  `&(p521_hyb_val t):int`
                              with Failure _ -> false) (map snd asl) in
    let t1 = rand(rator(concl cth)) in
    let eq3 = INT_ARITH(mk_eq(mk_comb(mk_comb(`(+):int->int->int`,t1),
                                      `&(p521_hyb_val c):int`),tgt)) in
    let th = MATCH_MP P521_LIN_CONG_CHAIN
               (CONJ (CONJUNCT2 th') (CONJ cth eq3)) in
    EXISTS_TAC (rand(concl mth)) THEN CONJ_TAC THENL
     [ACCEPT_TAC mth; ACCEPT_TAC(CONJ (CONJUNCT1 th') th)]));;

(* [sp+3424] - [sp+1904] + 2p -> [sp+2064];                                  *)
(* [sp+3424] + [sp+1904] - [sp+2944] + 2p -> [sp+2144].                      *)
(* (U'' = E - N'', V'' = E + N'' - r.)                                        *)

let P521_HYB_KP_LINB_CORRECT = prove
 (`!stackpointer x y w pc returnaddress.
     nonoverlapping (word pc,432) (word_add stackpointer (word 2064),160)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_linB_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               read (memory :> bytes(word_add stackpointer (word 3424),80)) s = x /\
               read (memory :> bytes(word_add stackpointer (word 1904),80)) s = y /\
               read (memory :> bytes(word_add stackpointer (word 2944),80)) s = w /\
               p521_hyb_carried x /\ p521_hyb_carried y /\ p521_hyb_carried w)
          (\s. read PC s = returnaddress /\
               (?u. read (memory :> bytes(word_add stackpointer (word 2064),80)) s = u /\
                    p521_hyb_carried u /\
                    (&(p521_hyb_val u):int ==
                     &(p521_hyb_val x) - &(p521_hyb_val y)) (mod &p_521)) /\
               (?v. read (memory :> bytes(word_add stackpointer (word 2144),80)) s = v /\
                    p521_hyb_carried v /\
                    (&(p521_hyb_val v):int ==
                     &(p521_hyb_val x) + &(p521_hyb_val y) - &(p521_hyb_val w))
                    (mod &p_521)))
          (MAYCHANGE [PC; X9; X10; X11] ,,
           MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 2064),160)])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  P521_LIN_INPUT_TAC "x_" `word_add stackpointer (word 3424):int64` THEN
  P521_LIN_INPUT_TAC "y_" `word_add stackpointer (word 1904):int64` THEN
  P521_LIN_INPUT_TAC "w_" `word_add stackpointer (word 2944):int64` THEN
  ARM_STEPS_TAC P521_HYB_KP_LINB_EXEC (1--108) THEN
  P521_LIN_CANON_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P521_LIN_OUTS_TAC
   [p521_lin_tmpl `lx - ly + &2 * bk:int` [`lx:int`,`x:num`; `ly:int`,`y:num`];
    p521_lin_tmpl `lx + ly - lw + &2 * bk:int`
      [`lx:int`,`x:num`; `ly:int`,`y:num`; `lw:int`,`w:num`]]);;

(* ========================================================================= *)
(* kp_lookup: constant-time selection of entry ix of a 32-entry table        *)
(* (stride 320 bytes, x R-form at +0, n R-form at +80), with n negated       *)
(* (2 * p_521 - n, carried) when ng = 1.                                     *)
(* ========================================================================= *)

let P521_HYB_KP_LOOKUP_EXEC = ARM_MK_EXEC_RULE p521_hyb_kp_lookup_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The cmeq mask of iteration i, as the simulator gives it.                  *)

let P521_LOOKUP_MASK = prove
 (`!ix:int64 i.
     i < 32
     ==> word_join
          (word_neg (word (bitval
             (word_subword (word_join ix ix:int128) (64,64):int64 =
              word_subword (word_join (word i:int64) (word i:int64):int128)
                           (64,64)))):int64)
          (word_neg (word (bitval
             (word_subword (word_join ix ix:int128) (0,64):int64 =
              word_subword (word_join (word i:int64) (word i:int64):int128)
                           (0,64)))):int64):int128 =
         if val ix = i then word 340282366920938463463374607431768211455
         else word 0`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  SUBGOAL_THEN `(ix:int64 = word i) <=> val ix = i` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `i < 32` THEN ARITH_TAC;
      REWRITE_TAC[]];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV]);;

(* bit with an all-zero or all-one mask.                                     *)

let P521_LOOKUP_SIMP = prove
 (`(!x:int128. word_or (word 0) x = x) /\ (!x:int128. word_or x (word 0) = x) /\
   (!x:int128. word_and (word 0) x = word 0) /\
   (!x:int128. word_and x (word 0) = word 0) /\
   (!x:int128. word_and x (word 340282366920938463463374607431768211455) = x) /\
   (!x:int128. word_and (word 340282366920938463463374607431768211455) x = x) /\
   word_not (word 0):int128 = word 340282366920938463463374607431768211455 /\
   word_not (word 340282366920938463463374607431768211455):int128 = word 0`,
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN CONV_TAC WORD_BLAST);;

let P521_LOOKUP_DIGITS = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:int64 m.
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9] = m
     ==> word(bigdigit m 0) = x0 /\ word(bigdigit m 1) = x1 /\
         word(bigdigit m 2) = x2 /\ word(bigdigit m 3) = x3 /\
         word(bigdigit m 4) = x4 /\ word(bigdigit m 5) = x5 /\
         word(bigdigit m 6) = x6 /\ word(bigdigit m 7) = x7 /\
         word(bigdigit m 8) = x8 /\ word(bigdigit m 9) = x9`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_VAL]);;

(* The loop counter X15 and the flag.                                        *)

let P521_LOOKUP_CTR = prove
 (`!i. i < 32 ==> word_sub (word (32 - i)) (word 1):int64 = word (32 - (i + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `32 - i = (32 - (i + 1)) + 1` SUBST1_TAC THENL
   [UNDISCH_TAC `i < 32` THEN ARITH_TAC;
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let P521_LOOKUP_ZF = prove
 (`!i. i < 32
       ==> (val (word_sub (word (32 - i)) (word 1):int64) = 0 <=> i + 1 = 32)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_LOOKUP_CTR] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(32 - (i + 1)) MOD 2 EXP 64 = 32 - (i + 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC;
    UNDISCH_TAC `i < 32` THEN ARITH_TAC]);;

(* The lane counter Q17 (sub v17, v17, v18 with v18 all ones).              *)

let P521_LOOKUP_INC = prove
 (`!x:int64. word_sub x (word 18446744073709551615) = word_add x (word 1)`,
  CONV_TAC WORD_BLAST);;

let P521_LOOKUP_Q17 = prove
 (`!i. word_join
        (word_sub (word_subword (word_join (word i:int64) (word i:int64):int128)
                                (64,64))
                  (word 18446744073709551615):int64)
        (word_sub (word_subword (word_join (word i:int64) (word i:int64):int128)
                                (0,64))
                  (word 18446744073709551615):int64):int128 =
       word_join (word (i + 1):int64) (word (i + 1):int64)`,
  GEN_TAC THEN CONV_TAC(LAND_CONV(DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
  REWRITE_TAC[P521_LOOKUP_INC; WORD_ADD]);;

let P521_LOOKUP_LT = ARITH_RULE `!a b. a < b + 1 <=> a = b \/ a < b`;;

let P521_LOOKUP_NG = prove
 (`!x:int64. val x < 2 ==> x = word 0 \/ x = word 1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* Rewrite the cmeq result in the current state to the all-ones or the zero *)
(* constant, using i < 32 and the case fact val ix = i or ~(val ix = i).     *)

let P521_LOOKUP_MASK_TAC : tactic = fun (asl,w) ->
  let ths = map snd asl in
  let ilt = find (fun th -> concl th = `i < 32`) ths in
  let cth = find (fun th -> let c = concl th in
                   c = `val(ix:int64) = i` || c = `~(val(ix:int64) = i)`) ths in
  let mth = MATCH_MP P521_LOOKUP_MASK ilt in
  let q19 = mk_comb(`read Q19`,rand w) in
  RULE_ASSUM_TAC (fun th ->
    try if lhs(concl th) = q19 then REWRITE_RULE[cth] (ONCE_REWRITE_RULE[mth] th)
        else th
    with Failure _ -> th) (asl,w);;

(* Drop all memory facts (there are no loads after the loop).                *)

let P521_LOOKUP_DROPMEM_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> can (find_term ((=) `memory`)) (concl th))));;

(* Goal read (memory :> bytes(p,80)) s = m, from the five store facts at p  *)
(* and an assumption bignum_of_wordlist [..] = m with the stored words.      *)

let P521_LOOKUP_COPY_TAC : tactic = fun (asl,w) ->
  let l = lhs w in
  let s = rand l and p = lhand(rand(rand(rand(rator l)))) in
  let mth = p521_lin_mem_th asl p s in
  let bth = find (fun th -> concl th = mk_eq(rand(concl mth),rhs w))
                 (map snd asl) in
  ACCEPT_TAC (TRANS mth bth) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant: after i iterations, the accumulators Q5-Q9 (x) and   *)
(* Q10-Q14 (n) hold entry ix if ix < i and zero otherwise.                   *)
(* ------------------------------------------------------------------------- *)

let p521_lookup_acc q tab j =
  let reg = mk_const("Q"^string_of_int q,[]) in
  let dig k = subst [mk_small_numeral k,`k:num`; tab,`t:num->num`]
                 `word(bigdigit (t(val(ix:int64))) k):int64` in
  let v = mk_comb(mk_comb(`word_join:int64->int64->int128`,dig(2*j+1)),dig(2*j)) in
  subst [reg,`r:(armstate,int128)component`; v,`v:int128`]
   `read (r:(armstate,int128)component) (s:armstate) =
    (if val(ix:int64) < (i:num) then (v:int128) else word 0)`;;

let p521_lookup_inv =
  let accs = map (fun j -> p521_lookup_acc (5+j) `tabx:num->num` j) (0--4) @
             map (fun j -> p521_lookup_acc (10+j) `tabn:num->num` j) (0--4) in
  let base = `read X9 s = word_add ptab (word(320 * i)) /\
              read X15 s = word(32 - i) /\
              read X12 s = ix /\ read X13 s = ng /\ read X14 s = pz /\
              read X30 s = returnaddress /\
              read Q16 s = word_join ix ix /\
              read Q17 s = word_join (word i:int64) (word i:int64) /\
              read Q18 s = word 340282366920938463463374607431768211455 /\
              read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
              read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
              read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
              (!i. i < 32
                   ==> read (memory :> bytes(word_add ptab (word(320 * i)),80)) s =
                       tabx i /\
                       read (memory :> bytes(word_add ptab (word(320 * i + 80)),80)) s =
                       tabn i) /\
              val(ix:int64) < 32 /\ val(ng:int64) < 2 /\
              p521_hyb_carried (tabn (val ix))` in
  let body = list_mk_conj(conjuncts base @ accs) in
  list_mk_abs([`i:num`;`s:armstate`],
              mk_conj(body,`read ZF s <=> i = 32`));;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                               *)
(* ------------------------------------------------------------------------- *)

let P521_HYB_KP_LOOKUP_CORRECT = prove
 (`!ptab ix ng pz tabx tabn pc returnaddress.
     nonoverlapping (word pc,304) (pz,160)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_lookup_mc /\
               read PC s = word pc /\ read X30 s = returnaddress /\
               read X9 s = ptab /\ read X12 s = ix /\ read X13 s = ng /\
               read X14 s = pz /\
               read Q28 s = word 0xffffffffffffffc7ffffffffffffffc6 /\
               read Q30 s = word 0x01ffffffffffffff03ffffffffffffff /\
               read Q31 s = word 0x03ffffffffffffff03ffffffffffffff /\
               (!i. i < 32
                    ==> read (memory :> bytes(word_add ptab (word(320 * i)),80)) s =
                        tabx i /\
                        read (memory :> bytes(word_add ptab (word(320 * i + 80)),80)) s =
                        tabn i) /\
               val ix < 32 /\ val ng < 2 /\ p521_hyb_carried (tabn (val ix)))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes(pz,80)) s = tabx (val ix) /\
               ?n. read (memory :> bytes(word_add pz (word 80),80)) s = n /\
                   p521_hyb_carried n /\
                   (if val ng = 0 then n = tabn (val ix)
                    else (&(p521_hyb_val n):int ==
                          -- &(p521_hyb_val (tabn (val ix)))) (mod &p_521)))
          (MAYCHANGE [PC; X9; X13; X15] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(pz,160)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_PUP_TAC `32` `pc + 56` `pc + 136` p521_lookup_inv THEN
  REPEAT CONJ_TAC THENL
   [(* 32 <> 0 *)
    CONV_TAC NUM_REDUCE_CONV;

    (* Initialization: 14 instructions. *)
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P521_HYB_KP_LOOKUP_EXEC (1--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; SUB_0; WORD_ADD_0; CONJUNCT1 LT] THEN
    CONV_TAC WORD_REDUCE_CONV;

    (* One iteration (20 instructions), cases ix = i and ix <> i. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD; WORD_ADD_ASSOC] o
      check (fun th -> rand(concl th) = `(tabn:num->num) i`)) THEN
    FIRST_X_ASSUM(MP_TAC o
      check (fun th -> rand(concl th) = `(tabx:num->num) i`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> lhs(concl th) = `read X9 s0`)) THEN
    ABBREV_TAC `qx = word_add (ptab:int64) (word (320 * i))` THEN
    REPEAT DISCH_TAC THEN
    P521_LIN_INPUT_AT_TAC "x_" `qx:int64` `s0:armstate` THEN
    P521_LIN_INPUT_AT_TAC "n_" `word_add qx (word 80):int64` `s0:armstate` THEN
    ASM_CASES_TAC `val(ix:int64) = i` THEN
    ARM_STEPS_TAC P521_HYB_KP_LOOKUP_EXEC (1--1) THEN P521_LOOKUP_MASK_TAC THEN
    ARM_STEPS_TAC P521_HYB_KP_LOOKUP_EXEC (2--20) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[P521_LOOKUP_SIMP]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_LOOKUP_DIGITS o
      check (fun th -> rand(concl th) = `(tabx:num->num) i`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P521_LOOKUP_DIGITS o
      check (fun th -> rand(concl th) = `(tabn:num->num) i`)) THEN
    (SUBGOAL_THEN
      `word_add qx (word 320):int64 = word_add ptab (word (320 * (i + 1)))`
     ASSUME_TAC THENL
      [EXPAND_TAC "qx" THEN
       REWRITE_TAC[ARITH_RULE `320 * (i + 1) = 320 * i + 320`;
                   WORD_ADD; WORD_ADD_ASSOC];
       ALL_TAC]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP P521_LOOKUP_ZF (ASSUME `i < 32`);
                                MATCH_MP P521_LOOKUP_CTR (ASSUME `i < 32`);
                                P521_LOOKUP_Q17]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[P521_LOOKUP_LT];

    (* Back edge: b.ne taken. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ARM_SIM_TAC P521_HYB_KP_LOOKUP_EXEC (1--1);

    (* Exit: b.ne not taken, the negation, the select and the stores. *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun lt -> if concl lt = `val(ix:int64) < 32` then
      RULE_ASSUM_TAC(fun th ->
        try if is_cond(rhs(concl th)) then REWRITE_RULE[lt] th else th
        with Failure _ -> th)
      else NO_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `val(ix:int64)` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    P521_LIN_INPUT_AT_TAC "x_"
      `word_add (ptab:int64) (word (320 * val(ix:int64)))` `s0:armstate` THEN
    P521_LIN_INPUT_AT_TAC "n_"
      `word_add (ptab:int64) (word (320 * val(ix:int64) + 80))` `s0:armstate` THEN
    FIRST_ASSUM((fun bth -> RULE_ASSUM_TAC
       (REWRITE_RULE(CONJUNCTS(MATCH_MP P521_LOOKUP_DIGITS bth)))) o
      check (fun th -> rand(concl th) = `(tabx:num->num) (val(ix:int64))`)) THEN
    FIRST_ASSUM((fun bth -> RULE_ASSUM_TAC
       (REWRITE_RULE(CONJUNCTS(MATCH_MP P521_LOOKUP_DIGITS bth)))) o
      check (fun th -> rand(concl th) = `(tabn:num->num) (val(ix:int64))`)) THEN
    P521_LOOKUP_DROPMEM_TAC THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP P521_LOOKUP_NG o
      check (fun th -> concl th = `val(ng:int64) < 2`)) THEN
    ARM_STEPS_TAC P521_HYB_KP_LOOKUP_EXEC (1--42) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[P521_LOOKUP_SIMP]) THEN P521_LIN_CANON_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD_1; ARITH_EQ] THEN
    (CONJ_TAC THENL [P521_LOOKUP_COPY_TAC; ALL_TAC]) THENL
     [EXISTS_TAC `(tabn:num->num) (val(ix:int64))` THEN ASM_REWRITE_TAC[] THEN
      P521_LOOKUP_COPY_TAC;
      P521_LIN_OUT_TAC (p521_lin_tmpl `&2 * bk - ln:int`
                          [`ln:int`,`(tabn:num->num) (val(ix:int64))`])]]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the lins and kp_lookup.                                         *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;

(* ======================================================================= *)
(* Tools: the room fact and the safety stepping of the leaves              *)
(* ======================================================================= *)

(* The two rooms are the halves of a 2048-aligned 2048-byte block, so the   *)
(* old room base + 368 is the new room base + 368 xor 1024 (cf. KP_ROOMS).   *)

let P521_HYB_SAFE_ROOMS = prove
 (`!rn ro:int64.
      aligned 2048 rn /\ ro = word_add rn (word 1024) \/
      aligned 2048 ro /\ rn = word_add ro (word 1024)
      ==> word_xor (word_add rn (word 368)) (word 1024) = word_add ro (word 368)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:int64. 2048 divides val x <=> word_and x (word 2047) = word 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_AND_MASK_WORD;
      ARITH_RULE `2047 = 2 EXP 11 - 1`] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC BITBLAST_RULE);;

(* A step of the safety simulation that also rewrites the state facts with *)
(* an assumption word_xor x y = z (the room fact), so that the old room     *)
(* address eor x3, x2, #0x400 and the final eor x2 become ro/rn + 368.      *)

let P521_HYB_SAFE_XOR_STEP_TAC exec sname : tactic =
  ARM_SINGLE_STEP_TAC exec sname THEN
  (fun (asl,w) ->
     let is_xor_eq th =
       let c = concl th in
       is_eq c &&
       (match lhs c with
          Comb(Comb(Const("word_xor",_),_),_) -> true
        | _ -> false) in
     match List.filter (fun (_,th) -> is_xor_eq th) asl with
       [] -> ALL_TAC (asl,w)
     | (_,xth)::_ ->
         let x = lhs(concl xth) in
         RULE_ASSUM_TAC
          (fun th ->
             let c = concl th in
             if is_eq c && not(is_xor_eq th) &&
                can (find_term ((=) x)) (rhs c)
             then REWRITE_RULE[xth] th else th) (asl,w));;

let P521_HYB_ROOM_SAFETY_TAC exec =
  GEN_PROVE_SAFETY_SPEC_TAC exec
    [ALIGNED_BYTES_LOADED_APPEND_CLAUSE; MODIFIABLE_SIMD_REGS;
     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    P521_HYB_SAFE_XOR_STEP_TAC;;

(* From |- ?f. !e vs. A /\ N ==> P  (A the room xor fact) to the goal        *)
(* ?f. !e vs. D /\ N ==> P with D the room disjunction.                      *)

let P521_HYB_SAFE_FROM_CORE_TAC core =
  MP_TAC core THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P521_HYB_SAFE_ROOMS)
                               ASSUME_TAC) THEN
    MATCH_MP_TAC(SPEC_ALL th) THEN ASM_REWRITE_TAC[]);;

(* ======================================================================= *)
(* kp lins and kp_lookup (straight line / 32 fixed iterations)             *)
(* ======================================================================= *)

let P521_HYB_KP_LIN_UV_SAFE = time prove
 (`exists f_events.
     forall e pd pn pl pu pv pc returnaddress.
       nonoverlapping (word pc,304) (pu,80) /\
       nonoverlapping (word pc,304) (pv,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_lin_uv_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pd /\ read X1 s = pn /\ read X3 s = pl /\
                 read X4 s = pu /\ read X5 s = pv /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pd pn pl pu pv pc returnaddress /\
                    memaccess_inbounds e2 [pd,80; pn,80; pl,80; pu,80; pv,80]
                                          [pu,80; pv,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15; Q16;
                        Q17; Q18; Q19; Q20; Q21] ,,
             MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pd:int64`; `pn:int64`; `pl:int64`;
                 `pu:int64`; `pv:int64`; `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_LIN_UV_EXEC);;

let P521_HYB_KP_LINA_SAFE = time prove
 (`exists f_events.
     forall e stackpointer pc returnaddress.
       nonoverlapping (word pc,652) (word_add stackpointer (word 3424),80) /\
       nonoverlapping (word pc,652) (word_add stackpointer (word 3584),80) /\
       nonoverlapping (word pc,652) (word_add stackpointer (word 1744),80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_linA_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read SP s = stackpointer /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events stackpointer pc returnaddress /\
                    memaccess_inbounds e2
                     [word_add stackpointer (word 3104),80;
                      word_add stackpointer (word 3184),80;
                      word_add stackpointer (word 3264),80;
                      word_add stackpointer (word 2944),80;
                      word_add stackpointer (word 3424),80;
                      word_add stackpointer (word 3584),80;
                      word_add stackpointer (word 1744),80]
                     [word_add stackpointer (word 3424),80;
                      word_add stackpointer (word 3584),80;
                      word_add stackpointer (word 1744),80]))
            (MAYCHANGE [PC; X9; X10; X11] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(word_add stackpointer (word 3424),80);
                        memory :> bytes(word_add stackpointer (word 3584),80);
                        memory :> bytes(word_add stackpointer (word 1744),80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `stackpointer:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_LINA_EXEC);;

let P521_HYB_KP_LINB_SAFE = time prove
 (`exists f_events.
     forall e stackpointer pc returnaddress.
       nonoverlapping (word pc,432) (word_add stackpointer (word 2064),160)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_linB_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read SP s = stackpointer /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events stackpointer pc returnaddress /\
                    memaccess_inbounds e2
                     [word_add stackpointer (word 3424),80;
                      word_add stackpointer (word 1904),80;
                      word_add stackpointer (word 2944),80;
                      word_add stackpointer (word 2064),160]
                     [word_add stackpointer (word 2064),160]))
            (MAYCHANGE [PC; X9; X10; X11] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(word_add stackpointer (word 2064),160)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `stackpointer:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_LINB_EXEC);;

let P521_HYB_KP_VLIN_SUB_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz pc returnaddress.
       nonoverlapping (word pc,184) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_sub_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pb,80; pz,80] [pz,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pb:int64`; `pz:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_VLIN_SUB_EXEC);;

let P521_HYB_KP_VLIN_ADD_SAFE = time prove
 (`exists f_events.
     forall e pa pb pz pc returnaddress.
       nonoverlapping (word pc,156) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_add_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pz pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pb,80; pz,80] [pz,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pb:int64`; `pz:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_VLIN_ADD_EXEC);;

let P521_HYB_KP_VLIN_UV0_SAFE = time prove
 (`exists f_events.
     forall e pa pb pu pv pc returnaddress.
       nonoverlapping (word pc,416) (pu,80) /\
       nonoverlapping (word pc,416) (pv,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_uv0_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X4 s = pu /\ read X5 s = pv /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pu pv pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pb,80; pu,80; pv,80]
                                          [pu,80; pv,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pb:int64`; `pu:int64`;
                 `pv:int64`; `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_VLIN_UV0_EXEC);;

let P521_HYB_KP_VLIN_24_SAFE = time prove
 (`exists f_events.
     forall e pa pz pc returnaddress.
       nonoverlapping (word pc,268) (pz,160)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_24_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pz pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pz,160] [pz,160]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,160)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pz:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_VLIN_24_EXEC);;

let P521_HYB_KP_VLIN_NEG_SAFE = time prove
 (`exists f_events.
     forall e pa pz pc returnaddress.
       nonoverlapping (word pc,144) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_vlin_neg_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pz pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pz,80] [pz,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14] ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pz:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_VLIN_NEG_EXEC);;

let P521_HYB_KP_LOOKUP_SAFE = time prove
 (`exists f_events.
     forall e ptab pz pc returnaddress.
       nonoverlapping (word pc,304) (pz,160)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_kp_lookup_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X9 s = ptab /\ read X14 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events ptab pz pc returnaddress /\
                    memaccess_inbounds e2 [ptab,10240; pz,160] [pz,160]))
            (MAYCHANGE [PC; X9; X13; X15] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                        Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(pz,160)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `ptab:int64`; `pz:int64`;
                 `pc:num`; `returnaddress:int64`]
   P521_HYB_KP_LOOKUP_EXEC);;

(* ======================================================================= *)
(* cb lins                                                                 *)
(* ======================================================================= *)

let P521_HYB_CB_LIN_BF_SAFE = time prove
 (`exists f_events.
     forall e pa pb pu pv pc returnaddress.
       nonoverlapping (word pc,272) (pu,80) /\
       nonoverlapping (word pc,272) (pv,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lin_bf_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\
                 read X4 s = pu /\ read X5 s = pv /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pa pb pu pv pc returnaddress /\
                    memaccess_inbounds e2 [pa,80; pb,80; pu,80; pv,80]
                                          [pu,80; pv,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                        Q13; Q14; Q15; Q16] ,,
             MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(pu,80); memory :> bytes(pv,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pa:int64`; `pb:int64`; `pu:int64`;
                 `pv:int64`; `pc:num`; `returnaddress:int64`]
   P521_HYB_CB_LIN_BF_EXEC);;

let P521_HYB_CB_LIN1_SAFE = time prove
 (`exists f_events.
     forall e pr pa pb pz pc returnaddress.
       nonoverlapping (word pc,208) (pz,80)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) p521_hyb_cb_lin1_mc /\
                 read PC s = word pc /\ read X30 s = returnaddress /\
                 read X0 s = pa /\ read X1 s = pb /\ read X3 s = pr /\
                 read X4 s = pz /\
                 read events s = e)
            (\s. read PC s = returnaddress /\
                 (exists e2.
                    read events s = APPEND e2 e /\
                    e2 = f_events pr pa pb pz pc returnaddress /\
                    memaccess_inbounds e2 [pr,64; pa,80; pb,80; pz,80] [pz,80]))
            (MAYCHANGE [PC] ,,
             MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                        Q13] ,,
             MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(pz,80)])`,
  PROVE_SAFETY_SPEC_TAC
   ~public_vars:[`e:(uarch_event)list`; `pr:int64`; `pa:int64`; `pb:int64`;
                 `pz:int64`; `pc:num`; `returnaddress:int64`]
   P521_HYB_CB_LIN1_EXEC);;
