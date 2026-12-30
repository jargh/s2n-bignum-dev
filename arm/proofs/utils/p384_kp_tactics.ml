(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics for the proof of p384_jscalarmul_alt.                             *)
(*                                                                           *)
(* The glue: the proofs of the glue pieces of the code (the recoding of the  *)
(* scalar, the conversions between six-word and R48 field elements, the      *)
(* constant-time table lookups), each for any code that contains the piece   *)
(* at a given offset.                                                        *)
(*                                                                           *)
(* The R48 machinery, for the symbolic simulation of the field arithmetic in *)
(* radix 2^48 (eight signed limbs in 64-bit lanes of general-purpose and     *)
(* NEON registers): canonical lane forms of register values; the             *)
(* abbreviation of the lanes by fresh variables, whose defining equations    *)
(* are kept out of the goal; integer facts (exact values, values modulo 2^64 *)
(* or 2^32, ranges) about these variables; a cheap MAYCHANGE compaction; the *)
(* generic driver pieces of the kernel proofs; lemmas for the proofs of the  *)
(* programs.                                                                 *)
(*                                                                           *)
(* A safety tactic.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/neon_helper.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/utils/p384_kp_spec.ml";;

(* ========================================================================= *)
(* The glue: helpers shared by the proofs of the glue pieces (the recoding   *)
(* of the scalar, the conversions between six-word and R48 field elements,   *)
(* the table lookups). All names are prefixed GLUE_ / glue_.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* bigdigit of an explicit word list.                                        *)
(* ------------------------------------------------------------------------- *)

let GLUE_BIGDIGIT_WORDLIST_CONV tm =
  let th = PART_MATCH (lhand o rand) BIGDIGIT_BIGNUM_OF_WORDLIST tm in
  let ante = lhand(concl th) in
  let th1 = MP th (EQT_ELIM((RAND_CONV LENGTH_CONV THENC NUM_LT_CONV) ante)) in
  CONV_RULE (RAND_CONV (RAND_CONV EL_CONV)) th1;;

(* ------------------------------------------------------------------------- *)
(* r48_value and r48_bounded of an explicit list of eight words.             *)
(* ------------------------------------------------------------------------- *)

let GLUE_R48_VALUE_WORDLIST = prove
 (`!l0 l1 l2 l3 l4 l5 l6 l7:int64.
     r48_value(bignum_of_wordlist [l0;l1;l2;l3;l4;l5;l6;l7]) =
     ival l0 + &2 pow 48 * ival l1 + &2 pow 96 * ival l2 +
     &2 pow 144 * ival l3 + &2 pow 192 * ival l4 + &2 pow 240 * ival l5 +
     &2 pow 288 * ival l6 + &2 pow 336 * ival l7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_value] THEN
  CONV_TAC(LAND_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV GLUE_BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[WORD_VAL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let GLUE_R48_BOUNDED_WORDLIST = prove
 (`!lo hi l0 l1 l2 l3 l4 l5 l6 l7:int64.
     r48_bounded (lo,hi) (bignum_of_wordlist [l0;l1;l2;l3;l4;l5;l6;l7]) <=>
     (lo <= ival l0 /\ ival l0 <= hi) /\ (lo <= ival l1 /\ ival l1 <= hi) /\
     (lo <= ival l2 /\ ival l2 <= hi) /\ (lo <= ival l3 /\ ival l3 <= hi) /\
     (lo <= ival l4 /\ ival l4 <= hi) /\ (lo <= ival l5 /\ ival l5 <= hi) /\
     (lo <= ival l6 /\ ival l6 <= hi) /\ (lo <= ival l7 /\ ival l7 <= hi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_bounded] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV GLUE_BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[WORD_VAL; GSYM CONJ_ASSOC]);;

(* Monotonicity of the bound, for weakening by the consumer.                 *)

let GLUE_R48_BOUNDED_MONO = prove
 (`!lo hi lo' hi' n.
     lo' <= lo /\ hi <= hi' /\ r48_bounded (lo,hi) n
     ==> r48_bounded (lo',hi') n`,
  REWRITE_TAC[r48_bounded] THEN MESON_TAC[INT_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Piece 2 (r64_to_r48): the limbs computed from three words a, b, c (the    *)
(* code treats words 0..2 and 3..5 the same way, giving limbs 0..3, 4..7).   *)
(* ------------------------------------------------------------------------- *)

let GLUE_R64_TO_R48_GROUP = prove
 (`!(a:int64) (b:int64) (c:int64).
     val(word_and a (word 281474976710655)) = val a MOD 2 EXP 48 /\
     val(word_and (word_subword (word_join b a:int128) (48,64):int64)
                  (word 281474976710655)) =
     val a DIV 2 EXP 48 + 2 EXP 16 * val b MOD 2 EXP 32 /\
     val(word_and (word_subword (word_join c b:int128) (32,64):int64)
                  (word 281474976710655)) =
     val b DIV 2 EXP 32 + 2 EXP 32 * val c MOD 2 EXP 16 /\
     val(word_ushr c 16) = val c DIV 2 EXP 16`,
  let m48 = GSYM(NUM_REDUCE_CONV `2 EXP 48 - 1`)
  and m32 = GSYM(NUM_REDUCE_CONV `2 EXP 32 - 1`)
  and m16 = GSYM(NUM_REDUCE_CONV `2 EXP 16 - 1`) in
  let ex1 = BITBLAST_RULE
   `word_and (word_subword (word_join (b:int64) (a:int64):int128) (48,64))
             (word 281474976710655):int64 =
    word_or (word_ushr a 48) (word_shl (word_and b (word 4294967295)) 16)`
  and dj1 = BITBLAST_RULE
   `word_and (word_ushr (a:int64) 48)
             (word_shl (word_and (b:int64) (word 4294967295)) 16) = word 0`
  and ex2 = BITBLAST_RULE
   `word_and (word_subword (word_join (c:int64) (b:int64):int128) (32,64))
             (word 281474976710655):int64 =
    word_or (word_ushr b 32) (word_shl (word_and c (word 65535)) 32)`
  and dj2 = BITBLAST_RULE
   `word_and (word_ushr (b:int64) 32)
             (word_shl (word_and (c:int64) (word 65535)) 32) = word 0` in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ex1; ex2; MATCH_MP VAL_WORD_OR_DISJOINT dj1;
              MATCH_MP VAL_WORD_OR_DISJOINT dj2] THEN
  REWRITE_TAC[m48; m32; m16; VAL_WORD_AND_MASK_WORD; VAL_WORD_USHR;
              VAL_WORD_SHL; DIMINDEX_64] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THENL
   [MP_TAC(SPECL [`val(b:int64)`; `2 EXP 32`] MOD_LT_EQ);
    MP_TAC(SPECL [`val(c:int64)`; `2 EXP 16`] MOD_LT_EQ)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* val of a limb of the shapes above is < 2^48                               *)

let GLUE_LIMB48_BOUND_TAC =
  let m48 = GSYM(NUM_REDUCE_CONV `2 EXP 48 - 1`) in
  FIRST
   [REWRITE_TAC[m48; VAL_WORD_AND_MASK_WORD; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]
    THEN NO_TAC;
    REWRITE_TAC[VAL_WORD_USHR] THEN
    SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    W(fun (_,w) -> MP_TAC(ISPEC (rand(lhand w)) VAL_BOUND_64)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];;

let GLUE_IVAL_VAL_48 = prove
 (`!x:int64. val x < 2 EXP 48 ==> ival x = &(val x)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IVAL_EQ_VAL THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let GLUE_R64_TO_R48_LEMMA = prove
 (`!(w0:int64) (w1:int64) (w2:int64) (w3:int64) (w4:int64) (w5:int64).
     r48_value
      (bignum_of_wordlist
        [word_and w0 (word 281474976710655);
         word_and (word_subword (word_join w1 w0:int128) (48,64):int64)
                  (word 281474976710655);
         word_and (word_subword (word_join w2 w1:int128) (32,64):int64)
                  (word 281474976710655);
         word_ushr w2 16;
         word_and w3 (word 281474976710655);
         word_and (word_subword (word_join w4 w3:int128) (48,64):int64)
                  (word 281474976710655);
         word_and (word_subword (word_join w5 w4:int128) (32,64):int64)
                  (word 281474976710655);
         word_ushr w5 16]) =
     &(val w0 + 2 EXP 64 * val w1 + 2 EXP 128 * val w2 +
       2 EXP 192 * val w3 + 2 EXP 256 * val w4 + 2 EXP 320 * val w5) /\
     r48_bounded (&0,&2 pow 48 - &1)
      (bignum_of_wordlist
        [word_and w0 (word 281474976710655);
         word_and (word_subword (word_join w1 w0:int128) (48,64):int64)
                  (word 281474976710655);
         word_and (word_subword (word_join w2 w1:int128) (32,64):int64)
                  (word 281474976710655);
         word_ushr w2 16;
         word_and w3 (word 281474976710655);
         word_and (word_subword (word_join w4 w3:int128) (48,64):int64)
                  (word 281474976710655);
         word_and (word_subword (word_join w5 w4:int128) (32,64):int64)
                  (word 281474976710655);
         word_ushr w5 16])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GLUE_R48_VALUE_WORDLIST; GLUE_R48_BOUNDED_WORDLIST] THEN
  (* every limb has val < 2^48, so ival = &val *)
  W(fun (_,w) ->
    let ls = setify(map rand (find_terms (fun t -> is_comb t &&
               rator t = `ival:int64->int`) w)) in
    MAP_EVERY (fun t ->
      let bth = prove(mk_binop `(<):num->num->bool`
                        (mk_comb(`val:int64->num`,t)) `2 EXP 48`,
                  GLUE_LIMB48_BOUND_TAC) in
      let ith = MATCH_MP GLUE_IVAL_VAL_48 bth in
      ASSUME_TAC bth THEN REWRITE_TAC[ith]) ls) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_POW; INT_SUB] THEN
  CONV_TAC(DEPTH_CONV(INT_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GLUE_R64_TO_R48_GROUP] THEN
    MAP_EVERY (fun (j,s) ->
      let vw = mk_comb(`val:int64->num`, mk_var("w"^string_of_int j,`:int64`))
      and e2 = mk_comb(mk_comb(`(EXP):num->num->num`, `2`),
                       mk_small_numeral s) in
      MP_TAC(SPECL [vw; e2] (CONJUNCT1 DIVISION_SIMP)) THEN
      ABBREV_TAC (mk_eq(mk_var("q"^string_of_int j,`:num`),
                        mk_binop `(DIV):num->num->num` vw e2)) THEN
      ABBREV_TAC (mk_eq(mk_var("r"^string_of_int j,`:num`),
                        mk_binop `(MOD):num->num->num` vw e2)))
     [0,48; 1,32; 2,16; 3,48; 4,32; 5,16] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING;
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC]);;

(* ========================================================================= *)
(* The pc-parametric statements of the glue pieces. Every statement is about *)
(* an arbitrary machine code mc (given by its EXEC theorem execth =          *)
(* ARM_MK_EXEC_RULE mc_def, whose first component is |- LENGTH mc = len)     *)
(* with the fragment starting at byte offset off from the code start pc,     *)
(* i.e. read PC s = word(pc + off).                                          *)
(* ========================================================================= *)

(* mc and its length (as a numeral term) from an EXEC theorem. *)

let glue_mc_of_exec (execth:thm * thm option array) =
  let l,r = dest_eq(concl(fst execth)) in rand l, r;;

(* Instantiate a statement template.  Templates use the variables            *)
(*   glue_mc:byte list, glue_len:num, glue_off:num, glue_end:num             *)
(* and register placeholders (component variables) as listed in regs.        *)

let glue_instantiate execth off endoff regs tm =
  let mc,len = glue_mc_of_exec execth in
  let sub = [mc, `glue_mc:byte list`;
             len, `glue_len:num`;
             mk_small_numeral off, `glue_off:num`;
             mk_small_numeral endoff, `glue_end:num`] @ regs in
  let tm1 = vsubst sub tm in
  (* at offset 0 the start pc is written word pc, as usual upstream *)
  if off <> 0 then tm1 else
  let vs,bod = strip_forall tm1 in
  list_mk_forall(vs, subst [`pc:num`, `pc + 0`] bod);;

(* The start offset and the end offset of the fragment in a goal of the form *)
(* ... ensures arm (\s. ... read PC s = word(pc + a) ...)                    *)
(*                 (\s. read PC s = word(pc + b) /\ ...) ...                 *)

let glue_pc_offsets w =
  let w = snd(strip_forall w) in
  let w = if is_imp w then rand w else w in
  let pre,post = match snd(strip_comb w) with
      [_;p;q;_] -> p,q | _ -> failwith "glue_pc_offsets: not an ensures" in
  let pcof t =
    let cs = conjuncts(body t) in
    let c = find (fun c -> is_eq c && lhand c = `read PC s`) cs in
    match rand(rand c) with
      Comb(Comb(Const("+",_),_),n) -> dest_small_numeral n
    | Var(_,_) -> 0
    | _ -> failwith "glue_pc_offsets" in
  pcof pre, pcof post;;

(* ========================================================================= *)
(* The instruction counts of the glue pieces (4 bytes each), from the code   *)
(* generator.                                                                *)
(* ========================================================================= *)

let glue_n_recode = 105;;
let glue_n_r64_to_r48 = 19;;
let glue_n_r48_to_r64 = 105;;
let glue_n_lookup_pre = 12;;
let glue_n_lookup_body = 437;;
let glue_lookup_passes = 39;;

(* ========================================================================= *)
(* The glue piece r64_to_r48(dst, src): six words at [src] (any 384-bit      *)
(* value v) -> eight limbs at [dst], each in [0, 2^48), with r48_value = &v. *)
(* Writes X3-X10 (not the flags).                                            *)
(* ========================================================================= *)

(* Statement template; placeholders glue_dreg, glue_sreg are the registers   *)
(* holding dst and src (X0 and X2, or X0 and X1, in the main body).          *)

let glue_r64_to_r48_template =
 `!dst src v pc.
    nonoverlapping (word pc,glue_len) (dst,64)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) glue_mc /\
              read PC s = word(pc + glue_off) /\
              read glue_dreg s = dst /\ read glue_sreg s = src /\
              bignum_from_memory(src,6) s = v)
         (\s. read PC s = word(pc + glue_end) /\
              r48_value(bignum_from_memory(dst,8) s) = &v /\
              r48_bounded (&0,&2 pow 48 - &1) (bignum_from_memory(dst,8) s))
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10] ,,
          MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(dst,64)])`;;

(* glue_r64_to_r48_spec execth off dreg sreg, e.g. dreg = `X0`, sreg = `X2` *)

let glue_r64_to_r48_spec execth off dreg sreg =
  glue_instantiate execth off (off + 4 * glue_n_r64_to_r48)
    [dreg, `glue_dreg:(armstate,int64)component`;
     sreg, `glue_sreg:(armstate,int64)component`]
    glue_r64_to_r48_template;;

(* The tactic proves any instance of the template (any mc, offset and       *)
(* registers); the number of steps comes from the goal's pc offsets.        *)

let GLUE_R64_TO_R48_TAC execth : tactic = fun (asl,w) ->
  let a,b = glue_pc_offsets w in
  (MAP_EVERY X_GEN_TAC [`dst:int64`; `src:int64`; `v:num`; `pc:num`] THEN
   REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC THEN
   REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
   BIGNUM_DIGITIZE_TAC "w_" `read (memory :> bytes(src,8 * 6)) s0` THEN
   ARM_STEPS_TAC execth (1--((b - a) / 4)) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
   CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
   EXPAND_TAC "v" THEN REWRITE_TAC[GLUE_R64_TO_R48_LEMMA]) (asl,w);;

let prove_glue_r64_to_r48 execth off dreg sreg =
  prove(glue_r64_to_r48_spec execth off dreg sreg,
        GLUE_R64_TO_R48_TAC execth);;

(* ========================================================================= *)
(* Arithmetic lemmas for the glue piece r48_to_r64.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Exact signed additions.                                                   *)
(* ------------------------------------------------------------------------- *)

let GLUE_IVAL_WORD_ADD_EXACT = prove
 (`!x y:int64.
     --(&2 pow 63) <= ival x + ival y /\ ival x + ival y < &2 pow 63
     ==> ival(word_add x y) = ival x + ival y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `(&2 pow 64):int` THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `word_add x y:int64` IVAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    REWRITE_TAC[GSYM DIMINDEX_64; ICONG_WORD_ADD]]);;

let GLUE_IVAL_ISHR48_BOUND = prove
 (`!e:int64. --(&2 pow 15) <= ival e div &2 pow 48 /\
             ival e div &2 pow 48 < &2 pow 15`,
  GEN_TAC THEN MP_TAC(ISPEC `e:int64` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_LT_POW2] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* One step of the sequential carry chain: add l, l, e, asr #48 *)

let GLUE_CARRY48 = prove
 (`!l e:int64.
     --(&2 pow 62) <= ival l /\ ival l <= &2 pow 62
     ==> ival(word_add l (word_ishr e 48)) = ival l + ival e div &2 pow 48`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IVAL_WORD_ISHR] THEN
  MATCH_MP_TAC GLUE_IVAL_WORD_ADD_EXACT THEN
  REWRITE_TAC[IVAL_WORD_ISHR] THEN
  MP_TAC(ISPEC `e:int64` GLUE_IVAL_ISHR48_BOUND) THEN ASM_INT_ARITH_TAC);;

(* The masked low part: and l, l, #0xffffffffffff *)

let GLUE_VAL_AND48 = prove
 (`!e:int64. &(val(word_and e (word 281474976710655))) = ival e rem &2 pow 48`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 48 - 1`);
              VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW; INT_REM_EQ] THEN
  MP_TAC(ISPEC `e:int64` IVAL_VAL_CONG) THEN REWRITE_TAC[DIMINDEX_64] THEN
  REWRITE_TAC[INT_ARITH `(&2 pow 64):int = &2 pow 48 * &2 pow 16`] THEN
  SPEC_TAC(`(&2 pow 16):int`, `b:int`) THEN
  SPEC_TAC(`(&2 pow 48):int`, `a:int`) THEN
  SPEC_TAC(`ival(e:int64)`, `x:int`) THEN
  SPEC_TAC(`&(val(e:int64)):int`, `y:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The carry chain telescopes.                                               *)
(* ------------------------------------------------------------------------- *)

let GLUE_R48_TELESCOPE = prove
 (`!l0 l1 l2 l3 l4 l5 l6 l7 e1 e2 e3 e4 e5 e6 e7:int.
     e1 = l1 + l0 div &2 pow 48 /\ e2 = l2 + e1 div &2 pow 48 /\
     e3 = l3 + e2 div &2 pow 48 /\ e4 = l4 + e3 div &2 pow 48 /\
     e5 = l5 + e4 div &2 pow 48 /\ e6 = l6 + e5 div &2 pow 48 /\
     e7 = l7 + e6 div &2 pow 48
     ==> l0 + &2 pow 48 * l1 + &2 pow 96 * l2 + &2 pow 144 * l3 +
         &2 pow 192 * l4 + &2 pow 240 * l5 + &2 pow 288 * l6 +
         &2 pow 336 * l7 =
         l0 rem &2 pow 48 + &2 pow 48 * e1 rem &2 pow 48 +
         &2 pow 96 * e2 rem &2 pow 48 + &2 pow 144 * e3 rem &2 pow 48 +
         &2 pow 192 * e4 rem &2 pow 48 + &2 pow 240 * e5 rem &2 pow 48 +
         &2 pow 288 * e6 rem &2 pow 48 + &2 pow 336 * e7 rem &2 pow 48 +
         &2 pow 384 * e7 div &2 pow 48`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> MP_TAC(SPECL [v; `(&2 pow 48):int`] INT_DIVISION_SIMP))
   [`l0:int`; `e1:int`; `e2:int`; `e3:int`; `e4:int`; `e5:int`; `e6:int`;
    `e7:int`] THEN
  MAP_EVERY (fun (v,i) ->
    ABBREV_TAC (mk_eq(mk_var("q"^string_of_int i,`:int`),
                      mk_binop `(div):int->int->int` v `(&2 pow 48):int`)) THEN
    ABBREV_TAC (mk_eq(mk_var("r"^string_of_int i,`:int`),
                      mk_binop `(rem):int->int->int` v `(&2 pow 48):int`)))
   [`l0:int`,0; `e1:int`,1; `e2:int`,2; `e3:int`,3; `e4:int`,4; `e5:int`,5;
    `e6:int`,6; `e7:int`,7] THEN
  CONV_TAC INT_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Packing eight masked limbs into six words.                                *)
(* ------------------------------------------------------------------------- *)

let GLUE_VAL_AND48_BOUND = prove
 (`!x:int64. val(word_and x (word 281474976710655)) < 2 EXP 48`,
  REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 48 - 1`);
              VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let GLUE_R48_PACK_GROUP = prove
 (`!a b c d:int64.
     val(word_or (word_and a (word 281474976710655))
                 (word_shl (word_and b (word 281474976710655)) 48)) +
     2 EXP 64 *
     val(word_or (word_ushr (word_and b (word 281474976710655)) 16)
                 (word_shl (word_and c (word 281474976710655)) 32)) +
     2 EXP 128 *
     val(word_or (word_ushr (word_and c (word 281474976710655)) 32)
                 (word_shl (word_and d (word 281474976710655)) 16)) =
     val(word_and a (word 281474976710655)) +
     2 EXP 48 * val(word_and b (word 281474976710655)) +
     2 EXP 96 * val(word_and c (word 281474976710655)) +
     2 EXP 144 * val(word_and d (word 281474976710655))`,
  let dj1 = BITBLAST_RULE
   `word_and (word_and (a:int64) (word 281474976710655))
             (word_shl (word_and (b:int64) (word 281474976710655)) 48) =
    word 0`
  and dj2 = BITBLAST_RULE
   `word_and (word_ushr (word_and (b:int64) (word 281474976710655)) 16)
             (word_shl (word_and (c:int64) (word 281474976710655)) 32) =
    word 0`
  and dj3 = BITBLAST_RULE
   `word_and (word_ushr (word_and (c:int64) (word 281474976710655)) 32)
             (word_shl (word_and (d:int64) (word 281474976710655)) 16) =
    word 0`
  and shl48 = prove
   (`!x. (2 EXP 48 * x) MOD 2 EXP 64 = 2 EXP 48 * x MOD 2 EXP 16`,
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 48 * 2 EXP 16`; MOD_MULT2])
  and shl32 = prove
   (`!x. (2 EXP 32 * x) MOD 2 EXP 64 = 2 EXP 32 * x MOD 2 EXP 32`,
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`; MOD_MULT2])
  and shl16 = prove
   (`!x. x < 2 EXP 48 ==> (2 EXP 16 * x) MOD 2 EXP 64 = 2 EXP 16 * x`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP VAL_WORD_OR_DISJOINT dj1;
              MATCH_MP VAL_WORD_OR_DISJOINT dj2;
              MATCH_MP VAL_WORD_OR_DISJOINT dj3] THEN
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64; shl48; shl32] THEN
  SIMP_TAC[shl16; GLUE_VAL_AND48_BOUND] THEN
  MAP_EVERY (fun v ->
    SPEC_TAC(mk_comb(`val:int64->num`,
                     mk_comb(mk_comb(`word_and:int64->int64->int64`, v),
                             `word 281474976710655:int64`)),
             mk_var("x"^fst(dest_var v),`:num`)))
   [`a:int64`; `b:int64`; `c:int64`; `d:int64`] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`xb:num`; `2 EXP 16`] (CONJUNCT1 DIVISION_SIMP)) THEN
  MP_TAC(SPECL [`xc:num`; `2 EXP 32`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ABBREV_TAC `qb = xb DIV 2 EXP 16` THEN ABBREV_TAC `rb = xb MOD 2 EXP 16` THEN
  ABBREV_TAC `qc = xc DIV 2 EXP 32` THEN ABBREV_TAC `rc = xc MOD 2 EXP 32` THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN CONV_TAC NUM_RING);;

let GLUE_R48_PACK = prove
 (`!e0 e1 e2 e3 e4 e5 e6 e7:int64.
     bignum_of_wordlist
      [word_or (word_and e0 (word 281474976710655))
               (word_shl (word_and e1 (word 281474976710655)) 48);
       word_or (word_ushr (word_and e1 (word 281474976710655)) 16)
               (word_shl (word_and e2 (word 281474976710655)) 32);
       word_or (word_ushr (word_and e2 (word 281474976710655)) 32)
               (word_shl (word_and e3 (word 281474976710655)) 16);
       word_or (word_and e4 (word 281474976710655))
               (word_shl (word_and e5 (word 281474976710655)) 48);
       word_or (word_ushr (word_and e5 (word 281474976710655)) 16)
               (word_shl (word_and e6 (word 281474976710655)) 32);
       word_or (word_ushr (word_and e6 (word 281474976710655)) 32)
               (word_shl (word_and e7 (word 281474976710655)) 16)] =
     val(word_and e0 (word 281474976710655)) +
     2 EXP 48 * val(word_and e1 (word 281474976710655)) +
     2 EXP 96 * val(word_and e2 (word 281474976710655)) +
     2 EXP 144 * val(word_and e3 (word 281474976710655)) +
     2 EXP 192 * val(word_and e4 (word 281474976710655)) +
     2 EXP 240 * val(word_and e5 (word 281474976710655)) +
     2 EXP 288 * val(word_and e6 (word 281474976710655)) +
     2 EXP 336 * val(word_and e7 (word 281474976710655))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  MP_TAC(SPECL [`e0:int64`; `e1:int64`; `e2:int64`; `e3:int64`]
         GLUE_R48_PACK_GROUP) THEN
  MP_TAC(SPECL [`e4:int64`; `e5:int64`; `e6:int64`; `e7:int64`]
         GLUE_R48_PACK_GROUP) THEN
  ARITH_TAC);;

(* Stage 1 of r48_to_r64 as one statement about the generic words: the     *)
(* carry chain + packing gives W + 2^384 c = the r48 value of the limbs.   *)
(* The chain values e1..e7 appear as abbreviations (as in the tactic).     *)

let GLUE_R48_STAGE1 = prove
 (`!l0 l1 l2 l3 l4 l5 l6 l7 e1 e2 e3 e4 e5 e6 e7:int64.
     (--(&2 pow 62) <= ival l1 /\ ival l1 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l2 /\ ival l2 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l3 /\ ival l3 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l4 /\ ival l4 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l5 /\ ival l5 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l6 /\ ival l6 <= &2 pow 62) /\
     (--(&2 pow 62) <= ival l7 /\ ival l7 <= &2 pow 62) /\
     word_add l1 (word_ishr l0 48) = e1 /\
     word_add l2 (word_ishr e1 48) = e2 /\
     word_add l3 (word_ishr e2 48) = e3 /\
     word_add l4 (word_ishr e3 48) = e4 /\
     word_add l5 (word_ishr e4 48) = e5 /\
     word_add l6 (word_ishr e5 48) = e6 /\
     word_add l7 (word_ishr e6 48) = e7
     ==> &(bignum_of_wordlist
            [word_or (word_and l0 (word 281474976710655))
                     (word_shl (word_and e1 (word 281474976710655)) 48);
             word_or (word_ushr (word_and e1 (word 281474976710655)) 16)
                     (word_shl (word_and e2 (word 281474976710655)) 32);
             word_or (word_ushr (word_and e2 (word 281474976710655)) 32)
                     (word_shl (word_and e3 (word 281474976710655)) 16);
             word_or (word_and e4 (word 281474976710655))
                     (word_shl (word_and e5 (word 281474976710655)) 48);
             word_or (word_ushr (word_and e5 (word 281474976710655)) 16)
                     (word_shl (word_and e6 (word 281474976710655)) 32);
             word_or (word_ushr (word_and e6 (word 281474976710655)) 32)
                     (word_shl (word_and e7 (word 281474976710655)) 16)]) +
         &2 pow 384 * ival(word_ishr e7 48) =
         ival l0 + &2 pow 48 * ival l1 + &2 pow 96 * ival l2 +
         &2 pow 144 * ival l3 + &2 pow 192 * ival l4 +
         &2 pow 240 * ival l5 + &2 pow 288 * ival l6 + &2 pow 336 * ival l7`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GLUE_R48_PACK; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW; GLUE_VAL_AND48; IVAL_WORD_ISHR] THEN
  MP_TAC(SPECL [`ival(l0:int64)`; `ival(l1:int64)`; `ival(l2:int64)`;
                `ival(l3:int64)`; `ival(l4:int64)`; `ival(l5:int64)`;
                `ival(l6:int64)`; `ival(l7:int64)`; `ival(e1:int64)`;
                `ival(e2:int64)`; `ival(e3:int64)`; `ival(e4:int64)`;
                `ival(e5:int64)`; `ival(e6:int64)`; `ival(e7:int64)`]
         GLUE_R48_TELESCOPE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM(fun th ->
                  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC GLUE_CARRY48 THEN ASM_REWRITE_TAC[];
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Stage 2/3 helpers: signed words as val minus 2^64 * msb, in int and real. *)
(* ------------------------------------------------------------------------- *)

let GLUE_IVAL_VAL_64 = prove
 (`!x:int64. ival x = &(val x) - &2 pow 64 * &(bitval(bit 63 x))`,
  GEN_TAC THEN REWRITE_TAC[IVAL_VAL; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let GLUE_MSB_BOUNDS = prove
 (`!x:int64. (bit 63 x ==> &2 pow 63 <= &(val x):real) /\
             (~bit 63 x ==> &(val x):real <= &2 pow 63 - &1) /\
             &(val x):real <= &2 pow 64 - &1`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` MSB_VAL) THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_LE_SUB_LADD; REAL_OF_NUM_POW; REAL_OF_NUM_ADD;
              REAL_OF_NUM_LE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let GLUE_WORD_ISHR63_MASK = prove
 (`!x:int64. word_ishr x 63 = word_neg(word(bitval(bit 63 x)))`,
  GEN_TAC THEN REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN CONV_TAC BITBLAST_RULE);;

let GLUE_VAL_ISHR63 = prove
 (`!x:int64.
   &(val(word_ishr x 63)):real = (&2 pow 64 - &1) * &(bitval(bit 63 x))`,
  REWRITE_TAC[GLUE_WORD_ISHR63_MASK; REAL_VAL_WORD_MASK; DIMINDEX_64]);;

(* the two derived words of stage 2 for a small carry word c *)

let GLUE_STAGE2_WORDS = prove
 (`!c:int64.
     --(&2 pow 15) <= ival c /\ ival c < &2 pow 15
     ==> &(val(word_shl c 32)):real =
         &2 pow 32 * (&(val c) - &2 pow 64 * &(bitval(bit 63 c))) +
         &2 pow 64 * &(bitval(bit 63 c)) /\
         &(val(word_sub c (word_shl c 32))):real =
         (&(val c) - &2 pow 64 * &(bitval(bit 63 c))) * (&1 - &2 pow 32) +
         &2 pow 64 * &(bitval(bit 63 (word_sub c (word_shl c 32))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `ival(word_shl (c:int64) 32) = &2 pow 32 * ival c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2 pow 64):int` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `word_shl (c:int64) 32` IVAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_INT_ARITH_TAC;
      MP_TAC(ISPEC `word_shl (c:int64) 32` IVAL_VAL_CONG) THEN
      MP_TAC(ISPEC `c:int64` IVAL_VAL_CONG) THEN
      REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64; GSYM INT_OF_NUM_REM;
                  GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
      REWRITE_TAC[INT_CONG_RREM] THEN
      SPEC_TAC(`(&2 pow 64):int`,`m:int`) THEN
      SPEC_TAC(`(&2 pow 32):int`,`k:int`) THEN
      SPEC_TAC(`ival(word_shl (c:int64) 32)`,`a:int`) THEN
      SPEC_TAC(`ival(c:int64)`,`b:int`) THEN
      SPEC_TAC(`&(val(c:int64)):int`,`d:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `ival(word_sub (c:int64) (word_shl c 32)) = ival c * (&1 - &2 pow 32)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2 pow 64):int` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `word_sub (c:int64) (word_shl c 32)` IVAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_INT_ARITH_TAC;
      MP_TAC(ISPECL [`c:int64`; `word_shl (c:int64) 32`] ICONG_WORD_SUB) THEN
      ASM_REWRITE_TAC[DIMINDEX_64] THEN
      SPEC_TAC(`(&2 pow 64):int`,`m:int`) THEN
      SPEC_TAC(`(&2 pow 32):int`,`k:int`) THEN
      SPEC_TAC(`ival(word_sub (c:int64) (word_shl c 32))`,`a:int`) THEN
      SPEC_TAC(`ival(c:int64)`,`b:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `bit 63 (word_shl (c:int64) 32) <=> bit 63 c` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_shl (c:int64) 32` MSB_IVAL) THEN
    MP_TAC(ISPEC `c:int64` MSB_IVAL) THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
              GSYM int_sub_th; GSYM int_add_th; GSYM int_eq] THEN
  MP_TAC(ISPEC `c:int64` GLUE_IVAL_VAL_64) THEN
  MP_TAC(ISPEC `word_shl (c:int64) 32` GLUE_IVAL_VAL_64) THEN
  MP_TAC(ISPEC `word_sub (c:int64) (word_shl c 32)` GLUE_IVAL_VAL_64) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* Equality of two reals in [-2^447, 2^447) congruent mod 2^448 *)

let GLUE_EQ_SIGNED448 = prove
 (`!x y:real.
     (--(&2 pow 447) <= x /\ x < &2 pow 447) /\
     (--(&2 pow 447) <= y /\ y < &2 pow 447) /\
     integer((x - y) / &2 pow 448)
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`448`; `x + &2 pow 447`; `y + &2 pow 447`; `&0`]
               EQUAL_FROM_CONGRUENT_REAL) THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED; REAL_ADD_RID;
                  REAL_ARITH `(x + a) - (y + a):real = x - y`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* A seven-word signed value: six low words (as a number < 2^384) and a    *)
(* top word read as signed lies in [-2^447, 2^447).                        *)

let GLUE_SIGNED7_BOUNDS = prove
 (`!lo t:int64.
     lo < 2 EXP 384
     ==> --(&2 pow 447) <=
         &lo + &2 pow 384 * (&(val t) - &2 pow 64 * &(bitval(bit 63 t))) /\
         &lo + &2 pow 384 * (&(val t) - &2 pow 64 * &(bitval(bit 63 t))):real <
         &2 pow 447`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(ISPEC `t:int64` GLUE_MSB_BOUNDS) THEN
  ASM_CASES_TAC `bit 63 (t:int64)` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPEC `lo:num` REAL_POS) THEN REAL_ARITH_TAC);;

let GLUE_BOUND6 = prove
 (`!a b c d e f:int64. bignum_of_wordlist [a;b;c;d;e;f] < 2 EXP 384`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `[a;b;c;d;e;f]:int64 list` BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let GLUE_SIGNED7_LO = prove
 (`!lo t:int64.
     lo < 2 EXP 384
     ==> --(&2 pow 447) <=
         &lo + &2 pow 384 * (&(val t) - &2 pow 64 * &(bitval(bit 63 t)))`,
  MESON_TAC[GLUE_SIGNED7_BOUNDS]);;

let GLUE_SIGNED7_HI = prove
 (`!lo t:int64.
     lo < 2 EXP 384
     ==> &lo + &2 pow 384 * (&(val t) - &2 pow 64 * &(bitval(bit 63 t))):real <
         &2 pow 447`,
  MESON_TAC[GLUE_SIGNED7_BOUNDS]);;

(* the carry word c = e7 >>s 48 in real form *)

let GLUE_ISHR48_REAL_BOUND = prove
 (`!e:int64.
     --(&2 pow 15) <=
     &(val(word_ishr e 48)) - &2 pow 64 * &(bitval(bit 63 (word_ishr e 48))) /\
     &(val(word_ishr e 48)) - &2 pow 64 *
       &(bitval(bit 63 (word_ishr e 48))):real <
     &2 pow 15`,
  GEN_TAC THEN MP_TAC(ISPEC `e:int64` GLUE_IVAL_ISHR48_BOUND) THEN
  REWRITE_TAC[GSYM IVAL_WORD_ISHR; GLUE_IVAL_VAL_64] THEN
  REWRITE_TAC[int_le; int_lt; int_add_th; int_mul_th; int_of_num_th;
              int_sub_th; int_pow_th; int_neg_th]);;

(* y = W + c * r stays well inside the signed 448-bit range *)

let GLUE_STAGE2_Y_BOUNDS = prove
 (`!w c:real.
     &0 <= w /\ w < &2 pow 384 /\ --(&2 pow 15) <= c /\ c < &2 pow 15
     ==> --(&2 pow 447) <= w + c * (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) /\
         w + c * (&2 pow 128 + &2 pow 96 - &2 pow 32 + &1) < &2 pow 447`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= w /\ --(&2 pow 15) * r <= c * r /\ &0 <= r /\
      &2 pow 15 * r <= &2 pow 447
      ==> --(&2 pow 447) <= w + c * r`);
    MATCH_MP_TAC(REAL_ARITH
     `w < &2 pow 384 /\ c * r <= &2 pow 15 * r /\
      &2 pow 384 + &2 pow 15 * r <= &2 pow 447
      ==> w + c * r < &2 pow 447`)] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The glue piece r48_to_r64(dst, src): eight signed R48 limbs at [src] ->   *)
(* the canonical residue mod p_384 of their value as six words at [dst].     *)
(* Precondition (weakest convenient): every limb has |ival| <= 2^62 (the     *)
(* code comment says 2^56; only limbs 1-7 actually need the bound, so that   *)
(* the carry-chain additions are exact). src and dst may overlap (all of src *)
(* is loaded before dst is written).                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Decoded instructions of a fragment, and simple classification.            *)
(* ------------------------------------------------------------------------- *)

let glue_decoded_instr (execth:thm * thm option array) off =
  match (snd execth).(off) with
    Some th -> rand(snd(dest_imp(snd(strip_forall(concl th)))))
  | None -> failwith ("glue_decoded_instr: no instruction at " ^
                      string_of_int off);;

let glue_instr_name t = fst(dest_const(fst(strip_comb t)));;

let glue_instr_args t = snd(strip_comb t);;

let glue_is_shifted kind x =
  try let f,xs = strip_comb x in
      fst(dest_const f) = "Shiftedreg" &&
      (match xs with [_;s;_] -> fst(dest_const s) = kind | _ -> false)
  with Failure _ -> false;;

(* Steps (1-based, within lo..hi) that ARM_ACCSTEPS_TAC should treat as      *)
(* accumulations: the flag-setting / carry-using additions and subtractions  *)
(* with a real destination register.                                         *)

let rec glue_dedup l =
  match l with [] -> [] | h::t -> h :: glue_dedup (filter ((<>) h) t);;

let glue_acc_steps ins lo hi =
  filter (fun k ->
    let t = ins.(k-1) in
    mem (glue_instr_name t)
        ["arm_ADDS"; "arm_ADCS"; "arm_ADC"; "arm_SUBS"; "arm_SBCS";
         "arm_SBC"] &&
    (match hd(glue_instr_args t) with
       Const("ZR",_) -> false | _ -> true)) (lo--hi);;

(* ------------------------------------------------------------------------- *)
(* Abbreviate the current value of a register, and read it back.             *)
(* ------------------------------------------------------------------------- *)

let glue_is_read_of reg th =
  let c = concl th in
  is_eq c &&
  (let l = lhs c in
   is_comb l && is_comb(rator l) && rand(rator l) = reg &&
   (match rator(rator l) with Const("read",_) -> true | _ -> false));;

let glue_read_value reg (asl:(string*thm) list) =
  rhs(concl(snd(find (fun (_,th) -> glue_is_read_of reg th) asl)));;

let GLUE_ABBREV_REG_TAC reg name : tactic = fun (asl,w) ->
  let t = glue_read_value reg asl in
  ABBREV_TAC (mk_eq(mk_var(name,`:int64`), t)) (asl,w);;

(* EXPAND_TAC for an abbreviation v, using the defining assumption t = v     *)
(* (not a state read  read c s = v, which also has v on the right).          *)

let GLUE_EXPAND_TAC name : tactic =
  let is_read t =
    try fst(dest_const(fst(strip_comb t))) = "read" with Failure _ -> false in
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    let c = concl th in
    is_eq c && is_var(rhs c) && fst(dest_var(rhs c)) = name &&
    not(is_read(lhs c)))) THEN
  BETA_TAC;;

(* The bound on the final carry cw = e7 >>s 48 from the abbreviation         *)
(* hypothesis word_ishr e 48 = cw; adds --(2^15) <= ival cw < 2^15.          *)

let GLUE_ISHR48_BOUND_TAC (cw:term) : tactic =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if r = cw && can (term_match [] `word_ishr (e:int64) 48`) l then
      MP_TAC(ISPEC (lhand l) GLUE_IVAL_ISHR48_BOUND) THEN
      REWRITE_TAC[GSYM IVAL_WORD_ISHR; th]
    else failwith "GLUE_ISHR48_BOUND_TAC");;

let GLUE_CW_REAL_BOUNDS = prove
 (`!c:int64.
     --(&2 pow 15) <= ival c /\ ival c < &2 pow 15
     ==> --(&2 pow 15) <= &(val c) - &2 pow 64 * &(bitval(bit 63 c)) /\
         &(val c) - &2 pow 64 * &(bitval(bit 63 c)):real < &2 pow 15`,
  REWRITE_TAC[GLUE_IVAL_VAL_64] THEN
  REWRITE_TAC[int_le; int_lt; int_add_th; int_mul_th; int_of_num_th;
              int_sub_th; int_pow_th; int_neg_th]);;

(* ------------------------------------------------------------------------- *)
(* Checkpoint proofs (all on the goal's current assumptions).                *)
(* ------------------------------------------------------------------------- *)

(* Rewrites for the final selection: a csel'd word, and a word masked by the *)
(* sign of y (and x, (y >>s 63)), in real form.                              *)

let GLUE_VAL_COND = prove
 (`!c (x:int64) (y:int64).
     &(val(if c then x else y)):real =
     &(bitval c) * &(val x) + (&1 - &(bitval c)) * &(val y)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN REAL_ARITH_TAC);;

let GLUE_VAL_AND_ISHR63 = prove
 (`!(x:int64) (y:int64).
     &(val(word_and x (word_ishr y 63))):real =
       &(bitval(bit 63 y)) * &(val x)`,
  REWRITE_TAC[GLUE_WORD_ISHR63_MASK; WORD_AND_MASK] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `bit 63 (y:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_0] THEN REAL_ARITH_TAC);;

let GLUE_BIT63_IVAL = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` MSB_IVAL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let GLUE_REAL_IVAL = prove
 (`!x:int64. real_of_int(ival x) = &(val x) - &2 pow 64 * &(bitval(bit 63 x))`,
  REWRITE_TAC[GLUE_IVAL_VAL_64; int_sub_th; int_mul_th; int_of_num_th;
              int_pow_th]);;

let GLUE_RB_REAL = prove
 (`!r. &0 <= r /\ r < &p_384
       ==> &0 <= real_of_int r /\ real_of_int r < &2 pow 384`,
  REWRITE_TAC[int_le; int_lt; int_of_num_th; p_384] THEN REAL_ARITH_TAC);;

(* integer((x - y) / 2^k) from the accumulation facts.  All the rewriting    *)
(* (accumulations, csel'd words, masks) is done in one pass so that every    *)
(* word value is fully expanded.                                             *)

let GLUE_INTEGRALITY_TAC : tactic =
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW; REAL_ADD_RID; REAL_MUL_RZERO] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th; GLUE_VAL_ISHR63; GLUE_VAL_COND;
                                      GLUE_VAL_AND_ISHR63]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

(* CP2: V = low6(v) + 2^384 ival(vtop) = W + cw * (2^384 mod p)              *)

let GLUE_CP2_TAC cp2 : tactic =
  SUBGOAL_THEN cp2 ASSUME_TAC THENL
   [REWRITE_TAC[GLUE_IVAL_VAL_64] THEN
    REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_of_num_th; int_sub_th;
                int_pow_th] THEN
    MATCH_MP_TAC GLUE_EQ_SIGNED448 THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GLUE_SIGNED7_LO; MATCH_MP_TAC GLUE_SIGNED7_HI] THEN
      REWRITE_TAC[GLUE_BOUND6];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GLUE_STAGE2_Y_BOUNDS THEN
      CONJ_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT; GLUE_BOUND6];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GLUE_CW_REAL_BOUNDS) THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GLUE_STAGE2_WORDS) THEN STRIP_TAC THEN
    GLUE_INTEGRALITY_TAC;
    ALL_TAC];;

(* VB: --(2^145) < V < 2^384 + 2^145, from CP2 and the bounds of W, cw       *)

let GLUE_VB_TAC vexpr wlist : tactic =
  SUBGOAL_THEN
   (subst [vexpr,`v:int`]
      `--(&2 pow 145) < v:int /\ v < &2 pow 384 + &2 pow 145`)
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = vexpr then REWRITE_TAC[th]
      else failwith "GLUE_VB_TAC") THEN
    MP_TAC(ISPECL wlist GLUE_BOUND6) THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    FIRST_ASSUM(fun th ->
      if can (term_match [] `--(&2 pow 15) <= ival(c:int64) /\
                             ival c < &2 pow 15`) (concl th)
      then MP_TAC th else failwith "GLUE_VB_TAC") THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN INT_ARITH_TAC;
    ALL_TAC];;

(* CP3: T = low6(t) + 2^384 ival(ttop) = V - p_384                           *)

let GLUE_CP3_TAC cp3 vexpr : tactic =
  SUBGOAL_THEN cp3 ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_conj(concl th) && can (find_term ((=) vexpr)) (concl th))) THEN
    REWRITE_TAC[GLUE_IVAL_VAL_64; p_384] THEN
    REWRITE_TAC[int_eq; int_lt; int_add_th; int_mul_th; int_of_num_th;
                int_sub_th; int_pow_th; int_neg_th] THEN
    DISCH_TAC THEN MATCH_MP_TAC GLUE_EQ_SIGNED448 THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GLUE_SIGNED7_LO THEN REWRITE_TAC[GLUE_BOUND6];
      MATCH_MP_TAC GLUE_SIGNED7_HI THEN REWRITE_TAC[GLUE_BOUND6];
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      GLUE_INTEGRALITY_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The simulation and the full tactic.                                       *)
(* ------------------------------------------------------------------------- *)

let glue_mk_word_list ts = mk_list(ts,`:int64`);;

let glue_low6_plus_top ws top =
  mk_binop `(+):int->int->int`
    (mk_comb(`int_of_num`,
             mk_comb(`bignum_of_wordlist`, glue_mk_word_list ws)))
    (mk_binop `( * ):int->int->int` `(&2:int) pow 384`
       (mk_comb(`ival:int64->int`, top)));;

(* The final arithmetic, after the last step.  vws/vtop: the words of V and  *)
(* its top word (after stage 2), tws/ttop: the same for T = V - p_384,       *)
(* ows: the output words.  The output is R = V - (c1 - b') p_384 with        *)
(* c1 = (T >= 0) and b' the sign of the selected top word.                   *)

let GLUE_SPLIT_TAC t : tactic =
  ASM_CASES_TAC t THEN
  POP_ASSUM(fun th -> ASSUME_TAC th THEN
                      REWRITE_TAC[th; GLUE_BIT63_IVAL; BITVAL_CLAUSES]);;

let GLUE_R48_FINAL_TAC wvars cwv vws vtop tws ttop ows : tactic =
  let vexpr = glue_low6_plus_top vws vtop
  and texpr = glue_low6_plus_top tws ttop in
  let mkneg0 x = mk_binop `(<):int->int->bool`
                   (mk_comb(`ival:int64->int`,x)) `&0:int` in
  let tneg = mkneg0 ttop and vneg = mkneg0 vtop in
  let c1 = mk_neg tneg in
  let b' = subst [c1,`c:bool`; ttop,`x:int64`; vtop,`y:int64`]
                 `bit 63 (if c then x else y:int64)` in
  let rr = subst [vexpr,`v:int`; c1,`c:bool`; b',`b:bool`]
                 `v - (&(bitval c) - &(bitval b)) * &p_384:int` in
  let rb = mk_conj(mk_binop `(<=):int->int->bool` `&0:int` rr,
                   mk_binop `(<):int->int->bool` rr `&p_384:int`)
  and vb = subst [vexpr,`v:int`]
                 `--(&2 pow 145) < v:int /\ v < &2 pow 384 + &2 pow 145`
  and cp2 = mk_eq(vexpr,
     mk_binop `(+):int->int->int`
       (mk_comb(`int_of_num`,
                mk_comb(`bignum_of_wordlist`, glue_mk_word_list wvars)))
       (mk_binop `( * ):int->int->int` (mk_comb(`ival:int64->int`,cwv))
          `&2 pow 128 + &2 pow 96 - &2 pow 32 + &1:int`))
  and cp3 = mk_eq(texpr, mk_binop `(-):int->int->int` vexpr `&p_384:int`)
  and outnum = mk_comb(`int_of_num`,
                 mk_comb(`bignum_of_wordlist`, glue_mk_word_list ows))
  and qq = subst [cwv,`w:int64`; c1,`c:bool`; b',`b:bool`]
                 `ival(w:int64) + &(bitval c) - &(bitval b)` in
  let lvars = map (fun i -> mk_var("l_" ^ string_of_int i,`:int64`)) (0--7)
  and evars = map (fun i -> mk_var("e" ^ string_of_int i,`:int64`)) (1--7) in
  let bnum ws = mk_comb(`bignum_of_wordlist`, glue_mk_word_list ws) in
  (* the output words, and n as a word list *)
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_eq(`n:num`, bnum lvars)) SUBST1_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GLUE_R48_VALUE_WORDLIST; GLUE_R48_BOUNDED_WORDLIST] THEN
  STRIP_TAC THEN
  (* CP1: r48_value = W + 2^384 cw, using the limb bounds *)
  MP_TAC(SPECL (lvars @ evars) GLUE_R48_STAGE1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  (* RB: 0 <= R < p_384 *)
  SUBGOAL_THEN rb ASSUME_TAC THENL
   [MP_TAC(ASSUME vb) THEN MP_TAC(ASSUME cp3) THEN
    MP_TAC(ISPECL tws GLUE_BOUND6) THEN MP_TAC(ISPECL vws GLUE_BOUND6) THEN
    MP_TAC(ISPEC (bnum tws) INT_POS) THEN MP_TAC(ISPEC (bnum vws) INT_POS) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    GLUE_SPLIT_TAC tneg THENL [GLUE_SPLIT_TAC vneg; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> let c = concl th in
       mem (if is_neg c then rand c else c) [tneg; vneg]))) THEN
    REWRITE_TAC[p_384] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* OUT: the output words hold R exactly (congruent mod 2^384, both small) *)
  SUBGOAL_THEN (mk_eq(outnum, rr)) ASSUME_TAC THENL
   [MP_TAC(MATCH_MP GLUE_RB_REAL (ASSUME rb)) THEN
    REWRITE_TAC[int_eq] THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th; int_pow_th;
                GLUE_REAL_IVAL; p_384] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT; GLUE_BOUND6];
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED];
      REWRITE_TAC[REAL_ADD_RID] THEN GLUE_INTEGRALITY_TAC];
    ALL_TAC] THEN
  (* R is the remainder of W + 2^384 cw = (cw + c1 - b') p_384 + R *)
  FIRST_ASSUM(fun th ->
    if concl th = mk_eq(outnum, rr) then REWRITE_TAC[th]
    else failwith "GLUE_R48_FINAL_TAC") THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC qq THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ASSUME cp2) THEN REWRITE_TAC[p_384] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN INT_ARITH_TAC;
    MP_TAC(ASSUME rb) THEN SIMP_TAC[];
    MP_TAC(ASSUME rb) THEN REWRITE_TAC[INT_ABS_NUM] THEN SIMP_TAC[]];;

(* The whole proof.  Everything that depends on the code layout (step        *)
(* numbers, registers) is read off the decoded instructions of the           *)
(* fragment between the start and end pcs of the goal.                       *)

let GLUE_R48_TO_R64_TAC execth : tactic = fun (asl,w) ->
  let a,b = glue_pc_offsets w in
  let n = (b - a) / 4 in
  let ins = Array.init n (fun i -> glue_decoded_instr execth (a + 4 * i)) in
  let name k = glue_instr_name ins.(k-1)
  and args k = glue_instr_args ins.(k-1) in
  let dest k = hd(args k) in
  let first p = find p (1--n) in
  let is_carry_add k =
    name k = "arm_ADD" &&
    (match args k with [_;_;x] -> glue_is_shifted "ASR" x | _ -> false) in
  let k_sub = first (fun k -> name k = "arm_SUB") in
  let k_pack_end = k_sub - 1 in
  let carry_adds = filter is_carry_add (1--k_pack_end) in
  let cw_reg = dest(first (fun k -> name k = "arm_ASR" &&
                                    el 2 (args k) = `48`)) in
  let w_regs = glue_dedup (map dest
      (filter (fun k -> name k = "arm_ORR") (1--k_pack_end))) in
  let acc = glue_acc_steps ins 1 n in
  let k_first_subs = first (fun k -> name k = "arm_SUBS" && mem k acc) in
  let k_cp2 = last (filter (fun k -> k < k_first_subs) acc) in
  let k_sbc = first (fun k -> name k = "arm_SBC") in
  let k_asr = first (fun k -> k > k_sbc && name k = "arm_ASR") in
  let accin lo hi = filter (fun k -> lo <= k && k <= hi) acc in
  let sumv k = mk_var("sum_s" ^ string_of_int k,`:int64`) in
  let last_writer r k = last (filter (fun j -> j <= k && dest j = r) acc) in
  let vws = map (fun r -> sumv(last_writer r k_cp2)) w_regs
  and vtop = sumv k_cp2 in
  let tws = map sumv (accin (k_cp2 + 1) (k_sbc - 1))
  and ttop = sumv k_sbc in
  let ows = map (fun r -> sumv(last_writer r n)) w_regs in
  let vexpr = glue_low6_plus_top vws vtop
  and texpr = glue_low6_plus_top tws ttop in
  let wvars = map (fun i -> mk_var("w" ^ string_of_int i,`:int64`)) (0--5) in
  let cwv = `cw:int64` in
  let cp2 = mk_eq(vexpr,
     mk_binop `(+):int->int->int`
       (mk_comb(`int_of_num`,
                mk_comb(`bignum_of_wordlist`, glue_mk_word_list wvars)))
       (mk_binop `( * ):int->int->int` (mk_comb(`ival:int64->int`,cwv))
          `&2 pow 128 + &2 pow 96 - &2 pow 32 + &1:int`))
  and cp3 = mk_eq(texpr, mk_binop `(-):int->int->int` vexpr `&p_384:int`) in
  (MAP_EVERY X_GEN_TAC [`dst:int64`; `src:int64`; `n:num`; `pc:num`] THEN
   REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN DISCH_TAC THEN
   REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
   BIGNUM_DIGITIZE_TAC "l_" `read (memory :> bytes(src,8 * 8)) s0` THEN
   (* stage 1: sequential carries (abbreviated e1..e7), then the packing *)
   MAP_EVERY (fun k ->
     ARM_STEPS_TAC execth [k] THEN
     (if mem k carry_adds then
        GLUE_ABBREV_REG_TAC (dest k)
          ("e" ^ string_of_int (index k carry_adds + 1))
      else ALL_TAC)) (1--k_pack_end) THEN
   MAP_EVERY (fun (r,v) -> GLUE_ABBREV_REG_TAC r (fst(dest_var v)))
             (zip (w_regs @ [cw_reg]) (wvars @ [cwv])) THEN
   GLUE_ISHR48_BOUND_TAC cwv THEN DISCH_TAC THEN
   (* stage 2: V = W + cw * (2^384 mod p_384) *)
   ARM_ACCSTEPS_TAC execth (accin (k_pack_end + 1) k_cp2)
                    ((k_pack_end + 1)--k_cp2) THEN
   GLUE_CP2_TAC cp2 THEN GLUE_VB_TAC vexpr wvars THEN
   (* stage 3: T = V - p_384, then the selections *)
   ARM_ACCSTEPS_TAC execth (accin (k_cp2 + 1) k_asr) ((k_cp2 + 1)--k_asr) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; INT_SUB_RZERO]) THEN
   GLUE_CP3_TAC cp3 vexpr THEN
   (* stage 4: the masked addition of p_384 and the stores *)
   ARM_ACCSTEPS_TAC execth (accin (k_asr + 1) n) ((k_asr + 1)--n) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   GLUE_R48_FINAL_TAC wvars cwv vws vtop tws ttop ows) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let glue_r48_to_r64_template =
 `!dst src n pc.
    nonoverlapping (word pc,glue_len) (dst,48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) glue_mc /\
              read PC s = word(pc + glue_off) /\
              read glue_dreg s = dst /\ read glue_sreg s = src /\
              bignum_from_memory(src,8) s = n)
         (\s. read PC s = word(pc + glue_end) /\
              (r48_bounded (--(&2 pow 62),&2 pow 62) n
               ==> &(bignum_from_memory(dst,6) s) = r48_value n rem &p_384))
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                     X14; X15; X16; X17] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(dst,48)])`;;

let glue_r48_to_r64_spec execth off dreg sreg =
  glue_instantiate execth off (off + 4 * glue_n_r48_to_r64)
    [dreg, `glue_dreg:(armstate,int64)component`;
     sreg, `glue_sreg:(armstate,int64)component`] glue_r48_to_r64_template;;

let prove_glue_r48_to_r64 execth off dreg sreg =
  prove(glue_r48_to_r64_spec execth off dreg sreg,
        GLUE_R48_TO_R64_TAC execth);;

(* ========================================================================= *)
(* The glue piece recode(src, dst): scalar k (6 words at [src], any value <  *)
(* 2^384) -> ten chunk words A_0, B_0, ..., A_4, B_4 at [dst] with 2^64 A_v  *)
(* + B_v = 2^51 chunk_v, chunk_v = (u DIV 2^(77 v)) MOD 2^77, u =            *)
(* glue_recode_u k:                                                          *)
(*   k1 = k MOD n_384 (one conditional subtraction: k < 2^384 < 2 n_384),    *)
(*   k' = glue_half_n384 k1 (k1 / 2 mod n_384), u = k' + C0 < 2^385.         *)
(* src and dst may overlap (src is loaded before dst is written).            *)
(* ========================================================================= *)

(* the words of C0 used by the code                                          *)

let GLUE_RECODE_C0_WORDS = prove
 (`glue_recode_c0 =
   bignum_of_wordlist
    [word 0x8989f34a999d6b46; word 0x53f2f926dba78c42;
     word 0x1c4e593f05e46910; word 0; word 0; word 0x8000000000000000]`,
  REWRITE_TAC[glue_recode_c0; n_384; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* Basic facts: 2 k' == k mod n_384, and the range of u                      *)

let GLUE_HALF_N384 = prove
 (`!x. x < n_384
       ==> glue_half_n384 x < n_384 /\ (2 * glue_half_n384 x) MOD n_384 = x`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[glue_half_n384] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ARITH_RULE `(2 * m) DIV 2 = m`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EVEN]) THEN
    REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ODD n_384` MP_TAC THENL
     [REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE
     `(SUC(2 * m) + SUC(2 * n)) DIV 2 = m + n + 1`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC]);;

let GLUE_RECODE_U_BOUND = prove
 (`!k. glue_recode_u k < 2 EXP 385`,
  GEN_TAC THEN REWRITE_TAC[glue_recode_u] THEN
  MP_TAC(SPEC `k MOD n_384` GLUE_HALF_N384) THEN
  REWRITE_TAC[MOD_LT_EQ; n_384; ARITH_EQ] THEN
  REWRITE_TAC[GSYM n_384] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a < n_384 /\ n_384 + c <= e ==> a + c < e`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[glue_recode_c0; n_384] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Word-level helpers for the halving and the chunk extraction.              *)
(* ------------------------------------------------------------------------- *)

(* the odd mask: x AND -(r0 AND 1)                                           *)

let GLUE_VAL_ODDMASK = prove
 (`!(x:int64) (y:int64).
     &(val(word_and y (word_sub (word 0) (word_and x (word 1))))):real =
     &(bitval(bit 0 x)) * &(val y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word_and (x:int64) (word 1) = word(bitval(bit 0 x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC BITBLAST_RULE;
    REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK]] THEN
  BOOL_CASES_TAC `bit 0 (x:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_0] THEN REAL_ARITH_TAC);;

let GLUE_EVEN_BIGNUM = prove
 (`!(w:int64) ws. EVEN(bignum_of_wordlist (CONS w ws)) <=> ~bit 0 w`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH_EVEN;
              ARITH_EQ; BIT_LSB; NOT_ODD]);;

let GLUE_HALF_STEP = prove
 (`!r b. (b <=> ~EVEN r)
         ==> glue_half_n384 r = (r + bitval b * n_384) DIV 2`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[glue_half_n384] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

(* the halving across seven words (s6 the carry word, val s6 < 2)            *)

let GLUE_HALVE7 = prove
 (`!(s0:int64) (s1:int64) (s2:int64) (s3:int64) (s4:int64) (s5:int64)
    (s6:int64).
     val s6 < 2
     ==> bignum_of_wordlist
          [word_subword (word_join s1 s0:int128) (1,64);
           word_subword (word_join s2 s1:int128) (1,64);
           word_subword (word_join s3 s2:int128) (1,64);
           word_subword (word_join s4 s3:int128) (1,64);
           word_subword (word_join s5 s4:int128) (1,64);
           word_subword (word_join s6 s5:int128) (1,64)] =
         (bignum_of_wordlist [s0;s1;s2;s3;s4;s5] + 2 EXP 384 * val s6) DIV 2`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(s0:int64) MOD 2` THEN
  REWRITE_TAC[ARITH_RULE `x MOD 2 < 2`] THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; ARITH; bignum_of_wordlist] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(s6:int64) MOD 2 = val s6` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun j ->
    let vw = mk_comb(`val:int64->num`, mk_var("s"^string_of_int j,`:int64`)) in
    MP_TAC(SPECL [vw; `2`] (CONJUNCT1 DIVISION_SIMP)) THEN
    ABBREV_TAC (mk_eq(mk_var("q"^string_of_int j,`:num`),
                      mk_binop `(DIV):num->num->num` vw `2`)) THEN
    ABBREV_TAC (mk_eq(mk_var("r"^string_of_int j,`:num`),
                      mk_binop `(MOD):num->num->num` vw `2`)))
   (0--5) THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ARITH_TAC);;

(* chunk extraction: a 192-bit window of three words                         *)

let GLUE_VAL_JOIN128 = prove
 (`!(x:int64) (y:int64). val(word_join x y:int128) = 2 EXP 64 * val x + val y`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[]);;

let GLUE_BIGNUM3 = prove
 (`!(a:int64) (b:int64) (c:int64) rest.
     bignum_of_wordlist (CONS a (CONS b (CONS c rest))) =
     val(word_join c (word_join b a:int128):(192)word) +
     2 EXP 192 * bignum_of_wordlist rest`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE o
    lhand o rand o snd) THEN
  REWRITE_TAC[DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GLUE_VAL_JOIN128; bignum_of_wordlist] THEN ARITH_TAC);;

let GLUE_WINDOW192 = prove
 (`!x r s k. s + k <= 192
             ==> ((x + 2 EXP 192 * r) DIV 2 EXP s) MOD 2 EXP k =
                 (x DIV 2 EXP s) MOD 2 EXP k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 192 = 2 EXP s * 2 EXP k * 2 EXP (192 - s - k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `x + (a * b * c) * r = (b * c * r) * a + x`] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[ARITH_RULE `b * c * r + x = (c * r) * b + x`; MOD_MULT_ADD]);;

let GLUE_VAL_CHUNK77 = prove
 (`!(w:(192)word) s.
     val(word_shl (word_zx (word_subword w (s,77):(77)word):int128) 51) =
     2 EXP 51 * ((val w DIV 2 EXP s) MOD 2 EXP 77)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_SUBWORD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_ZX o
    rand o lhand o lhand o snd) THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD_SUBWORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`val(w:(192)word) DIV 2 EXP s`; `2 EXP 77`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let GLUE_CHUNK_LEMMA = prove
 (`!(a:int64) (b:int64) (c:int64) rest s (x:int64) (y:int64).
     s + 77 <= 192 /\
     word_join x y:int128 =
     word_shl (word_zx (word_subword (word_join c (word_join b a:int128)
                                       :(192)word) (s,77):(77)word)) 51
     ==> 2 EXP 64 * val x + val y =
         2 EXP 51 *
         ((bignum_of_wordlist (CONS a (CONS b (CONS c rest))) DIV 2 EXP s)
          MOD 2 EXP 77)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM GLUE_VAL_JOIN128] THEN
  ASM_REWRITE_TAC[GLUE_VAL_CHUNK77; GLUE_BIGNUM3] THEN
  ASM_SIMP_TAC[GLUE_WINDOW192]);;

let GLUE_BIGNUM_DIV_PEEL = prove
 (`!(w:int64) ws m.
     bignum_of_wordlist (CONS w ws) DIV 2 EXP (64 + m) =
     bignum_of_wordlist ws DIV 2 EXP m`,
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; BIGNUM_OF_WORDLIST_DIV]);;

(* bignum_of_wordlist (CONS w ws) DIV 2 EXP m  (numeral m >= 64)  -->        *)
(* bignum_of_wordlist ws DIV 2 EXP (m - 64), repeatedly                      *)

let GLUE_PEEL_CONV =
  let pth = GLUE_BIGNUM_DIV_PEEL in
  let rec conv tm =
    match tm with
      Comb(Comb(Const("DIV",_),l),Comb(Comb(Const("EXP",_),two),mt))
        when is_numeral mt && dest_small_numeral mt >= 64 &&
             is_comb l && rator l = `bignum_of_wordlist` &&
             is_cons(rand l) ->
        let m = dest_small_numeral mt in
        let w,ws = dest_cons(rand l) in
        let th = SPECL [w; ws; mk_small_numeral(m - 64)] pth in
        let th' = CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV))) th in
        (CONV_RULE(RAND_CONV conv) th')
    | _ -> REFL tm in
  fun tm ->
    let th = conv tm in
    if rand(concl th) = tm then failwith "GLUE_PEEL_CONV" else th;;

(* ------------------------------------------------------------------------- *)
(* The final chunk goal for one v: peel whole words off u, then the window   *)
(* lemma, then a pure word identity (BITBLAST).                              *)
(* ------------------------------------------------------------------------- *)

let GLUE_CHUNK_TAC : tactic =
  CONV_TAC(RAND_CONV(RAND_CONV(LAND_CONV(TRY_CONV GLUE_PEEL_CONV)))) THEN
  MATCH_MP_TAC GLUE_CHUNK_LEMMA THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; CONV_TAC BITBLAST_RULE];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let glue_recode_template =
 `!src dst k pc.
    nonoverlapping (word pc,glue_len) (dst,80)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) glue_mc /\
              read PC s = word(pc + glue_off) /\
              read glue_sreg s = src /\ read glue_dreg s = dst /\
              bignum_from_memory(src,6) s = k)
         (\s. read PC s = word(pc + glue_end) /\
              !v. v < 5
                  ==> 2 EXP 64 * bigdigit (bignum_from_memory(dst, 10) s)
                    (2 * v) +
                      bigdigit (bignum_from_memory(dst,10) s) (2 * v + 1) =
                      2 EXP 51 * ((glue_recode_u k DIV 2 EXP (77 * v)) MOD 2
                                  EXP 77))
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                     X14; X15; X16; X17] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(dst,80)])`;;

let glue_recode_spec execth off sreg dreg =
  glue_instantiate execth off (off + 4 * glue_n_recode)
    [sreg, `glue_sreg:(armstate,int64)component`;
     dreg, `glue_dreg:(armstate,int64)component`] glue_recode_template;;

(* ------------------------------------------------------------------------- *)
(* The proof.  The layout (step numbers, registers) is read off the decoded  *)
(* instructions of the fragment between the start and end pcs of the goal:   *)
(*   stage A  1 .. last CSEL          k mod n (subs/sbcs chain, 6 csels)     *)
(*   stage B1 .. first ADC            k + (k odd ? n : 0), carry word c6     *)
(*   stage B2 the EXTRs after it      k' = (that) / 2                        *)
(*   stage C  .. second ADC           u = k' + C0, top word u6               *)
(*   stage D  .. end                  chunk words and stores                 *)
(* ------------------------------------------------------------------------- *)

let glue_recode_layout execth (a,b) =
  let n = (b - a) / 4 in
  let ins = Array.init n (fun i -> glue_decoded_instr execth (a + 4 * i)) in
  let name k = glue_instr_name ins.(k-1) in
  let dest k = hd(glue_instr_args ins.(k-1)) in
  let acc = filter (fun k ->
    mem (name k) ["arm_ADDS"; "arm_ADCS"; "arm_SUBS"; "arm_SBCS"] &&
    (match dest k with Const("ZR",_) -> false | _ -> true)) (1--n) in
  let csels = filter (fun k -> name k = "arm_CSEL") (1--n) in
  let adcs = filter (fun k -> name k = "arm_ADC") (1--n) in
  if length acc <> 18 || length csels <> 6 || length adcs <> 2
  then failwith "glue_recode_layout: unexpected code shape" else
  let k_csel_end = last csels in
  let k_adc1 = el 0 adcs and k_adc2 = el 1 adcs in
  let k_b2_end =
    find (fun k -> k > k_adc1 && name k <> "arm_EXTR") (1--n) - 1 in
  let part lo hi = filter (fun k -> lo <= k && k <= hi) acc in
  let acc_a = part 1 k_csel_end
  and acc_b = part (k_csel_end + 1) k_adc1
  and acc_c = part (k_b2_end + 1) k_adc2 in
  if map length [acc_a; acc_b; acc_c] <> [6; 6; 6] || k_b2_end - k_adc1 <> 6
  then failwith "glue_recode_layout: unexpected stage sizes" else
  n, acc_a, acc_b, acc_c, k_csel_end, k_adc1, k_b2_end, k_adc2,
  map dest csels, map dest ((k_adc1 + 1)--k_b2_end), dest k_adc1, dest k_adc2;;

let GLUE_RECODE_TAC execth : tactic = fun (asl,w) ->
  let n, acc_a, acc_b, acc_c, k_csel_end, k_adc1, k_b2_end, k_adc2,
      kregs, hregs, c6reg, u6reg =
    glue_recode_layout execth (glue_pc_offsets w) in
  let sumv k = mk_var("sum_s" ^ string_of_int k,`:int64`) in
  let wv s i = mk_var(s ^ string_of_int i,`:int64`) in
  let rvars = map (wv "r") (0--5) and hvars = map (wv "h") (0--5) in
  let bnum ws = mk_comb(`bignum_of_wordlist`, glue_mk_word_list ws) in
  let plus_top ws top =
    mk_binop `(+):num->num->num` (bnum ws)
      (mk_binop `( * ):num->num->num` `2 EXP 384`
         (mk_comb(`val:int64->num`, top))) in
  let carry = mk_var("carry_s" ^ string_of_int (last acc_a),`:bool`) in
  let cpb1 = mk_eq(plus_top (map sumv acc_b) `c6:int64`,
     mk_binop `(+):num->num->num` (bnum rvars)
       (subst [hd rvars,`x:int64`] `bitval(bit 0 (x:int64)) * n_384`))
  and cpb2 = mk_eq(bnum hvars, mk_comb(`glue_half_n384`, bnum rvars))
  and cpc = mk_eq(plus_top (map sumv acc_c) `u6:int64`,
     mk_binop `(+):num->num->num` (bnum hvars) `glue_recode_c0`)
  and ufact = mk_eq(`glue_recode_u k`, bnum (map sumv acc_c @ [`u6:int64`]))
  and cpa = mk_eq(bnum rvars, `k MOD n_384`) in
  let CPA_TAC : tactic = fun (asl,w) ->
    let rws = map (fun r -> glue_read_value r asl) kregs in
    (SUBGOAL_THEN (mk_eq(bnum rws, `k MOD n_384`)) ASSUME_TAC THENL
     [ASM_CASES_TAC `k < n_384` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[MOD_LT] THEN EXPAND_TAC "k" THEN
        REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `k MOD n_384 = k - n_384` SUBST1_TAC THENL
       [MP_TAC(SPECL [`k:num`; `n_384`] MOD_CASES) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC `k < 2 EXP (64 * 6)` THEN REWRITE_TAC[n_384] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
      EXPAND_TAC "k" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_ADD;
                  GSYM REAL_OF_NUM_MUL;
                  GSYM REAL_OF_NUM_POW; REAL_ADD_RID; REAL_MUL_RZERO] THEN
      MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
      MAP_EVERY EXISTS_TAC [`384`; `&0:real`] THEN
      CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_POW; REAL_OF_NUM_MUL] THEN
        ASM_REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `x:real < y ==> x - &n < y`) THEN
        REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[n_384] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
      ALL_TAC]) (asl,w) in
  (MAP_EVERY X_GEN_TAC [`src:int64`; `dst:int64`; `k:num`; `pc:num`] THEN
   REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN DISCH_TAC THEN
   BIGNUM_TERMRANGE_TAC `6` `k:num` THEN
   REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
   BIGNUM_DIGITIZE_TAC "k_" `read (memory :> bytes(src,8 * 6)) s0` THEN
   (* stage A: k1 = k mod n_384 by one conditional subtraction *)
   ARM_ACCSTEPS_TAC execth acc_a (1--k_csel_end) THEN
   SUBGOAL_THEN (mk_iff(carry,`k < n_384`)) SUBST_ALL_TAC THENL
    [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
     EXPAND_TAC "k" THEN REWRITE_TAC[n_384; GSYM REAL_OF_NUM_ADD] THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
     ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
     ALL_TAC] THEN
   CPA_TAC THEN
   MAP_EVERY (fun (r,v) -> GLUE_ABBREV_REG_TAC r (fst(dest_var v)))
             (zip kregs rvars) THEN
   (* stage B1: k1 + (k1 odd ? n_384 : 0), with carry word c6 *)
   ARM_ACCSTEPS_TAC execth acc_b ((k_csel_end + 1)--k_adc1) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
   GLUE_ABBREV_REG_TAC c6reg "c6" THEN
   SUBGOAL_THEN cpb1 ASSUME_TAC THENL
    [GLUE_EXPAND_TAC "c6" THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                 GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; REAL_ADD_RID;
                 REAL_MUL_RZERO; VAL_WORD_BITVAL] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
     REWRITE_TAC[GLUE_VAL_ODDMASK; n_384; VAL_WORD; DIMINDEX_64] THEN
     CONV_TAC NUM_REDUCE_CONV THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
   (* stage B2: k' = (that) / 2 = glue_half_n384 k1 *)
   ARM_STEPS_TAC execth ((k_adc1 + 1)--k_b2_end) THEN
   MAP_EVERY (fun (r,v) -> GLUE_ABBREV_REG_TAC r (fst(dest_var v)))
             (zip hregs hvars) THEN
   SUBGOAL_THEN cpb2 ASSUME_TAC THENL
    [MP_TAC(SPECL (map sumv acc_b @ [`c6:int64`]) GLUE_HALVE7) THEN
     ANTS_TAC THENL
      [GLUE_EXPAND_TAC "c6" THEN REWRITE_TAC[VAL_WORD_BITVAL; bitval] THEN
       COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
       ALL_TAC] THEN
     MAP_EVERY (GLUE_EXPAND_TAC o fst o dest_var) hvars THEN
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ASSUME cpb1] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC GLUE_HALF_STEP THEN
     REWRITE_TAC[GLUE_EVEN_BIGNUM];
     ALL_TAC] THEN
   (* stage C: u = k' + C0, top word u6 *)
   ARM_ACCSTEPS_TAC execth acc_c ((k_b2_end + 1)--k_adc2) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
   GLUE_ABBREV_REG_TAC u6reg "u6" THEN
   SUBGOAL_THEN cpc ASSUME_TAC THENL
    [GLUE_EXPAND_TAC "u6" THEN REWRITE_TAC[GLUE_RECODE_C0_WORDS] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                 GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; REAL_ADD_RID;
                 REAL_MUL_RZERO; VAL_WORD_BITVAL] THEN
     ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
   (* u as a word list *)
   SUBGOAL_THEN ufact ASSUME_TAC THENL
    [REWRITE_TAC[glue_recode_u; GSYM(ASSUME cpa); GSYM(ASSUME cpb2);
                 GSYM(ASSUME cpc)] THEN
     REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
     ALL_TAC] THEN
   (* stage D: the chunk words and the stores *)
   ARM_STEPS_TAC execth ((k_adc2 + 1)--n) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
   CONV_TAC EXPAND_CASES_CONV THEN
   CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
   CONV_TAC(DEPTH_CONV GLUE_BIGDIGIT_WORDLIST_CONV) THEN
   REPEAT CONJ_TAC THEN GLUE_CHUNK_TAC) (asl,w);;

let prove_glue_recode execth off sreg dreg =
  prove(glue_recode_spec execth off sreg dreg, GLUE_RECODE_TAC execth);;

(* ========================================================================= *)
(* The glue piece lookup: the constant-time column lookups. x0 = rm + 64     *)
(* (record base), x1 = tab (16 entries of 128 bytes: x cell, then n cell),   *)
(* x2 = ch (the ten chunk words A_0, B_0, ..., A_4, B_4 written by recode).  *)
(* 39 passes, two columns per pass. Result: zeros at [rm, rm + 64) and for c *)
(* = 0..77 the record at rm + 64 + 128 c: the x cell of entry idx_c and its  *)
(* n cell, limbwise negated when b4_c is false.                              *)
(*                                                                           *)
(* Entry points: glue_lookup_spec execth off (the statement at byte offset   *)
(* off of the code of execth), GLUE_LOOKUP_TAC execth (proves it; all step   *)
(* numbers and registers are read off the decoded instructions) and          *)
(* prove_glue_lookup execth off. At the end: GLUE_LOOKUP_U (b4/idx from      *)
(* recode's u) and GLUE_NEG48 (r48_value of the negated cell).               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemmas for the simulation: shifted chunk words, cells, masks, selection.  *)
(* ------------------------------------------------------------------------- *)

let GLUE_CHUNKW_BOUND = prove
 (`!chw v. glue_chunkw chw v < 2 EXP 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[glue_chunkw] THEN
  MP_TAC(SPECL [`chw:num`; `2 * v`] BIGDIGIT_BOUND) THEN
  MP_TAC(SPECL [`chw:num`; `2 * v + 1`] BIGDIGIT_BOUND) THEN
  ARITH_TAC);;

let GLUE_HI_LO_0 = prove
 (`!chw v. glue_hi chw v 0 = word(bigdigit chw (2 * v)) /\
           glue_lo chw v 0 = word(bigdigit chw (2 * v + 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[glue_hi; glue_lo; glue_chunkw; EXP; MULT_CLAUSES] THEN
  MP_TAC(SPECL [`chw:num`; `2 * v + 1`] BIGDIGIT_BOUND) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 * a + b = a * 2 EXP 64 + b`] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIV_LT] THEN
    REWRITE_TAC[ADD_CLAUSES];
    ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 * a + b = a * 2 EXP 64 + b`] THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;

(* one single-bit left shift of A_v:B_v (extr #63, lsl #1)                   *)

let GLUE_LO_SHIFT = prove
 (`!chw v n. word_shl (glue_lo chw v n) 1 = glue_lo chw v (n + 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[glue_lo; word_shl; VAL_WORD; DIMINDEX_64] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN AP_TERM_TAC THEN
  REWRITE_TAC[DIMINDEX_64; EXP_ADD; MULT_ASSOC] THEN
  CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[EXP_1]);;

let GLUE_HI_SHIFT = prove
 (`!chw v n.
     word_subword (word_join (glue_hi chw v n) (glue_lo chw v n):int128)
                  (63,64) = glue_hi chw v (n + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[glue_hi; glue_lo] THEN
  ABBREV_TAC `z = glue_chunkw chw v * 2 EXP n` THEN
  SUBGOAL_THEN `glue_chunkw chw v * 2 EXP (n + 1) = 2 * z` SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_JOIN; VAL_WORD;
              DIMINDEX_64; DIMINDEX_128] THEN
  REWRITE_TAC[GSYM MOD_MULT_MOD; GSYM EXP_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  REWRITE_TAC[ARITH_RULE `128 = 63 + 65`; EXP_ADD; GSYM DIV_MOD] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `64 = 1 + 63`; EXP_ADD; GSYM DIV_DIV] THEN
  REWRITE_TAC[EXP_1; ARITH_RULE `(2 * z) DIV 2 = z`]);;

(* the top bit of A_v after n shifts is bit 127 - n of 2^64 A_v + B_v        *)

let GLUE_HI_TOPBIT = prove
 (`!chw v n. n <= 127
             ==> word_ushr (glue_hi chw v n) 63 =
                 word(bitval(glue_lookup_bit chw v n))`,
  let lemma = prove
   (`!x. (x MOD 2 EXP 64) DIV 2 EXP 63 = (x DIV 2 EXP 63) MOD 2`,
    REWRITE_TAC[DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[glue_hi; glue_lookup_bit; GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD;
              DIMINDEX_64; BITVAL_ODD] THEN
  SUBGOAL_THEN `(glue_chunkw chw v DIV 2 EXP (127 - n)) MOD 2 < 2 EXP 64`
  (fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[lemma] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  SUBGOAL_THEN `2 EXP 127 = 2 EXP n * 2 EXP (127 - n)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

(* the four 128-bit words of a 64-byte cell, in terms of its digits          *)

let GLUE_CELL_Q4 = prove
 (`!a x s.
     read (memory :> bytes(a,64)) s = x
     ==> read (memory :> bytes128 a) s =
         word_join (word(bigdigit x 1):int64) (word(bigdigit x 0):int64) /\
         read (memory :> bytes128 (word_add a (word 16))) s =
         word_join (word(bigdigit x 3):int64) (word(bigdigit x 2):int64) /\
         read (memory :> bytes128 (word_add a (word 32))) s =
         word_join (word(bigdigit x 5):int64) (word(bigdigit x 4):int64) /\
         read (memory :> bytes128 (word_add a (word 48))) s =
         word_join (word(bigdigit x 7):int64) (word(bigdigit x 6):int64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_VAL; READ_MEMORY_BYTESIZED_SPLIT] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD_0]);;

let GLUE_CMEQ_MASK = prove
 (`!(q:int64) (idx:int64).
     word_join
      (word_neg(word(bitval(q =
                            word_subword (word_join idx idx:int128) (64, 64))))
       :int64)
      (word_neg(word(bitval(q =
                            word_subword (word_join idx idx:int128) (0, 64))))
       :int64)
     :int128 = glue_mask (q = idx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_BLAST
              `word_subword (word_join (x:int64) x:int128) (64, 64):int64 = x`;
              WORD_BLAST `word_subword (word_join (x:int64) x:int128) (0,
                  64):int64 = x`] THEN
  REWRITE_TAC[glue_mask] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV);;

let GLUE_BIT_MASK = prove
 (`!b (d:int128) n.
     word_or (word_and d (word_not (glue_mask b))) (word_and n (glue_mask b)) =
     if b then n else d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[glue_mask] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let GLUE_AND_MASK = prove
 (`!b (n:int128). word_and (glue_mask b) n = if b then n else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[glue_mask] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* the result of the 16 conditional selections                               *)

let GLUE_SEL16 =
  let tm = `if word 15 = (idx:int64) then f 15 else if word 14 =
            idx then f 14 else
            if word 13 = idx then f 13 else if word 12 = idx then f 12 else
            if word 11 = idx then f 11 else if word 10 = idx then f 10 else
            if word 9 = idx then f 9 else if word 8 = idx then f 8 else
            if word 7 = idx then f 7 else if word 6 = idx then f 6 else
            if word 5 = idx then f 5 else if word 4 = idx then f 4 else
            if word 3 = idx then f 3 else if word 2 = idx then f 2 else
            if word 1 = idx then f 1 else if word 0 = idx then f 0
            else (word 0:int128)` in
  let th0 = prove
   (mk_forall(`f:num->int128`, mk_forall(`n:num`,
      mk_imp(`n < 16`, mk_eq(subst [`word n:int64`,`idx:int64`] tm,
                             `(f:num->int128) n`)))),
    GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]) in
  prove
   (mk_forall(`idx:int64`, mk_forall(`f:num->int128`,
      mk_imp(`val(idx:int64) < 16`,
             mk_eq(tm, `(f:num->int128)(val(idx:int64))`)))),
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `f:num->int128` th0)) THEN
    REWRITE_TAC[WORD_VAL]);;

let GLUE_BYTES64_SPLIT128 = prove
 (`!a s. read (memory :> bytes(a,8 * 8)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT)] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;

let GLUE_JOIN4_WORDLIST = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7:int64.
     val(word_join a1 a0:int128) + 2 EXP 128 * val(word_join a3 a2:int128) +
     2 EXP 256 * val(word_join a5 a4:int128) +
     2 EXP 384 * val(word_join a7 a6:int128) =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7]`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC);;

let GLUE_DIGITS_WORDLIST = prove
 (`!x. x < 2 EXP 512
       ==> bignum_of_wordlist
            [word(bigdigit x 0):int64; word(bigdigit x 1); word(bigdigit x 2);
             word(bigdigit x 3); word(bigdigit x 4); word(bigdigit x 5);
             word(bigdigit x 6); word(bigdigit x 7)] = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `8`] BIGDIGITSUM_WORKS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `64 * 8 = 512`] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  REWRITE_TAC[GSYM numseg; ARITH_RULE `i < 8 <=> 0 <= i /\ i <= 7`] THEN
  CONV_TAC(RAND_CONV(EXPAND_NSUM_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; BIGDIGIT_BOUND] THEN ARITH_TAC);;

let GLUE_NEG_LANES = prove
 (`!(sg:int64) (a:int64) (b:int64).
     word_join
      (word_sub
        (word_subword
         (word_xor (word_join sg sg:int128) (word_join a b:int128))
                      (64,64):int64)
        (word_subword (word_join sg sg:int128) (64,64)))
      (word_sub
        (word_subword
         (word_xor (word_join sg sg:int128) (word_join a b:int128))
                      (0,64):int64)
        (word_subword (word_join sg sg:int128) (0,64))):int128 =
     word_join (word_sub (word_xor sg a) sg) (word_sub (word_xor sg b) sg)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_BLAST `word_subword (word_xor (x:int128) y) (64,64):int64 =
                          word_xor (word_subword x (64, 64))
                            (word_subword y (64, 64))`;
              WORD_BLAST `word_subword (word_xor (x:int128) y) (0,64):int64 =
                          word_xor (word_subword x (0, 64))
                            (word_subword y (0, 64))`;
              WORD_BLAST `word_subword (word_join (x:int64) (y:int64):int128)
                                       (64,64):int64 = x`;
              WORD_BLAST `word_subword (word_join (x:int64) (y:int64):int128)
                                       (0,64):int64 = y`]);;

let GLUE_SG_CASES = prove
 (`!b (x:int64).
     word_sub (word_xor (word_sub (word(bitval b)) (word 1)) x)
              (word_sub (word(bitval b)) (word 1)) =
     if b then x else word_neg x`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC WORD_BLAST);;

let GLUE_BYTES64_SPLIT128_64 =
  REWRITE_RULE[ARITH_RULE `8 * 8 = 64`] GLUE_BYTES64_SPLIT128;;

let GLUE_IDX_LT16 = prove
 (`!chw c. glue_lookup_idx chw c < 16`,
  REPEAT GEN_TAC THEN REWRITE_TAC[glue_lookup_idx] THEN
  MAP_EVERY (fun v -> MP_TAC(ISPEC (subst [mk_small_numeral v,`v:num`]
      `~(glue_lookup_bit chw v c <=> glue_lookup_b4 chw c)`) BITVAL_BOUND))
    (0--3) THEN ARITH_TAC);;

let GLUE_TABLE_BOUNDS = prove
 (`!tab tx tn s.
     (!j. j < 16
          ==> read (memory :> bytes (word_add tab (word (128 * j)),8 * 8)) s =
              tx j /\
              read (memory :> bytes (word_add tab (word (128 * j + 64)),
                                     8 * 8)) s =
              tn j)
     ==> !j. j < 16 ==> tx j < 2 EXP 512 /\ tn j < 2 EXP 512`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[ARITH_RULE `512 = 64 * 8`; BIGNUM_FROM_MEMORY_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers.                                                       *)
(* ------------------------------------------------------------------------- *)

(* word_add (word_add a (word m)) (word n) -> word_add a (word (m + n))      *)

let GLUE_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[WORD_ADD_0];;

let GLUE_OFFSET_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* The 128 facts  read (memory :> bytes128 (word_add tab (word K))) s0 =     *)
(* word_join (word(bigdigit (tx j) m+1)) (word(bigdigit (tx j) m)) (and tn)  *)
(* from the quantified table assumption.                                     *)

let GLUE_TABLE_FACTS_TAC : tactic = fun (asl,w) ->
  let th = snd(find (fun (_,th) ->
     let c = concl th in is_forall c &&
       (let v,b = dest_forall c in is_imp b &&
          (try rand(lhand b) = `16` with Failure _ -> false) &&
          can (find_term ((=) `tx:num->num`)) b)) asl) in
  let facts j =
    let th1 = SPEC (mk_small_numeral j) th in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
    let cs = CONJUNCTS th2 in
    flat(map (fun c ->
      let c1 = CONV_RULE NUM_REDUCE_CONV c in
      CONJUNCTS(CONV_RULE GLUE_ADDR_CONV (MATCH_MP GLUE_CELL_Q4 c1))) cs) in
  MAP_EVERY ASSUME_TAC (flat(map facts (0--15))) (asl,w);;

(* Normal form of the selection registers (masks, BIT, AND).                 *)

let glue_is_qread th =
  let c = concl th in
  is_eq c && (let l = lhs c in is_comb l && is_comb(rator l) &&
    (match rator(rator l) with Const("read",_) -> true | _ -> false) &&
    (match rand(rator l) with
       Const(n,_) -> String.length n >= 2 && n.[0] = 'Q'
     | _ -> false));;

let GLUE_SEL_NORM_TAC : tactic =
  RULE_ASSUM_TAC(fun th -> if glue_is_qread th
    then REWRITE_RULE[GLUE_CMEQ_MASK; GLUE_BIT_MASK;
                      GLUE_AND_MASK] th else th);;

(* Drop the (no longer needed) table facts of entry q.                       *)

let glue_tab_addr_off th =
  let c = concl th in
  if not (is_eq c) then -1 else
  let l = lhs c in
  try
    let comp = rand(rator l) in
    let f,args = strip_comb comp in
    if fst(dest_const f) <> ":>" then -1 else
    let b = el 1 args in
    let bf,ba = dest_comb b in
    if fst(dest_const bf) <> "bytes128" then -1 else
    if ba = `tab:int64` then 0 else
    let w,ofs = dest_binop `word_add:int64->int64->int64` ba in
    if w <> `tab:int64` then -1 else dest_small_numeral(rand ofs)
  with Failure _ -> -1;;

let GLUE_DROP_ENTRY_TAC q : tactic =
  let lo = 128 * q and hi = 128 * q + 128 in
  fun (asl,w) ->
    ALL_TAC (filter (fun (_,th) -> let k = glue_tab_addr_off th in
                       not (lo <= k && k < hi)) asl, w);;

(* val idx = glue_lookup_idx chw c, by cases on the five column bits.        *)

let GLUE_BITS_CASES_TAC : tactic = fun (asl,w) ->
  let bits = setify(find_terms (fun t ->
     try let f,args = strip_comb t in
         fst(dest_const f) = "glue_lookup_bit" && length args = 3
     with Failure _ -> false) w) in
  let vs = map (fun j -> mk_var("gb" ^ string_of_int j,`:bool`))
               (1--length bits) in
  (MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v)) (zip bits vs) THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN BOOL_CASES_TAC v) (rev vs)) (asl,w);;

let GLUE_IDX_VAL_TAC idxname c : tactic =
  let idx = mk_var(idxname,`:int64`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`val:int64->num`,idx),
                      list_mk_comb(`glue_lookup_idx`,[`chw:num`; c])))
   ASSUME_TAC THENL
   [GLUE_EXPAND_TAC idxname THEN
    REWRITE_TAC[glue_lookup_idx; glue_lookup_b4] THEN
    GLUE_BITS_CASES_TAC THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);
    ALL_TAC];;

(* The 16-way selection chains -> the selected entry (GLUE_SEL16).           *)

let GLUE_SEL_FINAL_TAC (idxname:string) : tactic = fun (asl,w) ->
  let idx = mk_var(idxname,`:int64`) in
  let valfact = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && lhs c = mk_comb(`val:int64->num`,idx)) asl) in
  let ltfact = REWRITE_RULE[GSYM valfact]
                 (SPECL [`chw:num`; rand(rhs(concl valfact))] GLUE_IDX_LT16) in
  let w15 = mk_eq(`word 15:int64`, idx) in
  let jv = `j:num` in
  let conv th =
    if not (glue_is_qread th) then th else
    let r = rhs(concl th) in
    if not (is_cond r) then th else
    let c,(e15,_) = dest_cond r in
    if c <> w15 then th else
    let f = mk_abs(jv, subst [jv, `15`] e15) in
    let lem = MP (SPECL [idx; f] GLUE_SEL16) ltfact in
    let lem' = CONV_RULE (BINOP_CONV(TOP_DEPTH_CONV BETA_CONV)) lem in
    GEN_REWRITE_RULE RAND_CONV [lem'] th in
  (ASSUME_TAC ltfact THEN RULE_ASSUM_TAC conv) (asl,w);;

let glue_is_mem128_fact th =
  let c = concl th in
  is_eq c && (try let comp = rand(rator(lhs c)) in
                  let f,args = strip_comb comp in
                  fst(dest_const f) = ":>" &&
                  fst(dest_const(rator(el 1 args))) = "bytes128"
              with Failure _ -> false);;

(* One record (x cell and n cell) written in this pass, from the stores.     *)

let GLUE_REC_CELL_TAC : tactic =
  GEN_REWRITE_TAC LAND_CONV [GLUE_BYTES64_SPLIT128] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV GLUE_OFFSET_CONV)) THEN
  ASM_REWRITE_TAC[GLUE_NEG_LANES];;

let GLUE_REC_PAIR_TAC sgname : tactic =
  CONJ_TAC THEN GLUE_REC_CELL_TAC THEN REWRITE_TAC[GLUE_JOIN4_WORDLIST] THENL
   [MATCH_MP_TAC GLUE_DIGITS_WORDLIST THEN ASM_REWRITE_TAC[];
    GLUE_EXPAND_TAC sgname THEN REWRITE_TAC[GLUE_SG_CASES; glue_lookup_b4] THEN
    COND_CASES_TAC THEN REWRITE_TAC[glue_neg48] THEN
    MATCH_MP_TAC GLUE_DIGITS_WORDLIST THEN ASM_REWRITE_TAC[]];;

let glue_rec_addr_rules = ARITH_RULE
  `128 * (2 * i) + 64 = 256 * i + 64 /\ 128 * (2 * i) + 128 = 256 * i + 128 /\
   128 * (2 * i + 1) + 64 = 256 * i + 192 /\
   128 * (2 * i + 1) + 128 = 256 * i + 256`;;

(* ------------------------------------------------------------------------- *)
(* The statement.  ncol = 2 * passes columns (78), the record region         *)
(* [rm, rm + rlen) with rlen = 256 * passes + 64 (10048).  The loop label    *)
(* follows the preamble after the alignment NOPs (if any); the end is after  *)
(* the loop's b.ne.                                                          *)
(* ------------------------------------------------------------------------- *)

let glue_lookup_template =
 `!rm tab ch chw tx tn pc.
    nonoverlapping (word pc,glue_len) (rm,glue_rlen) /\
    nonoverlapping (tab,2048) (rm,glue_rlen)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) glue_mc /\
              read PC s = word(pc + glue_off) /\
              read X0 s = word_add rm (word 64) /\ read X1 s = tab /\
              read X2 s = ch /\
              bignum_from_memory(ch,10) s = chw /\
              (!j. j < 16
                   ==> bignum_from_memory(word_add tab (word(128 * j)),8) s =
                       tx j /\
                       bignum_from_memory(word_add tab (word(128 * j + 64)),
                                          8) s =
                       tn j))
         (\s. read PC s = word(pc + glue_end) /\
              bignum_from_memory(rm,8) s = 0 /\
              (!c. c < glue_ncol
                   ==> bignum_from_memory(word_add rm (word(128 * c + 64)),
                                          8) s =
                       tx(glue_lookup_idx chw c) /\
                       bignum_from_memory(word_add rm (word(128 * c + 128)),
                                          8) s =
                       (if glue_lookup_b4 chw c then tn(glue_lookup_idx chw c)
                        else glue_neg48(tn(glue_lookup_idx chw c)))))
         (MAYCHANGE [PC; X0; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                     X14; X15; X19; X20; X21; X22; X23; X24] ,,
          MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                     Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                     Q24; Q25; Q26; Q27; Q28; Q29; Q30] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(rm,glue_rlen)])`;;

(* offsets: (start, loop label, end) of the fragment starting at off         *)

let glue_lookup_offsets execth off =
  let is_nop a = try glue_instr_name (glue_decoded_instr execth a) = "arm_NOP"
                 with Failure _ -> false in
  let rec skip a = if is_nop a then skip (a + 4) else a in
  let loop = skip (off + 4 * glue_n_lookup_pre) in
  off, loop, loop + 4 * glue_n_lookup_body;;

let glue_lookup_spec execth off =
  let _,_,e = glue_lookup_offsets execth off in
  glue_instantiate execth off e
    [mk_small_numeral(2 * glue_lookup_passes), `glue_ncol:num`;
     mk_small_numeral(256 * glue_lookup_passes + 64), `glue_rlen:num`]
    glue_lookup_template;;

(* ------------------------------------------------------------------------- *)
(* The loop invariant (pass i of glue_np, i.e. columns 0 .. 2 i - 1 done).   *)
(* glue_a0..4, glue_b0..4: the A_v, B_v registers; glue_t2: tab + 1024;      *)
(* glue_cnt: the pass counter; glue_one: the vector of 64-bit ones.          *)
(* ------------------------------------------------------------------------- *)

let glue_lookup_inv_template =
 `\i s.
  (read X0 s = word_add rm (word(256 * i + 64)) /\
   read X1 s = tab /\
   read (glue_t2:(armstate,int64)component) s = word_add tab (word 1024) /\
   read (glue_cnt:(armstate,int64)component) s = word(glue_np - i) /\
   read (glue_one:(armstate,int128)component) s = word 18446744073709551617 /\
   read (glue_a0:(armstate,int64)component) s = glue_hi chw 0 (2 * i) /\
   read (glue_a1:(armstate,int64)component) s = glue_hi chw 1 (2 * i) /\
   read (glue_a2:(armstate,int64)component) s = glue_hi chw 2 (2 * i) /\
   read (glue_a3:(armstate,int64)component) s = glue_hi chw 3 (2 * i) /\
   read (glue_a4:(armstate,int64)component) s = glue_hi chw 4 (2 * i) /\
   read (glue_b0:(armstate,int64)component) s = glue_lo chw 0 (2 * i) /\
   read (glue_b1:(armstate,int64)component) s = glue_lo chw 1 (2 * i) /\
   read (glue_b2:(armstate,int64)component) s = glue_lo chw 2 (2 * i) /\
   read (glue_b3:(armstate,int64)component) s = glue_lo chw 3 (2 * i) /\
   read (glue_b4:(armstate,int64)component) s = glue_lo chw 4 (2 * i) /\
   (!j. j < 16
        ==> bignum_from_memory(word_add tab (word(128 * j)),8) s = tx j /\
            bignum_from_memory(word_add tab (word(128 * j + 64)), 8) s = tn j)
              /\
   bignum_from_memory(rm,8) s = 0 /\
   (!c. c < 2 * i
        ==> bignum_from_memory(word_add rm (word(128 * c + 64)),8) s =
            tx(glue_lookup_idx chw c) /\
            bignum_from_memory(word_add rm (word(128 * c + 128)),8) s =
            (if glue_lookup_b4 chw c then tn(glue_lookup_idx chw c)
             else glue_neg48(tn(glue_lookup_idx chw c))))) /\
  (read ZF s <=> i = glue_np)`;;

(* Everything layout-dependent, read off the decoded instructions:           *)
(* registers (A_v, B_v from the preamble's ldp's from x2; tab + 1024 from    *)
(* its add; the ones vector from its dup; the counter from the body's subs;  *)
(* idx/sg from the body's dup's) and the body's step numbers (index steps    *)
(* 1 .. kd-1, set-up kd .. kl-1, entry q = starts_q .. ends_q, then the      *)
(* sign fix-up and stores up to the b.ne at step nb).                        *)

let glue_lookup_layout execth (a,loop,e) =
  let pre = Array.init glue_n_lookup_pre
              (fun i -> glue_decoded_instr execth (a + 4 * i)) in
  let nb = (e - loop) / 4 in
  let ins = Array.init nb (fun i ->
                           glue_decoded_instr execth (loop + 4 * i)) in
  let name k =
    glue_instr_name ins.(k-1) and args k = glue_instr_args ins.(k-1) in
  let pname i =
    glue_instr_name pre.(i) and pargs i = glue_instr_args pre.(i) in
  let ldps_pre = filter (fun i -> pname i = "arm_LDP" &&
                                  el 2 (pargs i) = `X2`)
                                    (0--(glue_n_lookup_pre-1)) in
  if length ldps_pre <> 5 then failwith "glue_lookup_layout: preamble ldp" else
  let aregs = map (fun i -> el 0 (pargs i)) ldps_pre
  and bregs = map (fun i -> el 1 (pargs i)) ldps_pre in
  let t2reg = el 0 (pargs (find (fun i -> pname i = "arm_ADD")
                                (0--(glue_n_lookup_pre-1)))) in
  let onereg = el 0 (pargs (find (fun i -> pname i = "arm_DUP_GEN")
                                 (0--(glue_n_lookup_pre-1)))) in
  if name nb <> "arm_Bcond" || name (nb - 1) <> "arm_SUBS"
  then failwith "glue_lookup_layout: loop end" else
  let cntreg = el 0 (args (nb - 1)) in
  let dups = filter (fun k -> name k = "arm_DUP_GEN") (1--nb) in
  if length dups <> 4 then failwith "glue_lookup_layout: dup" else
  let src k = el 1 (args k) in
  let idxregs = map src [el 0 dups; el 1 dups]
  and sgregs = map src [el 2 dups; el 3 dups] in
  let ldps = filter (fun k -> name k = "arm_LDP") (1--nb) in
  if length ldps <> 64 then failwith "glue_lookup_layout: body ldp" else
  let starts = map (fun q -> el (4 * q) ldps) (0--15) in
  let k_lastbit = last (filter (fun k -> name k = "arm_BIT") (1--nb)) in
  let ends = map (fun k -> k - 1) (tl starts) @ [k_lastbit] in
  let regsub =
    zip aregs [`glue_a0:(armstate,int64)component`;
               `glue_a1:(armstate,int64)component`;
               `glue_a2:(armstate,int64)component`;
               `glue_a3:(armstate,int64)component`;
               `glue_a4:(armstate,int64)component`] @
    zip bregs [`glue_b0:(armstate,int64)component`;
               `glue_b1:(armstate,int64)component`;
               `glue_b2:(armstate,int64)component`;
               `glue_b3:(armstate,int64)component`;
               `glue_b4:(armstate,int64)component`] @
    [t2reg, `glue_t2:(armstate,int64)component`;
     cntreg, `glue_cnt:(armstate,int64)component`;
     onereg, `glue_one:(armstate,int128)component`] in
  let inv = vsubst ((mk_small_numeral glue_lookup_passes, `glue_np:num`) ::
                    regsub) glue_lookup_inv_template in
  inv, (hd dups, hd starts, starts, ends, k_lastbit, nb), idxregs, sgregs;;

(* ------------------------------------------------------------------------- *)
(* The five parts of the loop proof.                                         *)
(* ------------------------------------------------------------------------- *)

let GLUE_LOOKUP_PRE_TAC execth nsteps : tactic =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "c_" `read (memory :> bytes(ch,8 * 10)) s0` THEN
  ARM_STEPS_TAC execth (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; LT] THEN
  REWRITE_TAC[GLUE_HI_LO_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `chw:num`)) THEN
  CONV_TAC(DEPTH_CONV GLUE_BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[WORD_VAL] THEN
  REWRITE_TAC[GLUE_BYTES64_SPLIT128_64] THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN
  ARITH_TAC;;

let GLUE_LOOKUP_BODY_TAC execth
      (kd,kl,starts,ends,k_lastbit,nb) idxregs sgregs : tactic =
  let np = mk_small_numeral glue_lookup_passes in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 * i <= 127 /\ 2 * i + 1 <= 127` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC (mk_binop `(<):num->num->bool` `i:num` np) THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  GLUE_TABLE_FACTS_TAC THEN
  (* the two column indices and signs; the chunk words shifted twice *)
  ARM_STEPS_TAC execth (1--(kd - 1)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GLUE_HI_SHIFT; GLUE_LO_SHIFT]) THEN
  RULE_ASSUM_TAC(SIMP_RULE[GLUE_HI_TOPBIT; ASSUME `2 * i <= 127`;
                           ASSUME `2 * i + 1 <= 127`]) THEN
  GLUE_ABBREV_REG_TAC (el 0 idxregs) "idx1" THEN
  GLUE_ABBREV_REG_TAC (el 1 idxregs) "idx2" THEN
  GLUE_ABBREV_REG_TAC (el 0 sgregs) "sg1" THEN
  GLUE_ABBREV_REG_TAC (el 1 sgregs) "sg2" THEN
  (* the 16 entries *)
  ARM_STEPS_TAC execth (kd--(kl - 1)) THEN
  MAP_EVERY (fun (q,(a,b)) ->
    ARM_STEPS_TAC execth (a--b) THEN GLUE_SEL_NORM_TAC THEN
    GLUE_DROP_ENTRY_TAC q) (zip (0--15) (zip starts ends)) THEN
  GLUE_IDX_VAL_TAC "idx1" `2 * i` THEN GLUE_IDX_VAL_TAC "idx2" `2 * i + 1` THEN
  GLUE_SEL_FINAL_TAC "idx1" THEN GLUE_SEL_FINAL_TAC "idx2" THEN
  (* the conditional negation, stores, pointer and counter updates *)
  ARM_STEPS_TAC execth ((k_lastbit + 1)--(nb - 1)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `(2 * i + 1) + 1 = 2 * (i + 1)`]) THEN
  RULE_ASSUM_TAC(fun th -> if glue_is_mem128_fact th
     then CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV GLUE_OFFSET_CONV)) th else
       th) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (subst [np,`np:num`]
    `word_sub (word (np - i)) (word 1):int64 = word (np - (i + 1))`)
  SUBST1_TAC THENL
   [SUBGOAL_THEN (subst [np,`np:num`] `np - (i + 1) = (np - i) - 1`)
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* pointer *)
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    (* counter *)
    REFL_TAC;
    (* records *)
    X_GEN_TAC `c:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP GLUE_TABLE_BOUNDS th)) THEN
    DISCH_THEN(MP_TAC o SPEC `glue_lookup_idx chw c`) THEN
    REWRITE_TAC[GLUE_IDX_LT16] THEN STRIP_TAC THEN
    SUBGOAL_THEN `c < 2 * i \/ c = 2 * i \/ c = 2 * i + 1`
     (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
     [UNDISCH_TAC `c < 2 * (i + 1)` THEN ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        (let _,b = dest_forall(concl th) in
         is_imp b && lhand b = `c < 2 * i`))) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
                                           concl th = `c = 2 * i`)) THEN
      REWRITE_TAC[glue_rec_addr_rules] THEN GLUE_REC_PAIR_TAC "sg1";
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `c = 2 * i + 1`)) THEN
      REWRITE_TAC[glue_rec_addr_rules] THEN GLUE_REC_PAIR_TAC "sg2"];
    (* flag *)
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN (subst [np,`np:num`]
       `(np - (i + 1)) MOD 2 EXP 64 = np - (i + 1)`) SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]];;

let GLUE_LOOKUP_BACK_TAC execth : tactic =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC execth [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let GLUE_LOOKUP_EXIT_TAC execth : tactic =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC execth [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The whole proof, for the statement glue_lookup_spec execth off.           *)
(* ------------------------------------------------------------------------- *)

let GLUE_LOOKUP_TAC execth : tactic = fun (asl,w) ->
  let a,e = glue_pc_offsets w in
  let _,loop,e' = glue_lookup_offsets execth a in
  if e <> e' then failwith "GLUE_LOOKUP_TAC: unexpected end offset" else
  let inv,steps,idxregs,sgregs = glue_lookup_layout execth (a,loop,e) in
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  (MAP_EVERY X_GEN_TAC [`rm:int64`; `tab:int64`; `ch:int64`; `chw:num`;
                        `tx:num->num`; `tn:num->num`; `pc:num`] THEN
   REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN STRIP_TAC THEN
   ENSURES_WHILE_PUP_TAC (mk_small_numeral glue_lookup_passes)
     (pcplus loop) (pcplus (e - 4)) inv THEN
   REPEAT CONJ_TAC THENL
    [CONV_TAC NUM_REDUCE_CONV;
     GLUE_LOOKUP_PRE_TAC execth ((loop - a) / 4);
     GLUE_LOOKUP_BODY_TAC execth steps idxregs sgregs;
     GLUE_LOOKUP_BACK_TAC execth;
     GLUE_LOOKUP_EXIT_TAC execth]) (asl,w);;

let prove_glue_lookup execth off =
  prove(glue_lookup_spec execth off, GLUE_LOOKUP_TAC execth);;

(* ------------------------------------------------------------------------- *)
(* Interface lemmas: the column bits in terms of u; the negation.            *)
(* ------------------------------------------------------------------------- *)

let GLUE_LOOKUP_BIT_U = prove
 (`!chw u.
     (!v. v < 5
          ==> 2 EXP 64 * bigdigit chw (2 * v) + bigdigit chw (2 * v + 1) =
              2 EXP 51 * ((u DIV 2 EXP (77 * v)) MOD 2 EXP 77))
     ==> (!v c. v < 5 /\ c <= 76
                ==> (glue_lookup_bit chw v c <=>
                     ODD(u DIV 2 EXP (77 * v + (76 - c))))) /\
         (!v. v < 5 ==> ~glue_lookup_bit chw v 77)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:num`; `c:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[glue_lookup_bit; glue_chunkw] THEN
    SUBGOAL_THEN `127 - c = 51 + (76 - c) /\
                  2 EXP 77 = 2 EXP (76 - c) * 2 EXP (SUC c)`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN CONJ_TAC THEN TRY AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
    SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM DIV_MOD] THEN REWRITE_TAC[ODD_MOD] THEN
    REWRITE_TAC[EXP; MOD_MOD];
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[glue_lookup_bit; glue_chunkw] THEN
    REWRITE_TAC[ARITH_RULE `127 - 77 = 50`;
                ARITH_RULE `2 EXP 51 * x = 2 EXP 50 * (2 * x)`] THEN
    SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[ODD_MULT; ARITH_ODD]]);;

let GLUE_LOOKUP_U = prove
 (`!chw u.
     (!v. v < 5
          ==> 2 EXP 64 * bigdigit chw (2 * v) + bigdigit chw (2 * v + 1) =
              2 EXP 51 * ((u DIV 2 EXP (77 * v)) MOD 2 EXP 77))
     ==> (!c. c <= 76
              ==> (glue_lookup_b4 chw c <=> ODD(u DIV 2 EXP (308 + (76 - c))))
                /\
                  glue_lookup_idx chw c =
                  bitval(~(ODD(u DIV 2 EXP (76 - c)) <=>
                           ODD(u DIV 2 EXP (308 + (76 - c))))) +
                  2 * bitval(~(ODD(u DIV 2 EXP (77 + (76 - c))) <=>
                               ODD(u DIV 2 EXP (308 + (76 - c))))) +
                  4 * bitval(~(ODD(u DIV 2 EXP (154 + (76 - c))) <=>
                               ODD(u DIV 2 EXP (308 + (76 - c))))) +
                  8 * bitval(~(ODD(u DIV 2 EXP (231 + (76 - c))) <=>
                               ODD(u DIV 2 EXP (308 + (76 - c)))))) /\
         ~glue_lookup_b4 chw 77 /\ glue_lookup_idx chw 77 = 0`,
  let lt5 = ARITH_RULE `0 < 5 /\ 1 < 5 /\ 2 < 5 /\ 3 < 5 /\ 4 < 5` in
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GLUE_LOOKUP_BIT_U) THEN
  STRIP_TAC THEN REWRITE_TAC[glue_lookup_idx; glue_lookup_b4] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[lt5] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES];
    ASM_SIMP_TAC[lt5] THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let GLUE_IVAL_WORD_NEG = prove
 (`!x:int64. --(&2 pow 63) < ival x ==> ival(word_neg x) = --(ival x)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM IWORD_IVAL] THEN
  REWRITE_TAC[GSYM IWORD_INT_NEG] THEN MATCH_MP_TAC IVAL_IWORD THEN
  MP_TAC(ISPEC `x:int64` IVAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let GLUE_NEG48 = prove
 (`!lo hi n.
     --(&2 pow 63) < lo /\ r48_bounded (lo,hi) n
     ==> r48_value(glue_neg48 n) = --(r48_value n) /\
         r48_bounded (--hi,--lo) (glue_neg48 n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[glue_neg48; GLUE_R48_VALUE_WORDLIST;
              GLUE_R48_BOUNDED_WORDLIST] THEN
  REWRITE_TAC[r48_bounded; r48_value] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  W(fun (_,w) ->
    let ts = setify(find_terms (fun t ->
      is_comb t && rator t = `ival:int64->int` &&
      (try fst(dest_const(rator(rand t))) = "word_neg" with Failure _ ->
       false))
      w) in
    MAP_EVERY (fun t ->
      let x = rand(rand t) in
      SUBGOAL_THEN (mk_eq(t, mk_comb(`(--):int->int`,
                                     mk_comb(`ival:int64->int`, x))))
        SUBST1_TAC THENL
       [MATCH_MP_TAC GLUE_IVAL_WORD_NEG THEN
        ASM_INT_ARITH_TAC; ALL_TAC]) ts) THEN
  CONJ_TAC THENL [INT_ARITH_TAC; REPEAT CONJ_TAC THEN ASM_INT_ARITH_TAC]);;

let GLUE_NEG48_COND = prove
 (`!lo hi n b.
     --(&2 pow 63) < lo /\ r48_bounded (lo,hi) n
     ==> r48_value(if b then n else glue_neg48 n) =
         (if b then r48_value n else --(r48_value n))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GLUE_NEG48]);;

prioritize_int();;

(* ========================================================================= *)
(* The R48 machinery: lemmas for the integer facts of lanes.                 *)
(*                                                                           *)
(* Fact forms for a lane variable v (int64 or int32):                        *)
(*   exact:   |- ival v = P                                                  *)
(*   modular: |- iword P = v        (the value of v is P modulo 2^64/2^32)   *)
(*   range:   |- lo <= T /\ T <= hi (T an int term, lo hi numerals)          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Modular (iword) rules.                                                    *)
(* ------------------------------------------------------------------------- *)

let K48_IWORD_NEG0 = prove
 (`!a. iword(--a):N word = word_sub (word 0) (iword a)`,
  REWRITE_TAC[IWORD_INT_NEG; WORD_SUB_LZERO]);;

let K48_IWORD_ISHR = prove
 (`!(x:N word) n. iword(ival x div &2 pow n):N word = word_ishr x n`,
  REWRITE_TAC[GSYM IVAL_WORD_ISHR; IWORD_IVAL]);;

let K48_IWORD_OF_IVAL = prove
 (`!(x:N word) p. ival x = p ==> iword p = x`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IWORD_IVAL]);;

let K48_IWORD_SXMUL = prove
 (`!(p:int32) (q:int32).
   word_mul (word_sx p) (word_sx q):int64 = iword(ival p * ival q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IWORD_INT_MUL] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [GSYM IWORD_IVAL] THEN
  SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let K48_DIVREM52 = prove
 (`!m. &2 pow 52 * m div &2 pow 52 + m rem &2 pow 52 = m`,
  GEN_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  REWRITE_TAC[INT_DIVISION_SIMP]);;

let K48_IWORD_MUL52 = prove
 (`!(x:int64) (y:int64).
     word(0 + val x * val y):int64 =
     iword(&2 pow 52 * (ival x * ival y) div &2 pow 52 +
           (ival x * ival y) rem &2 pow 52)`,
  REWRITE_TAC[K48_DIVREM52; ADD_CLAUSES; IWORD_INT_MUL; IWORD_IVAL] THEN
  REWRITE_TAC[WORD_MUL; WORD_VAL]);;

let K48_IWORD_USHR_SHL = prove
 (`!(c:int64) n m.
     m <= n /\ n <= 64
     ==> word_ushr (word_shl c n) m =
         iword(&2 pow (n - m) * ival c rem &2 pow (64 - n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INT_REM_IVAL; DIMINDEX_64; ARITH_RULE `64 - n <= 64`] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; GSYM WORD_IWORD] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD_SHL; VAL_WORD;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP n * 2 EXP (64 - n)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MULT2]] THEN
  SUBGOAL_THEN `2 EXP n = 2 EXP m * 2 EXP (n - m)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
  MATCH_MP_TAC LTE_TRANS THEN
  EXISTS_TAC `2 EXP (n - m) * 2 EXP (64 - n)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LT_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ; MOD_LT_EQ];
    REWRITE_TAC[GSYM EXP_ADD; MULT_CLAUSES; LE_EXP] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Exact rules.                                                              *)
(* ------------------------------------------------------------------------- *)

let K48_IVAL_OF_IWORD = prove
 (`!(x:N word) p.
     iword p = x /\
     --(&2 pow (dimindex(:N) - 1)) <= p /\ p < &2 pow (dimindex(:N) - 1)
     ==> ival x = p`,
  MESON_TAC[IVAL_IWORD]);;

let K48_IVAL_OF_IWORD64 =
  CONV_RULE (DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV)
   (INST_TYPE [`:64`,`:N`] K48_IVAL_OF_IWORD);;

let K48_IVAL_OF_IWORD32 =
  CONV_RULE (DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV)
   (INST_TYPE [`:32`,`:N`] K48_IVAL_OF_IWORD);;

let K48_IVAL_AND32 = prove
 (`!x:int64. ival(word_and x (word 4294967295)) = ival x rem &2 pow 32`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `32`] IVAL_WORD_AND_MASK) THEN
  REWRITE_TAC[WORD_OF_BITS_MASK; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let K48_IVAL_AND48 = prove
 (`!x:int64. ival(word_and x (word 281474976710655)) = ival x rem &2 pow 48`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `48`] IVAL_WORD_AND_MASK) THEN
  REWRITE_TAC[WORD_OF_BITS_MASK; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let K48_IVAL_AND48_L = prove
 (`!x:int64. ival(word_and (word 281474976710655) x) = ival x rem &2 pow 48`,
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN REWRITE_TAC[K48_IVAL_AND48]);;

let K48_IVAL_MASK24_R = prove
 (`!x:int64. ival(word_and (word_subword x (0,32)) (word 16777215):int32) =
             ival x rem &2 pow 24`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word_subword (x:int64) (0, 32):int32`;
                 `24`] IVAL_WORD_AND_MASK) THEN
  REWRITE_TAC[WORD_OF_BITS_MASK; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[INT_REM_IVAL; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_32; EXP; DIV_1] THEN
  REWRITE_TAC[ARITH_RULE `16777216 = 2 EXP 24`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let K48_IVAL_MASK24_L = prove
 (`!x:int64. ival(word_and (word 16777215) (word_subword x (0,32)):int32) =
             ival x rem &2 pow 24`,
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN REWRITE_TAC[K48_IVAL_MASK24_R]);;

let K48_IWORD_IVAL_SUB32 = prove
 (`!z:int64. iword(ival z):int32 = word_subword z (0,32)`,
  GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM IWORD_IVAL] THEN
  REWRITE_TAC[IWORD_EQ; DIMINDEX_32] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN
  SIMP_TAC[INT_REM_IVAL; DIMINDEX_32; DIMINDEX_64; ARITH; LE_REFL] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_32; EXP; DIV_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let K48_IVAL_SHRN24 = prove
 (`!x:int64.
     --(&2 pow 55) <= ival x /\ ival x < &2 pow 55
     ==> ival(word_subword (word_ushr x 24) (0, 32):int32) =
       ival x div &2 pow 24`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC K48_IVAL_OF_IWORD32 THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IVAL_WORD_ISHR; K48_IWORD_IVAL_SUB32] THEN
    CONV_TAC WORD_BLAST;
    SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_LT_POW2] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let K48_IVAL_SMULH = prove
 (`!(u:int64) (y:int64).
     ival(iword((ival u * ival y) div &(2 EXP 64)):int64) =
     (ival u * ival y) div &2 pow 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_LT_POW2] THEN
  SUBGOAL_THEN
    `abs(ival(u:int64) * ival(y:int64)) <= (&2:int) pow 126` MP_TAC THENL
   [MP_TAC(ISPEC `u:int64` IVAL_BOUND) THEN
    MP_TAC(ISPEC `y:int64` IVAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `(&2:int) pow 126 = &2 pow 63 * &2 pow 63` SUBST1_TAC THENL
     [CONV_TAC INT_REDUCE_CONV; MATCH_MP_TAC INT_LE_MUL2] THEN
    REWRITE_TAC[INT_ABS_POS] THEN ASM_INT_ARITH_TAC;
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

let K48_DIV4096 = prove
 (`!m:int. (&4096 * m) div &2 pow 64 = m div &2 pow 52`,
  GEN_TAC THEN
  REWRITE_TAC[EQT_ELIM(INT_REDUCE_CONV
                       `(&2:int) pow 64 = &4096 * &2 pow 52`)] THEN
  SIMP_TAC[GSYM INT_DIV_DIV; INT_POS] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(CONJUNCT2 INT_DIV_MUL) THEN CONV_TAC INT_REDUCE_CONV);;

let K48_IVAL_OF_VAL = prove
 (`!(w:int64) n. val w = n /\ n < 2 EXP 63 ==> ival w = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_IVAL; DIMINDEX_64] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let K48_IVAL_SLI48 = prove
 (`!(x:int64) (y:int64).
     ival(word_and (word_or (word_shl y 32) (word_and x (word 4294967295)))
                   (word 281474976710655)) =
     ival x rem &2 pow 32 + &2 pow 32 * ival y rem &2 pow 16`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[INT_REM_IVAL; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC K48_IVAL_OF_VAL THEN
  SUBGOAL_THEN
   `word_and (word_or (word_shl y 32) (word_and x (word 4294967295)))
             (word 281474976710655):int64 =
    word_or (word_shl (word_and y (word 65535)) 32)
      (word_and x (word 4294967295))`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_shl (word_and y (word 65535)) 32)
                (word_and x (word 4294967295)):int64) =
    val(word_shl (word_and y (word 65535)) 32:int64) +
    val(word_and x (word 4294967295):int64)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_OR_DISJOINT THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN `word 65535:int64 = word(2 EXP 16 - 1) /\
                word 4294967295:int64 = word(2 EXP 32 - 1)`
   (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; VAL_WORD_SHL; DIMINDEX_64] THEN
  SUBGOAL_THEN `(2 EXP 32 * val(y:int64) MOD 2 EXP 16) MOD 2 EXP 64 =
                2 EXP 32 * val y MOD 2 EXP 16` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`val(y:int64)`; `2 EXP 16`] MOD_LT_EQ) THEN ARITH_TAC;
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC]] THEN
  MP_TAC(SPECL [`val(y:int64)`; `2 EXP 16`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 32`] MOD_LT_EQ) THEN ARITH_TAC);;

let K48_IVAL_BFI = prove
 (`!(d:int64) (y:int64).
     &0 <= ival d /\ ival d < &2 pow 32
     ==> ival(word_insert d (32,16) y:int64) =
         ival d + &2 pow 32 * ival y rem &2 pow 16`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(d:int64) = &(val d)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_IVAL_REM; DIMINDEX_64] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_REM_LT THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(d:int64) < 4294967296` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(y:int64) MOD 65536 < 65536` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[INT_REM_IVAL; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC K48_IVAL_OF_VAL THEN
  REWRITE_TAC[word_insert; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
    `val(d:int64) DIV 281474976710656 = 0 /\ val d MOD 4294967296 = val d`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL [MATCH_MP_TAC DIV_LT; MATCH_MP_TAC MOD_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `!a b n. a + b < n ==> (b + a) MOD n = a + b`
   (fun th -> MATCH_MP_TAC th) THENL
   [MESON_TAC[MOD_LT; ADD_SYM]; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Range rules (all terms :int, bounds numerals).                            *)
(* ------------------------------------------------------------------------- *)

let K48_RNG_ADD = prove
 (`!x y a b c d:int. (a <= x /\ x <= b) /\ (c <= (y:int) /\ y <= d)
                     ==> a + c <= x + y /\ x + y <= b + d`,
  INT_ARITH_TAC);;

let K48_RNG_SUB = prove
 (`!x y a b c d:int. (a <= x /\ x <= b) /\ (c <= y /\ y <= d)
                     ==> a - d <= x - y /\ x - y <= b - c`,
  INT_ARITH_TAC);;

let K48_RNG_NEG = prove
 (`!x a b:int. a <= x /\ x <= b ==> --b <= --x /\ --x <= --a`,
  INT_ARITH_TAC);;

let K48_RNG_CMUL_POS = prove
 (`!k x a b:int. &0 <= k /\ (a <= x /\ x <= b) ==> k * a <= k * x
   /\ k * x <= k * b`,
  SIMP_TAC[INT_LE_LMUL]);;

let K48_RNG_CMUL_NEG = prove
 (`!k x a b:int. k <= &0 /\ (a <= x /\ x <= b) ==> k * b <= k * x
   /\ k * x <= k * a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[INT_ARITH `k * x:int <= k * y <=> --k * y <= --k * x`] THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC);;

let K48_RNG_CONST = prove
 (`!k:int. k <= k /\ k <= k`, REWRITE_TAC[INT_LE_REFL]);;

let K48_MUL_SIDE = prove
 (`!a b x y:int. a <= x /\ x <= b
     ==> (a * y <= x * y /\ x * y <= b * y)
       \/ (b * y <= x * y /\ x * y <= a * y)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= (y:int) \/ y <= &0`) THENL
   [DISJ1_TAC THEN CONJ_TAC THEN MATCH_MP_TAC INT_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    ONCE_REWRITE_TAC[INT_ARITH
                     `x * y:int <= z * y <=> z * --y <= x * --y`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC]);;

let K48_RNG_MUL = prove
 (`!x y a b c d lo (hi:int).
     (a <= x /\ x <= b) /\ (c <= y /\ y <= d) /\
     (lo <= a * c /\ lo <= a * d /\ lo <= b * c /\ lo <= b * d) /\
     (a * c <= hi /\ a * d <= hi /\ b * c <= hi /\ b * d <= hi)
     ==> lo <= x * y /\ x * y <= hi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:int`; `y:int`] K48_MUL_SIDE) THEN
  MP_TAC(SPECL [`c:int`; `d:int`; `y:int`; `a:int`] K48_MUL_SIDE) THEN
  MP_TAC(SPECL [`c:int`; `d:int`; `y:int`; `b:int`] K48_MUL_SIDE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `y * a:int = a * y`; INT_ARITH `c * a:int = a * c`;
              INT_ARITH `d * a:int = a * d`; INT_ARITH `c * b:int = b * c`;
              INT_ARITH `d * b:int = b * d`] THEN
  ASM_INT_ARITH_TAC);;

let K48_RNG_DIV = prove
 (`!x a b n:int. &0 < n /\ (a <= x /\ x <= b) ==> a div n <= x div n
   /\ x div n <= b div n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_LE_DIV_EQ] THEN
    TRANS_TAC INT_LE_TRANS `a:int` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int`; `n:int`] INT_DIVISION) THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[INT_DIV_LE_EQ] THEN
    TRANS_TAC INT_LET_TRANS `b:int` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`b:int`; `n:int`] INT_DIVISION) THEN ASM_INT_ARITH_TAC]);;

let K48_RNG_REM = prove
 (`!x n:int. &0 < n ==> &0 <= x rem n /\ x rem n <= n - &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:int`; `n:int`] INT_DIVISION) THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Further exact rules.                                                      *)
(* ------------------------------------------------------------------------- *)

let K48_IVAL_UBFIZ = prove
 (`!x:int64. ival(word_shl (word_subword x (0,16):int64) 32) =
             &2 pow 32 * ival x rem &2 pow 16`,
  GEN_TAC THEN
  SIMP_TAC[INT_REM_IVAL; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC K48_IVAL_OF_VAL THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_SUBWORD; DIMINDEX_64; EXP; DIV_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `65536 = 2 EXP 16`; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`val(x:int64)`; `65536`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN ASM_ARITH_TAC);;

let K48_SMULH_EXACT = prove
 (`!(a:int64) (b:int64) (x:int64).
     ival a = &4096 * ival x
     ==> ival(iword((ival a * ival b) div &(2 EXP 64)):int64) =
         (ival x * ival b) div &2 pow 52`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[K48_IVAL_SMULH] THEN
  ASM_REWRITE_TAC[GSYM INT_MUL_ASSOC; K48_DIV4096]);;

let K48_SMULH_EXACT_SWAP = prove
 (`!(a:int64) (b:int64) (x:int64).
     ival a = &4096 * ival x
     ==> ival(iword((ival a * ival b) div &(2 EXP 64)):int64) =
         (ival b * ival x) div &2 pow 52`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[K48_SMULH_EXACT] THEN
  REWRITE_TAC[INT_MUL_SYM]);;

let K48_IWORD_MUL52_SWAP = prove
 (`!(x:int64) (y:int64).
     word(0 + val x * val y):int64 =
     iword(&2 pow 52 * (ival y * ival x) div &2 pow 52 +
           (ival y * ival x) rem &2 pow 52)`,
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[K48_IWORD_MUL52]);;

let K48_IVAL_SHRN24_RNG = prove
 (`!(x:int64) lo hi.
     (lo <= ival x /\ ival x <= hi) /\ (--(&2 pow 55) <= lo /\ hi < &2 pow 55)
     ==> ival(word_subword (word_ushr x 24) (0, 32):int32) =
       ival x div &2 pow 24`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC K48_IVAL_SHRN24 THEN ASM_INT_ARITH_TAC);;

let K48_IVAL_BFI_RNG = prove
 (`!(d:int64) (y:int64) lo hi.
     (lo <= ival d /\ ival d <= hi) /\ (&0 <= lo /\ hi < &2 pow 32)
     ==> ival(word_insert d (32,16) y:int64) =
         ival d + &2 pow 32 * ival y rem &2 pow 16`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC K48_IVAL_BFI THEN ASM_INT_ARITH_TAC);;

let K48_IVAL_SLI48_DEF = prove
 (`!(x:int64) (y:int64) s.
     word_or (word_shl y 32) (word_and x (word 4294967295)) = s
     ==> ival(word_and (word 281474976710655) s) =
         ival x rem &2 pow 32 + &2 pow 32 * ival y rem &2 pow 16 /\
         ival(word_and s (word 281474976710655)) =
         ival x rem &2 pow 32 + &2 pow 32 * ival y rem &2 pow 16`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN REWRITE_TAC[K48_IVAL_SLI48] THEN
  ONCE_REWRITE_TAC[WORD_AND_SYM] THEN REWRITE_TAC[K48_IVAL_SLI48]);;

(* ------------------------------------------------------------------------- *)
(* Modular composition: |- t = iword P.                                      *)
(* ------------------------------------------------------------------------- *)

let K48_MOD_SELF = prove
 (`!x:N word. x = iword(ival x)`, REWRITE_TAC[IWORD_IVAL]);;

let K48_MOD_OF_IVAL = prove
 (`!(x:N word) p. ival x = p ==> x = iword p`,
  MESON_TAC[IWORD_IVAL]);;

let K48_MOD_WORD = prove
 (`!n. word n:N word = iword(&n)`, REWRITE_TAC[WORD_IWORD]);;

let K48_MOD_ADD = prove
 (`!(a:N word) b p q. a = iword p /\ b = iword q
   ==> word_add a b = iword(p + q)`,
  SIMP_TAC[IWORD_INT_ADD]);;

let K48_MOD_SUB = prove
 (`!(a:N word) b p q. a = iword p /\ b = iword q
   ==> word_sub a b = iword(p - q)`,
  SIMP_TAC[IWORD_INT_SUB]);;

let K48_MOD_SHL = prove
 (`!(a:N word) p. a = iword p ==> !n. word_shl a n = iword(&2 pow n * p)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[word_shl; WORD_IWORD; IWORD_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(x:int == y) (mod m) ==> (x * k == k * y) (mod m)`) THEN
  REWRITE_TAC[VAL_IWORD_CONG]);;

let K48_MOD_ISHR = prove
 (`!(x:N word) n. word_ishr x n = iword(ival x div &2 pow n)`,
  REWRITE_TAC[K48_IWORD_ISHR]);;

let K48_MOD_SXMUL = prove
 (`!(p:int32) (q:int32) a b.
     ival p = a /\ ival q = b
     ==> word_mul (word_sx p) (word_sx q):int64 = iword(a * b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[K48_IWORD_SXMUL] THEN ASM_REWRITE_TAC[]);;

let K48_MOD_USHR_SHL = prove
 (`!(c:int64) s n m.
     word_shl c n = s /\ m <= n /\ n <= 64
     ==> word_ushr s m = iword(&2 pow (n - m) * ival c rem &2 pow (64 - n))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[K48_IWORD_USHR_SHL]);;

(* ------------------------------------------------------------------------- *)
(* Promotion (modular -> exact) and transfer of ranges.                      *)
(* ------------------------------------------------------------------------- *)

let K48_PROMOTE64 = prove
 (`!(x:int64) p lo hi.
     x = iword p /\ (lo <= p /\ p <= hi) /\
     (--(&2 pow 63) <= lo /\ hi < &2 pow 63)
     ==> ival x = p`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let K48_PROMOTE32 = prove
 (`!(x:int32) p lo hi.
     x = iword p /\ (lo <= p /\ p <= hi) /\
     (--(&2 pow 31) <= lo /\ hi < &2 pow 31)
     ==> ival x = p`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let K48_RNG_EQ = prove
 (`!x p lo hi:int. x = p /\ (lo <= p /\ p <= hi) ==> lo <= x /\ x <= hi`,
  MESON_TAC[]);;

let K48_REM_ELIM = prove
 (`!m n:int. m rem n = m - n * m div n`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`m:int`; `n:int`] INT_DIVISION_SIMP) THEN
  INT_ARITH_TAC);;

let K48_CONG_OF_EQ = prove
 (`!x y n q:int. x - y = n * q ==> (x == y) (mod n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* R48 cells as word lists.                                                  *)
(* ------------------------------------------------------------------------- *)

let K48_R48_VALUE_WORDLIST = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7:int64.
     r48_value(bignum_of_wordlist[w0;w1;w2;w3;w4;w5;w6;w7]) =
     ival w0 + &2 pow 48 * ival w1 + &2 pow 96 * ival w2 +
     &2 pow 144 * ival w3 + &2 pow 192 * ival w4 + &2 pow 240 * ival w5 +
     &2 pow 288 * ival w6 + &2 pow 336 * ival w7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_value] THEN
  CONV_TAC(LAND_CONV EXPAND_ISUM_CONV) THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_VAL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let K48_R48_BOUNDED_WORDLIST = prove
 (`!lo hi w0 w1 w2 w3 w4 w5 w6 w7:int64.
     r48_bounded (lo,hi) (bignum_of_wordlist[w0;w1;w2;w3;w4;w5;w6;w7]) <=>
     (lo <= ival w0 /\ ival w0 <= hi) /\ (lo <= ival w1 /\ ival w1 <= hi) /\
     (lo <= ival w2 /\ ival w2 <= hi) /\ (lo <= ival w3 /\ ival w3 <= hi) /\
     (lo <= ival w4 /\ ival w4 <= hi) /\ (lo <= ival w5 /\ ival w5 <= hi) /\
     (lo <= ival w6 /\ ival w6 <= hi) /\ (lo <= ival w7 /\ ival w7 <= hi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_bounded] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  SIMP_TAC[BIGDIGIT_BIGNUM_OF_WORDLIST; LENGTH; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[WORD_VAL] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Final-state helpers.                                                      *)
(* ------------------------------------------------------------------------- *)

let K48_RNG_WEAKEN = prove
 (`!x a b c d:int. (a <= x /\ x <= b) /\ (c <= a /\ b <= d) ==> c <= x
   /\ x <= d`,
  INT_ARITH_TAC);;

let K48_BYTES128_SPLIT = prove
 (`!a (s:armstate) h l.
     read (memory :> bytes128 a) s = word_join h l
     ==> read (memory :> bytes64 a) s = l /\
         read (memory :> bytes64 (word_add a (word 8))) s = h`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `\x:int128. word_subword x (0,64):int64` th) THEN
    MP_TAC(AP_TERM `\x:int128. word_subword x (64,64):int64` th)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[WORD_BLAST
   `word_subword (word_join (h:int64) (l:int64):int128) (0,64):int64 = l`;
              WORD_BLAST
   `word_subword (word_join (h:int64) (l:int64):int128) (64, 64):int64 =
    h`] THEN
  MESON_TAC[]);;

let K48_IVAL_PIECES24 = prove
 (`!x:int64. ival x = &2 pow 24 * ival x div &2 pow 24 + ival x rem &2 pow 24`,
  GEN_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  REWRITE_TAC[INT_DIVISION_SIMP]);;

(* ========================================================================= *)
(* The R48 machinery, part 1: canonical lane forms of register values.       *)
(*                                                                           *)
(* Every Q register value is kept as a word_join of two 64-bit lanes ("2d")  *)
(* or of two 64-bit joins of 32-bit lanes ("4s"), each lane a small term     *)
(* over lane variables (abbreviated values), a numeral or a subword of a     *)
(* variable. GPR values are single 64-bit lanes.                             *)
(* ========================================================================= *)

let WORD_SUBWORD_OUT = prove
 (`!(x:N word) pos len.
     dimindex(:N) <= pos ==> (word_subword x (pos,len):M word) = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `dimindex(:N) <= pos + i`
   (fun th -> REWRITE_TAC[MATCH_MP BIT_TRIVIAL th]) THEN
  ASM_ARITH_TAC);;

let K48_SUBWORD_OUT_CONV tm =
  match tm with
    Comb(Comb(Const("word_subword",_),x),Comb(Comb(Const(",",_),p),l))
      when is_numeral p ->
      let th = PART_MATCH (lhand o rand) WORD_SUBWORD_OUT tm in
      let a = lhand(concl th) in
      let ath = EQT_ELIM((LAND_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) a) in
      MP th ath
  | _ -> failwith "K48_SUBWORD_OUT_CONV";;

(* a subword of a zero-extension (shrn writes word_subword j64 (0,128)) *)
let K48_SUBWORD_ZX128 = prove
 (`!(x:int64) pos len.
     word_subword (word_subword x (0,128):int128) (pos,len):P word =
     word_subword x (pos,len)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; ADD_CLAUSES] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[DIMINDEX_128; ARITH_RULE `MIN 128 128 = 128`] THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_64] (ISPEC `x:int64` BIT_TRIVIAL)) THEN
  DISCH_THEN(MP_TAC o SPEC `pos + i:num`) THEN
  ASM_CASES_TAC `pos + i < 128` THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* simplification of a lane term: push subwords inward, reduce numerals *)
let K48_LANE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC REWR_CONV WORD_SUBWORD_OR ORELSEC
    REWR_CONV K48_SUBWORD_ZX128 ORELSEC
    WORD_SIMPLE_SUBWORD_CONV ORELSEC K48_SUBWORD_OUT_CONV ORELSEC
    WORD_RED_CONV);;

let K48_SPLIT128_2D = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64)
                            (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let K48_SPLIT64_2S = prove
 (`!x:int64. x = word_join (word_subword x (32,32):int32)
                           (word_subword x (0,32):int32)`,
  CONV_TAC WORD_BLAST);;

let k48_ty128 = `:int128` and k48_ty64 = `:int64` and k48_ty32 = `:int32`;;

let k48_is_join64 t =
  match t with
    Comb(Comb(Const("word_join",_),h),l) -> type_of l = k48_ty64
  | _ -> false;;

let k48_is_join32 t =
  match t with
    Comb(Comb(Const("word_join",_),h),l) -> type_of l = k48_ty32
  | _ -> false;;

(* a 64-bit term as a join of 32-bit lanes *)
let K48_CANON_2S_CONV t =
  if k48_is_join32 t then BINOP_CONV K48_LANE_CONV t
  else
    let th = K48_LANE_CONV t in
    let t' = rhs(concl th) in
    if k48_is_join32 t' then TRANS th (BINOP_CONV K48_LANE_CONV t')
    else TRANS th ((REWR_CONV K48_SPLIT64_2S THENC
                    BINOP_CONV K48_LANE_CONV) t');;

(* a 128-bit term as a join of two 64-bit lanes *)
let K48_CANON_2D_CONV t =
  if k48_is_join64 t then BINOP_CONV K48_LANE_CONV t
  else (REWR_CONV K48_SPLIT128_2D THENC BINOP_CONV K48_LANE_CONV) t;;

(* a 128-bit term as a join of two joins of 32-bit lanes *)
let K48_CANON_4S_CONV t =
  (K48_CANON_2D_CONV THENC BINOP_CONV K48_CANON_2S_CONV) t;;

(* the lanes of a canonical value, low lane first, with rebuilders *)
let k48_lanes layout t =
  match layout with
    "x" -> [t]
  | "2d" -> let h, l = dest_binop `word_join:int64->int64->int128` t in [l; h]
  | "4s" ->
      let h, l = dest_binop `word_join:int64->int64->int128` t in
      let h1, h0 = dest_binop `word_join:int32->int32->int64` h
      and l1, l0 = dest_binop `word_join:int32->int32->int64` l in
      [l0; l1; h0; h1]
  | _ -> failwith "k48_lanes";;

let k48_rebuild layout ls =
  match layout, ls with
    "x", [t] -> t
  | "2d", [l; h] -> mk_binop `word_join:int64->int64->int128` h l
  | "4s", [l0; l1; h0; h1] ->
      mk_binop `word_join:int64->int64->int128`
        (mk_binop `word_join:int32->int32->int64` h1 h0)
        (mk_binop `word_join:int32->int32->int64` l1 l0)
  | _ -> failwith "k48_rebuild";;

let K48_CANON_CONV layout =
  match layout with
    "x" -> K48_LANE_CONV
  | "2d" -> K48_CANON_2D_CONV
  | "4s" -> K48_CANON_4S_CONV
  | _ -> failwith "K48_CANON_CONV";;

(* lanes that are not abbreviated: variables, numerals, subwords of
   variables *)
let k48_keep t =
  is_var t ||
  (match t with
     Comb(Const("word",_),n) -> is_numeral n
   | Comb(Comb(Const("word_subword",_),x),_) -> is_var x
   | _ -> false);;

(* ========================================================================= *)
(* The R48 machinery, part 2: abbreviation of register lanes.                *)
(*                                                                           *)
(* K48_ABBREV_REG_TAC reg layout names replaces the assumption               *)
(*   read reg s = EXPR                                                       *)
(* by read reg s = CANON' where CANON is the canonical lane form of EXPR and *)
(* CANON' has fresh variables v_i in place of its non-trivial lanes e_i.     *)
(* The defining equations e_i = v_i are NOT assumptions: they are kept as    *)
(* ASSUME theorems in the table k48_defs and every fact derived from them    *)
(* has them as hypotheses. The justification instantiates v_i := e_i, which  *)
(* turns each def hypothesis into e_i = e_i (discharged by REFL) and the new *)
(* register assumption back into read reg s = CANON (discharged from the     *)
(* original assumption and the canonicalization theorem). So the goal stays  *)
(* small, the stepping tactics never see the facts, and the final theorem    *)
(* has no extra hypotheses. Goalstack note: the standard `e` checks tactic   *)
(* validity and rejects proofs that use the facts; use refine(by tac).       *)
(*                                                                           *)
(* Block mode (k48_rebase_mode := true, as the kernel proofs set it; the     *)
(* default is the per-step mode): the theorems that the justifications       *)
(* carry back have one hypothesis per definition in the per-step mode, and   *)
(* every primitive inference of every later justification merges them. In    *)
(* block mode                                                                *)
(* - a step's justification only replaces the new register assumption by     *)
(*   the old one, from the hidden definitions (no instantiation per step);   *)
(* - K48_FLUSH_TAC, placed before each block of steps, (forward) closes the  *)
(*   previous block: its definitions become one hypothesis, the conjunction  *)
(*   D of the block's definitions, in every stored fact (k48_on_rebase,      *)
(*   installed by part 3); (backward) its justification instantiates         *)
(*   the block's variables at once (expanded within the block) and           *)
(*   discharges D (and any single definitions) by reflexivity.               *)
(* So the carried theorems have a few hypotheses (one per closed block).     *)
(* In block mode every definition must be made after a K48_FLUSH_TAC (put    *)
(* one first), and in the per-step mode K48_FLUSH_TAC is ALL_TAC.            *)
(* ========================================================================= *)

type k48def = { kv : term; ke : term; kdef : thm; kstep : int };;

let k48_defs = (Hashtbl.create 8192 : (string, k48def) Hashtbl.t);;
let k48_order = ref ([] : string list);;      (* newest first *)
let k48_step = ref 0;;
let k48_names_used = (Hashtbl.create 8192 : (string, unit) Hashtbl.t);;

(* block mode *)
let k48_rebase_mode = ref false;;

type k48blk = { mutable kb_defs : (term * term) list;      (* newest first *)
                mutable kb_conj : term option;
                kb_open : bool };;  (* started by a flush *)
let k48_new_blk op = { kb_defs = []; kb_conj = None; kb_open = op };;
let k48_cur_blk = ref (k48_new_blk false);;

let k48_reset_defs () =
  Hashtbl.reset k48_defs; k48_order := []; Hashtbl.reset k48_names_used;
  k48_cur_blk := k48_new_blk false;;

(* hook run on every new definition (the facts machinery installs itself) *)
let k48_on_def : (k48def -> unit) ref = ref (fun _ -> ());;

let k48_fresh base ty =
  let rec go k =
    let nm = if k = 0 then base else base ^ "_" ^ string_of_int k in
    if Hashtbl.mem k48_names_used nm then go (k + 1) else nm in
  let nm = go 0 in
  Hashtbl.add k48_names_used nm (); mk_var(nm, ty);;

let k48_def_of v = Hashtbl.find k48_defs (fst(dest_var v));;

(* the assumption read r s = t for the state s of the goal *)
let k48_find_read asl s r =
  find (fun (_,th) -> let c = concl th in is_eq c &&
          (match lhs c with
             Comb(Comb(Const("read",_),r'),s') -> r' = r && s' = s
           | _ -> false)) asl;;

let k48_goal_state w = rand w;;

(* |- t = t' for terms equal up to lanes e (in t) vs v (in t'), e = v in
   defths *)
let rec k48_diff_eq defths t t' =
  if t == t' || t = t' then REFL t else
  match t, t' with
    Comb(f, x), Comb(f', x') ->
      MK_COMB(k48_diff_eq defths f f', k48_diff_eq defths x x')
  | _ -> find (fun d -> let c = concl d in lhs c = t && rhs c = t') defths;;

(* names: base names for the lanes, low lane first ("" = default) *)
let K48_ABBREV_REG_TAC (reg:term) (layout:string)
  (names:string list) : tactic =
  fun (asl,w) ->
    let s = k48_goal_state w in
    let (lab, th0) as asm0 = k48_find_read asl s reg in
    let expr = rhs(concl th0) in
    let cth = K48_CANON_CONV layout expr in
    let canon = rhs(concl cth) in
    let lanes = k48_lanes layout canon in
    let nms = if names = [] then map (fun _ -> "") lanes else names in
    let todo = ref [] in
    let lanes' = map2 (fun e nm ->
        if k48_keep e then e else
        let base = if nm = "" then "kv" else nm in
        let v = k48_fresh base (type_of e) in
        todo := (e, v) :: !todo; v) lanes nms in
    let todo = rev !todo in
    if todo = [] && canon = expr then ALL_TAC (asl,w) else
    let blockmode = !k48_rebase_mode in
    let blk = !k48_cur_blk in
    if blockmode && todo <> [] && not blk.kb_open then
      failwith ("K48_ABBREV_REG_TAC: block mode, definition before the " ^
                "first K48_FLUSH_TAC") else
    let canon' = k48_rebuild layout lanes' in
    let newasm = mk_eq(lhs(concl th0), canon') in
    let defs = map (fun (e, v) ->
        let d = { kv = v; ke = e; kdef = ASSUME(mk_eq(e, v));
          kstep = !k48_step } in
        Hashtbl.replace k48_defs (fst(dest_var v)) d;
        k48_order := fst(dest_var v) :: !k48_order; d) todo in
    do_list (fun d -> !k48_on_def d) defs;
    let asl' = map (fun (l, th as a) ->
                    if a == asm0 then (l, ASSUME newasm) else a) asl in
    let just =
      if not blockmode then
        (fun i ths ->
           match ths with
             [th] ->
               let th1 = INST todo th in
               let th2 = itlist (fun (e, _) t ->
                                 PROVE_HYP (REFL e) t) todo th1 in
               PROVE_HYP (TRANS th0 cth) th2
           | _ -> failwith "K48_ABBREV_REG_TAC: justification")
      else begin
        blk.kb_defs <- List.rev_append todo blk.kb_defs;
        let names = map (fun (_, v) -> fst(dest_var v)) todo in
        (fun i ths ->
           match ths with
             [th] ->
               (* the definitions as they are at justification time
                  (rebased) *)
               let defths =
                 map (fun nm -> (Hashtbl.find k48_defs nm).kdef) names in
               let link = TRANS (TRANS th0 cth)
                 (k48_diff_eq defths canon canon') in
               PROVE_HYP link th
           | _ -> failwith "K48_ABBREV_REG_TAC: justification")
      end in
    (null_meta, [asl', w], just);;

(* the current value of register r in the goal's state *)
let k48_reg_value (asl,w) r =
  rhs(concl(snd(k48_find_read asl (k48_goal_state w) r)));;

(* ------------------------------------------------------------------------- *)
(* Block mode: closing a block, K48_FLUSH_TAC.                               *)
(* ------------------------------------------------------------------------- *)

(* rebasing hook: (variable name -> |- e = v with hypothesis D) table *)
let k48_on_rebase : ((string, thm) Hashtbl.t -> unit) ref = ref (fun _ -> ());;

(* close block b: one conjunction hypothesis for its definitions *)
let k48_close_blk b =
  let defs = List.rev b.kb_defs in
  if defs = [] || b.kb_conj <> None then () else
  let d = list_mk_conj (map (fun (e, v) -> mk_eq(e, v)) defs) in
  let cths = CONJUNCTS (ASSUME d) in
  let tbl = Hashtbl.create (2 * length defs + 1) in
  do_list (fun ((_, v), th) ->
     let nm = fst(dest_var v) in
     Hashtbl.replace tbl nm th;
     let kd = Hashtbl.find k48_defs nm in
     Hashtbl.replace k48_defs nm { kd with kdef = th }) (zip defs cths);
  !k48_on_rebase tbl;
  b.kb_conj <- Some d;;

(* start a block (closing the previous one); its justification instantiates *)
(* the block's definitions and discharges them                              *)
let K48_FLUSH_TAC : tactic = fun (asl,w) ->
  if not !k48_rebase_mode then ALL_TAC (asl,w) else
  let prev = !k48_cur_blk in
  if prev.kb_defs <> [] && not prev.kb_open then
    failwith "K48_FLUSH_TAC: definitions outside any block" else
  k48_close_blk prev;
  let blk = k48_new_blk true in
  k48_cur_blk := blk;
  let just = fun i ths ->
    match ths with
      [th] ->
        let defs = List.rev blk.kb_defs in
        let theta =
          List.fold_left (fun th (e, v) -> (vsubst th e, v) :: th) [] defs in
        let th1 = INST theta th in
        let refls = map (fun (e', _) -> REFL e') (List.rev theta) in
        let th2 = List.fold_left (fun t r -> PROVE_HYP r t) th1 refls in
        (match blk.kb_conj with
           Some _ when refls <> [] -> PROVE_HYP (end_itlist CONJ refls) th2
         | _ -> th2)
    | _ -> failwith "K48_FLUSH_TAC: justification" in
  (null_meta, [asl,w], just);;

(* ========================================================================= *)
(* The R48 machinery, part 3: integer facts about lane variables.            *)
(*                                                                           *)
(* For each lane variable v (made by K48_ABBREV_REG_TAC, or an input digit)  *)
(* the table k48_info holds                                                  *)
(*   fe  |- ival v = P        exact value                                    *)
(*   fm  |- v = iword P       value modulo 2^N                               *)
(*   rg  |- lo <= ival v /\ ival v <= hi                                     *)
(*   shl, sli: the defining equation (for the usra / sli+and consumers).     *)
(* P is an integer polynomial over ATOMS: ival u (u opaque: an input digit   *)
(* or a promoted value), x div &2 pow n and x rem &2 pow n (x = ival u or a  *)
(* product ival u * ival w, factors ordered by name). Linear consumers       *)
(* compose modular facts (no side conditions); nonlinear consumers need      *)
(* exact values, so a modular value is PROMOTED there: its polynomial is     *)
(* normalized (INT_POLY_CONV), its range is proved from the atom ranges,     *)
(* and it becomes an opaque atom ival v with that range. Exact facts from    *)
(* the shape rules (masks, shifts, smulh, bfi, sli) are small and stay       *)
(* transparent (consumers substitute P). Facts carry the defining equations  *)
(* of the variables they use as hypotheses (see part 2).                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Numerals.                                                                 *)
(* ------------------------------------------------------------------------- *)

let k48_pow2 n = power_num (Num.num_of_int 2) (Num.num_of_int n);;
let k48_le_c = `(<=):int->int->bool` and k48_lt_c = `(<):int->int->bool`;;
let k48_izero = `&0:int`;;

let k48_numthm t = EQT_ELIM(INT_REDUCE_CONV t);;
let k48_numthms t = end_itlist CONJ (map k48_numthm (conjuncts t));;
let k48_natthms t =
  end_itlist CONJ (map (EQT_ELIM o NUM_REDUCE_CONV) (conjuncts t));;

let k48_ival v = mk_icomb(`ival:N word->int`, v);;
let k48_name v = fst(dest_var v);;

(* ------------------------------------------------------------------------- *)
(* Ranges |- lo <= t /\ t <= hi with numerals lo, hi.                        *)
(* ------------------------------------------------------------------------- *)

let K48_RNG_FIX =
  let cv = TRY_CONV INT_REDUCE_CONV in
  CONV_RULE (LAND_CONV (LAND_CONV cv) THENC RAND_CONV (RAND_CONV cv));;

let k48_bounds th =
  let l, r = dest_conj(concl th) in
    dest_intconst(lhand l), dest_intconst(rand r);;

let k48_rng_tm th = rand(lhand(concl th));;

let K48_RNG_PROD tha thb =
  let (a, b) = k48_bounds tha and (c, d) = k48_bounds thb in
  let cs = [a */ c; a */ d; b */ c; b */ d] in
  let lo = end_itlist min_num cs and hi = end_itlist max_num cs in
  let la = lhand(lhand(concl tha)) and ha = rand(rand(concl tha))
  and lc = lhand(lhand(concl thb)) and hc = rand(rand(concl thb)) in
  let x = k48_rng_tm tha and y = k48_rng_tm thb in
  let ith = SPECL [x; y; la; ha; lc; hc; mk_intconst lo; mk_intconst hi]
                  K48_RNG_MUL in
  let g = rand(rand(lhand(concl ith))) in
  MP ith (CONJ tha
          (CONJ thb (CONJ (k48_numthms(lhand g)) (k48_numthms(rand g)))));;

let k48_atom_range : (term -> thm) ref =
  ref (fun t -> failwith ("k48_atom_range: " ^ string_of_term t));;

let k48_rcache = (Hashtbl.create 20000 : (term, thm) Hashtbl.t);;

let k48_eval_int t =
  if is_intconst t then dest_intconst t
  else dest_intconst(rhs(concl(INT_REDUCE_CONV t)));;

let rec K48_RANGE t =
  if is_intconst t then SPEC t K48_RNG_CONST else
  match t with
    Comb(Comb(Const("int_add",_),a),b) ->
      K48_RNG_FIX(MATCH_MP K48_RNG_ADD (CONJ (K48_RANGE a) (K48_RANGE b)))
  | Comb(Comb(Const("int_sub",_),a),b) ->
      K48_RNG_FIX(MATCH_MP K48_RNG_SUB (CONJ (K48_RANGE a) (K48_RANGE b)))
  | Comb(Const("int_neg",_),a) ->
      K48_RNG_FIX(MATCH_MP K48_RNG_NEG (K48_RANGE a))
  | Comb(Comb(Const("int_mul",_),a),b) ->
      (try Hashtbl.find k48_rcache t with Not_found ->
       let th =
         if frees a = [] then
           let k = k48_eval_int a in
           let rb = K48_RANGE b in
           if ge_num k (Num.num_of_int 0) then
             K48_RNG_FIX(MATCH_MP K48_RNG_CMUL_POS
               (CONJ (k48_numthm(mk_binop k48_le_c k48_izero a)) rb))
           else
             K48_RNG_FIX(MATCH_MP K48_RNG_CMUL_NEG
               (CONJ (k48_numthm(mk_binop k48_le_c a k48_izero)) rb))
         else K48_RNG_PROD (K48_RANGE a) (K48_RANGE b) in
       Hashtbl.add k48_rcache t th; th)
  | Comb(Comb(Const("int_pow",_),a),n) when frees t = [] ->
      let eth = INT_REDUCE_CONV t in
      MATCH_MP K48_RNG_EQ (CONJ eth (SPEC (rhs(concl eth)) K48_RNG_CONST))
  | Comb(Comb(Const("int_pow",_),a),n) when n = `2` ->
      (try Hashtbl.find k48_rcache t with Not_found ->
       let r = K48_RANGE a in
       let th = MATCH_MP K48_RNG_EQ
         (CONJ (ISPEC a INT_POW_2) (K48_RNG_PROD r r)) in
       Hashtbl.add k48_rcache t th; th)
  | _ ->
      (try Hashtbl.find k48_rcache t with Not_found ->
       let th = !k48_atom_range t in Hashtbl.add k48_rcache t th; th);;

(* ------------------------------------------------------------------------- *)
(* The fact table.                                                           *)
(* ------------------------------------------------------------------------- *)

type k48info = {
  mutable fe : thm option;
  mutable tr : bool;
  mutable fm : thm option;
  mutable rg : thm option;
  mutable shl : (term * term * thm) option;
  mutable sli : thm option };;

let k48_info = (Hashtbl.create 20000 : (string, k48info) Hashtbl.t);;

let k48_get v =
  let n = k48_name v in
  try Hashtbl.find k48_info n with Not_found ->
    let i = { fe = None; tr = false; fm = None; rg = None; shl = None;
      sli = None } in
    Hashtbl.add k48_info n i; i;;

(* names of variables that must stay opaque (product operands: their         *)
(* consumers, e.g. smulh on a12 = a << 12, need ival a as an atom)           *)
let k48_opaque = (Hashtbl.create 256 : (string, unit) Hashtbl.t);;

let k48_promote v =
  let i = k48_get v in
  match i.fe with Some _ -> () | None ->
  match i.fm with
    None -> failwith ("k48_promote: no fact for " ^ k48_name v)
  | Some th ->
      let ip = rand(concl th) in
      let p = rand ip in
      let nth = INT_POLY_CONV p in
      let p' = rhs(concl nth) in
      let th' = TRANS th (AP_TERM (rator ip) nth) in
      let r = K48_RANGE p' in
      let lo, hi = k48_bounds r in
      let lem, w =
        if type_of v = `:int64` then K48_PROMOTE64, 63
        else if type_of v = `:int32` then K48_PROMOTE32, 31
        else failwith "k48_promote: type" in
      if lt_num lo (minus_num (k48_pow2 w)) || ge_num hi (k48_pow2 w) then
        failwith ("k48_promote: overflow of " ^ k48_name v ^ ": [" ^
                  string_of_num lo ^ ", " ^ string_of_num hi ^ "]") else
      let ith = SPECL [v; p'; lhand(lhand(concl r));
                       rand(rand(concl r))] lem in
      let side = rand(rand(lhand(concl ith))) in
      let e = MP ith (CONJ th' (CONJ r (k48_numthms side))) in
      i.fe <- Some e;
      (* small values stay transparent (e.g. the Karatsuba differences, so   *)
      (* that column polynomials expand and cancel in the piece atoms)       *)
      i.tr <- length (striplist (dest_binop `(+):int->int->int`) p') <= 2 &&
              not (Hashtbl.mem k48_opaque (k48_name v));
      i.rg <- Some (MATCH_MP K48_RNG_EQ (CONJ e r));;

let k48_var_range v =
  let i = k48_get v in
  match i.rg with
    Some r -> r
  | None ->
     (match i.fe with
        Some e ->
          let r = MATCH_MP K48_RNG_EQ (CONJ e (K48_RANGE (rhs(concl e)))) in
          i.rg <- Some r; r
      | None ->
          k48_promote v;
          match i.rg with Some r -> r
          | None -> failwith ("k48_var_range: " ^ k48_name v));;

let k48_var_mod v =
  let i = k48_get v in
  match i.fe with
    Some e -> if i.tr then MATCH_MP K48_MOD_OF_IVAL e else ISPEC v K48_MOD_SELF
  | None ->
      if Hashtbl.mem k48_opaque (k48_name v) then ISPEC v K48_MOD_SELF else
      (match i.fm with Some th -> th | None -> ISPEC v K48_MOD_SELF);;

let k48_var_exact v =
  let i = k48_get v in
  match i.fe with
    Some e -> if i.tr then e else REFL(k48_ival v)
  | None ->
      (match i.fm with
         Some _ -> k48_promote v; REFL(k48_ival v)
       | None -> REFL(k48_ival v));;

(* the E fact of v (promoting it), regardless of transparency                *)
let k48_efact v =
  let i = k48_get v in
  (match i.fe with Some _ -> () | None -> k48_promote v);
  match i.fe with Some e -> e | None -> failwith "k48_efact";;

let () =
  k48_atom_range := fun t ->
    match t with
      Comb(Comb(Const("div",_),x),n) ->
        let rx = K48_RANGE x in
        let np = k48_numthm(mk_binop k48_lt_c k48_izero n) in
        K48_RNG_FIX(MATCH_MP K48_RNG_DIV (CONJ np rx))
    | Comb(Comb(Const("rem",_),x),n) ->
        let np = k48_numthm(mk_binop k48_lt_c k48_izero n) in
        K48_RNG_FIX(MP (SPECL [x; n] K48_RNG_REM) np)
    | Comb(Const("ival",_),v) when is_var v -> k48_var_range v
    | _ -> failwith ("k48_atom_range: " ^ string_of_term t);;

(* ------------------------------------------------------------------------- *)
(* Shape rules.                                                              *)
(* ------------------------------------------------------------------------- *)

let k48_is_wnum s t =
  match t with
    Comb(Const("word", _), k) ->
      is_numeral k && dest_numeral k =/ num_of_string s
  | _ -> false;;

let k48_is_sub0 len t =   (* word_subword x (0,len) with x a variable *)
  match t with
    Comb(Comb(Const("word_subword",_),x),Comb(Comb(Const(",",_),p),l)) ->
      is_var x && p = `0` && l = mk_small_numeral len
  | _ -> false;;

let k48_lt_name x y = k48_name x <= k48_name y;;

let k48_range_side r ith =
  (* MP an instance whose antecedent is (lo <= t /\ t <= hi) /\ side *)
  let side = rand(lhand(concl ith)) in
  MP ith (CONJ r (k48_numthms side));;

(* |- ival t = P for the exact top-level shapes, or None                     *)
let k48_exact_top t : thm option =
  match t with
    Comb(Comb(Const("word_and", _), x),
         m) when is_var x && k48_is_wnum "4294967295" m ->
      Some(ISPEC x K48_IVAL_AND32)
  | Comb(Comb(Const("word_and", _), m),
         y) when k48_is_wnum "16777215" m && k48_is_sub0 32 y ->
      Some(ISPEC (lhand y) K48_IVAL_MASK24_L)
  | Comb(Comb(Const("word_and", _), y),
         m) when k48_is_wnum "16777215" m && k48_is_sub0 32 y ->
      Some(ISPEC (lhand y) K48_IVAL_MASK24_R)
  | Comb(Comb(Const("word_and", _), m),
         s) when is_var s && k48_is_wnum "281474976710655" m ->
      (match (k48_get s).sli with
         Some d -> Some(CONJUNCT1(MATCH_MP K48_IVAL_SLI48_DEF d))
       | None -> if type_of s = `:int64` then Some(ISPEC s K48_IVAL_AND48_L)
         else None)
  | Comb(Comb(Const("word_and", _), s),
         m) when is_var s && k48_is_wnum "281474976710655" m ->
      (match (k48_get s).sli with
         Some d -> Some(CONJUNCT2(MATCH_MP K48_IVAL_SLI48_DEF d))
       | None -> if type_of s = `:int64` then Some(ISPEC s K48_IVAL_AND48) else
         None)
  | Comb(Comb(Const("word_subword",_),Comb(Comb(Const("word_ushr",_),x),k)),pl)
      when is_var x && k = `24` && pl = `0,32` && type_of t = `:int32` ->
      let r = k48_var_range x in
      let ith = SPECL [x; lhand(lhand(concl r));
                       rand(rand(concl r))] K48_IVAL_SHRN24_RNG in
      Some(k48_range_side r ith)
  | Comb(Comb(Const("word_shl", _), y),
         k) when k48_is_sub0 16 y && k = `32` && type_of t = `:int64` ->
      Some(ISPEC (lhand y) K48_IVAL_UBFIZ)
  | Comb(Comb(Comb(Const("word_insert",_),l),pl),y)
      when is_var l && is_var y && pl = `32,16` && type_of t = `:int64` ->
      let r = k48_var_range l in
      let ith = SPECL [l; y; lhand(lhand(concl r));
                       rand(rand(concl r))] K48_IVAL_BFI_RNG in
      let th = k48_range_side r ith in
      let lth = k48_var_exact l in
      Some(CONV_RULE (RAND_CONV (LAND_CONV (K lth))) th)
  | Comb(Comb(Const("word_ishr",_),x),n) when is_var x ->
      Some(ISPECL [x; n] IVAL_WORD_ISHR)
  | Comb(Const("iword",_),Comb(Comb(Const("div",_),
         Comb(Comb(Const("int_mul", _), Comb(Const("ival", _), a)),
              Comb(Const("ival", _), b))), _))
      when is_var a && is_var b && type_of t = `:int64` ->
      let ea = k48_efact a in
      (match rhs(concl ea) with
         Comb(Comb(Const("int_mul",_),k),Comb(Const("ival",_),x))
           when k = `&4096:int` && is_var x ->
           let lem = if k48_lt_name x b then K48_SMULH_EXACT else
             K48_SMULH_EXACT_SWAP in
           Some(MP (SPECL [a; b; x] lem) ea)
       | _ -> failwith ("k48_exact_top: smulh operand " ^ k48_name a ^
                        " is not 4096 * limb: " ^ string_of_term
                          (rhs(concl ea))))
  | _ -> None;;

let k48_exact t =
  if is_var t then k48_var_exact t else
  match k48_exact_top t with
    Some th -> th
  | None -> failwith ("k48_exact: " ^ string_of_term t);;

let rec k48_mod t =
  match t with
    Var(_,_) -> k48_var_mod t
  | Comb(Const("word",_),n) when is_numeral n -> PART_MATCH lhs K48_MOD_WORD t
  | Comb(Comb(Const("word_add",_),a),b) ->
      MATCH_MP K48_MOD_ADD (CONJ (k48_mod a) (k48_mod b))
  | Comb(Comb(Const("word_sub",_),a),b) ->
      MATCH_MP K48_MOD_SUB (CONJ (k48_mod a) (k48_mod b))
  | Comb(Comb(Const("word_ushr",_),s),m) when is_var s ->
      (match (k48_get s).shl with
         Some (c, n, d) ->
           let ith = SPECL [c; s; n; m] K48_MOD_USHR_SHL in
           let side = rand(lhand(concl ith)) in
           CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
             (MP ith (CONJ d (k48_natthms side)))
       | None -> failwith ("k48_mod: ushr of a non-shl value " ^ k48_name s))
  | Comb(Const("word",_),Comb(Comb(Const("+",_),z),
         Comb(Comb(Const("*", _), Comb(Const("val", _), x)),
              Comb(Const("val", _), y))))
      when z = `0` && is_var x && is_var y ->
      SPECL [x; y]
        (if k48_lt_name x y then K48_IWORD_MUL52 else K48_IWORD_MUL52_SWAP)
  | Comb(Comb(Const("word_mul", _), Comb(Const("word_sx", _), p)),
         Comb(Const("word_sx", _), q)) ->
      MATCH_MP K48_MOD_SXMUL (CONJ (k48_exact p) (k48_exact q))
  | _ ->
      match k48_exact_top t with
        Some th -> MATCH_MP K48_MOD_OF_IVAL th
      | None ->
          match t with
            Comb(Comb(Const("word_shl", _), a), n) ->
              SPEC n (MATCH_MP K48_MOD_SHL (k48_mod a))
          | _ -> failwith ("k48_mod: " ^ string_of_term t);;

(* ------------------------------------------------------------------------- *)
(* The definition hook.                                                      *)
(* ------------------------------------------------------------------------- *)

let k48_def_facts (d : k48def) =
  let v = d.kv and e = d.ke and dth = d.kdef in
  let i = k48_get v in
  (match e with
     Comb(Comb(Const("word_shl",_),c),n) when is_var c ->
       i.shl <- Some (c, n, dth);
       i.fm <- Some (TRANS (SYM dth) (k48_mod e))
   | Comb(Comb(Const("word_or",_),Comb(Comb(Const("word_shl",_),_),_)),
          Comb(Comb(Const("word_and",_),_),_)) ->
       i.sli <- Some dth
   | _ ->
       match k48_exact_top e with
         Some eth ->
           i.fe <- Some
             (TRANS (AP_TERM (rator(lhs(concl eth))) (SYM dth)) eth);
           i.tr <- not (Hashtbl.mem k48_opaque (k48_name v))
       | None -> i.fm <- Some (TRANS (SYM dth) (k48_mod e)));;

k48_on_def := k48_def_facts;;

let k48_reset_facts () =
  Hashtbl.reset k48_info; Hashtbl.reset k48_rcache;;

(* ------------------------------------------------------------------------- *)
(* Expansion to irreducible atoms (memoized), for the final identities:      *)
(* ival v -> its exact value (unless v is in the stop set or has no exact    *)
(* fact), x rem n -> x - n * x div n; div atoms are kept.                    *)
(* ------------------------------------------------------------------------- *)

let k48_exp_cache = (Hashtbl.create 20000 : (string, thm) Hashtbl.t);;
let k48_exp_stop = ref (fun (v:term) -> false);;

let rec K48_EXPAND_CONV t =
  match t with
    Comb(Comb(Const(("int_add"|"int_sub"|"int_mul"),_),_),_) ->
      BINOP_CONV K48_EXPAND_CONV t
  | Comb(Const("int_neg",_),_) -> RAND_CONV K48_EXPAND_CONV t
  | Comb(Comb(Const("int_pow",_),_),_) -> LAND_CONV K48_EXPAND_CONV t
  | Comb(Const("ival",_),v) when is_var v -> k48_expand_var v
  | Comb(Comb(Const("rem",_),_),_) ->
      (REWR_CONV K48_REM_ELIM THENC LAND_CONV K48_EXPAND_CONV) t
  | _ -> REFL t
and k48_expand_var v =
  let n = k48_name v in
  try Hashtbl.find k48_exp_cache n with Not_found ->
  let i = k48_get v in
  let th =
    match i.fe with
      Some e when not (!k48_exp_stop v) ->
        TRANS e (K48_EXPAND_CONV (rhs(concl e)))
    | _ -> REFL(k48_ival v) in
  Hashtbl.add k48_exp_cache n th; th;;

let k48_expand_with stop t =
  Hashtbl.reset k48_exp_cache; k48_exp_stop := stop;
  K48_EXPAND_CONV t;;

(* ------------------------------------------------------------------------- *)
(* Rebasing (block mode, see part 2): replace the definition                 *)
(* hypotheses of a closed block by the block's conjunction in every          *)
(* stored fact.                                                              *)
(* ------------------------------------------------------------------------- *)

let k48_rebase_thm tbl th =
  let hs = hyp th in
  let key h = if is_eq h && is_var (rand h) then
                (try Some (Hashtbl.find tbl
                           (fst(dest_var(rand h)))) with Not_found -> None)
              else None in
  if not (exists (fun h -> key h <> None) hs) then th else
  itlist (fun h t -> match key h with
                       Some c when concl c = h -> PROVE_HYP c t
                     | _ -> t) hs th;;

let k48_rebase_all tbl =
  let rb = k48_rebase_thm tbl in
  let ro = function Some th -> Some (rb th) | None -> None in
  Hashtbl.iter (fun _ i ->
     i.fe <- ro i.fe; i.fm <- ro i.fm; i.rg <- ro i.rg; i.sli <- ro i.sli;
     i.shl <- (match i.shl with Some (c, n, d) -> Some (c, n, rb d) | None ->
               None)) k48_info;
  Hashtbl.filter_map_inplace (fun _ th -> Some (rb th)) k48_rcache;;

k48_on_rebase := k48_rebase_all;;

(* ========================================================================= *)
(* The R48 machinery, part 4: cheap MAYCHANGE compaction.                    *)
(*                                                                           *)
(* The standard step (MAYCHANGE_UPDATE_RULE) moves every written component   *)
(* back through the whole MAYCHANGE chain of the goal: after the plain       *)
(* compaction (K48_COMPACT_MAYCHANGE_TAC: the chain := the goal's frame,     *)
(* ~70 components) that is ~40 ms per instruction, and each memory write     *)
(* left in the chain costs an uncached swap proof per later write; the       *)
(* plain compaction itself (SUBSUMED_MAYCHANGE_TAC: the frame's              *)
(* idempotence and a search per component) is ~3 s.                          *)
(*                                                                           *)
(* Here the chain is replaced by  (\s s'. Dc s s') ,, MAYCHANGE [PC]  (Dc =  *)
(* the canonical frame, the same relation). The update cannot move a         *)
(* component into the lambda, so it only scans what was written since the    *)
(* last compaction (PC is absorbed at once). The compaction is a forward     *)
(* proof of  A subsumed Dc  by SUBSUMED_FOR_SEQ over the tree of the chain   *)
(* A, with the frame's idempotence proved once and a cache of the leaves     *)
(* (MAYCHANGE [c] subsumed Dc, built from per-element facts). The final      *)
(* (ENSURES_FINAL_STATE_TAC's MONOTONE_MAYCHANGE_TAC) eta-reduces the        *)
(* lambda itself. Only the proof changes, never a statement.                 *)
(* ========================================================================= *)

let k48_seq_tm =
  `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
        (armstate->armstate->bool)`;;
let k48_subsumed_tm =
  `(subsumed):(armstate->armstate->bool)->(armstate->armstate->bool)->bool`;;
let k48_eq_tm = `(=):armstate->armstate->bool`;;
let k48_mpc_tm = `MAYCHANGE [PC]`;;

let k48_mk_seq a b = mk_comb(mk_comb(k48_seq_tm, a), b);;
let k48_mk_subsumed a b = mk_comb(mk_comb(k48_subsumed_tm, a), b);;

let K48_MAYCHANGE_MONO = prove
 (`!(R:armstate->armstate->bool) R' s s'. R s s' ==> R subsumed R'
   ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

(* per frame d: (dc, lam, |- dc ,, dc = dc, |- dc = lam ,, MAYCHANGE [PC],  *)
(* elements, suffixes, |- (=) subsumed element, |- (=) subsumed suffix,     *)
(* leaf cache)                                                              *)
let k48_frame_tbl =
  ref ([] : (term * (term * term * thm * thm * term list * term list *
                                        thm list * thm list *
                                          (term, thm) Hashtbl.t)) list);;

let k48_frame_info d =
  try assoc d !k48_frame_tbl with Failure _ ->
  let dc = rand(concl(MAYCHANGE_CANON_CONV d)) in
  let rec sufs t = match t with
      Comb(Comb(Const(",,",_),_),r) -> t :: sufs r
    | _ -> [t] in
  let sl = sufs dc in
  let els = map (fun t -> match t with
                    Comb(Comb(Const(",,",_),l),_) -> l
                  | _ -> t) sl in
  let idl = map (fun e ->
                 prove(k48_mk_subsumed k48_eq_tm e,
                       SUBSUMED_ASSIGNS_TAC)) els in
  let rec idsufs sl idl = match sl, idl with
      [_], [i] -> [i]
    | s :: st, i :: it ->
        let rest = idsufs st it in
        MP (ISPECL [lhand s; rand s] SUBSUMED_ID_SEQ)
          (CONJ i (hd rest)) :: rest
    | _ -> failwith "k48_frame_info: idsufs" in
  let ids = idsufs sl idl in
  let idem = prove(mk_eq(k48_mk_seq dc dc, dc), MAYCHANGE_IDEMPOT_TAC) in
  let sa = mk_var("k48_sa", `:armstate`) and sb = mk_var("k48_sb",
      `:armstate`) in
  let lam = mk_abs(sa, mk_abs(sb, list_mk_comb(dc, [sa; sb]))) in
  let eta = prove(mk_eq(lam, dc), REWRITE_TAC[ETA_AX]) in
  (* lam ,, MAYCHANGE [PC] = dc ,, ASSIGNS PC = dc *)
  let th1 = AP_THM (AP_TERM k48_seq_tm eta) k48_mpc_tm in
  let th2 = CONV_RULE (RAND_CONV (RAND_CONV (REWR_CONV MAYCHANGE_SING))) th1 in
  let n, th3 = ASSIGNS_MOVE_BACK_CONV ASSIGNS_IDEMPOT_CONV (rand(concl th2)) in
  if n <> 1 || rand(concl th3) <> dc then failwith
    "k48_frame_info: PC not absorbed" else
  let fto = SYM (TRANS th2 th3) in
  let lamsub = EQ_MP (SYM (AP_THM (AP_TERM k48_subsumed_tm eta) dc))
                     (ISPEC dc SUBSUMED_REFL) in
  let leaves = Hashtbl.create 256 in
  Hashtbl.replace leaves lam lamsub;
  let info = (dc, lam, idem, fto, els, sl, idl, ids, leaves) in
  k48_frame_tbl := (d, info) :: !k48_frame_tbl;
  info;;

(* |- ASSIGNS c subsumed dc: the first element e_k with ASSIGNS c subsumed  *)
(* e_k (the same component, or a memory range containing it), then          *)
(* SUBSUMED_SEQ_LEFT at k and SUBSUMED_SEQ_RIGHT before it                  *)
let k48_assigns_leaf (dc, _, _, _, els, sl, idl, ids, _) ac =
  let c = rand ac in
  let rec find_k k es = match es with
      [] -> failwith "k48_assigns_leaf: not in the frame"
    | e :: et ->
        if e = ac then (k, ISPEC e SUBSUMED_REFL) else
        if not (is_const c) && not (is_const (rand e)) then
          (try (k, prove(k48_mk_subsumed ac e, SUBSUMED_ASSIGNS_TAC))
           with Failure _ -> find_k (k + 1) et)
        else find_k (k + 1) et in
  let k, thk = find_k 0 els in
  let nel = length els in
  let th0 =
    if k = nel - 1 then thk else
    MP (ISPECL [ac; el k els; el (k + 1) sl] SUBSUMED_SEQ_LEFT)
       (CONJ thk (el (k + 1) ids)) in
  itlist (fun i th ->
      MP (ISPECL [ac; el i els; el (i + 1) sl] SUBSUMED_SEQ_RIGHT)
         (CONJ (el i idl) th))
    (0 -- (k - 1)) th0;;

(* |- l subsumed dc for a leaf of the chain (cached) *)
let k48_leaf info l =
  let (dc, _, _, _, _, _, _, ids, leaves) = info in
  try Hashtbl.find leaves l with Not_found ->
  let th =
    try
      let eq = MAYCHANGE_CANON_CONV l in
      let l' = rand(concl eq) in
      let th' =
        if l' = k48_eq_tm then hd ids else
        match l' with
          Comb(Const("ASSIGNS",_),_) -> k48_assigns_leaf info l'
        | _ -> failwith "k48_leaf: not a single component" in
      EQ_MP (SYM (AP_THM (AP_TERM k48_subsumed_tm eq) dc)) th'
    with Failure _ ->
      prove(k48_mk_subsumed l dc, SUBSUMED_MAYCHANGE_TAC) in
  Hashtbl.replace leaves l th;
  th;;

(* |- a subsumed dc over the ,,-tree of a *)
let rec k48_sub_proof info a =
  let (dc, _, idem, _, _, _, _, _, _) = info in
  match a with
    Comb(Comb(Const(",,",_),l),r) ->
      MP (ISPECL [l; r; dc] SUBSUMED_FOR_SEQ)
         (CONJ idem (CONJ (k48_sub_proof info l) (k48_sub_proof info r)))
  | _ -> k48_leaf info a;;

(* the fast compaction; the frame is the goal's, as
   K48_COMPACT_MAYCHANGE_TAC *)
let K48_FAST_COMPACT_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let a = rator(rator(concl mth)) in
  let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let info = k48_frame_info (rator(rator fr)) in
  let (dc, _, _, fto, _, _, _, _, _) = info in
  let sub = k48_sub_proof info a in
  let th1 = MP (MP (ISPECL [a; dc; s0; sn] K48_MAYCHANGE_MONO) mth) sub in
  let th2 = EQ_MP (AP_THM (AP_THM fto s0) sn) th1 in
  (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl mth)) THEN
   ASSUME_TAC th2) gl;;

(* ========================================================================= *)
(* The R48 machinery, part 5: generic driver pieces for kernels that keep    *)
(* their data at base + offset: register writes with hints, memory views     *)
(* (merge two bytes64 facts into a bytes128 fact, split the other way),      *)
(* dropping dead input facts, MAYCHANGE compaction.                          *)
(* ========================================================================= *)

let k48_reg_tbl = Hashtbl.create 64;;
let k48_reg s = try Hashtbl.find k48_reg_tbl s with Not_found ->
  let t = parse_term s in Hashtbl.add k48_reg_tbl s t; t;;

(* the address base + off as the simulator writes it (off < 0: base - |off|) *)
let k48_addr base off =
  if off = 0 then base else
  if off < 0 then
    mk_comb(mk_comb(`word_sub:int64->int64->int64`, base),
            mk_comb(`word:num->int64`, mk_small_numeral (-off)))
  else
  mk_comb(mk_comb(`word_add:int64->int64->int64`, base),
          mk_comb(`word:num->int64`, mk_small_numeral off));;

let K48_ADDR_SUBADD_LT = prove
 (`!(x:int64) (m:num) (n:num).
     n < m ==> word_add (word_sub x (word m)) (word n) =
       word_sub x (word(m - n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
                                     `(n:num) < m ==> m = (m - n) + n`)) THEN
  REWRITE_TAC[ARITH_RULE `((m:num) - n + n) - n = m - n`; WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

let K48_ADDR_SUBADD_EQ = prove
 (`!(x:int64) (m:num). word_add (word_sub x (word m)) (word m) = x`,
  CONV_TAC WORD_RULE);;

let K48_ADDR_SUBADD_GT = prove
 (`!(x:int64) (m:num) (n:num).
     m < n ==> word_add (word_sub x (word m)) (word n) =
       word_add x (word(n - m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
                                     `(m:num) < n ==> n = (n - m) + m`)) THEN
  REWRITE_TAC[ARITH_RULE `((n:num) - m + m) - m = n - m`; WORD_ADD] THEN
  CONV_TAC WORD_RULE);;

(* word_add (word_sub x (word m)) (word n), numerals m, n                    *)
let K48_SUBADD_CONV t =
  match t with
    Comb(Comb(Const("word_add", _),
              Comb(Comb(Const("word_sub", _), x), Comb(Const("word", _), m))),
         Comb(Const("word",_),n)) when is_numeral m && is_numeral n ->
      let a = dest_numeral m and b = dest_numeral n in
      if a =/ b then ISPECL [x; m] K48_ADDR_SUBADD_EQ
      else
        let lem = if b </ a then K48_ADDR_SUBADD_LT else K48_ADDR_SUBADD_GT in
        let th = ISPECL [x; m; n] lem in
        let th1 = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th)))) in
        CONV_RULE (RAND_CONV (RAND_CONV (RAND_CONV NUM_SUB_CONV))) th1
  | _ -> failwith "K48_SUBADD_CONV";;

(* normalize word_add (word_add b (word m)) (word n), word_add b (word 0) and*)
(* word_add (word_sub b (word m)) (word n)                                   *)
let K48_ADDR_CONV =
  TRY_CONV (REWR_CONV WORD_ADD_ASSOC_CONSTS THENC
            RAND_CONV(RAND_CONV NUM_ADD_CONV)) THENC
  TRY_CONV K48_SUBADD_CONV THENC
  TRY_CONV (REWR_CONV (WORD_RULE `word_add (z:int64) (word 0) = z`));;

(* on read (memory :> bytesNN a) s: normalize a                              *)
let K48_READ_ADDR_CONV =
  RATOR_CONV (RAND_CONV (RAND_CONV (RAND_CONV K48_ADDR_CONV)));;

let K48_MEM_ADDR_RULE = CONV_RULE (LAND_CONV K48_READ_ADDR_CONV);;

(* (size, base, offset) of a memory fact read (memory :> bytesNN a) s = v;   *)
(* a = base, base + n, base - n or (base - m) + n (the model's form of the   *)
(* second address of an ldp with a negative offset)                          *)
let k48_mem_fact th =
  match concl th with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
         Comb(Comb(Const(":>", _), Const("memory", _)),
              Comb(Const(b, _), addr))), s)), _) ->
      (match addr with
         Comb(Comb(Const("word_add", _),
                   Comb(Comb(Const("word_sub", _), x),
                        Comb(Const("word", _), m))),
              Comb(Const("word",_),n)) when is_numeral m && is_numeral n ->
           Some (b, x, dest_small_numeral n - dest_small_numeral m, s)
       | Comb(Comb(Const("word_add", _), x),
              Comb(Const("word", _), n)) when is_numeral n ->
           Some (b, x, dest_small_numeral n, s)
       | Comb(Comb(Const("word_sub", _), x),
              Comb(Const("word", _), n)) when is_numeral n ->
           Some (b, x, - (dest_small_numeral n), s)
       | _ -> Some (b, addr, 0, s))
  | _ -> None;;

let k48_find_mem asl size base off s =
  snd(find (fun (_,th) -> match k48_mem_fact th with
           Some (b, x, ofs, s') -> b = size && x = base && ofs = off && s' = s
         | None -> false) asl);;

(* before a q load: read (memory :> bytes128 (base + off)) s from the two    *)
(* bytes64 facts at base + off and base + off + 8                            *)
let K48_MERGE128_TAC base off : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let lo = k48_find_mem asl "bytes64" base off s
  and hi = k48_find_mem asl "bytes64" base (off + 8) s in
  let th0 = ISPECL [`memory:(armstate, int64->byte)component`;
                    k48_addr base off; s]
                   (el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)) in
  let th1 = CONV_RULE (RAND_CONV (LAND_CONV K48_READ_ADDR_CONV)) th0 in
  let th2 = CONV_RULE
    (RAND_CONV (BINOP_CONV (GEN_REWRITE_CONV I [lo; hi]))) th1 in
  ASSUME_TAC th2 gl;;

(* after a q store: the two bytes64 facts of the bytes128 fact at base + off *)
let K48_SPLIT128_TAC base off : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let th = k48_find_mem asl "bytes128" base off s in
  let ths = map K48_MEM_ADDR_RULE
    (CONJUNCTS(MATCH_MP K48_BYTES128_SPLIT th)) in
  MAP_EVERY ASSUME_TAC ths gl;;

(* drop the memory facts at base + off, lo <= off < hi (dead inputs)         *)
let K48_DROP_MEM_RANGE_TAC base lo hi : tactic =
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    match k48_mem_fact th with
      Some (b, x, ofs, _) -> x = base && lo <= ofs && ofs < hi
    | None -> false);;

(* drop the bytes64 / bytes128 memory facts at the given bases none of       *)
(* whose 8-byte words is live (live: per base the live word offsets, from    *)
(* the liveness tables); facts at other bases are kept                       *)
let K48_DROP_DEAD_MEM_TAC (live : (term * int list) list) : tactic = fun gl ->
  let tbl = Hashtbl.create 256 in
  do_list (fun (b, offs) ->
           do_list (fun w -> Hashtbl.replace tbl (b, w) ()) offs) live;
  let bases = map fst live in
  let dead th =
    match k48_mem_fact th with
      Some (sz, x, ofs, _) when mem x bases ->
        let nw = if sz = "bytes128" then 2 else if sz = "bytes64" then 1 else 0
          in
        nw > 0 && not
          (exists (fun k -> Hashtbl.mem tbl (x, ofs + 8 * k)) (0 -- (nw - 1)))
    | _ -> false in
  DISCARD_ASSUMPTIONS_TAC dead gl;;

(* MAYCHANGE compaction: replace the accumulated MAYCHANGE assumption by     *)
(* the goal's frame.                                                         *)
let K48_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let newg = mk_comb(mk_comb(rator(rator fr), s0), sn) in
  (SUBGOAL_THEN newg ASSUME_TAC THENL
    [MONOTONE_MAYCHANGE_TAC;
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl mth))]) gl;;

(* the compaction of the drivers: the fast one (part 4), or the one above    *)
(* if that fails                                                             *)
let K48_COMPACT_TAC : tactic = fun gl ->
  try K48_FAST_COMPACT_TAC gl with Failure _ -> K48_COMPACT_MAYCHANGE_TAC gl;;

(* a register write from the hints: abbreviate the lanes; "W" = fold word,   *)
(* promoted at once                                                          *)
let K48_WRITE_TAC (reg, lay, names, flags) : tactic = fun gl ->
  let before = !k48_order in
  let res = K48_ABBREV_REG_TAC (k48_reg reg) lay names gl in
  (if flags = "W" then
     let rec newv l = if l == before then [] else
       match l with h::t -> h :: newv t | [] -> [] in
     do_list (fun nm ->
              k48_promote (Hashtbl.find k48_defs nm).kv) (newv !k48_order));
  res;;

(* ------------------------------------------------------------------------- *)
(* R48 sums of lane lists and the fold quotient.                             *)
(* ------------------------------------------------------------------------- *)

let k48_p384_num = num_of_string
  ("394020061963944792122790401001436138050797392704654466679482934042457217" ^
   "71496870329047266088258938001861606973112319");;
let k48_p384_tm = mk_intconst k48_p384_num;;

(* ival w0 + &2 pow 48 * ival w1 + ... (the form of K48_R48_VALUE_WORDLIST)  *)
let k48_r48_sum ws =
  let ts = map (fun (k, w) ->
     let iv = k48_ival w in
     if k = 0 then iv else
     mk_binop `( * ):int->int->int`
       (mk_binop `(pow):int->num->int` `&2:int`
        (mk_small_numeral (48 * k))) iv)
     (zip (0--(length ws - 1)) ws) in
  end_itlist (mk_binop `(+):int->int->int`) ts;;

let k48_quotient p t =
  if t = `&0:int` then `&0:int` else
  let ms = striplist (dest_binop `(+):int->int->int`) t in
  let qm m =
    let c, r =
      match m with
        Comb(Comb(Const("int_mul", _), c), r) when is_intconst c ->
          dest_intconst c, Some r
      | _ when is_intconst m -> dest_intconst m, None
      | _ -> Num.num_of_int 1, Some m in
    if not (mod_num c p =/ Num.num_of_int 0) then
      failwith ("k48_quotient: coefficient not divisible: " ^ string_of_term m)
        else
    let q = mk_intconst (quo_num c p) in
    match r with None -> q | Some r -> mk_binop `( * ):int->int->int` q r in
  end_itlist (mk_binop `(+):int->int->int`) (map qm ms);;

(* ========================================================================= *)
(* Lemmas for the proofs of the programs ENTRY, TABLE5, W2END and EXIT: the  *)
(* norm's 48-bit mask, 64-byte cells as 128-bit views and as digit sums with *)
(* bounds, the congruence steps of the semantic chain from the machine       *)
(* values to the exact let-chain values.                                     *)
(* ========================================================================= *)

(* the norm's mask: the low 48 bits as an integer remainder *)
let P48_IVAL_AND48 = prove
 (`!x:int64. ival(word_and x (word 281474976710655)) = ival x rem &2 pow 48`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `48`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
      NUM_REDUCE_CONV))))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `word_and x (word 281474976710655):int64` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 48` THEN
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[VAL_IVAL; DIMINDEX_64] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(n:int) divides m ==> (x + m * b == x) (mod n)`) THEN
  REWRITE_TAC[INT_POW_ADD; ARITH_RULE `64 = 48 + 16`] THEN
  CONV_TAC INTEGER_RULE);;

(* bounds weakening *)
let R48_BOUNDED_MONO = prove
 (`!lo hi lo' hi' n. r48_bounded (lo,hi) n /\ lo' <= lo /\ hi <= hi'
                     ==> r48_bounded (lo',hi') n`,
  REWRITE_TAC[r48_bounded] THEN MESON_TAC[INT_LE_TRANS]);;

(* a 64-byte cell as four 128-bit views of its digits *)
let P48_CELL_BYTES128 = prove
 (`!a (s:armstate) n.
     read (memory :> bytes(a,8 * 8)) s = n
     ==> read (memory :> bytes128 a) s =
           word_join (word(bigdigit n 1):int64) (word(bigdigit n 0):int64) /\
         read (memory :> bytes128 (word_add a (word 16))) s =
           word_join (word(bigdigit n 3):int64) (word(bigdigit n 2):int64) /\
         read (memory :> bytes128 (word_add a (word 32))) s =
           word_join (word(bigdigit n 5):int64) (word(bigdigit n 4):int64) /\
         read (memory :> bytes128 (word_add a (word 48))) s =
           word_join (word(bigdigit n 7):int64) (word(bigdigit n 6):int64)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_VAL; WORD_ADD_0] THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV);;

(* a 64-byte cell from its four 128-bit views *)
let P48_CELL_FROM_BYTES128 = prove
 (`!a (s:armstate) l0 l1 l2 l3 l4 l5 l6 l7:int64.
     read (memory :> bytes128 a) s = word_join l1 l0 /\
     read (memory :> bytes128 (word_add a (word 16))) s = word_join l3 l2 /\
     read (memory :> bytes128 (word_add a (word 32))) s = word_join l5 l4 /\
     read (memory :> bytes128 (word_add a (word 48))) s = word_join l7 l6
     ==> read (memory :> bytes(a,8 * 8)) s =
         bignum_of_wordlist [l0; l1; l2; l3; l4; l5; l6; l7]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  FIRST_ASSUM(fun th ->
              REWRITE_TAC(map (CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV) o
       REWRITE_RULE[WORD_ADD_ASSOC_CONSTS])
     (List.concat
      (map (CONJUNCTS o MATCH_MP K48_BYTES128_SPLIT) (CONJUNCTS th))))));;

(* r48_value of a cell number as the digit sum, and the digit bounds *)
let P48_R48_VALUE_DIGITS = prove
 (`!n. r48_value n =
       ival(word(bigdigit n 0):int64) + &2 pow 48 *
         ival(word(bigdigit n 1):int64) +
       &2 pow 96 * ival(word(bigdigit n 2):int64) + &2 pow 144 *
         ival(word(bigdigit n 3):int64) +
       &2 pow 192 * ival(word(bigdigit n 4):int64) + &2 pow 240 *
         ival(word(bigdigit n 5):int64) +
       &2 pow 288 * ival(word(bigdigit n 6):int64) + &2 pow 336 *
         ival(word(bigdigit n 7):int64)`,
  GEN_TAC THEN REWRITE_TAC[r48_value] THEN
  CONV_TAC(LAND_CONV EXPAND_ISUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let P48_R48_BOUNDED_DIGITS = prove
 (`!lo hi n.
     r48_bounded (lo,hi) n <=>
     (lo <= ival(word(bigdigit n 0):int64)
      /\ ival(word(bigdigit n 0):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 1):int64)
      /\ ival(word(bigdigit n 1):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 2):int64)
      /\ ival(word(bigdigit n 2):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 3):int64)
      /\ ival(word(bigdigit n 3):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 4):int64)
      /\ ival(word(bigdigit n 4):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 5):int64)
      /\ ival(word(bigdigit n 5):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 6):int64)
      /\ ival(word(bigdigit n 6):int64) <= hi) /\
     (lo <= ival(word(bigdigit n 7):int64)
      /\ ival(word(bigdigit n 7):int64) <= hi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r48_bounded] THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[GSYM CONJ_ASSOC]);;

(* congruence steps for the semantic chain: machine value m, exact value v *)
let P48_CHAIN_MUL = prove
 (`!p m ma mb a b v:int.
     (m == ma * mb) (mod p) /\ (ma == a) (mod p) /\ (mb == b) (mod p)
       /\ v = a * b
     ==> (m == v) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let P48_CHAIN_ADD = prove
 (`!p m ma mb a b v:int.
     (m == ma + mb) (mod p) /\ (ma == a) (mod p) /\ (mb == b) (mod p)
       /\ v = a + b
     ==> (m == v) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let P48_CHAIN_SUB = prove
 (`!p m ma mb a b v:int.
     (m == ma - mb) (mod p) /\ (ma == a) (mod p) /\ (mb == b) (mod p)
       /\ v = a - b
     ==> (m == v) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let P48_CHAIN_NEG = prove
 (`!p m ma a v:int.
     (m == --ma) (mod p) /\ (ma == a) (mod p) /\ v = --a
     ==> (m == v) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let P48_CHAIN_CMUL = prove
 (`!p c m ma a v:int.
     (m == c * ma) (mod p) /\ (ma == a) (mod p) /\ v = c * a
     ==> (m == v) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let P48_CONG_REFL = prove
 (`!p x:int. (x == x) (mod p)`,
  CONV_TAC INTEGER_RULE);;

(* the final relation of a stored value: from x - y = p * q *)
let P48_CONG_OF_SUB = prove
 (`!p x y q:int. x - y = p * q ==> (x == y) (mod p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[]);;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Safety: DISCHARGE_SAFETY_PROPERTY_TAC with a tactic pre_memaccess_tac run *)
(* just before the memaccess_inbounds predicates are proved, e.g. to         *)
(* abbreviate terms that would get in the way of arithmetic (the same as     *)
(* GEN_DISCHARGE_SAFETY_PROPERTY_TAC of common/consttime.ml where that       *)
(* exists).                                                                  *)
(* ========================================================================= *)

let KP_GEN_DISCHARGE_SAFETY_PROPERTY_TAC (pre_memaccess_tac:tactic) =
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
  W (fun (asl,w) ->
    (if is_conj w then
      (CONJ_TAC THENL [ FULL_UNIFY_F_EVENTS_TAC; ALL_TAC ])
    else ALL_TAC) THEN
    pre_memaccess_tac THEN
    (* Prove memaccess_inbounds predicates *)
    DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
