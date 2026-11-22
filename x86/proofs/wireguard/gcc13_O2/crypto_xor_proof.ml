(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of crypto_xor_spec.ml, as for AArch64: the loop over *)
(* the n DIV 8 64-bit words (for n >= 8) to join1, then the remaining n MOD  *)
(* 8 bytes as chunks of 4, 2 and 1 bytes, for each value of n MOD 8, with    *)
(* the arrays as functions (wg_bytes). On x86-64 the loop indexes the bytes  *)
(* (8 per word) and the chunks of 2 and 1 bytes are xored in the low parts   *)
(* of a 64-bit register (XOR_PARTIAL).                                       *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/crypto_xor_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha_common.ml";;

let WIREGUARD_CRYPTO_XOR_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "__crypto_xor"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the number of bytes of the words and of the remaining bytes as    *)
(* the code computes them from the 32-bit size, and the values of the chunks *)
(* of 2 and 1 bytes as the simulation gives them.                            *)
(* ------------------------------------------------------------------------- *)

let XOR_WORDS_BOUND = prove
 (`!len:int64. 8 <= val len /\ val len < 2 EXP 32
     ==> word_shl (word_zx (word_add (word_ushr (word_add
            (word_subword len (0,32):int32) (word 4294967288)) 3) (word 1))
            :int64) 3 =
         word(8 * (val len DIV 8))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_USHR;
              VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  ABBREV_TAC `m = val(len:int64)` THEN
  SUBGOAL_THEN `m MOD 4294967296 = m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `m < 2 EXP 32` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m + 4294967288) MOD 4294967296 = m - 8` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`8 <= m`; `m < 2 EXP 32`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(m - 8) DIV 8 + 1 = m DIV 8` SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x = y + 1 ==> y + 1 = x`) THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `(m - 8) MOD 8` THEN
    MP_TAC(SPECL [`m - 8`; `8`] DIVISION) THEN UNDISCH_TAC `8 <= m` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m DIV 8 < 4294967296 /\ 8 * m DIV 8 < 18446744073709551616`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `m < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
    `m DIV 8 < 4294967296 ==> m DIV 8 < 18446744073709551616`] THEN
  REWRITE_TAC[MULT_SYM]);;

let XOR_TAIL_LENGTH = prove
 (`!len:int64. val len < 2 EXP 32
     ==> word_zx (word_and (word_subword len (0,32):int32) (word 7)):int64 =
         word(val len MOD 8)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(ISPECL [`word_subword (len:int64) (0,32):int32`; `3`]
    (CONJUNCT1 WORD_AND_MASK_WORD)) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; VAL_WORD_SUBWORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  UNDISCH_TAC `val(len:int64) < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `val(len:int64) MOD 8 < 4294967296` ASSUME_TAC THENL
   [ARITH_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
  SUBGOAL_THEN `val(len:int64) MOD 8 < 18446744073709551616` ASSUME_TAC THENL
   [ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

let XOR_WORD_VAL_MOD = prove
 (`(!z:int64. word(val z MOD 65536):int16 = word_zx z) /\
   (!z:int64. word(val z MOD 256):byte = word_zx z)`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let XOR_PARTIAL = prove
 (`(!x y:int16.
     word_zx (word_join
       (word_subword (word_zx (word_zx x:int32):int64) (16,48):48 word)
       (word_xor (word_zx (word_zx (word_zx x:int32):int64):int16) y)
       :int64):int16 =
     word_xor x y) /\
   (!x y:byte.
     word_zx (word_join
       (word_subword (word_zx (word_zx x:int32):int64) (8,56):56 word)
       (word_xor (word_zx (word_zx (word_zx x:int32):int64):byte) y)
       :int64):byte =
     word_xor x y)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The setup: the arrays as functions, n the size.                           *)
(* ------------------------------------------------------------------------- *)

let XOR_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`dst:int64`; `a:int64`; `b:int64`; `len:int64`;
     `la:byte list`; `lb:byte list`; `pc:num`; `stackpointer:int64`;
     `returnaddress:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[WG_NUM_OF_BYTELIST_SEQ] THEN
  ASM_SIMP_TAC[WG_BYTES_OF_LIST] THEN
  ABBREV_TAC
   `xf = \i. word_xor (EL i (la:byte list)) (EL i (lb:byte list))` THEN
  ABBREV_TAC `fa = \i. EL i (la:byte list)` THEN
  ABBREV_TAC `fb = \i. EL i (lb:byte list)` THEN
  SUBGOAL_THEN `!i. (xf:num->byte) i = word_xor (fa i) (fb i)` ASSUME_TAC
  THENL [MAP_EVERY EXPAND_TAC ["xf"; "fa"; "fb"] THEN REWRITE_TAC[];
         ALL_TAC] THEN
  ABBREV_TAC `n = val(len:int64)`;;

let XOR_ZX_TAC =
  SUBGOAL_THEN `val(word_zx (len:int64):int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC];;

let XOR_BE7 = MP (SPECL [`word_zx (len:int64):int32`; `7`] WG_VAL_BE_COND32)
                 (ARITH_RULE `7 < 2 EXP 32`);;

(* ------------------------------------------------------------------------- *)
(* The state at join1 (after the words), the invariant of the loop over the  *)
(* words after i of them, and the loop from the entry to join1.              *)
(* ------------------------------------------------------------------------- *)

let xor_join_tm aa =
  subst [aa,`aa:int64`]
  `\s. read RSP s = stackpointer /\
       read (memory :> bytes64 stackpointer) s = returnaddress /\
       read RDI s = word_add (dst:int64) (word(8 * (n DIV 8))) /\
       read R8 s = word_add aa (word(8 * (n DIV 8))) /\
       read RSI s = word_add (b:int64) (word(8 * (n DIV 8))) /\
       read R9 s = word(n MOD 8) /\
       read (memory :> bytes(dst,8 * (n DIV 8))) s =
         wg_bytes (xf:num->byte) (8 * (n DIV 8)) /\
       read (memory :> bytes(word_add aa (word(8 * (n DIV 8))),n MOD 8)) s =
         wg_bytes (\i. (fa:num->byte)(8 * (n DIV 8) + i)) (n MOD 8) /\
       read (memory :> bytes(word_add b (word(8 * (n DIV 8))),n MOD 8)) s =
         wg_bytes (\i. (fb:num->byte)(8 * (n DIV 8) + i)) (n MOD 8)`;;

let xor_loop_tm aa =
  subst [aa,`aa:int64`]
  `\i s. (read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = dst /\ read R8 s = aa /\ read RSI s = b /\
          read R9 s = word_zx(word_subword (len:int64) (0,32):int32) /\
          read RAX s = word(8 * i) /\ read RCX s = word(8 * (n DIV 8)) /\
          read (memory :> bytes(dst,8 * i)) s =
            wg_bytes (xf:num->byte) (8 * i) /\
          read (memory :> bytes(word_add aa (word(8 * i)),n - 8 * i)) s =
            wg_bytes (\j. (fa:num->byte)(8 * i + j)) (n - 8 * i) /\
          read (memory :> bytes(word_add b (word(8 * i)),n - 8 * i)) s =
            wg_bytes (\j. (fb:num->byte)(8 * i + j)) (n - 8 * i)) /\
         (read ZF s <=> i = n DIV 8)`;;

(* Fewer than 8 bytes: straight to join1.                                    *)

let XOR_SHORT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC WIREGUARD_CRYPTO_XOR_GCC13_O2_EXEC (1--5) THEN XOR_ZX_TAC THEN
  WG_RIP_REWRITE_CLEAN_TAC[XOR_BE7; ASSUME `val(word_zx (len:int64):int32) = n`;
                           ASSUME `n <= 7`] THEN
  SUBGOAL_THEN `n DIV 8 = 0 /\ n MOD 8 = n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_LT; MOD_LT; ARITH_RULE `n <= 7 ==> n < 8`]; ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word_subword (len:int64) (0,32):int32):int64 = len`
  ASSUME_TAC THENL [MATCH_MP_TAC WG_LEN_ZX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word n:int64 = len` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME `val(len:int64) = n`); WORD_VAL]; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES; ETA_AX; wg_bytes;
                  READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];;

(* After the body: the stored word as the next 8 bytes of the output.        *)

let XOR_BODY_POST_TAC s =
  SUBGOAL_THEN
   (vsubst [s,`s:x86state`]
     `read (memory :> bytes(word_add (dst:int64) (word(8 * i)),8)) s =
      wg_bytes (\j. (xf:num->byte)(8 * i + j)) 8`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 WG_READ_BYTES_OF_WORDS) THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
        vsubst [s,`s:x86state`]
          `read (memory :> bytes64 (word_add (dst:int64) (word(8 * i)))) s`
        then REWRITE_TAC[th] else failwith "XOR_BODY_POST_TAC") THEN
      REWRITE_TAC[CONJUNCT1 WG_XOR_BYTES_FUN] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `xf:num->byte`)) (concl th)
         then REWRITE_TAC[th] else failwith "XOR_BODY_POST_TAC");
      REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; WG_BYTES_BOUND]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`dst:int64`; `xf:num->byte`; `8 * i`; `8`; s]
               WG_READ_BYTES_FUN_COMBINE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* The loop. The final states are checked conjunct by conjunct from the      *)
(* assumptions, which here is much faster than rewriting with them.          *)

let XOR_LOOP_TAC aa =
  let EXEC = WIREGUARD_CRYPTO_XOR_GCC13_O2_EXEC in
  ENSURES_WHILE_PUP_TAC `n DIV 8` `pc + __crypto_xor_loop1`
    `pc + __crypto_xor_loop1_back` (xor_loop_tm aa) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[DIV_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN WG_STEPS_TAC EXEC (1--5) THEN XOR_ZX_TAC THEN
    WG_RIP_REWRITE_CLEAN_TAC[XOR_BE7;
      ASSUME `val(word_zx (len:int64):int32) = n`; ASSUME `~(n <= 7)`] THEN
    WG_STEPS_TAC EXEC (6--10) THEN
    SUBGOAL_THEN `8 <= val(len:int64) /\ val len < 2 EXP 32` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN
      UNDISCH_TAC `~(n <= 7)` THEN UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `8 <= val(len:int64) /\ val len < 2 EXP 32` then
        RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[ASSUME `val(len:int64) = n`]
          (MP (SPEC `len:int64` XOR_WORDS_BOUND) th)])
      else failwith "") THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[MULT_CLAUSES; SUB_0; ADD_CLAUSES; WORD_ADD_0; ETA_AX] THEN
    REWRITE_TAC[wg_bytes; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `8 * i + 8 <= n` ASSUME_TAC THENL
     [UNDISCH_TAC `i < n DIV 8` THEN ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY (fun (a,f) ->
      let a8 = mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                       `word(8 * i):int64`) in
      let g = mk_abs(`j:num`,mk_comb(f,`8 * i + j`)) in
      WG_BYTES_FUN_SUB_TAC a8 g `n - 8 * i` `s0:x86state` `0` `8` THEN
      WG_BYTES_FUN_SUB_TAC a8 g `n - 8 * i` `s0:x86state` `8`
                           `n - (8 * i + 8)` THEN
      WG_WORD_FACT_AT_TAC a8 `s0:x86state` 8)
     [aa,`fa:num->byte`; `b:int64`,`fb:num->byte`] THEN
    WG_STEPS_TAC EXEC (1--5) THEN
    XOR_BODY_POST_TAC `s5:x86state` THEN
    RULE_ASSUM_TAC(fun th ->
      if (try lhand(concl th) = `read RAX s5` ||
              lhand(concl th) = `read ZF s5` with Failure _ -> false)
      then REWRITE_RULE[GSYM WORD_ADD] th else th) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * (i + 1) = 8 * i + 8`; GSYM ADD_ASSOC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th ->
      if (try lhand(concl th) = `read ZF s5` with Failure _ -> false)
      then REWRITE_TAC[th] else failwith "") THEN
    W(MP_TAC o PART_MATCH (lhand o rand) WG_VAL_WORD_SUB_EQ_0 o
      lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `i < n DIV 8` THEN UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    WG_X86_STEPS_TAC EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC);

    ENSURES_INIT_TAC "s0" THEN WG_STEPS_TAC EXEC (1--5) THEN
    SUBGOAL_THEN `val(len:int64) < 2 EXP 32` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th ->
      if (try lhand(concl th) = `read R9 s5` with Failure _ -> false)
      then REWRITE_RULE[ASSUME `val(len:int64) = n`]
            (REWRITE_RULE[MP (SPEC `len:int64` XOR_TAIL_LENGTH)
                             (ASSUME `val(len:int64) < 2 EXP 32`)] th)
      else REWRITE_RULE[ARITH_RULE `n - 8 * n DIV 8 = n MOD 8`] th) THEN
    ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC)];;

(* ------------------------------------------------------------------------- *)
(* From join1: the r = n MOD 8 remaining bytes, as chunks (offset, size) of  *)
(* 4, 2 and 1 bytes, the number of steps, and the tactic for each r.         *)
(* ------------------------------------------------------------------------- *)

let xor_chunks r =
  let c4 = if r >= 4 then [0,4] else [] in
  let r1 = if r >= 4 then r - 4 else r in
  let o2 = if r >= 4 then 4 else 0 in
  let c2 = if r1 >= 2 then [o2,2] else [] in
  let r2 = if r1 >= 2 then r1 - 2 else r1 in
  let o1 = o2 + (if r1 >= 2 then 2 else 0) in
  let c1 = if r2 = 1 then [o1,1] else [] in
  c4 @ c2 @ c1;;

let xor_tail_steps r =
  let r1 = if r >= 4 then r - 4 else r in
  let r2 = if r1 >= 2 then r1 - 2 else r1 in
  2 + (if r >= 4 then 7 else 0) + 2 + (if r1 >= 2 then 7 else 0) + 2 +
  (if r2 = 1 then 3 else 0) + 1;;

let xor_base aa =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,aa),
          `word(8 * n DIV 8):int64`);;

let xor_fun f = mk_abs(`i:num`,mk_comb(f,`8 * n DIV 8 + i`));;

let xor_koff off =
  if off = 0 then `8 * n DIV 8` else
  mk_binop `(+):num->num->num` `8 * n DIV 8` (mk_small_numeral off);;

let xor_addr aa off =
  if off = 0 then xor_base aa else
  mk_comb(mk_comb(`word_add:int64->int64->int64`,aa),
          mk_comb(`word:num->int64`,xor_koff off));;

let xor_xf_fun off =
  mk_abs(`i:num`,mk_comb(`xf:num->byte`,
    if off = 0 then `8 * n DIV 8 + i` else
    mk_binop `(+):num->num->num` `8 * n DIV 8`
      (mk_binop `(+):num->num->num` (mk_small_numeral off) `i:num`)));;

let xor_width_th c =
  match c with
    8 -> CONJUNCT1 WG_READ_BYTES_OF_WORDS
  | 4 -> CONJUNCT1(CONJUNCT2 WG_READ_BYTES_OF_WORDS)
  | 2 -> CONJUNCT1(CONJUNCT2(CONJUNCT2 WG_READ_BYTES_OF_WORDS))
  | _ -> CONJUNCT2(CONJUNCT2(CONJUNCT2 WG_READ_BYTES_OF_WORDS));;

let xor_comp c =
  match c with
    4 -> "bytes32" | 2 -> "bytes16" | _ -> "bytes8";;

(* A stored chunk as bytes of the output, and its combination with the       *)
(* output so far.                                                            *)

let XOR_CHUNK_BYTES_TAC s (off,c) =
  let x = xor_addr `dst:int64` off in
  let tm = vsubst [x,`x:int64`; mk_small_numeral c,`c:num`;
                   s,`s:x86state`; xor_xf_fun off,`g:num->byte`]
             `read (memory :> bytes(x,c)) s = wg_bytes g c` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MATCH_MP_TAC(xor_width_th c) THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
         (match lhand(concl th) with
            Comb(Comb(Const("read",_),
                      Comb(Comb(Const(":>",_),Const("memory",_)),
                           Comb(Const(k,_),a))),s') ->
              s' = s && a = x && k = xor_comp c
          | _ -> false)
        then REWRITE_TAC[th] else failwith "XOR_CHUNK_BYTES_TAC") THEN
      REWRITE_TAC[XOR_WORD_VAL_MOD] THEN REWRITE_TAC[XOR_PARTIAL] THEN
      REWRITE_TAC[WG_XOR_BYTES_FUN] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `xf:num->byte`)) (concl th)
         then REWRITE_TAC[th] else failwith "XOR_CHUNK_BYTES_TAC") THEN
      REWRITE_TAC[ADD_ASSOC];
      REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4) /\
                              2 EXP 16 = 2 EXP (8 * 2) /\
                              2 EXP 8 = 2 EXP (8 * 1) /\
                              2 EXP 64 = 2 EXP (8 * 8)`;
                  WG_BYTES_BOUND]];
    ALL_TAC];;

let XOR_COMBINE_TAC s (off,c) =
  MP_TAC(SPECL [`dst:int64`; `xf:num->byte`; xor_koff off; mk_small_numeral c;
                s] WG_READ_BYTES_FUN_COMBINE) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

let XOR_TAIL_TAC aa r =
  let cs = xor_chunks r and ns = xor_tail_steps r in
  let sN = mk_var("s"^string_of_int ns,`:x86state`) in
  let rn = mk_small_numeral r in
  REWRITE_TAC[ASSUME (mk_eq(`n MOD 8`,rn))] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (a,f) -> MAP_EVERY (fun (off,c) ->
     WG_BYTES_FUN_SUB_TAC (xor_base a) (xor_fun f) rn `s0:x86state`
                 (mk_small_numeral off) (mk_small_numeral c) THEN
     WG_WORD_FACT_AT_TAC (xor_addr a off) `s0:x86state` c) cs)
   [aa,`fa:num->byte`; `b:int64`,`fb:num->byte`] THEN
  WG_STEPS_TAC WIREGUARD_CRYPTO_XOR_GCC13_O2_EXEC (1--ns) THEN
  MAP_EVERY (XOR_CHUNK_BYTES_TAC sN) cs THEN
  MAP_EVERY (XOR_COMBINE_TAC sN) cs THEN
  ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN
   (mk_eq(`n:num`,if r = 0 then `8 * n DIV 8`
                  else mk_binop `(+):num->num->num` `8 * n DIV 8` rn))
   (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [MP_TAC(SPECL [`n:num`; `8`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    UNDISCH_TAC (mk_eq(`n MOD 8`,rn)) THEN ARITH_TAC;
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let XOR_MAIN_TAC aa =
  ENSURES_SEQUENCE_TAC `pc + __crypto_xor_join1` (xor_join_tm aa) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `n <= 7` THENL [XOR_SHORT_TAC; XOR_LOOP_TAC aa];
    MP_TAC(ARITH_RULE `n MOD 8 = 0 \/ n MOD 8 = 1 \/ n MOD 8 = 2 \/
                       n MOD 8 = 3 \/ n MOD 8 = 4 \/ n MOD 8 = 5 \/
                       n MOD 8 = 6 \/ n MOD 8 = 7`) THEN
    STRIP_TAC THENL (map (XOR_TAIL_TAC aa) (0--7))];;

let WIREGUARD_CRYPTO_XOR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_CRYPTO_XOR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  XOR_SETUP_TAC THEN ASM_CASES_TAC `dst:int64 = a` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                  check (fun th -> concl th = `dst:int64 = a`)) THEN
    XOR_MAIN_TAC `dst:int64`;
    UNDISCH_TAC
     `dst:int64 = a \/
      nonoverlapping_modulo (2 EXP 64) (val dst,n) (val(a:int64),n)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    XOR_MAIN_TAC `a:int64`]);;
