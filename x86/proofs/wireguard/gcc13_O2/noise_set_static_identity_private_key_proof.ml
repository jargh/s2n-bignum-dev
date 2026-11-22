(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_set_static_identity_private_key_spec.ml, as *)
(* for AArch64, with the bytes of the key named b0, rmid (30 bytes) and b31  *)
(* (from the key at pk). On x86-64 the code copies the key in 64-bit words   *)
(* and clamps its first byte before it copies the last word, so the facts    *)
(* for the copies of the first and last words are split into bytes (as the  *)
(* simulation drops a fact for 8 bytes when one of them is written).        *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_set_static_identity_private_key_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_set_static_identity_private_key"];;

let SI_EXEC = WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_EXEC;;

let SI_GENPUB_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,SI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CURVE25519_GENERATE_PUBLIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a 64-bit word in memory as its first byte and the 7 after, or the *)
(* 7 bytes and the last; and the 30 bytes after the first of 32 from their   *)
(* parts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let SI_SPLIT_LOW = prove
 (`!a:int64 w s:x86state.
     read (memory :> bytes64 a) s = w
     ==> read (memory :> bytes8 a) s = word_zx w /\
         read (memory :> bytes(word_add a (word 1),7)) s = val w DIV 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WG_READ_WORDS_BYTES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `8 = 1 + 7`) THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory s`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add a (word 1):int64`; `7`; `read memory s`]
    READ_BYTES_BOUND) THEN
  SPEC_TAC(`read (bytes(word_add a (word 1),7)) (read memory s)`,`y:num`) THEN
  SPEC_TAC(`read (bytes(a,1)) (read memory s)`,`x:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `x + 256 * y < 18446744073709551616` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ONCE_REWRITE_TAC[ARITH_RULE `x + 256 * y = y * 256 + x`] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x:num` THEN
    ASM_ARITH_TAC]);;

let SI_SPLIT_HIGH = prove
 (`!a:int64 w s:x86state.
     read (memory :> bytes64 a) s = w
     ==> read (memory :> bytes(a,7)) s = val w MOD 2 EXP 56 /\
         read (memory :> bytes8 (word_add a (word 7))) s =
         word_zx(word_ushr w 56)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WG_READ_WORDS_BYTES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBST1_TAC(ARITH_RULE `8 = 7 + 1`) THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  MP_TAC(ISPECL [`a:int64`; `7`; `read memory s`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add a (word 7):int64`; `1`; `read memory s`]
    READ_BYTES_BOUND) THEN
  SPEC_TAC(`read (bytes(word_add a (word 7),1)) (read memory s)`,`y:num`) THEN
  SPEC_TAC(`read (bytes(a,7)) (read memory s)`,`x:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[word_zx; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `x + 72057594037927936 * y < 18446744073709551616`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `x + 72057594037927936 * y =
                                 y * 72057594037927936 + x`] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `(x + 72057594037927936 * y) DIV 72057594037927936 = y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x:num` THEN ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]]);;

let SI_COMBINE30 = prove
 (`!a:int64 s:x86state.
     read (memory :> bytes(word_add a (word 1),30)) s =
     read (memory :> bytes(word_add a (word 1),7)) s +
     2 EXP 56 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
     2 EXP 120 * val(read (memory :> bytes64 (word_add a (word 16))) s) +
     2 EXP 184 * read (memory :> bytes(word_add a (word 24),7)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WG_READ_WORDS_BYTES; READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word_add a (word 8):int64`; `8`; `read memory s`]
    READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add a (word 16):int64`; `8`; `read memory s`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN REPEAT DISCH_TAC THEN
  SUBST1_TAC(ARITH_RULE `30 = 7 + 8 + 8 + 7`) THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

(* The clamped last byte, as the code computes it from the last word.        *)

let SI_CLAMP_LAST = prove
 (`!w:int64.
     word(val(word_zx(word_or (word_and
       (word_subword (word_ushr w 56) (0,32):int32) (word 63)) (word 64))
       :int64) MOD 256):byte =
     word_or (word_and (word_zx(word_ushr w 56):byte) (word 127)) (word 64)`,
  GEN_TAC THEN REWRITE_TAC[WG_BYTE_OF_REG] THEN BITBLAST_TAC);;

(* The key as its named bytes.                                               *)

let si_r = `CONS (b0:byte) (APPEND (bytelist_of_num 30 rmid) [b31])`;;

(* The facts of lemma for the fact with the left side l (addresses in the    *)
(* form of the simulation); a rewrite of the whole goal would change it.     *)

let SI_LEMMA_TAC lemma l =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = l
    then STRIP_ASSUME_TAC
          (CONV_RULE(ONCE_DEPTH_CONV WG_ADDR_CONV) (MATCH_MP lemma th))
    else failwith "SI_LEMMA_TAC");;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_SET_STATIC_IDENTITY_PRIVATE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let w j = mk_comb(`word:num->int64`,
              mk_comb(`num_of_bytelist`,
                mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
                                mk_pair(mk_small_numeral(8 * j),`8`)),
                        `sk:byte list`))) in
  MAP_EVERY X_GEN_TAC
   [`sid:int64`; `pk:int64`; `sk:byte list`; `cfn:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 1672 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The key as its 64-bit words and as its named bytes (with the       ***)
  (*** equations for the names oriented so as not to expand them, which    ***)
  (*** would loop through the words of sk)                                  ***)

  WG_BYTES32_WORDS_TAC `pk:int64` `s0:x86state` THEN
  SI_LEMMA_TAC SI_SPLIT_LOW `read (memory :> bytes64 pk) s0` THEN
  SI_LEMMA_TAC SI_SPLIT_HIGH
    `read (memory :> bytes64 (word_add pk (word 24))) s0` THEN
  W(fun (asl,w) -> ASSUME_TAC(REWRITE_RULE (map snd asl)
    (CONV_RULE(ONCE_DEPTH_CONV WG_ADDR_CONV)
      (SPECL [`pk:int64`; `s0:x86state`] SI_COMBINE30)))) THEN
  ABBREV_TAC (mk_eq(`b0:byte`,
    mk_comb(`word_zx:int64->byte`,w 0))) THEN
  ABBREV_TAC (mk_eq(`b31:byte`,
    mk_comb(`word_zx:int64->byte`,
      mk_comb(mk_comb(`word_ushr:int64->num->int64`,w 3),`56`)))) THEN
  ABBREV_TAC `rmid = read (memory :> bytes (word_add pk (word 1),30)) s0` THEN
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `rmid:num` with Failure _ -> false)
    then ASSUME_TAC(SYM th) else failwith "") THEN
  SUBGOAL_THEN (mk_eq(si_r,`sk:byte list`)) ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`sk:byte list`; si_r] WG_NUM_OF_BYTELIST_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(SPECL [`pk:int64`; `b0:byte`; `rmid:num`;
                  `b31:byte`; `s0:x86state`] WG_BYTES32_CONS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN

  (*** The copy, with the first word split into bytes before the clamping ***)
  (*** of its first byte, and the last word before that of its last byte  ***)

  WG_STEPS_TAC SI_EXEC (1--9) THEN
  SI_LEMMA_TAC SI_SPLIT_LOW
    `read (memory :> bytes64 (word_add sid (word 32))) s9` THEN
  WG_STEPS_TAC SI_EXEC (10--12) THEN
  SI_LEMMA_TAC SI_SPLIT_HIGH
    `read (memory :> bytes64 (word_add sid (word 56))) s12` THEN
  WG_STEPS_TAC SI_EXEC (13--16) THEN

  (*** The clamped key at sid + 32 ***)

  SUBGOAL_THEN
   `read (memory :> bytes(word_add sid (word 33),30)) s16 = rmid`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add sid (word 32):int64`; `s16:x86state`]
      SI_COMBINE30) THEN
    CONV_TAC(ONCE_DEPTH_CONV WG_ADDR_CONV) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add sid (word 32),32)) s16 =
    num_of_bytelist(wg_clamp sk)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add sid (word 32):int64`; `b0:byte`; `rmid:num`;
                  `b31:byte`; `s16:x86state`] WG_CLAMP_BYTES) THEN
    CONV_TAC(ONCE_DEPTH_CONV WG_ADDR_CONV) THEN
    ASM_REWRITE_TAC[SI_CLAMP_LAST];
    ALL_TAC] THEN

  (*** The public key and has_identity ***)

  WG_STEPS_TAC SI_EXEC [17] THEN
  SI_GENPUB_TAC
   [`read RDI s`; `read RSI s`; `sk:byte list`; `cfn:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 18 THEN
  ABBREV_TAC `r = read RAX s18` THEN
  WG_STEPS_TAC SI_EXEC (19--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WG_BYTE_OF_REG]);;
