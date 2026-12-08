(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_shift_spec.ml. The function copies    *)
(* the 40 bytes of the stuffer into its frame with two 128-bit and one       *)
(* 64-bit moves, calls s2n_blob_validate and s2n_stuffer_write_bytes on the  *)
(* copy and moves the copy back. The 128-bit words are stated as joins of    *)
(* 64-bit ones (and those of 32-bit ones) before the loads, and split into   *)
(* the words that the callee reads after the stores, as in                   *)
(* s2n_handshake_transcript_update_proof.ml (the helpers are copies of       *)
(* those there, with the bytes of padding as the ghosts w2 and hi). The      *)
(* paths are those of a read cursor equal to the write cursor (no bytes to   *)
(* move: s2n_stuffer_write_bytes returns at once) and the main one. The      *)
(* error report for a NULL stuffer, and the returns after failed callees,    *)
(* are not reached under the assumptions of the statement.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_shift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_SHIFT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_shift"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the injectivity of joins, the halves of 128-bit and 64-bit words  *)
(* in memory, the low byte of a word in memory, the halves of a zero word,  *)
(* the address of the copy in the frame is not NULL, and the address of the  *)
(* bytes to move is not NULL.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHF_JOIN_INJ = prove
 (`!(x:int64) (y:int64) h l.
     (word_join x y:int128) = word_join h l ==> x = h /\ y = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_128; DIMINDEX_64; ARITH] THEN
  MP_TAC(ISPEC `y:int64` VAL_BOUND) THEN MP_TAC(ISPEC `l:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\v. v MOD 18446744073709551616` th) THEN
    MP_TAC(AP_TERM `\v. v DIV 18446744073709551616` th)) THEN
  BETA_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_SHF_JOIN32_INJ = prove
 (`!(x:int32) (y:int32) h l.
     (word_join x y:int64) = word_join h l ==> x = h /\ y = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_32; ARITH] THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN MP_TAC(ISPEC `l:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\v. v MOD 4294967296` th) THEN
    MP_TAC(AP_TERM `\v. v DIV 4294967296` th)) THEN
  BETA_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_SHF_SPLIT128 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes128 a) s = word_join (h:int64) (l:int64)
     ==> read (memory :> bytes64 a) s = l /\
         read (memory :> bytes64 (word_add a (word 8))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_SHF_JOIN_INJ) THEN MESON_TAC[]);;

let S2N_SHF_SPLIT64 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes64 a) s = word_join (h:int32) (l:int32)
     ==> read (memory :> bytes32 a) s = l /\
         read (memory :> bytes32 (word_add a (word 4))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_SHF_JOIN32_INJ) THEN MESON_TAC[]);;

let S2N_SHF_LOW8_32 = prove
 (`!(a:int64) s (w:int32).
     read (memory :> bytes32 a) s = w
     ==> read (memory :> bytes8 a) s = word_subword w (0,8)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV
   [el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let S2N_SHF_LOW8_64 = prove
 (`!(a:int64) s (w:int64).
     read (memory :> bytes64 a) s = w
     ==> read (memory :> bytes8 a) s = word_subword w (0,8)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV
   [el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV
   [el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

let S2N_SHF_ZERO64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32 (word_add a (word 4))) s = word 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word 0:int64 = word_join (word 0:int32) (word 0:int32)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_SHF_SPLIT64) THEN MESON_TAC[]);;

let S2N_SHF_COPY_NZ = prove
 (`!sp:int64. aligned 16 sp
      ==> ~(word_add (word_sub sp (word 96)) (word 56) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sp = word 40:int64` SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `word_add (word_sub sp (word 96)) (word 56) = word 0:int64` THEN
    CONV_TAC WORD_RULE; ALL_TAC] THEN
  UNDISCH_TAC `aligned 16 (word 40:int64)` THEN
  REWRITE_TAC[aligned; DIVIDES_MOD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHF_NONNULL = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32).
     ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
     val rc < val bsize
     ==> ~(word_add bdata (word(val rc)) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `val(rc:int32) < 2 EXP 64 /\ val(bdata:int64) + val rc < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_stuffer_write_bytes for the write cursor 0 of the copy *)
(* and a size n (a size of 0 for the paths with nothing to move).            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHF_WB_THM =
  GENL [`stuffer:int64`; `data:int64`; `n:int32`; `bdata:int64`;
        `bsize:int32`]
   (REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; LE_0; WORD_ADD_0; WORD_VAL]
     (SPECL [`stuffer:int64`; `data:int64`; `n:int32`; `bdata:int64`;
             `bsize:int32`; `word 0:int32`]
       S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_SHF_WB0_THM =
  GENL [`stuffer:int64`; `data:int64`; `bdata:int64`; `bsize:int32`]
   (REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES; LE_0; WORD_ADD_0; WORD_VAL;
                 READ_MEMORY_BYTES_TRIVIAL]
     (SPECL [`stuffer:int64`; `data:int64`; `word 0:int32`; `bdata:int64`;
             `bsize:int32`; `word 0:int32`]
       S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* Helpers (copies of those of s2n_handshake_transcript_update_proof.ml):    *)
(* the 128-bit (k = 1) or 64-bit (k = 2) word at a at the current state as   *)
(* the join of its halves, from the facts about them, and the halves of such *)
(* a word that is known to be a join.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_shf_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let S2N_SHF_JOIN_TAC k a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = CONV_RULE s2n_shf_addr_conv
      (ISPECL [`memory:(armstate,int64->byte)component`; a; s]
              (el k (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) in
    let hi,lo = dest_binary "word_join" (rhs(concl th)) in
    let fact t = snd(find (fun (_,th) -> is_eq(concl th) &&
                                         lhand(concl th) = t) asl) in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[fact hi; fact lo])) th));;

let S2N_SHF_HALVES_TAC k a =
  W(fun (asl,w) ->
    let s = rand w in
    let pat = if k = 1 then `read (memory :> bytes128 aa) s`
              else `read (memory :> bytes64 aa) s` in
    let l = vsubst [s,`s:armstate`] (subst [a,`aa:int64`] pat) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                      asl) in
    let th2 = MATCH_MP (if k = 1 then S2N_SHF_SPLIT128 else S2N_SHF_SPLIT64)
                       th in
    STRIP_ASSUME_TAC(CONV_RULE s2n_shf_addr_conv th2));;

(* The two 32-bit halves of the 64-bit word at a that is known to be zero *)

let S2N_SHF_ZERO_SPLIT_TAC a =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(CONV_RULE s2n_shf_addr_conv (ISPECL [a; s] S2N_SHF_ZERO64)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC);;

let S2N_SHF_GHOST_TAC name tm =
  ABBREV_TAC(mk_eq(mk_var(name,type_of tm),tm));;

(* The address sp1 + k, with sp1 the stack pointer in the body of the        *)
(* function (stackpointer - 96)                                              *)

let s2n_shf_sp1 k =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,
                  `word_sub stackpointer (word 96):int64`),
          mk_comb(`word:num->int64`,mk_small_numeral k));;

(* ------------------------------------------------------------------------- *)
(* The proof. The frame of the function is from sp1 = stackpointer - 96, the *)
(* copy of the stuffer at sp1 + 56 (its blob at sp1 + 56, the cursors at     *)
(* sp1 + 80 and sp1 + 84, the high water mark and the flags at sp1 + 88 and  *)
(* sp1 + 92).                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_SHIFT_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let sp1 = s2n_shf_sp1 in
  (* From the entry to the call of s2n_stuffer_write_bytes *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_SHF_GHOST_TAC "w2"
      `read (memory :> bytes64(word_add stuffer (word 16))) s0` THEN
    S2N_SHF_GHOST_TAC "hi"
      `read (memory :> bytes32(word_add stuffer (word 36))) s0` THEN
    S2N_SHF_JOIN_TAC 2 `word_add stuffer (word 8):int64` THEN
    S2N_SHF_JOIN_TAC 1 `stuffer:int64` THEN
    S2N_SHF_JOIN_TAC 2 `word_add stuffer (word 24):int64` THEN
    S2N_SHF_JOIN_TAC 1 `word_add stuffer (word 16):int64` THEN
    S2N_SHF_JOIN_TAC 2 `word_add stuffer (word 32):int64` THEN
    SUBGOAL_THEN `word_subword (w2:int64) (0,8) = (g:byte)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`word_add stuffer (word 16):int64`; `s0:armstate`;
                     `w2:int64`] S2N_SHF_LOW8_64) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `word_subword (hi:int32) (0,8) = (fl:byte)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`word_add stuffer (word 36):int64`; `s0:armstate`;
                     `hi:int32`] S2N_SHF_LOW8_32) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    (* The copy of the stuffer, and the halves of the words of the copy *)
    ARM_STEPS_TAC ex (1--12) THEN
    S2N_SHF_HALVES_TAC 1 (sp1 56) THEN S2N_SHF_HALVES_TAC 1 (sp1 72) THEN
    S2N_SHF_HALVES_TAC 2 (sp1 64) THEN S2N_SHF_HALVES_TAC 2 (sp1 88) THEN
    MP_TAC(ISPECL [sp1 92; `s12:armstate`; `hi:int32`] S2N_SHF_LOW8_32) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    (* s2n_blob_validate of the copy *)
    ASSUME_TAC(MATCH_MP S2N_SHF_COPY_NZ
                (ASSUME `aligned 16 (stackpointer:int64)`)) THEN
    ARM_STEPS_TAC ex [13] THEN
    S2N_SUBROUTINE_SIM_TAC (lth, ex,
      S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 14 THEN
    (* The cursors of the copy are cleared, and the arguments of the call *)
    ARM_STEPS_TAC ex (15--22) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    S2N_SHF_ZERO_SPLIT_TAC (sp1 80) THEN
    RULE_ASSUM_TAC(fun th ->
      if (try lhand(concl th) = `read X1 s22` with Failure _ -> false)
      then REWRITE_RULE[word_zx] th else th) in
  (* The 32-bit argument of s2n_stuffer_write_bytes in W2 *)
  let w2fact tm =
    SUBGOAL_THEN (mk_eq(`read W2 s22`,tm)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]; ALL_TAC] in
  (* From the return of s2n_stuffer_write_bytes: the copy is moved back *)
  let suffix joins =
    ARM_STEPS_TAC ex (25--25) THEN joins THEN ARM_STEPS_TAC ex (26--34) THEN
    S2N_SHF_HALVES_TAC 1 `stuffer:int64` THEN
    S2N_SHF_HALVES_TAC 2 `word_add stuffer (word 8):int64` THEN
    S2N_SHF_HALVES_TAC 1 `word_add stuffer (word 16):int64` in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `x:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  prefix THEN
  ASM_CASES_TAC `wc:int32 = rc` THENL
   [(* Nothing to move: the write cursor equals the read cursor *)
    SUBGOAL_THEN `val(wc:int32) - val(rc:int32) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUB_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `word_sub wc rc:int32 = word 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB_REFL]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `wc:int32 = rc`)) THEN
    w2fact `word 0:int32` THEN
    SUBGOAL_THEN `x = 0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `x:num` &&
        (try fst(dest_const(rator(rator(lhand(concl th))))) = "read"
         with Failure _ -> false))) THEN
      ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN MESON_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex [23] THEN
    S2N_SUBROUTINE_SIM_TAC (lth, ex, S2N_SHF_WB0_THM)
     [`read X0 s`; `word_add data (word(val(rc:int32))):int64`;
      `data:int64`; `size:int32`;
      `hwm:int32`; `fl:byte`; `x:num`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 24 THEN
    suffix (S2N_SHF_JOIN_TAC 1 (sp1 72)) THEN
    S2N_SHF_ZERO_SPLIT_TAC `word_add stuffer (word 24):int64` THEN
    S2N_SHF_HALVES_TAC 2 `word_add stuffer (word 32):int64` THEN
    MP_TAC(ISPECL [`word_add stuffer (word 16):int64`; `s34:armstate`;
                   `w2:int64`] S2N_SHF_LOW8_64) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`word_add stuffer (word 36):int64`; `s34:armstate`;
                   `hi:int32`] S2N_SHF_LOW8_32) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
    (* Bytes to move *)
    SUBGOAL_THEN `val(rc:int32) < val(wc:int32)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(wc:int32 = rc)` THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    w2fact `word_sub wc rc:int32` THEN
    SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32))` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(size:int32) < val(wc:int32) - val(rc:int32))`
    ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(data:int64) + val(size:int32) <= 2 EXP 64`
    ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(word_sub wc rc:int32 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(word_add data (word(val(rc:int32))):int64 = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SHF_NONNULL THEN EXISTS_TAC `size:int32` THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `MAX (val(hwm:int32)) (val(wc:int32) - val(rc:int32)) =
                  val hwm` ASSUME_TAC THENL
     [REWRITE_TAC[MAX] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    (* s2n_stuffer_write_bytes moves the bytes *)
    ARM_STEPS_TAC ex [23] THEN
    S2N_SUBROUTINE_SIM_TAC (lth, ex, S2N_SHF_WB_THM)
     [`read X0 s`; `word_add data (word(val(rc:int32))):int64`;
      `word_sub wc rc:int32`; `data:int64`; `size:int32`;
      `hwm:int32`; `fl:byte`; `x:num`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 24 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_VAL]) THEN
    suffix (S2N_SHF_JOIN_TAC 2 (sp1 80) THEN S2N_SHF_JOIN_TAC 1 (sp1 72) THEN
            S2N_SHF_JOIN_TAC 2 (sp1 88)) THEN
    SUBGOAL_THEN `word_sub wc rc:int32 = word(val wc - val rc)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
      S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_SHF_HALVES_TAC 2 `word_add stuffer (word 24):int64` THEN
    S2N_SHF_HALVES_TAC 2 `word_add stuffer (word 32):int64` THEN
    MP_TAC(ISPECL [`word_add stuffer (word 16):int64`; `s34:armstate`;
                   `w2:int64`] S2N_SHF_LOW8_64) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`word_add stuffer (word 36):int64`; `s34:armstate`;
                   `hi:int32`] S2N_SHF_LOW8_32) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE]);;
