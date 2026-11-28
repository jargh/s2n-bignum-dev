(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_should_flush_spec.ml: the paths for the flag  *)
(* multirecord_send clear and for no data left, then the call of             *)
(* s2n_record_max_write_payload_size (its errors, or the payload pl in the   *)
(* frame), the smaller m of pl and the data left (the CSEL of a signed       *)
(* comparison), the call of s2n_record_max_write_size for m, and the         *)
(* comparison of m + e with the space of the output stuffer and the test of  *)
(* its data pointer, all split before the simulation.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_should_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SHOULD_FLUSH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_should_flush"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions; the condition GT of a 64-bit CMP; the buffers in *)
(* the frame are not NULL; the bounds of e and of the payload.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SF_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SF_ZX_CONV =
  DEPTH_CONV WORD_RED_CONV THENC
  SIMP_CONV[S2N_SF_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_SF_ZX = prove
 (`(!x:int16. val(word_zx x:int32) = val x) /\
   (!x:int16. val(word_zx x:int64) = val x) /\
   (!x:int32. val(word_zx x:int64) = val x) /\
   (!x:int32. bit 14 (word_zx(word_zx x:int64):int32) <=> bit 14 x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  TRY(MATCH_MP_TAC VAL_WORD_ZX THEN
      REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC) THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64]);;

let S2N_SF_GT = prove
 (`!m n:int64.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int64`; `n:int64`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int64` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int64` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int64` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int64)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int64)`,`x:int`) THEN SPEC_TAC(`ival(n:int64)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_SF_LE = prove
 (`!m n:int64.
     (val(word_sub m n) = 0 \/
      ~(ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival m <= ival n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m:int64`; `n:int64`] S2N_SF_GT) THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN CONV_TAC TAUT);;

let S2N_SF_GT0 = GEN `m:int64`
  (REWRITE_RULE[IVAL_WORD_0] (ISPECL [`m:int64`; `word 0:int64`] S2N_SF_GT));;

let S2N_SF_FRAME_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 144))
              ==> ~(word_add sp (word 140) = word 0) /\
                  ~(word_add sp (word 142) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 144):int64)` THENL
   [REWRITE_TAC[WORD_RULE `word_add sp (word 144):int64 =
                           word_add (word_add sp (word 140)) (word 4)`];
    REWRITE_TAC[WORD_RULE `word_add sp (word 144):int64 =
                           word_add (word_add sp (word 142)) (word 2)`]] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_SF_EXTRA = prove
 (`!htype version.
     261 <= s2n_record_max_write_extra_gcc13_O2 htype version /\
     s2n_record_max_write_extra_gcc13_O2 htype version <= 1029`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_max_write_extra_gcc13_O2] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SF_PAYLOAD = prove
 (`!mfl override e. s2n_record_max_write_payload_gcc13_O2 mfl override e
                    <= 16384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_max_write_payload_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the comparisons, for the payload pl (at most 2^14), the *)
(* data left dleft (positive) and e (at most 1029): pl as a signed 64-bit    *)
(* value, dleft as a signed value, the low 16 bits of the CSEL, and the size *)
(* m + e of the record of m bytes, the smaller of pl and dleft.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SF_SUMS = prove
 (`!pl (dleft:int64) e.
     pl <= 16384 /\ e <= 1029
     ==> (!x:int16. word_subword (word_and (word_zx x:int32) (word 65535))
                                 (0,16) = x) /\
         word_subword (word_and (word_zx dleft:int32) (word 65535)) (0,16) =
         (word_zx dleft:int16) /\
         (pl <= val dleft
          ==> val(word_add (word pl:int16) (word e)) = pl + e) /\
         (val dleft < pl
          ==> val(word_add (word_zx dleft:int16) (word e)) = val dleft + e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word pl:int16) = pl` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    CONV_TAC WORD_BLAST;
    DISCH_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `e <= 1029 ==> e < 65536`] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    DISCH_TAC THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(dleft:int64) < 16384` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `e <= 1029 ==> e < 65536`;
                 ARITH_RULE `r < 16384 ==> r < 65536`] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let S2N_SF_IVALS = prove
 (`!pl (dleft:int64).
     pl <= 16384 /\ ~(ival dleft <= &0)
     ==> ival(word_zx(word pl:int16):int64) = &pl /\
         ival dleft = &(val dleft)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word pl:int16) = pl` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `word_zx(word pl:int16):int64` IVAL_EQ_VAL) THEN
    ASM_REWRITE_TAC[S2N_SF_ZX; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[ival] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ival(dleft:int64) <= &0)` THEN REWRITE_TAC[ival] THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `dleft:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64; GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls of s2n_record_max_write_payload_size (with the  *)
(* buffer at stackpointer + 140) and s2n_record_max_write_size (with m and   *)
(* the buffer at stackpointer + 142), and the branches.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SF_RUN_TAC m =
  let ex = S2N_SHOULD_FLUSH_GCC13_O2_EXEC in
  let mp = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and mw = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_record_max_write_payload_size",
    (fun k ->
      mp [`conn:int64`; `word_add stackpointer (word 140):int64`;
          `config:int64`; `mfl:int16`; `override:int32`; `htype:int32`;
          `version:byte`; `pc:num`; `read X30 s`; `read SP s`;
          `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_record_max_write_size",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN
       (subst [s,`s:armstate`] (mk_eq(`read (W1 :> bottom_16) s`,m)))
       ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC S2N_SF_ZX_CONV THEN
        REWRITE_TAC[S2N_SF_GT] THEN
        MP_TAC(SPECL [`pl:num`; `dleft:int64`] S2N_SF_IVALS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LT; NOT_LT] THEN
        CONV_TAC S2N_SF_ZX_CONV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mw [`conn:int64`; m; `word_add stackpointer (word 142):int64`;
          `htype:int32`; `version:byte`; `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k)]);;

let S2N_SF_BRANCH_TAC =
  let pcfact w th =
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read PC:armstate->int64`,rand w) in
  let conditional_pc (asl,w) =
    try is_cond(rand(concl(snd(find (pcfact w o snd) asl))))
    with Failure _ -> false in
  let rewrite =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SF_ZX; S2N_WORD_HI_LEMMA; S2N_SF_LE;
               S2N_SF_GT0; INT_NOT_LT]
  and fold = W(fun (asl,w) ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV S2N_SF_ZX_CONV) o
                  check (pcfact w))) in
  W(fun gl ->
    if not(conditional_pc gl) then FAIL_TAC "S2N_SF_BRANCH_TAC"
    else
      rewrite THEN TRY fold THEN rewrite THEN
      W(fun gl' -> if conditional_pc gl' then FAIL_TAC "S2N_SF_BRANCH_TAC"
                   else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let paths m = S2N_SF_RUN_TAC m THEN
                REPEAT(S2N_SF_BRANCH_TAC THEN S2N_SF_RUN_TAC m)
  and finish =
    S2N_FINAL_TAC THEN REWRITE_TAC[WORD_SUB_0; VAL_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) in
  let leaf m = init THEN paths m THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `len:int64`; `cflags:int32`;
    `consumed:int64`; `config:int64`; `mfl:int16`; `override:int32`;
    `htype:int32`; `version:byte`; `osize:int32`; `owc:int32`;
    `odata:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_should_flush_gcc13_O2; GSYM INT_NOT_LE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  MP_TAC(SPECL [`htype:int32`; `version:byte`] S2N_SF_EXTRA) THEN
  ABBREV_TAC `e = s2n_record_max_write_extra_gcc13_O2 htype version` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`mfl:int16`; `override:int32`; `e:num`] S2N_SF_PAYLOAD) THEN
  ABBREV_TAC `pl = s2n_record_max_write_payload_gcc13_O2 mfl override e` THEN
  DISCH_TAC THEN
  ABBREV_TAC `dleft:int64 = word_sub len consumed` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SF_FRAME_NONZERO) THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* multirecord_send clear; no data left *)
  ASM_CASES_TAC `bit 14 (cflags:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; leaf `mfl:int16`] THEN
  ASM_CASES_TAC `ival(dleft:int64) <= &0` THEN ASM_REWRITE_TAC[] THENL
   [leaf `mfl:int16`; ALL_TAC] THEN
  (* The errors of s2n_record_max_write_payload_size *)
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [leaf `mfl:int16`; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `mfl:int16 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [leaf `mfl:int16`; ALL_TAC] THEN
  ASM_CASES_TAC `~(override:int32 = word 0) /\ val override <= e` THEN
  ASM_REWRITE_TAC[] THENL
   [leaf `mfl:int16`; ALL_TAC] THEN
  (* The payload pl, the data left and the record of the smaller m (the  *)
  (* signed facts of S2N_SF_IVALS are kept out of the assumptions, where    *)
  (* the simulation would rewrite the flags with them)                      *)
  ASM_CASES_TAC `pl <= val(dleft:int64)` THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MIN a b = a`;
               ARITH_RULE `~(a <= b) ==> MIN a b = b`] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LE; GSYM NOT_LT] o check
   (fun th -> concl th = `pl <= val(dleft:int64)` ||
              concl th = `~(pl <= val(dleft:int64))`)) THEN
  MP_TAC(SPECL [`pl:num`; `dleft:int64`; `e:num`] S2N_SF_SUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `odata:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let m = if exists (fun (_,th) -> concl th = `pl <= val(dleft:int64)`) asl
            then `word pl:int16` else `word_zx (dleft:int64):int16` in
    let size = if m = `word pl:int16` then `pl + e`
               else `val(dleft:int64) + e` in
    ASM_CASES_TAC (mk_binary "<"
      (`val(word_sub (osize:int32) owc)`,size)) THEN
    ASM_REWRITE_TAC[NOT_LT] THEN leaf m));;
