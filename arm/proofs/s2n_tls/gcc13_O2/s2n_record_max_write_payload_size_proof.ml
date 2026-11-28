(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_max_write_payload_size_spec.ml: the    *)
(* error reports for NULL conn, config and out and an mfl of 0, then for the *)
(* payload pw stored first (mfl if it is at most 2^14, 2^14 otherwise) the   *)
(* paths for no override, and otherwise the call of                          *)
(* s2n_record_max_write_size with pw and the comparisons of the override     *)
(* with pw + e and with e, all split before the simulation. The arithmetic   *)
(* of the branches (in 16, 32 and 64 bits, with a sign extension) is given   *)
(* by facts about pw and e proved before the simulation.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_payload_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_record_max_write_payload_size"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions; the condition HI of CMP with 2^14; the low 16    *)
(* bits of a zero-extended 16-bit value; the bytes e added, 261 or 1029; the *)
(* buffer in the frame is not NULL.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RMWPS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_RMWPS_ZX16 = prove
 (`(!x:int16. word_zx(word_zx(word_zx x:int32):int64):int32 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int32):int64 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int64):int32 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int32):int16 = x) /\
   (!x:int16. word_zx(word_zx x:int64):int16 = x) /\
   (!x:int16. val(word_zx x:int32) = val x) /\
   (!x:int16. val(word_zx x:int64) = val x) /\
   (!x:int32. val(word_zx x:int64) = val x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  TRY(MATCH_MP_TAC VAL_WORD_ZX THEN
      REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC) THEN
  TRY(MATCH_MP_TAC WORD_ZX_ZX THEN
      REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC) THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64] THEN MATCH_MP_TAC S2N_RMWPS_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_RMWPS_HI16384 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 16384:int32`] S2N_WORD_HI_LEMMA));;

let S2N_RMWPS_SUB16 = prove
 (`!x:int16. word_subword (word_zx x:int32) (0,16) = x`,
  CONV_TAC WORD_BLAST);;

let S2N_RMWPS_EXTRA = prove
 (`!htype version.
     261 <= s2n_record_max_write_extra_gcc13_O2 htype version /\
     s2n_record_max_write_extra_gcc13_O2 htype version <= 1029`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_max_write_extra_gcc13_O2] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RMWPS_FRAME_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 96))
              ==> ~(word_add sp (word 94) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 96):int64)` THEN
  REWRITE_TAC[WORD_RULE `word_add sp (word 96):int64 =
                         word_add (word_add sp (word 94)) (word 2)`] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic for a payload p of at most 2^14 and e at most 1029: the    *)
(* size p + e of a record (no overflow in 16 bits), the difference of the    *)
(* size and the payload in 32 bits, its sign extension (the SXTW), and the   *)
(* value stored for an override ov between e and p + e.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RMWPS_SUM = prove
 (`!p:int16 e. val p <= 16384 /\ e <= 1029
               ==> val(word_add p (word e)) = val p + e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `e <= 1029 ==> e < 65536`] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RMWPS_SUB = prove
 (`!p:int16 e. val p <= 16384 /\ e <= 1029
               ==> word_sub (word_zx (word_add p (word e)):int32)
                            (word_zx p) = word e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int16`; `e:num`] S2N_RMWPS_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES; S2N_RMWPS_ZX16] THEN
  ASM_REWRITE_TAC[ARITH_RULE `p <= p + e`; ADD_SUB2; VAL_WORD;
                  DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RMWPS_SXTW = BITBLAST_RULE
 `!x:int32. val x < 2147483648
            ==> word_sxfrom 31 (word_subword (word_zx x:int64) (0,32)):int64 =
                word_zx x`;;

let S2N_RMWPS_WORDE = prove
 (`!e. e <= 1029
       ==> val(word e:int32) = e /\
           word_sxfrom 31 (word_subword (word_zx (word e:int32):int64)
                                        (0,32)):int64 =
           word_zx (word e:int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word e:int32) = e` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RMWPS_SXTW THEN
    ASM_ARITH_TAC]);;

let S2N_RMWPS_STORE = prove
 (`!p:int16 e (ov:int32).
     val p <= 16384 /\ e <= 1029 /\ e < val ov /\ val ov < val p + e
     ==> word_zx(word_add (word_sub (word_zx p)
                                    (word_zx (word_add p (word e))))
                          ov):int16 =
         word(val ov - e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `word_zx (word_add (p:int16) (word e)):int32 =
    word_add (word_zx p) (word e)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`p:int16`; `e:num`] S2N_RMWPS_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[S2N_RMWPS_ZX16; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `e <= 1029 ==> e < 4294967296`] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_sub (x:int32) (word_add x y)) z = word_sub z y`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  SUBGOAL_THEN `val(word_sub (ov:int32) (word e)) = val ov - e`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `e <= 1029 ==> e < 4294967296`;
                 LT_IMP_LE];
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC(ARITH_RULE `x < 65536 ==> x MOD 65536 = x MOD 65536`) THEN
  ASM_ARITH_TAC);;

(* The facts about the payload pw (mfl or word 16384) for the simulation,    *)
(* with val(word 16384) reduced, and the numerals in the zero extensions of  *)
(* word 16384 also reduced (the simulation may fold them).                   *)

let S2N_RMWPS_FACTS_TAC pw =
  let red = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) in
  let sum = red(SPECL [pw; `e:num`] S2N_RMWPS_SUM)
  and sub = red(SPECL [pw; `e:num`] S2N_RMWPS_SUB) in
  let reduced th =
    let th' = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th in
    if concl th' = concl th then ALL_TAC else MP_TAC th' in
  MP_TAC sum THEN MP_TAC sub THEN reduced sub THEN
  MP_TAC(SPEC `e:num` S2N_RMWPS_WORDE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_LE_CONV) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC;;

let S2N_RMWPS_STORE_FACT_TAC pw =
  let red = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) in
  let store = red(SPECL [pw; `e:num`; `override:int32`] S2N_RMWPS_STORE) in
  let store' = CONV_RULE(DEPTH_CONV WORD_RED_CONV) store in
  MP_TAC store THEN
  (if concl store' = concl store then ALL_TAC else MP_TAC store') THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN CONV_TAC(DEPTH_CONV NUM_LE_CONV) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The simulation: the error reports, the call of s2n_record_max_write_size  *)
(* for the payload pw and the buffer at stackpointer + 94 (whose 16-bit      *)
(* argument in w1 is the CSEL of mfl and 2^14), and the branches.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RMWPS_RUN_TAC pw =
  let ex = S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and mw = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_record_max_write_size",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN
       (subst [s,`s:armstate`] (mk_eq(`read (W1 :> bottom_16) s`,pw)))
       ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
        ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_RMWPS_ZX16; S2N_RMWPS_HI16384;
                        NOT_LT] THEN
        TRY(REWRITE_TAC[S2N_RMWPS_SUB16] THEN NO_TAC) THEN
        CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      mw [`conn:int64`; pw; `word_add stackpointer (word 94):int64`;
          `htype:int32`; `version:byte`; `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k)]);;

(* The zero extensions of a 16-bit value through wider words, and those of   *)
(* numerals (for the payload 2^14), folded.                                  *)

let S2N_RMWPS_ZX_CONV =
  DEPTH_CONV WORD_RED_CONV THENC
  SIMP_CONV[S2N_RMWPS_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8; DIMINDEX_16;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_RMWPS_BRANCH_TAC =
  let pcfact w th =
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read PC:armstate->int64`,rand w) in
  let conditional_pc (asl,w) =
    try is_cond(rand(concl(snd(find (pcfact w o snd) asl))))
    with Failure _ -> false in
  let rewrite =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RMWPS_ZX16; S2N_WORD_HI_LEMMA;
               S2N_RMWPS_HI16384; NOT_LT]
  and fold = W(fun (asl,w) ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV S2N_RMWPS_ZX_CONV) o
                  check (pcfact w))) in
  W(fun gl ->
    if not(conditional_pc gl) then FAIL_TAC "S2N_RMWPS_BRANCH_TAC"
    else
      rewrite THEN TRY fold THEN rewrite THEN
      W(fun gl' -> if conditional_pc gl' then FAIL_TAC "S2N_RMWPS_BRANCH_TAC"
                   else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let paths pw = S2N_RMWPS_RUN_TAC pw THEN
                 REPEAT(S2N_RMWPS_BRANCH_TAC THEN S2N_RMWPS_RUN_TAC pw)
  and store =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_RMWPS_ZX16; S2N_RMWPS_HI16384; NOT_LT;
                WORD_VAL] THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC S2N_RMWPS_ZX_CONV) THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) in
  let errors = STRIP_TAC THEN init THEN paths `mfl:int16` THEN S2N_FINAL_TAC
  and body pw pv =
    let fits = mk_binary "<=" (mk_binary "+" (pv,`e:num`),
                               `val(override:int32)`) in
    S2N_RMWPS_FACTS_TAC pw THEN
    ASM_CASES_TAC `override:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [(* No override: the payload *)
      init THEN paths pw THEN store;
      SUBGOAL_THEN `~(val(override:int32) = 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
      ASM_CASES_TAC `val(override:int32) <= e` THEN ASM_REWRITE_TAC[] THENL
       [(* The error S2N_ERR_SAFETY *)
        SUBGOAL_THEN (mk_neg fits) ASSUME_TAC THENL
         [POP_ASSUM MP_TAC THEN
          FIRST_ASSUM(MP_TAC o check (fun th ->
            concl th = mk_neg(mk_eq(pv,`0`)))) THEN
          ARITH_TAC;
          ALL_TAC] THEN
        init THEN paths pw THEN S2N_FINAL_TAC;
        (* The payload, or the override less e *)
        ASM_CASES_TAC fits THEN ASM_REWRITE_TAC[] THENL
         [init THEN paths pw THEN store;
          S2N_RMWPS_STORE_FACT_TAC pw THEN
          init THEN paths pw THEN store]]] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `config:int64`;
    `mfl:int16`; `override:int32`; `htype:int32`; `version:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_record_max_write_payload_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  MP_TAC(SPECL [`htype:int32`; `version:byte`] S2N_RMWPS_EXTRA) THEN
  ABBREV_TAC `e = s2n_record_max_write_extra_gcc13_O2 htype version` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RMWPS_FRAME_NONZERO) THEN
  (* The errors for NULL pointers and an mfl of 0 *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [errors; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [errors; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(config:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [errors; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `mfl:int16 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [errors; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(mfl:int16) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The payload stored first: mfl up to 2^14, or 2^14 *)
  ASM_CASES_TAC `val(mfl:int16) <= 16384` THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MIN a b = a`;
               ARITH_RULE `~(a <= b) ==> MIN a b = b`] THENL
   [body `mfl:int16` `val(mfl:int16)`;
    SUBGOAL_THEN `~(16384 = 0)` ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    body `word 16384:int16` `16384`]);;
