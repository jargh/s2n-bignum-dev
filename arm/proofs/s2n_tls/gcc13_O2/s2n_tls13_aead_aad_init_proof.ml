(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_aead_aad_init_spec.ml: the eight paths  *)
(* of the tests, split at the start (the frame depends on them), each        *)
(* simulated to the return with S2N_RUN_TAC of common.ml (error reports      *)
(* included) and the branches resolved with the lemmas below; on the last,  *)
(* the five bytes stored are those of the additional data.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_aead_aad_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_aead_aad_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The conditions of the branches: HI after a CMP of a 32-bit value with a   *)
(* constant (from S2N_WORD_HI_LEMMA), the comparisons of the zero-extended   *)
(* type and version with constants, and the value of the zero-extended      *)
(* length.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_AAD_HI = prove
 (`!(a:int32) k.
     k < 2 EXP 32
     ==> ((&(val a) - &k:int = &(val(word_sub a (word k))) /\
           ~(val(word_sub a (word k)) = 0)) <=> ~(val a <= k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word k:int32`] S2N_WORD_HI_LEMMA) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT; NOT_LE]);;

let S2N_AAD_HI4 =
  REWRITE_RULE[ARITH_RULE `4 < 2 EXP 32`]
   (SPEC `4` (SPEC `a:int32` S2N_AAD_HI));;

let S2N_AAD_HI16640 =
  REWRITE_RULE[ARITH_RULE `16640 < 2 EXP 32`]
   (SPEC `16640` (SPEC `a:int32` S2N_AAD_HI));;

let S2N_AAD_T23 = prove
 (`!t:byte. word_zx t:int32 = word 23 <=> t = word 23`,
  CONV_TAC WORD_BLAST);;

let S2N_AAD_V771 = prove
 (`!v:int16. word_zx v:int32 = word 771 <=> v = word 771`,
  CONV_TAC WORD_BLAST);;

let S2N_AAD_VAL_ZX16 = prove
 (`!v:int16. val(word_zx v:int32) = val v`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The five bytes at a as a byte list, and the bytes of the additional data. *)
(* ------------------------------------------------------------------------- *)

let S2N_AAD_BYTELIST5 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,5)) s =
     [read (memory :> bytes8 a) s;
      read (memory :> bytes8 (word_add a (word 1))) s;
      read (memory :> bytes8 (word_add a (word 2))) s;
      read (memory :> bytes8 (word_add a (word 3))) s;
      read (memory :> bytes8 (word_add a (word 4))) s]`,
  REWRITE_TAC[ARITH_RULE `5 = SUC(SUC(SUC(SUC(SUC 0))))`;
              READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[WORD_ADD_0]);;

let S2N_AAD_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word_subword w (8,8); word_subword w (0,8)]`,
  GEN_TAC THEN
  REWRITE_TAC[tls_u16; tls_uint; ARITH_RULE `2 = SUC(SUC 0)`;
              bytelist_of_num; REVERSE; APPEND; CONS_11; word_subword] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

let S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run_tac =
    S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                      (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let lemmas = [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; S2N_AAD_HI4;
                S2N_AAD_HI16640; S2N_AAD_T23; S2N_AAD_V771;
                S2N_AAD_VAL_ZX16] in
  let rec drive_tac n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    let k = (match rand w with
        Var(sn,_) -> int_of_string(String.sub sn 1 (String.length sn - 1))
      | _ -> failwith "drive_tac") in
    let l = mk_comb(`read PC`,mk_var("s"^string_of_int k,`:armstate`)) in
    let pcv = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = l) asl))) in
    if pcv = `returnaddress:int64` then ALL_TAC g
    else (S2N_PC_TAC lemmas THEN run_tac THEN drive_tac (n - 1)) g in
  let path_tac =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run_tac THEN drive_tac 10 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC
   [`header:int64`; `ad:int64`; `t:byte`; `v:int16`; `len:int16`;
    `adata:int64`; `asize:int32`; `e0:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* NULL header or blob *)
  ASM_CASES_TAC `header:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(header:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `ad:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(ad:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(header:int64 = word 0) /\ ~(ad:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The size of the blob and its data pointer *)
  ASM_CASES_TAC `val(asize:int32) <= 4` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; ALL_TAC] THEN
  ASM_CASES_TAC `adata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(adata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The type, the version and the length *)
  ASM_CASES_TAC `t:byte = word 23` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path_tac] THEN
  ASM_CASES_TAC `v:int16 = word 771` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path_tac] THEN
  ASM_CASES_TAC `val(len:int16) <= 16640` THENL
   [SUBGOAL_THEN `~(16640 < val(len:int16))` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `16640 < val(len:int16)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; path_tac]] THEN
  (* The stores of the five bytes *)
  path_tac THEN
  REWRITE_TAC[S2N_AAD_BYTELIST5; S2N_AAD_TLS_U16; APPEND; CONS_11] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;
