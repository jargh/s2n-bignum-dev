(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stream_cipher_null_endecrypt_spec.ml: the     *)
(* comparison of the sizes (CMP, then the carry by CARRY_WORD_SUB), the test *)
(* of a zero size or equal data pointers (CCMP), and the copy by             *)
(* s2n_ensure_memmove_trace (its theorem with the 64-bit length the zero     *)
(* extension of osize), each error path ending with an error report.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_endecrypt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stream_cipher_null_endecrypt";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The zero extension of the size, and the theorem of                        *)
(* s2n_ensure_memmove_trace for the length word_zx n, with its conditional   *)
(* disjointness for non-NULL pointers required unconditionally (so that the  *)
(* call on the paths with a NULL pointer needs no case split on it).         *)
(* ------------------------------------------------------------------------- *)

let S2N_SCNE_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SCNE_MEMMOVE_TRACE =
  let th =
    SPEC_ALL S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = REWRITE_RULE[S2N_SCNE_VAL_ZX]
             (INST [`word_zx(n:int32):int64`,`len:int64`] th) in
  let taut = TAUT `(a /\ b /\ c /\ d /\ e /\ f /\ g /\ (p ==> q) ==> r)
                   ==> (a /\ b /\ c /\ d /\ e /\ f /\ g /\ q ==> r)` in
  GENL [`dst:int64`; `src:int64`; `n:int32`; `x:num`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (MATCH_MP taut th');;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let mt = S2N_SUBROUTINE_SIM_TAC
             (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_SCNE_MEMMOVE_TRACE) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_ensure_memmove_trace",
    (fun k -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
              mt [`odata:int64`; `idata:int64`; `osize:int32`; `x:num`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let final = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
              TRY(CONV_TAC WORD_RULE) in
  let lemmas = [WORD_ZX_ZX_32_64; CARRY_WORD_SUB; VAL_EQ_0; WORD_SUB_0;
                WORD_SUB_EQ_0; WORD_SUB_REFL; VAL_WORD_0; COND_ID] in
  MAP_EVERY X_GEN_TAC [`key:int64`; `inb:int64`; `outb:int64`;
    `idata:int64`; `isize:int32`; `odata:int64`; `osize:int32`; `x:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `val(osize:int32) < val(isize:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The output is smaller than the input *)
    STRIP_TAC THEN init THEN ARM_STEPS_TAC ex (1--6) THEN
    S2N_PC_TAC lemmas THEN run THEN final;
    ALL_TAC] THEN
  ASM_CASES_TAC `osize:int32 = word 0 \/ idata:int64 = odata` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Nothing to copy *)
    STRIP_TAC THEN init THEN ARM_STEPS_TAC ex (1--6) THEN
    S2N_PC_TAC lemmas THEN ARM_STEPS_TAC ex (7--11) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    S2N_PC_TAC lemmas THEN run THEN final;
    ALL_TAC] THEN
  (* The copy *)
  SUBGOAL_THEN `val(isize:int32) <= val(osize:int32) /\
                ~(osize:int32 = word 0) /\ ~(idata:int64 = odata)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT; DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  let to_call =
    init THEN ARM_STEPS_TAC ex (1--6) THEN
    S2N_PC_TAC lemmas THEN ARM_STEPS_TAC ex (7--11) THEN
    S2N_PC_TAC lemmas THEN run in
  ASM_CASES_TAC `odata:int64 = word 0 \/ idata:int64 = word 0` THENL
   [(* A NULL pointer: s2n_ensure_memmove_trace fails *)
    to_call THEN final;
    (* The copy *)
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    to_call THEN S2N_PC_TAC lemmas THEN run THEN final]);;
