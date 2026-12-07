(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_check_record_limit_spec.ml: the paths by the  *)
(* NULL tests of conn, seq, sec, cs and ra (five error reports, each sharing *)
(* its end with the others), and, for the others, the call of                *)
(* s2n_sequence_number_to_uint64, the unsigned comparison of the limit with  *)
(* the number (split on whether it is reached) and the call of               *)
(* s2n_atomic_flag_set when it is.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_record_limit_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CHECK_RECORD_LIMIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_check_record_limit"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the condition LS (not C, or Z) after a CMP a, b of 64-bit values; *)
(* the value of a number of at most 8 bytes as a 64-bit word; the length of  *)
(* a list of bytes read.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CRL_LS = prove
 (`!a b:int64.
     ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
       ~(val(word_sub a b) = 0)) <=> val a <= val b`,
  REWRITE_TAC[S2N_WORD_HI_LEMMA; NOT_LT]);;

let S2N_CRL_VAL = prove
 (`!l:byte list. LENGTH l <= 8 ==> val(word(tls_num l):int64) = tls_num l`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  SUBGOAL_THEN `256 EXP LENGTH(l:byte list) <= 256 EXP 8` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `l:byte list` TLS_NUM_BOUND) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_CRL_LS3 = prove
 (`!l:byte list lim:int64.
     LENGTH l <= 8
     ==> (~(val(word(tls_num l):int64) <= val lim /\
            ~(val(word_sub lim (word(tls_num l):int64)) = 0)) <=>
          val lim <= tls_num l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[S2N_CRL_VAL] THEN ARITH_TAC);;

let S2N_CRL_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ                                    *)

let S2N_CRL_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CHECK_RECORD_LIMIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sn k =
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`seq:int64`; `read X1 s`; `data:int64`; `n:int32`; `l:byte list`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k in
  let af k =
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`word_add conn (word 4208):int64`; `pc:num`; `read X30 s`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_sequence_number_to_uint64", sn;
    layout "s2n_atomic_flag_set", af]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let init =
    TRY STRIP_TAC THEN S2N_CRL_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let path =
    init THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `seq:int64`; `sec:int64`; `cs:int64`;
    `ra:int64`; `lim:int64`; `data:int64`; `n:int32`; `l:byte list`;
    `flag:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `seq:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `sec:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `cs:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `ra:int64 = word 0` THENL [path; ALL_TAC] THEN
  (* The call of s2n_sequence_number_to_uint64, the comparison of the limit *)
  (* with the value, and (if it is reached) the call that sets the flag     *)
  init THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`data:int64`; `val(n:int32)`; `s0:armstate`]
               S2N_CRL_LENGTH_BYTELIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(l:byte list) <= 8` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  run THEN
  ASM_CASES_TAC `val(lim:int64) <= tls_num(l:byte list)` THEN
  S2N_PC_TAC [MP (SPECL [`l:byte list`; `lim:int64`] S2N_CRL_LS3)
                 (ASSUME `LENGTH(l:byte list) <= 8`)] THEN
  run THEN finish);;
