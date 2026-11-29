(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hash_alg_to_evp_md_spec.ml: the error report  *)
(* for an algorithm above 8, and otherwise the load of the entry of the      *)
(* table, at the address that the simulation computes from the zero          *)
(* extensions of the argument (S2N_HASH_ALG_TO_EVP_MD_ENTRY).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hash_alg_to_evp_md"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The entries of the table, as 64-bit words at the offsets 8 * i.           *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_ALG_TO_EVP_MD_BYTES64 = prove
 (`!(a:int64) (s:armstate) i.
     i <= 8
     ==> read (memory :> bytes64 (word_add a (word(8 * i)))) s =
         word((read (memory :> bytes(a,72)) s DIV 2 EXP (64 * i)) MOD
              2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `64 * i = 8 * (8 * i)`;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `i <= 8 ==> MIN (72 - 8 * i) 8 = 8`]);;

let S2N_HASH_ALG_TO_EVP_MD_ENTRY = prove
 (`!pc mds (s:armstate) i j.
     read (memory :> bytes(word_add (word pc) (word data_s2n_evp_mds),72)) s =
     s2n_evp_mds_gcc13_O2 mds /\ i <= 8 /\ j = i
     ==> read (memory :> bytes64
                (word_add (word pc) (word(data_s2n_evp_mds + 8 * j)))) s =
         (if i = 0 then word 0 else mds i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word pc) (word(k + 8 * i)):int64 =
    word_add (word_add (word pc) (word k)) (word(8 * i))`] THEN
  ASM_SIMP_TAC[S2N_HASH_ALG_TO_EVP_MD_BYTES64; s2n_evp_mds_gcc13_O2] THEN
  MP_TAC(ISPECL [`[word 0:int64; mds 1; mds 2; mds 3; mds 4; mds 5;
                   mds 6; mds 7; mds 8]`; `i:num`] NUM_OF_WORDLIST_EL) THEN
  REWRITE_TAC[DIMINDEX_64; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `i <= 8 ==> i < 9`; WORD_VAL] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `i <= 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/
               i = 6 \/ i = 7 \/ i = 8`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[ARITH_EQ]);;

(* The index of the load: the 32-bit argument, zero-extended twice           *)

let S2N_HASH_ALG_TO_EVP_MD_ZX = prove
 (`!x:int64. val(word_zx(word_zx(word_zx x:int32):int32):int64) =
             val(word_zx x:int32)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 32 ==> x < 2 EXP 64`) THEN
  REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

(* HI after a CMP with the immediate 8                                       *)

let S2N_HASH_ALG_TO_EVP_MD_HI8 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 8:int32`] S2N_WORD_HI_LEMMA));;

let S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`alg:int32`; `mds:num->int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THENL
   [(* The error report *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x0:int64` `read X0` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `alg:int32` `x0:int64` THEN
    ARM_STEPS_TAC ex (1--2) THEN S2N_PC_TAC [S2N_HASH_ALG_TO_EVP_MD_HI8] THEN
    ARM_STEPS_TAC ex (3--4) THEN
    S2N_ERROR_REPORT_TAC (ex,S2N_CALCULATE_STACKTRACE_TAC ex) 5 THEN
    ARM_STEPS_TAC ex (33--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The load of the entry *)
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `alg:int32` `x0:int64` THEN
  ARM_STEPS_TAC ex (1--2) THEN S2N_PC_TAC [S2N_HASH_ALG_TO_EVP_MD_HI8] THEN
  ARM_STEPS_TAC ex [3] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [4] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`; `s4:armstate`;
                `val(word_zx(x0:int64):int32)`;
                `val(word_zx(word_zx(word_zx(x0:int64):int32):int32):int64)`]
         S2N_HASH_ALG_TO_EVP_MD_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_HASH_ALG_TO_EVP_MD_ZX; GSYM NOT_LT]; DISCH_TAC] THEN
  ARM_STEPS_TAC ex (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
