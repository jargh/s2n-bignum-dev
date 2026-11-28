(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_allowed_to_cache_connection_spec.ml: the call *)
(* of s2n_connection_is_client_auth_enabled and, when it returns 0, the test *)
(* of the configuration (not NULL there) and the extraction (UBFX) of bit 3  *)
(* of its first word, which is bit 3 of its first byte.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_allowed_to_cache_connection_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_allowed_to_cache_connection"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the first byte of a 64-bit word in memory (as in                  *)
(* s2n_alloc_proof.ml), so that bit 3 of the 64-bit word loaded is bit 3 of  *)
(* the byte, and the result of the UBFX of that bit.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ATCC_BYTES8_64 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ATCC_BIT3 = prove
 (`!(a:int64) s.
     bit 3 (read (memory :> bytes8 a) s) <=>
     bit 3 (read (memory :> bytes64 a) s)`,
  REWRITE_TAC[S2N_ATCC_BYTES8_64; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ATCC_UBFX = prove
 (`!x:int64. word_zx (word_subword (word_zx x:int32) (3,1):int32):int64 =
             if bit 3 x then word 1 else word 0`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_BLAST
   `word_zx (word_subword (word_zx x:int32) (3,1):int32):int64 =
    word(bitval(bit 3 x))`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[BITVAL_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The proof, by cases on conn and cfg being NULL and on the type of client  *)
(* authentication being 0.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ia = sim
   S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_client_auth_enabled",
    (fun k -> ia [`conn:int64`; `cfg:int64`; `cov:byte`; `ctype:int32`;
                  `mode:int32`; `fov:byte`; `ftype:int32`; `pc:num`;
                  `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] k)]) in
  let rec go k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64] THEN go (k - 1)) in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` in
  let finish =
    S2N_FINAL_TAC THEN REWRITE_TAC[S2N_ATCC_UBFX] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  let path =
    init THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    go 3 THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cfg:int64`; `cov:byte`;
    `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`; `fflags:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [init THEN GHOST_INTRO_TAC `fw:int64` `read (memory :> bytes64 cfg)` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(ISPECL [`cfg:int64`; `s0:armstate`] S2N_ATCC_BIT3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    go 3 THEN finish;
    path]);;
