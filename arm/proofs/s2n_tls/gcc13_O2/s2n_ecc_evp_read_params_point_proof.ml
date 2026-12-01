(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_evp_read_params_point_spec.ml: the error  *)
(* reports for a NULL stuffer or point and a negative n, and otherwise the   *)
(* store of the size, the call of s2n_stuffer_raw_read and, for its three    *)
(* outcomes (fewer than n bytes left, NULL data, the bytes read), the store  *)
(* of the data pointer and the error report for a NULL one. The cases are    *)
(* split before the simulation, which S2N_RUN_TAC does. The stack pointer is *)
(* rebased so that the frames of the function and of s2n_stuffer_raw_read    *)
(* are at offsets from one variable.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_read_params_point_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ecc_evp_read_params_point"; "plt_tls_get_addr"];;

(* The 32-bit argument of s2n_stuffer_raw_read at the current state: the low *)
(* half of the ghost x1 of X1, which the code keeps                          *)

let S2N_ERPP_W1_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = word_zx(x1:int64)`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* The facts ~(val p = 0) for the pointers p not NULL, for the CBZs          *)

let S2N_ERPP_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let rr = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_raw_read",
    (fun k -> S2N_ERPP_W1_TAC THEN
              rr [`stuffer:int64`; `word_zx(x1:int64):int32`; `data:int64`;
                  `rc:int32`; `wc:int32`; `fl:byte`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k)]) in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` in
  (* The paths with both pointers not NULL, n the low half of X1 *)
  let main =
    STRIP_TAC THEN S2N_ERPP_VALS_TAC THEN preserved THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `n:int32` `x1:int64` THEN
    run THEN TRY(S2N_PC_TAC[VAL_EQ_0] THEN run) THEN S2N_FINAL_TAC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `point:int64`;
    `data:int64`; `rc:int32`; `wc:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `point:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL point *)
    STRIP_TAC THEN S2N_ERPP_VALS_TAC THEN preserved THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `bit 31 (n:int32)` THEN ASM_REWRITE_TAC[] THENL
   [(* A negative n *)
    main;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than n bytes left *)
    main;
    ALL_TAC] THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* NULL data *)
    main;
    ALL_TAC] THEN
  ASM_CASES_TAC `word_add data (word(val(rc:int32))):int64 = word 0` THEN
  ASM_REWRITE_TAC[] THEN
  (* The pointer to the bytes wraps around to NULL, or the bytes read *)
  main);;
