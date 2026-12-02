(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_sequence_number_spec.ml: the   *)
(* paths by the tests of conn, seq and sec (the error reports, two of which  *)
(* branch into the first one) and by the mode (0, 1 or another), with        *)
(* S2N_RUN_TAC through the call of s2n_blob_init.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_sequence_number"; "plt_tls_get_addr"];;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ                                    *)

let S2N_CGSN_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* Addresses inside a region that does not contain the address 0            *)

let S2N_CGSN_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The fact read wr s = v for the 32-bit register wr of the current state s  *)

let S2N_CGSN_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* The test of the mode against 1 (cmp w1, #0x1)                            *)

let S2N_CGSN_SUB1 = prove
 (`!x:int32. val(word_sub x (word 1)) = 0 <=> val x = 1`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD_1]);;

let S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let bi_tac k =
    S2N_CGSN_WREG_TAC `read W2` `word 8:int32` THEN
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`seq:int64`; `read X1 s`; `word 8:int32`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bi_tac]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let init =
    STRIP_TAC THEN S2N_CGSN_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let path =
    init THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `md:int32`; `seq:int64`; `sec:int64`;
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
    MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `seq:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `sec:int64 = word 0` THENL [path; ALL_TAC] THEN
  (* The mode, the low half of X1, and the addresses of the sequence        *)
  (* numbers, not NULL                                                      *)
  init THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`sec:int64`; `s2n_crypto_parameters_size:num`;
                  mk_small_numeral k] S2N_CGSN_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) [936; 944] THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `md:int32` `x1:int64` THEN
  ASM_CASES_TAC `val(word_zx(x1:int64):int32) = 0` THEN
  ASM_REWRITE_TAC[ARITH_EQ] THENL [run THEN finish; ALL_TAC] THEN
  ASM_CASES_TAC `val(word_zx(x1:int64):int32) = 1` THEN
  MP_TAC(ISPEC `word_zx(x1:int64):int32` S2N_CGSN_SUB1) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN run THEN finish);;
