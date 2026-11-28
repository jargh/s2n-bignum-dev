(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_io_check_read_result_spec.ml: the three       *)
(* cases of the sign of the result, and for a negative result the call of    *)
(* __errno_location through the PLT (by its contract) and the test of errno; *)
(* each error is a standard error report.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_check_read_result_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IO_CHECK_READ_RESULT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_io_check_read_result"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* The number of the current state sN of the goal                            *)

let S2N_IOCRR_STATE_NUM w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_IOCRR_STATE_NUM";;

let S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IO_CHECK_READ_RESULT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  (* __errno_location, after its PLT stub *)
  let errno_tac =
    W(fun (asl,w) ->
      S2N_CALL_TAC "errno" ex [`read X30 s`] (S2N_IOCRR_STATE_NUM w + 1)) in
  (* The steps up to the test of the sign *)
  let start =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN
    S2N_PC_TAC[WORD_SUB_0; INT_SUB_RZERO]
  and final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`r:int64`; `e:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `(&0:int < ival(r:int64) <=> ~(ival r < &0) /\ ~(r = word 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IVAL_EQ_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ival(r:int64) < &0` THEN ASM_REWRITE_TAC[] THENL
   [(* A failed read: the test of errno *)
    start THEN run THEN errno_tac THEN run THEN
    ASM_CASES_TAC `e:int32 = word 11` THEN ASM_REWRITE_TAC[] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    run THEN final;
    ALL_TAC] THEN
  (* The end of the stream, or a success *)
  ASM_CASES_TAC `r:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  start THEN run THEN
  TRY(S2N_PC_TAC[WORD_SUB_0; VAL_EQ_0] THEN run) THEN final);;
