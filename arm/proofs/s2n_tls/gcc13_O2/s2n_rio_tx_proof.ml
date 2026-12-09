(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE TX OF s2n_handshake_read_io (S2N_RIO_TX_STMT of                 *)
(* s2n_rio_stmts_spec.ml): a record of a type that the function does not     *)
(* know (not 20, 21, 22 or 23, and not isSSLv2) is in `in`; at the offset    *)
(* 808 the code reports S2N_ERR_BAD_MESSAGE (the address of the debug        *)
(* information from __tls_get_addr, the two pointers of the strings stored   *)
(* there, the address of s2n_errno from __tls_get_addr, the code stored      *)
(* there, s2n_calculate_stacktrace), sets the result to -1 and returns,      *)
(* restoring X19, X20, X29 and X30 from the frame (X21 to X23 were not       *)
(* saved on this path).                                                      *)
(*                                                                           *)
(* The postcondition is the failed outcome of the read: the result -1 with   *)
(* an error of the type protocol (not blocked), the heap and the ties of     *)
(* the callbacks' region those of the state after the read, and the failed   *)
(* step of the abstract machine that s2n_rio_rdok gives (S2N_RT_FAIL_TAC of  *)
(* s2n_rio_rt_lib.ml). The simulation is that of the error report.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;

let S2N_RTX_CORE =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_RT_EXEC in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_RT_STACK_DENORM_TAC THEN
  S2N_RUN_TAC (S2N_RT_EXEC,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC WORD_RULE;
    REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV];;

let S2N_RIO_TX =
  prove(S2N_RIO_TX_STMT,
        S2N_RT_FAIL_TAC [] S2N_RT_RDOK_FAIL_FACTS S2N_RTX_CORE);;
