(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools shared by the proofs of this build: the contracts of __tls_get_addr *)
(* for s2n_errno and the debug information, and the simulation of an error   *)
(* report.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The contract of __tls_get_addr for one thread-local variable, from        *)
(* tls_get_addr_contract f ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb): the     *)
(* theorem !returnaddress. ensures ... for the variable whose tls_index pair *)
(* is at idx and which is at var.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS_VAR_CONTRACT th idx var =
  let th1 = REWRITE_RULE[tls_get_addr_contract] th in
  let th2 = SPECL [idx; var] th1 in
  GEN_ALL(MP (SPEC_ALL th2)
   (EQT_ELIM(REWRITE_CONV[s2n_tls_vars_gcc13_O2; MEM; PAIR_EQ]
     (lhand(concl(SPEC_ALL th2))))));;

(* The assumptions "tls_dbg" and "tls_errno" for the debug information (by  *)
(* the pair that error reports use) and s2n_errno, from the contract th.    *)

let S2N_TLS_CONTRACTS_TAC th =
  LABEL_TAC "tls_dbg" (S2N_TLS_VAR_CONTRACT th
     `word(pc + got_tls_s2n_debug_info_2):int64`
     `word_add (tlsb:int64) (word tls_s2n_debug_info)`) THEN
  LABEL_TAC "tls_errno" (S2N_TLS_VAR_CONTRACT th
     `word(pc + got_tls_s2n_errno):int64`
     `word_add (tlsb:int64) (word tls_s2n_errno)`);;

(* ------------------------------------------------------------------------- *)
(* An error report, as the compiler emits it at the place of an error: the   *)
(* address of the debug information from __tls_get_addr, the two pointers of *)
(* the debug information stored there, the address of s2n_errno from        *)
(* __tls_get_addr, the error code (MOV and MOVK) stored there, and the call  *)
(* of s2n_calculate_stacktrace. S2N_ERROR_REPORT_TAC (execth,cstac) k does   *)
(* the 28 steps from the ADRP at step k up to the return of                  *)
(* s2n_calculate_stacktrace, with cstac its S2N_SUBROUTINE_SIM_TAC.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ERROR_REPORT_TAC (ex,cstac) k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 10)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 11)--(k + 14)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 15)--(k + 16)) THEN S2N_PLT_TAC ex (k + 16) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 21) THEN
  ARM_STEPS_TAC ex ((k + 22)--(k + 26)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 27);;

(* The S2N_SUBROUTINE_SIM_TAC for s2n_calculate_stacktrace in execth        *)

let S2N_CALCULATE_STACKTRACE_TAC execth =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, execth,
    S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
