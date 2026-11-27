(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_noop_if_missing_spec.ml: a MOV of   *)
(* the constant 0 and the return.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_noop_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_noop_if_missing"];;

let S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_RUN_TAC (S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_EXEC,[]) THEN
  S2N_FINAL_TAC);;
