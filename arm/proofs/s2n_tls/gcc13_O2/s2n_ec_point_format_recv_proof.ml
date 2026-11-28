(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ec_point_format_recv_spec.ml: a load, an ORR  *)
(* and a store of the 32-bit word at conn, and the return; the zero          *)
(* extensions of the 32-bit values through the 64-bit registers cancel.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ec_point_format_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EC_POINT_FORMAT_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_ec_point_format_recv"];;

let S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `w:int32`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_RUN_TAC (S2N_EC_POINT_FORMAT_RECV_GCC13_O2_EXEC,[]) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64]);;
