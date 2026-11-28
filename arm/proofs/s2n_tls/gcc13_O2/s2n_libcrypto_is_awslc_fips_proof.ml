(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_libcrypto_is_awslc_fips_spec.ml: the branch   *)
(* to s2n_is_in_fips_mode (a tail call, with the return address of the       *)
(* caller in X30), after which the theorem of that function gives the        *)
(* return.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_libcrypto_is_awslc_fips_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_libcrypto_is_awslc_fips"];;

let S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`fips:byte`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex [1] THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`fips:byte`; `pc:num`; `read X30 s`] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
