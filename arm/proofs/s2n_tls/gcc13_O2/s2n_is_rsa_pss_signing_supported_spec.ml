(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_rsa_pss_signing_supported() in the image: whether the libcrypto    *)
(* supports RSA-PSS signatures (s2n_signature_scheme_validate_for_send asks  *)
(* this before allowing the RSA-PSS schemes with RSA keys). In this build    *)
(* the function returns the constant 1 (true). It uses no stack and writes   *)
(* no memory.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_rsa_pss_signing_supported) /\
               read X30 s = returnaddress)
          (\s. read PC s = returnaddress /\ read X0 s = word 1)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
