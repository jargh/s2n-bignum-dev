(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_error_get_type(error) in the image: for a 32-bit int error, the       *)
(* result is error shifted right arithmetically by 26 bits, the type field   *)
(* of an s2n-tls error code (S2N_ERR_T_OK to S2N_ERR_T_USAGE, 0 to 7, for    *)
(* the codes that s2n-tls defines; a negative error gives a negative         *)
(* result). It uses no stack and changes no memory.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_error_get_type");;

let S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!error pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_error_get_type) /\
               read X30 s = returnaddress /\
               read W0 s = error)
          (\s. read PC s = returnaddress /\
               read X0 s = word_zx(word_ishr error 26))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
