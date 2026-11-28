(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_in_fips_mode() in the image: whether s2n-tls runs in FIPS mode.    *)
(* The result is the byte fips of the writable data of the library at        *)
(* data_s2n_fips_mode_enabled (the flag that s2n-tls sets at its             *)
(* initialisation), zero-extended. The function uses no stack and writes no  *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_is_in_fips_mode"; "data_s2n_fips_mode_enabled"];;

let S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!fips pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_in_fips_mode) /\
               read X30 s = returnaddress /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips)
          (\s. read PC s = returnaddress /\ read X0 s = word_zx(fips:byte))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
