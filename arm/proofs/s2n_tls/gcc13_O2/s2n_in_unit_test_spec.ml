(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_in_unit_test() in the image: whether s2n-tls runs in its unit tests,  *)
(* the byte data_s2n_in_unit_test_value in the library's writable data       *)
(* (in .bss, so 0 when the library is loaded, and set only by                *)
(* s2n_in_unit_test_set), zero-extended. It uses no stack and writes no      *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!u pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_in_unit_test) /\
               read X30 s = returnaddress /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = u)
          (\s. read PC s = returnaddress /\ read X0 s = word_zx u)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
