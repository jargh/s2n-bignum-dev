(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_in_test() in the image: whether s2n-tls runs in its unit tests or in  *)
(* its integration tests, from the bytes data_s2n_in_unit_test_value (u) and *)
(* data_s2n_in_integ_test_value (v) of the library's writable data (in       *)
(* .bss, so 0 when the library is loaded; s2n_in_unit_test_set sets u, and   *)
(* s2n_init sets v when the environment variable S2N_INTEG_TEST is defined). *)
(* The result is u, zero-extended, if bit 0 of u is set, and otherwise v,    *)
(* zero-extended (callers test bit 0 of the result). It uses no stack and    *)
(* writes no memory.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_in_test"; "data_s2n_in_unit_test_value";
   "data_s2n_in_integ_test_value"];;

let S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!u v pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_in_test) /\
               read X30 s = returnaddress /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = u /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_integ_test_value))) s = v)
          (\s. read PC s = returnaddress /\
               read X0 s = word_zx(if bit 0 u then u else v))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
