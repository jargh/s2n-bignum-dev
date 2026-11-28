(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_atomic_flag_test(flag) in the image: whether the struct               *)
(* s2n_atomic_flag at flag (its 32-bit field val, as for the flags           *)
(* read_closed and write_closed of s2n_connection, which s2n_atomic_flag_set *)
(* sets to 1) is set: the result is 1 if the 32-bit word at flag is not 0,   *)
(* and 0 otherwise. The function uses no stack and writes no memory.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n)) ["s2n_atomic_flag_test"];;

let S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!flag v pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_atomic_flag_test) /\
               read X30 s = returnaddress /\
               read X0 s = flag /\
               read (memory :> bytes32 flag) s = v)
          (\s. read PC s = returnaddress /\
               read X0 s = (if v = word 0 then word 0 else word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
