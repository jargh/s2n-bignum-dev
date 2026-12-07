(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_atomic_flag_clear(flag) in the image: clears the struct               *)
(* s2n_atomic_flag at flag (its 32-bit field val, as for the flags           *)
(* read_closed and write_closed of s2n_connection and the pending key update *)
(* request of the connection, which s2n_atomic_flag_set sets to 1) by a      *)
(* 32-bit store of 0. It uses no stack and writes no other memory.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n)) ["s2n_atomic_flag_clear"];;

let S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!flag pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     nonoverlapping (flag,4) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_atomic_flag_clear) /\
               read X30 s = returnaddress /\
               read X0 s = flag)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes32 flag) s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(flag,4)])`;;

let S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
