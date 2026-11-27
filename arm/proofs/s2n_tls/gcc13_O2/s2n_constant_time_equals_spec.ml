(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_constant_time_equals(a, b, len) in the image: whether the len bytes   *)
(* at a and the len bytes at b are the same, for a 32-bit unsigned len. The  *)
(* result is 1 (true) if len is 0, and otherwise 1 if neither a nor b is     *)
(* NULL and the bytes are equal, and 0 (false) if not. The code reads all    *)
(* the len bytes from each pointer, or len times the byte data_standin of    *)
(* the library's writable data in place of a NULL pointer, and ORs the XORs  *)
(* of the pairs of bytes into an accumulator that starts at 1 if a pointer   *)
(* is NULL and at 0 otherwise, so that the sequence of its instructions does *)
(* not depend on the contents (the statement is about the result, not the    *)
(* timing). It uses no stack and writes no memory.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a b len la lb pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_constant_time_equals) /\
               read X30 s = returnaddress /\
               read X0 s = a /\ read X1 s = b /\ read W2 s = len /\
               read (memory :> bytelist(a,val len)) s = la /\
               read (memory :> bytelist(b,val len)) s = lb)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if len = word 0 \/ ~(a = word 0) /\ ~(b = word 0) /\ la = lb
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
