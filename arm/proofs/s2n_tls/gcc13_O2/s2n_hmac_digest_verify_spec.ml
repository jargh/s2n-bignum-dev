(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hmac_digest_verify(a, b, len) in the image: whether the len bytes la  *)
(* at a and the len bytes lb at b are the same, for a 32-bit unsigned len,   *)
(* by s2n_constant_time_equals (see s2n_constant_time_equals_spec.ml, which  *)
(* reads all the bytes whatever their values): the result is 0 if len is 0,  *)
(* or neither a nor b is NULL and the bytes are equal, and -1 otherwise (the *)
(* boolean result of s2n_constant_time_equals minus 1). The function uses 16 *)
(* bytes of stack for its frame (disjoint from the bytes compared) and       *)
(* writes no other memory.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hmac_digest_verify"; "s2n_constant_time_equals"];;

let S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a b len la lb pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; a,val len; b,val len]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hmac_digest_verify) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = a /\ read X1 s = b /\ read W2 s = len /\
               read (memory :> bytelist(a,val len)) s = la /\
               read (memory :> bytelist(b,val len)) s = lb)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if len = word 0 \/ ~(a = word 0) /\ ~(b = word 0) /\ la = lb
                then word 0 else word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
