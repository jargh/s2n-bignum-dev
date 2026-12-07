(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stream_cipher_null_destroy_key(key) in the image: the destroy_key     *)
(* function of the null cipher (the cipher of the cipher suite that a        *)
(* connection has before the handshake gives it a real one), whose session   *)
(* keys hold no cipher context. It returns 0 and does nothing else: its     *)
(* argument is not read, it uses no stack and writes no memory.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_stream_cipher_null_destroy_key");;

let S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stream_cipher_null_destroy_key) /\
               read X30 s = returnaddress)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
