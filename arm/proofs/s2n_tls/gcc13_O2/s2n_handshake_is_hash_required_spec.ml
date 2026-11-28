(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_is_hash_required(handshake, hash_alg) in the image: whether *)
(* the hash algorithm hash_alg (a 32-bit enumeration value) is required for  *)
(* the transcript of the struct s2n_handshake at handshake: the result is    *)
(* the byte b of the array of flags at s2n_handshake__required_hash_algs (9  *)
(* bytes, one per algorithm) at the index hash_alg, zero-extended. The code  *)
(* does not check the index, so the statement gives the byte at that offset  *)
(* for any value of hash_alg. The function uses no stack and writes no       *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_is_hash_required"; "s2n_handshake__required_hash_algs"];;

let S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!handshake hash_alg b pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_is_hash_required) /\
               read X30 s = returnaddress /\
               read X0 s = handshake /\ read W1 s = hash_alg /\
               read (memory :> bytes8(word_add handshake
                      (word(s2n_handshake__required_hash_algs +
                            val(hash_alg:int32))))) s = b)
          (\s. read PC s = returnaddress /\ read X0 s = word_zx(b:byte))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
