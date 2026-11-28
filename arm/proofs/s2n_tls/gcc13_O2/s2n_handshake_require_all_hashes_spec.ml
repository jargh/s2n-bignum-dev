(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_require_all_hashes(handshake) in the image: makes all the   *)
(* hash algorithms required for the transcript of the struct s2n_handshake   *)
(* at handshake: each of the 9 flags of the array at                         *)
(* s2n_handshake__required_hash_algs becomes 1 (true), i.e. the 9 bytes      *)
(* there become 01 01 01 01 01 01 01 01 01 (stored as 8 bytes and 1 byte     *)
(* from a vector register), and the result is 0. It uses no stack and writes *)
(* no other memory.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_require_all_hashes"; "s2n_handshake__required_hash_algs";
   "s2n_handshake__required_hash_algs_size"];;

let () = assert (layout "s2n_handshake__required_hash_algs_size" = 9);;

let S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!handshake pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     nonoverlapping (word_add handshake
                       (word s2n_handshake__required_hash_algs),
                     s2n_handshake__required_hash_algs_size)
                    (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_require_all_hashes) /\
               read X30 s = returnaddress /\
               read X0 s = handshake)
          (\s. read PC s = returnaddress /\ read X0 s = word 0 /\
               read (memory :> bytes(word_add handshake
                       (word s2n_handshake__required_hash_algs),
                     s2n_handshake__required_hash_algs_size)) s =
               0x010101010101010101)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_add handshake
                       (word s2n_handshake__required_hash_algs),
                     s2n_handshake__required_hash_algs_size)])`;;

let S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
