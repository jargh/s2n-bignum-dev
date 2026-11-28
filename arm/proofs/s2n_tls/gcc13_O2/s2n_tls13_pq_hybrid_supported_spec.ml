(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_pq_hybrid_supported(conn) in the image: whether a hybrid        *)
(* (post-quantum) key exchange group has been negotiated for the struct      *)
(* s2n_connection at conn: the result is 1 if the server's KEM group kg (the *)
(* pointer at s2n_kgn_kem_group, the field                                   *)
(* kex_params.server_kem_group_params.kem_group, named in                    *)
(* s2n_connection_get_kem_group_name_spec.ml) is not NULL, and 0 if it is    *)
(* NULL. The code reads the pointer without testing conn. The function uses  *)
(* no stack and writes no memory.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_group_name_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_pq_hybrid_supported"; "s2n_kgn_kem_group"];;

let S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn kg pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_pq_hybrid_supported) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kgn_kem_group))) s = kg)
          (\s. read PC s = returnaddress /\
               read X0 s = (if kg = word 0 then word 0 else word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
