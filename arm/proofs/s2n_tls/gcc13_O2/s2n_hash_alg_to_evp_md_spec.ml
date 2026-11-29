(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_hash_alg_to_evp_md(alg) in the image: the AWS-LC object (EVP_MD) of   *)
(* the hash algorithm alg, a 32-bit s2n_hash_algorithm, from the table       *)
(* data_s2n_evp_mds of nine 64-bit pointers in the library's writable data.  *)
(* For alg at most 8 the result is the entry alg of the table; otherwise the *)
(* error S2N_ERR_SAFETY is reported (the debug information is set and        *)
(* s2n_calculate_stacktrace is called) and the result is NULL.               *)
(*                                                                           *)
(* s2n_hash_algorithms_init fills the entries 1 to 8 with the objects that   *)
(* AWS-LC's functions EVP_md5, EVP_sha1, EVP_sha224, EVP_sha256,             *)
(* EVP_sha384, EVP_sha512, EVP_md5_sha1 and EVP_shake256 return, and the     *)
(* entry 0 (S2N_HASH_NONE) stays NULL, as the table is zero-initialized. The *)
(* statement has these contents as a precondition, for the addresses mds a   *)
(* of the objects of the algorithms a (as in crypto_contracts.ml):           *)
(* s2n_evp_mds_gcc13_O2 mds below. The function uses 16 bytes of stack and   *)
(* writes the thread-local variables only on its error path.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_hash_alg_to_evp_md"; "data_s2n_evp_mds"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The contents of the table data_s2n_evp_mds: NULL for S2N_HASH_NONE, then  *)
(* the objects of the algorithms 1 to 8.                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_evp_mds_gcc13_O2 = new_definition
 `s2n_evp_mds_gcc13_O2 (mds:num->int64) =
    num_of_wordlist [word 0:int64; mds 1; mds 2; mds 3; mds 4; mds 5;
                     mds 6; mds 7; mds 8]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg mds pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_alg_to_evp_md) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds)
          (\s. read PC s = returnaddress /\
               (if 8 < val alg then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = (if val alg = 0 then word 0 else mds(val alg))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if 8 < val alg
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 16),16);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [X18]))`;;

let S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
