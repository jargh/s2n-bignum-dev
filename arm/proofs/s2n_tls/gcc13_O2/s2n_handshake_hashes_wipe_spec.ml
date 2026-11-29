(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_hashes_wipe(hashes) in the image resets the eight hash      *)
(* states of the struct s2n_handshake_hashes at hs with s2n_hash_reset (see  *)
(* s2n_hash_reset_spec.ml), in the order MD5, SHA-1, SHA-224, SHA-256,       *)
(* SHA-384, SHA-512, MD5_SHA1 and the workspace, and stops at the first that *)
(* fails, with the result -1; otherwise the result is 0. If hs is NULL the   *)
(* error S2N_ERR_NULL is reported and the result is -1.                      *)
(*                                                                           *)
(* With the handshake hashes as in s2n_handshake_hashes_new_spec.ml, on      *)
(* success each state keeps its algorithm and context and has absorbed no    *)
(* bytes, the workspace being ready again, and the contexts other than the   *)
(* eight of the hashes keep their relations. A reset fails in AWS-LC         *)
(* (S2N_ERR_HASH_WIPE_FAILED or S2N_ERR_HASH_INIT_FAILED), or for the        *)
(* workspace if AWS-LC has no object for its algorithm                       *)
(* (S2N_ERR_HASH_INVALID_ALGORITHM); then the eight contexts are still       *)
(* contexts (s2n_handshake_hashes_live_gcc13_O2, so that the hashes can be   *)
(* freed) and the other contexts keep their relations. The bytes of          *)
(* transcript_hash_digest do not change.                                     *)
(*                                                                           *)
(* The statement has the relocated slots of the reset and init functions in  *)
(* the table data_s2n_evp_hash, the table data_s2n_evp_mds and the contracts *)
(* of EVP_MD_CTX_reset and EVP_DigestInit_ex as preconditions. The function  *)
(* uses 32 bytes of stack for its frame, and s2n_hash_reset sk + 80 below    *)
(* it.                                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_hashes_wipe"; "s2n_hash_reset"; "s2n_evp_hash_reset";
   "s2n_evp_hash_init"; "data_s2n_evp_hash"; "data_s2n_evp_mds";
   "s2n_hash__reset"; "s2n_hash__init"; "got_EVP_MD_CTX_reset";
   "got_EVP_DigestInit_ex"; "s2n_handshake_hashes__hash_workspace";
   "S2N_ERR_NULL"; "S2N_ERR_HASH_WIPE_FAILED"; "S2N_ERR_HASH_INIT_FAILED";
   "S2N_ERR_HASH_INVALID_ALGORITHM"];;

let S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!hs ctx bss wa wr mds m pc returnaddress stackpointer tga rsf dif sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(hs = word 0)
      ==> ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 112)),sk + 112;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          val hs + s2n_handshake_hashes_size <= 2 EXP 64)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_hashes_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = hs /\
               (~(hs = word 0)
                ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss
                      wa wr s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if hs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  (read X0 s = word 0 /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                          (\a. []) wa T s /\
                        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                          (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m') \/
                  (read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_WIPE_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_INIT_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_INVALID_ALGORITHM) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_handshake_hashes_live_gcc13_O2 pc mdr m' hs ctx
                          s /\
                        s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                          (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           (if hs = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(hs,392);
                            memory :> bytes(word_add hs
                              (word s2n_handshake_hashes__hash_workspace),
                              56);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
