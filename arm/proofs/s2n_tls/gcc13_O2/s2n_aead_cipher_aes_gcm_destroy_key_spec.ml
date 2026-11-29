(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_aead_cipher_aes_gcm_destroy_key(key) in the image, the destroy_key    *)
(* function of the AES-GCM ciphers of s2n-tls, for the struct                *)
(* s2n_session_key at key (see s2n_session_key_alloc_spec.ml): if key is     *)
(* NULL the error S2N_ERR_NULL is reported and the result is -1; otherwise   *)
(* EVP_AEAD_CTX_cleanup is called through the PLT for the AEAD context actx  *)
(* of the key (the pointer at s2n_session_key__evp_aead_ctx, offset 8),      *)
(* which must be an AEAD context, and the result is 0: actx is a context     *)
(* with no algorithm (its key is gone), and the other objects of AWS-LC are  *)
(* unchanged (crypto_aead_contracts.ml, whose contract of                    *)
(* EVP_AEAD_CTX_cleanup is a hypothesis). The function uses 16 bytes of     *)
(* stack for its frame and EVP_AEAD_CTX_cleanup sk bytes below it; it writes *)
(* s2n-tls's thread-local block only for a NULL key, and AWS-LC's region     *)
(* only for another one.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_aead_cipher_aes_gcm_destroy_key"; "got_EVP_AEAD_CTX_cleanup";
   "s2n_session_key__evp_aead_ctx"; "S2N_ERR_NULL"];;

let S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key actx m pc returnaddress stackpointer tga clf sk ka kl
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_aead_ctx_cleanup_contract clf ea el ev sk ka kl aeadv blkv cipv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(key = word 0)
      ==> ~(aeadv m actx = NONE) /\
          nonoverlapping (key,16)
                         (word_sub stackpointer (word(sk + 16)),sk + 16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_aead_cipher_aes_gcm_destroy_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key /\
               read (memory :> bytes64(word_add key (word 8))) s = actx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_cleanup)))
                    s = clf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if key = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       aeadv m' actx = SOME(0,[]) /\
                       aead_frame aeadv blkv cipv ko m {actx} {} {} m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if key = word 0 then
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16);
                         memory :> bytes(tlsb,libs2n_tls_size)]
            else
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                         sk + 16);
                         memory :> bytes(ka,kl)]))`;;

let S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
