(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_aead_chacha20_poly1305_destroy_key(key) in the image, the             *)
(* destroy_key function of the ChaCha20-Poly1305 ciphers of s2n-tls, for the *)
(* struct s2n_session_key at key (see s2n_session_key_alloc_spec.ml):        *)
(* EVP_AEAD_CTX_cleanup is called through the PLT for the AEAD context actx  *)
(* of the key (the pointer at s2n_session_key__evp_aead_ctx, offset 8),      *)
(* which must be an AEAD context, and the result is 0: actx is a context     *)
(* with no algorithm (its key is gone), and the other objects of AWS-LC are  *)
(* unchanged (crypto_aead_contracts.ml, whose contract of                    *)
(* EVP_AEAD_CTX_cleanup is a hypothesis). Unlike its AES-GCM counterpart the *)
(* code does not test key for NULL, so the statement assumes that it is      *)
(* not. It reports no errors. The function uses 16 bytes of stack for its    *)
(* frame and EVP_AEAD_CTX_cleanup sk bytes below it.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_aead_chacha20_poly1305_destroy_key"; "got_EVP_AEAD_CTX_cleanup";
   "s2n_session_key__evp_aead_ctx"];;

let S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key actx m pc returnaddress stackpointer clf sk ka kl
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     evp_aead_ctx_cleanup_contract clf ea el ev sk ka kl aeadv blkv cipv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; key,16] /\
     ~(aeadv m actx = NONE) /\ ~(key = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_aead_chacha20_poly1305_destroy_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key /\
               read (memory :> bytes64(word_add key (word 8))) s = actx /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_cleanup)))
                    s = clf /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    aeadv m' actx = SOME(0,[]) /\
                    aead_frame aeadv blkv cipv ko m {actx} {} {} m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16);
                      memory :> bytes(ka,kl)])`;;

let S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
