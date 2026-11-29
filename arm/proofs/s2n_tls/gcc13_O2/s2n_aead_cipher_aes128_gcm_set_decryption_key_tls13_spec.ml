(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13(key, in) in the       *)
(* image, the set_decryption_key function of s2n-tls's cipher for the TLS    *)
(* 1.3 suite TLS_AES_128_GCM_SHA256, for the struct s2n_session_key at key   *)
(* (see s2n_session_key_alloc_spec.ml) and the struct s2n_blob at in (the    *)
(* data pointer kdata at offset 0 and the 32-bit size ksize at offset 8):    *)
(*                                                                           *)
(*  - if key or in is NULL the error S2N_ERR_NULL is reported and the result *)
(*    is -1;                                                                 *)
(*  - if ksize is not 16 the error S2N_ERR_SAFETY is reported and the result *)
(*    is -1;                                                                 *)
(*  - otherwise EVP_aead_aes_128_gcm_tls13 gives the object aeads 5 of the   *)
(*    algorithm 5 (AES-128-GCM with the nonce checks for TLS 1.3, in the     *)
(*    numbering of crypto_aead_contracts.ml), and                            *)
(*    EVP_AEAD_CTX_init(actx, aeads 5, kdata, 16, 16, NULL) is called for    *)
(*    the AEAD context actx of the key (the pointer at                       *)
(*    s2n_session_key__evp_aead_ctx, offset 8), which must have no           *)
(*    algorithm: if it returns 1 the result is 0 and the session key         *)
(*    represents (5,kb), with kb the 16 bytes of the key at kdata, i.e. actx *)
(*    is an AEAD context with the algorithm 5 and the key kb; otherwise the  *)
(*    error S2N_ERR_KEY_INIT is reported and the result is -1. In both cases *)
(*    actx is still a context and the other objects of AWS-LC are            *)
(*    unchanged.                                                             *)
(*                                                                           *)
(* The AWS-LC functions are abstract (crypto_aead_contracts.ml, whose        *)
(* contracts are hypotheses). Its code is the same as that of                *)
(* s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13 (both call            *)
(* EVP_AEAD_CTX_init, which sets the key for both directions). The function  *)
(* uses 32 bytes of stack for its frame, and the AWS-LC functions sk bytes   *)
(* below it.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13";
   "got_EVP_aead_aes_128_gcm_tls13"; "got_EVP_AEAD_CTX_init";
   "s2n_session_key__evp_aead_ctx"; "s2n_blob__data"; "s2n_blob__size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_KEY_INIT"];;

let () = assert (layout "s2n_blob__data" = 0 && layout "s2n_blob__size" = 8);;

let S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key inb actx kdata ksize kb m pc returnaddress stackpointer tga agf itf
   sk ka kl (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (aeads:num->int64) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_aead_contract agf ea el ev sk ka kl aeadv blkv cipv ko
                       (aeads 5) /\
     evp_aead_ctx_init_contract itf ea el ev sk ka kl aeadv blkv cipv ko
                                aeads /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(key = word 0) /\ ~(inb = word 0)
      ==> nonoverlapping (key,16)
                         (word_sub stackpointer (word(sk + 32)),sk + 32) /\
          ALL (nonoverlapping (inb,24))
              [word_sub stackpointer (word(sk + 32)),sk + 32; ka,kl]) /\
     (~(key = word 0) /\ ~(inb = word 0) /\ ksize = word 16
      ==> aeadv m actx = SOME(0,[]) /\
          ALL (nonoverlapping (kdata,16))
              [word_sub stackpointer (word(sk + 32)),sk + 32; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc +
                    s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key /\ read X1 s = inb /\
               read (memory :> bytes64(word_add key (word 8))) s = actx /\
               read (memory :> bytes64 inb) s = kdata /\
               read (memory :> bytes32(word_add inb (word 8))) s = ksize /\
               read (memory :> bytelist(kdata,16)) s = kb /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_aes_128_gcm_tls13))) s = agf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_init))) s =
               itf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if key = word 0 \/ inb = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(ksize = word 16) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       ~(aeadv m' actx = NONE) /\
                       aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                       (read X0 s = word 0 /\ aeadv m' actx = SOME(5,kb) \/
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_KEY_INIT)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
