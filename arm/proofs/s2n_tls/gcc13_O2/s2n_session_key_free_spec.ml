(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_session_key_free(key) in the image, for the struct s2n_session_key at *)
(* key (see s2n_session_key_alloc_spec.ml) with the cipher context cc at     *)
(* offset 0 and the AEAD context ac at offset 8: if cc is not NULL,          *)
(* EVP_CIPHER_CTX_free(cc) is called through the PLT and offset 0 becomes    *)
(* NULL; if ac is not NULL, EVP_AEAD_CTX_free(ac) is called and offset 8     *)
(* becomes NULL; the result is 0. A non-NULL cc must be a cipher context,    *)
(* and a non-NULL ac an AEAD context in a block of OPENSSL_malloc (as        *)
(* s2n_session_key_alloc makes them); afterwards they are gone and the       *)
(* other objects of AWS-LC are unchanged (crypto_aead_contracts.ml, whose    *)
(* contracts are hypotheses). The function reports no errors. The code reads *)
(* the fields without checking that key is not NULL, so the statement        *)
(* assumes that. It uses 32 bytes of stack for its frame, and the AWS-LC     *)
(* functions sk bytes below it.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_session_key_free"; "got_EVP_CIPHER_CTX_free"; "got_EVP_AEAD_CTX_free";
   "s2n_session_key__evp_cipher_ctx"; "s2n_session_key__evp_aead_ctx"];;

let S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key cc ac m pc returnaddress stackpointer cff aff sk ka kl
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (key,16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32; ea,el; ka,kl] /\
     (~(cc = word 0) ==> ~(cipv m cc = NONE)) /\
     (~(ac = word 0) ==> ~(aeadv m ac = NONE) /\ ~(blkv m ac = NONE)) /\
     ~(key = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_session_key_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = key /\
               read (memory :> bytes64 key) s = cc /\
               read (memory :> bytes64(word_add key (word 8))) s = ac /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64 key) s = word 0 /\
               read (memory :> bytes64(word_add key (word 8))) s = word 0 /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    (~(cc = word 0) ==> cipv m' cc = NONE) /\
                    (~(ac = word 0)
                     ==> aeadv m' ac = NONE /\ blkv m' ac = NONE) /\
                    aead_frame aeadv blkv cipv ko m {ac} {ac} {cc} m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(key,16);
                      memory :> bytes(ka,kl)])`;;

let S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
