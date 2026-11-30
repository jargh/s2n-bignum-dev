(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_evp_kem_encapsulate(kem, ct, ss, pk) in the image: the encapsulation  *)
(* of the KEM of the struct s2n_kem at kem (its libcrypto NID nid at 8, the  *)
(* 16-bit lengths of the public key, the shared secret and the ciphertext    *)
(* pklen, sslen and ctlen at 14, 18 and 20) for the raw public key pkb, the  *)
(* pklen bytes at pk, into the buffers ct (ctlen bytes) and ss (sslen        *)
(* bytes). In TLS 1.3 with a KEM group this is the server's side of the key  *)
(* exchange: ct is sent in the key_exchange of the server's KeyShareEntry    *)
(* (RFC 8446, 4.2.8) and ss is the KEM part of the shared secret.            *)
(*                                                                           *)
(* If kem is NULL the error S2N_ERR_NULL is reported, and if nid is 0 the    *)
(* error S2N_ERR_UNIMPLEMENTED; the result is then -1 and AWS-LC's region is *)
(* unchanged. Otherwise the AWS-LC functions are called through the PLT,     *)
(* with the contracts of crypto_kex_contracts.ml and crypto_kem_contracts.ml *)
(* (kct and kss are the ciphertext and the secret of the abstract KEM): a    *)
(* key is made from the public key (EVP_PKEY_kem_new_raw_public_key), a      *)
(* context for it (EVP_PKEY_CTX_new), and EVP_PKEY_encapsulate writes the    *)
(* ciphertext and the secret, with the buffer sizes ctlen and sslen, and     *)
(* their lengths, which the code checks against ctlen and sslen; the context *)
(* and the key are freed (EVP_PKEY_CTX_free and EVP_PKEY_free) on every path *)
(* where they were made. If an AWS-LC function fails the error S2N_ERR_NULL  *)
(* or S2N_ERR_PQ_CRYPTO is reported, and for other lengths S2N_ERR_SAFETY    *)
(* (the statement does not say which); the result is then -1. Otherwise the  *)
(* result is 0, and for some randomness x the ctlen bytes at ct are the      *)
(* ciphertext kct (val nid) pkb x and the sslen bytes at ss the secret       *)
(* kss (val nid) pkb x, of those lengths. No object of AWS-LC changes        *)
(* (evp_kex_frame at NULL), on every path.                                   *)
(*                                                                           *)
(* The statement assumes, for a kem that is not NULL, that ct and ss are not *)
(* NULL (as for the caller, s2n_kem_encapsulate) and that the struct, the    *)
(* public key and the two buffers are apart from what the function and its   *)
(* callees write. It uses 80 bytes of stack for its frame and, below it, the *)
(* sk bytes that the AWS-LC functions may use.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kem_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_evp_kem_encapsulate"; "got_EVP_PKEY_kem_new_raw_public_key";
   "got_EVP_PKEY_CTX_new"; "got_EVP_PKEY_encapsulate";
   "got_EVP_PKEY_CTX_free"; "got_EVP_PKEY_free"; "libs2n_data";
   "libs2n_data_size"; "s2n_kem__kem_nid"; "s2n_kem__public_key_length";
   "s2n_kem__shared_secret_key_length"; "s2n_kem__ciphertext_length";
   "S2N_ERR_NULL"; "S2N_ERR_UNIMPLEMENTED"];;

let () = assert (layout "s2n_kem__kem_nid" = 8 &&
                 layout "s2n_kem__public_key_length" = 14 &&
                 layout "s2n_kem__shared_secret_key_length" = 18 &&
                 layout "s2n_kem__ciphertext_length" = 20);;

let S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!kem ct ss pk nid pklen sslen ctlen pkb m pc returnaddress stackpointer
   tga nrf cxf enf cff pff sk ka kl (kv:num->int64->kex_obj option)
   (ko:num->K) (kct:num->byte list->num->byte list)
   (kss:num->byte list->num->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_kem_new_raw_public_key_contract nrf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_encapsulate_contract enf ea el ev sk ka kl kv ko kct kss /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(kem = word 0)
      ==> ~(ct = word 0) /\ ~(ss = word 0) /\
          ALL (nonoverlapping (kem,24))
           [word_sub stackpointer (word(sk + 80)),sk + 80;
            tlsb,libs2n_tls_size; ka,kl; ct,val ctlen; ss,val sslen] /\
          nonoverlapping (pk,val pklen) (word_sub stackpointer (word 80),80) /\
          ALL (nonoverlapping (ct,val ctlen))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 80)),sk + 80;
            tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ALL (nonoverlapping (ss,val sslen))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 80)),sk + 80;
            tlsb,libs2n_tls_size; ea,el; ka,kl; ct,val ctlen])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_evp_kem_encapsulate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [kem; ct; ss; pk] s /\
               (~(kem = word 0)
                ==> read (memory :> bytes32(word_add kem
                           (word s2n_kem__kem_nid))) s = nid /\
                    read (memory :> bytes16(word_add kem
                           (word s2n_kem__public_key_length))) s = pklen /\
                    read (memory :> bytes16(word_add kem
                           (word s2n_kem__shared_secret_key_length))) s =
                    sslen /\
                    read (memory :> bytes16(word_add kem
                           (word s2n_kem__ciphertext_length))) s = ctlen /\
                    read (memory :> bytelist(pk,val pklen)) s = pkb) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_kem_new_raw_public_key))) s =
               nrf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_encapsulate))) s = enf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if kem = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if nid = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNIMPLEMENTED /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m (word 0) m' /\
                       (if read X0 s = word 0
                        then ?x. LENGTH(kct (val nid) pkb x) = val ctlen /\
                                 LENGTH(kss (val nid) pkb x) = val sslen /\
                                 read (memory :> bytelist(ct,val ctlen)) s =
                                 kct (val nid) pkb x /\
                                 read (memory :> bytelist(ss,val sslen)) s =
                                 kss (val nid) pkb x
                        else read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80);
                      memory :> bytes(ct,val ctlen);
                      memory :> bytes(ss,val sslen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
