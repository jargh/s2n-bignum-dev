(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_generate_key_x25519(curve, pp) in the image: the generation   *)
(* of a key pair for the curve at curve (a struct s2n_ecc_named_curve, whose *)
(* libcrypto_nid nid is read at offset 4; it is 948, X25519, for the curve   *)
(* that uses this function) into the key pointer at pp, with AWS-LC's        *)
(* EVP_PKEY functions, called through the PLT with the contracts of          *)
(* crypto_kex_contracts.ml: a context for the key type nid                   *)
(* (EVP_PKEY_CTX_new_id), initialized for key generation                     *)
(* (EVP_PKEY_keygen_init), generates the key (EVP_PKEY_keygen, which stores  *)
(* it at pp), and the context is freed (EVP_PKEY_CTX_free) on every path     *)
(* where it was made.                                                        *)
(*                                                                           *)
(* The result is 0 if all three calls succeed (the code checks after the     *)
(* generation that pp is not NULL, which the statement assumes); the key pk  *)
(* at pp is then a new key pair of the group val nid, with a private key k   *)
(* chosen by the generator. Otherwise the error S2N_ERR_ECDHE_GEN_KEY is     *)
(* reported and the result is -1; pk is then NULL or a new key that the      *)
(* failed generation left there. The statement assumes that the key pointer  *)
(* at pp is NULL on entry (as for the parameters of the callers). No other   *)
(* object of AWS-LC changes (evp_kex_frame at pk). The function uses 48      *)
(* bytes of stack for its frame and, below it, the sk bytes that the AWS-LC  *)
(* functions may use; the 32 bytes of the curve are apart from the stack.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_generate_key_x25519"; "got_EVP_PKEY_CTX_new_id";
   "got_EVP_PKEY_keygen_init"; "got_EVP_PKEY_keygen";
   "got_EVP_PKEY_CTX_free"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_ECDHE_GEN_KEY"];;

let S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!curve pp nid m pc returnaddress stackpointer tga cnf kif kgf cff sk ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     ~(pp = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (pp,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 48)),sk + 48;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     nonoverlapping (curve,32) (word_sub stackpointer (word(sk + 48)),sk + 48)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_generate_key_x25519) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = curve /\ read X1 s = pp /\
               read (memory :> bytes32(word_add curve (word 4))) s = nid /\
               read (memory :> bytes64 pp) s = word 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
               kgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?pk m'. read (memory :> bytes64 pp) s = pk /\
                       read (memory :> bytes(ka,kl)) s = m' /\
                       evp_kex_frame kv ko m pk m' /\
                       (~(pk = word 0)
                        ==> kv m pk = NONE /\
                            ?v. kv m' pk = SOME(Kex_pkey v)) /\
                       (if read X0 s = word 0
                        then ~(pk = word 0) /\
                             ?k. kv m' pk =
                                 SOME(Kex_pkey(Evp_pkey_pair (val nid) k))
                        else read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_ECDHE_GEN_KEY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(pp,8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
