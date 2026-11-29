(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ecc_evp_generate_ephemeral_key(params) in the image: the generation   *)
(* of the ephemeral key pair of an ECDHE key exchange (in TLS 1.3 the        *)
(* private key behind the key_exchange of a KeyShareEntry, RFC 8446,         *)
(* 4.2.8) for the struct s2n_ecc_evp_params at params (the curve at 0 and    *)
(* the key pointer pk0 at 8). If the curve is NULL the error S2N_ERR_NULL is *)
(* reported; if the key pointer is not NULL (a key exists already), or the   *)
(* generation function of the curve (the pointer gk at offset 24 of the      *)
(* struct s2n_ecc_named_curve) is NULL, the error S2N_ERR_ECDHE_GEN_KEY is   *)
(* reported; the result is then -1, and nothing else changes. Otherwise gk   *)
(* is called with the curve and the address of the key pointer, and the      *)
(* result is that of the call if it is 0 and the key pointer is then not     *)
(* NULL, and otherwise -1 with the error S2N_ERR_ECDHE_GEN_KEY.              *)
(*                                                                           *)
(* The statement covers the generation functions of s2n-tls's curves:        *)
(* s2n_ecc_evp_generate_key_x25519 (X25519) and                              *)
(* s2n_ecc_evp_generate_key_nist_curves (the NIST curves), whose theorems    *)
(* give their behaviour (they take the curve's libcrypto_nid nid at offset   *)
(* 4 as the group): with pk the key pointer after the call, the result is 0  *)
(* if pk is a new key pair of the group val nid (with a private key k chosen *)
(* by the generator), and otherwise -1, with pk NULL or a new key that the   *)
(* failed generation left. No other object of AWS-LC changes (evp_kex_frame  *)
(* at pk). The function uses 32 bytes of stack for its frame and, below it,  *)
(* the stack of the generation function (up to sk + 64 bytes). The struct    *)
(* at params does not contain the address 0.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_key_x25519_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_key_nist_curves_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ecc_evp_generate_ephemeral_key"; "s2n_ecc_evp_generate_key_x25519";
   "s2n_ecc_evp_generate_key_nist_curves"; "S2N_ERR_NULL";
   "S2N_ERR_ECDHE_GEN_KEY"];;

let S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!params curve pk0 gk nid m pc returnaddress stackpointer tga cnf pif scf
   pgf cxf kif kgf pff cff sk ka kl (kv:num->int64->kex_obj option)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract kif ea el ev sk ka kl kv ko /\
     evp_pkey_keygen_contract kgf ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     ~(params = word 0) /\
     (~(curve = word 0) /\ pk0 = word 0 /\ ~(gk = word 0)
      ==> gk = word(pc + s2n_ecc_evp_generate_key_x25519) \/
          gk = word(pc + s2n_ecc_evp_generate_key_nist_curves)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (params,16))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 96)),sk + 96;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     (~(curve = word 0)
      ==> ALL (nonoverlapping (curve,32))
           [word_sub stackpointer (word(sk + 96)),sk + 96; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ecc_evp_generate_ephemeral_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes64 params) s = curve /\
               read (memory :> bytes64(word_add params (word 8))) s = pk0 /\
               (~(curve = word 0)
                ==> read (memory :> bytes32(word_add curve (word 4))) s =
                    nid /\
                    read (memory :> bytes64(word_add curve (word 24))) s =
                    gk) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s =
               cnf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid)))
                    s = scf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s =
               pgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_keygen_init))) s = kif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_keygen))) s =
               kgf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if curve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if ~(pk0 = word 0) \/ gk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ECDHE_GEN_KEY /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  ?pk m'. read (memory :> bytes64
                                 (word_add params (word 8))) s = pk /\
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
                                       (word_add tlsb (word tls_s2n_errno)))
                                     s = word S2N_ERR_ECDHE_GEN_KEY)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add params (word 8),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
