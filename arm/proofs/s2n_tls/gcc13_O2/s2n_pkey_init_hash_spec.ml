(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_init_hash(pkey, sig_alg, state) in the image: for the 32-bit     *)
(* s2n_signature_algorithm sig_alg, the struct s2n_pkey at pkey (as in       *)
(* s2n_pkey_evp_size_spec.ml) and the struct s2n_hash_state at st, the       *)
(* preparation of the hash state for a signature with the key. For every     *)
(* algorithm other than ML-DSA (226) it does nothing and returns 0; for      *)
(* ML-DSA it calls s2n_mldsa_init_mu_hash(state, pkey) and returns 0 if that *)
(* returns 0 and -1 otherwise.                                               *)
(*                                                                           *)
(* s2n_mldsa_init_mu_hash is not verified here: its behaviour is the         *)
(* contract hypothesis s2n_mldsa_init_mu_hash_contract_gcc13_O2 below. From  *)
(* its code, it checks the pointers and that the state has absorbed nothing, *)
(* gets the raw public key of the AWS-LC key (EVP_PKEY_get_raw_public_key),  *)
(* digests it into 64 bytes tr with the state, resets the state and absorbs  *)
(* tr and two zero bytes, the prefix of the message representative mu of     *)
(* ML-DSA (FIPS 204) for an empty context string. The contract abstracts     *)
(* that prefix as mup alg k for the algorithm alg of the state and the key k *)
(* of the AWS-LC key: from a ready state that has absorbed nothing, the      *)
(* result is 0 with the state consistent with (alg, mup alg k, ready), or -1 *)
(* with the implementation and the context of the state kept and the context *)
(* still a context; the other digest contexts keep their relations and the   *)
(* other objects of AWS-LC do not change (evp_md_ctx_frame). Its             *)
(* preconditions are the slots of the image that its callees read (those of  *)
(* the hash functions as in their specs, and those of memset and             *)
(* EVP_PKEY_get_raw_public_key), so that it can be discharged from a proof   *)
(* of the function with the contracts of these AWS-LC functions. It uses     *)
(* 2720 bytes of stack for its frame and 96 + sk below it.                   *)
(*                                                                           *)
(* The statement assumes, for ML-DSA, that pkey and the state are not NULL,  *)
(* nor is the AWS-LC key epk of pkey (with the key k), and that the state is *)
(* ready and has absorbed nothing (as after s2n_hash_init). It uses 16 bytes *)
(* of stack for its frame on that path, and the callee sk + 2816 below it.   *)
(*                                                                           *)
(* The contract of s2n_mldsa_init_mu_hash is assumed only when sig_alg is    *)
(* 226 (ML-DSA, the one algorithm for which the function calls it): the      *)
(* antecedent of the statement is val sig_alg = 226 ==> contract. For any    *)
(* other algorithm the statement needs no contract, so that a caller that    *)
(* knows that its algorithm is not ML-DSA (the signature scheme chosen from  *)
(* the security policy) does not depend on a function not verified here.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_init_hash"; "s2n_mldsa_init_mu_hash"; "data_s2n_evp_hash";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__reset";
   "s2n_hash__init"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "s2n_evp_hash_reset"; "s2n_evp_hash_init"; "data_s2n_evp_mds";
   "got_memset"; "got_EVP_PKEY_get_raw_public_key"; "got_EVP_MD_CTX_md";
   "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_reset";
   "got_EVP_DigestInit_ex"];;

(* ------------------------------------------------------------------------- *)
(* The slots of the image that s2n_mldsa_init_mu_hash and its callees read:  *)
(* the functions of AWS-LC in the GOT (memset, EVP_PKEY_get_raw_public_key,  *)
(* and those of the hash functions), the functions of the implementation     *)
(* s2n_evp_hash and the table of the digests of AWS-LC.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_mldsa_init_mu_hash_env_gcc13_O2 = new_definition
 `s2n_mldsa_init_mu_hash_env_gcc13_O2 (pc:num) (mds:num->int64)
    (msf:int64) (grf:int64) (mdf:int64) (duf:int64) (szf:int64)
    (fnf:int64) (xff:int64) (rsf:int64) (dif:int64) (s:armstate) <=>
    read (memory :> bytes64
           (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
    word(pc + s2n_evp_hash_update) /\
    read (memory :> bytes64
           (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
    word(pc + s2n_evp_hash_digest) /\
    read (memory :> bytes64
           (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
    word(pc + s2n_evp_hash_reset) /\
    read (memory :> bytes64
           (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
    word(pc + s2n_evp_hash_init) /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
    s2n_evp_mds_gcc13_O2 mds /\
    read (memory :> bytes64(word(pc + got_memset))) s = msf /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_get_raw_public_key))) s =
    grf /\
    read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s = mdf /\
    read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s = duf /\
    read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s = szf /\
    read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s = fnf /\
    read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s = xff /\
    read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s = rsf /\
    read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s = dif`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_mldsa_init_mu_hash(state, pkey).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_mldsa_init_mu_hash_contract_gcc13_O2 = new_definition
 `s2n_mldsa_init_mu_hash_contract_gcc13_O2 (pc:num) (mds:num->int64)
    (mup:num->num->byte list) (tga:int64) (msf:int64) (grf:int64)
    (mdf:int64) (duf:int64) (szf:int64) (fnf:int64) (xff:int64)
    (rsf:int64) (dif:int64) (sk:num) (ka:int64) (kl:num)
    (pkv:num->int64->num option) (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !st pkey epk k ctx alg m returnaddress stackpointer.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 2816)),
                           sk + 2816))
          [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
           tlsb,libs2n_tls_size; ea,el; ka,kl] /\
      ALL (nonoverlapping (st,56))
          [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
           word_sub stackpointer (word(sk + 2816)),sk + 2816;
           tlsb,libs2n_tls_size; ea,el; ka,kl] /\
      nonoverlapping (pkey,8)
        (word_sub stackpointer (word(sk + 2816)),sk + 2816) /\
      ~(st = word 0) /\ ~(pkey = word 0) /\ ~(epk = word 0) /\
      pkv m epk = SOME k
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = word(pc + s2n_mldsa_init_mu_hash) /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = st /\ read X1 s = pkey /\
                read (memory :> bytes64 pkey) s = epk /\
                s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T [] s /\
                s2n_mldsa_init_mu_hash_env_gcc13_O2 pc mds msf grf mdf duf
                  szf fnf xff rsf dif s /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m ctx m' /\
                     (read X0 s = word 0 /\
                      s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg T
                        (mup alg k) s \/
                      read X0 s = word 0xffffffff /\
                      read (memory :> bytes64 st) s =
                      word(pc + data_s2n_evp_hash) /\
                      read (memory :> bytes64(word_add st (word 32))) s =
                      ctx /\
                      mdr m' ctx 0 []))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer
                                         (word(sk + 2816)),sk + 2816);
                       memory :> bytes(word_add st (word 8),16);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey sig_alg st epk k ctx alg mds (mup:num->num->byte list) m pc
   returnaddress stackpointer tga msf grf mdf duf szf fnf xff rsf dif sk ka
   kl (pkv:num->int64->num option) (mdr:num->int64->num->byte list->bool)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     (val sig_alg = 226
      ==> s2n_mldsa_init_mu_hash_contract_gcc13_O2 pc mds mup tga msf grf mdf
            duf szf fnf xff rsf dif sk ka kl pkv mdr ko tlsb ea el ev) /\
     (val sig_alg = 226
      ==> ALL (nonoverlapping (word_sub stackpointer (word(sk + 2832)),
                               sk + 2832))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ALL (nonoverlapping (tlsb,libs2n_tls_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; ka,kl] /\
          ALL (nonoverlapping (ka,kl))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el] /\
          ALL (nonoverlapping (st,56))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               word_sub stackpointer (word(sk + 2832)),sk + 2832;
               tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          nonoverlapping (pkey,8)
            (word_sub stackpointer (word(sk + 2832)),sk + 2832) /\
          ~(st = word 0) /\ ~(pkey = word 0) /\ ~(epk = word 0) /\
          pkv m epk = SOME k)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_init_hash) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read W1 s = sig_alg /\ read X2 s = st /\
               (val sig_alg = 226
                ==> read (memory :> bytes64 pkey) s = epk /\
                    s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T [] s /\
                    s2n_mldsa_init_mu_hash_env_gcc13_O2 pc mds msf grf mdf
                      duf szf fnf xff rsf dif s /\
                    read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                    tga /\
                    read (memory :> bytes8
                           (word(pc + data_s_s2n_stack_traces_enabled))) s =
                    word 0 /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(ka,kl)) s = m))
          (\s. read PC s = returnaddress /\
               (if val sig_alg = 226 then
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m ctx m' /\
                       (read X0 s = word 0 /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg T
                          (mup alg k) s \/
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes64 st) s =
                        word(pc + data_s2n_evp_hash) /\
                        read (memory :> bytes64(word_add st (word 32))) s =
                        ctx /\
                        mdr m' ctx 0 [])
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if val sig_alg = 226
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 2832)),sk + 2832);
                            memory :> bytes(word_add st (word 8),16);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [X0]))`;;

let S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
