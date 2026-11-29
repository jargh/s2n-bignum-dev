(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_evp_sign(pkey, sig_alg, digest, signature) in the image, the     *)
(* sign function of the EVP implementation of s2n-tls's keys: the signature  *)
(* of the digest of the hash state at digest with the private key of the     *)
(* struct s2n_pkey at pkey (as in s2n_pkey_evp_size_spec.ml), for the 32-bit *)
(* s2n_signature_algorithm sig_alg, into the struct s2n_blob at signature    *)
(* (its data sd and its 32-bit size ssz, the space for the signature).       *)
(*                                                                           *)
(* If the AWS-LC key epk of pkey (the pointer at s2n_pkey__pkey) is NULL,    *)
(* the error S2N_ERR_NULL is reported (twice) and the result is -1.          *)
(* Otherwise a pkey context for epk is made (EVP_PKEY_CTX_new; S2N_ERR_NULL  *)
(* if that fails) and initialized for signing (EVP_PKEY_sign_init). For      *)
(* ML-DSA (sig_alg 226) nothing is set; otherwise the signature digest of    *)
(* the context becomes the object of the hash algorithm alg of the state     *)
(* (EVP_PKEY_CTX_set_signature_md with s2n_hash_alg_to_evp_md(alg)), and for *)
(* RSA-PSS (sig_alg 224 or 225) the padding becomes PSS (6) and the salt     *)
(* length that of the digest (-1); a failure of one of these is reported as  *)
(* S2N_ERR_PKEY_CTX_INIT. Then, for ML-DSA or outside FIPS mode (bit 0 of    *)
(* the byte fips at data_s2n_fips_mode_enabled, through                      *)
(* s2n_libcrypto_is_awslc_fips), the digest of the state, of s2n's length of *)
(* the digests of alg (s2n_hash_digest_size, at most 64 bytes), is computed  *)
(* with s2n_hash_digest into a zeroed buffer of the frame and signed with    *)
(* EVP_PKEY_sign into the ssz bytes at sd; in FIPS mode (for the other       *)
(* algorithms) the context is attached to the AWS-LC digest context ctx of   *)
(* the state (EVP_MD_CTX_set_pkey_ctx, after the check that s2n's own        *)
(* MD5_SHA1 hash is not in use and that the mode is still FIPS), the digest  *)
(* is signed by EVP_DigestSignFinal, and on success it is detached again. A  *)
(* failure of the signing is reported as S2N_ERR_SIGN, one of the digest as  *)
(* S2N_ERR_HASH_DIGEST_FAILED (from s2n_hash_digest), and a signature longer *)
(* than ssz as S2N_ERR_SIZE_MISMATCH, which the contracts exclude. On        *)
(* success the size of the blob becomes the length of the signature and the  *)
(* result is 0; on failure the size is unchanged. The context is freed on    *)
(* every path where it was made.                                             *)
(*                                                                           *)
(* So, with the abstract signing of crypto_sign_contracts.ml, on success the *)
(* signature is SIGN v (H alg bs) r for some random choices r, where bs are  *)
(* the bytes that the state is consistent with having absorbed under alg,    *)
(* and v = s2n_pkey_evp_sign_ctx_gcc13_O2 dps k sig_alg alg below is the     *)
(* value of the context: the key k of epk, the signature digest alg (none    *)
(* for ML-DSA), and PSS with the salt length -1 for RSA-PSS (the padding and *)
(* salt length dps k of a new context otherwise). Every AWS-LC call may      *)
(* fail, so the result may also be -1 with one of the error codes above; in  *)
(* every case where epk is not NULL, no key or pkey context of AWS-LC        *)
(* changes (evp_sign_frame at NULL: the context made is freed), the digest   *)
(* contexts other than ctx keep their relations, and ctx is still a context. *)
(*                                                                           *)
(* The statement assumes that pkey, the state and the blob are not NULL (its *)
(* callers check them, or read them before), nor is the data of the blob or  *)
(* an address of the stack (which the callees test for NULL),                *)
(* that the state is ready, has an algorithm alg (not 0) and is consistent   *)
(* with (alg, bs, ready) (s2n_hash_state_gcc13_O2 of s2n_hash_new_spec.ml),  *)
(* that the length HL alg of the abstract digests of alg is s2n's length of  *)
(* them (so that the digest signed is H alg bs), and that in FIPS mode the   *)
(* algorithm of a signature other than ML-DSA is not the XOF SHAKE256_64 (8; *)
(* s2n-tls uses it only for ML-DSA), for which EVP_DigestSignFinal has no    *)
(* contract. The AWS-LC functions are called through the PLT with their      *)
(* contracts as hypotheses, those of the digest group with the keys, the     *)
(* pkey contexts and the other objects (pkv, scv, ko) as their other         *)
(* objects. It uses 128 bytes of stack for its frame and, below it,          *)
(* s2n_hash_digest 96 + sk bytes (AWS-LC sk bytes).                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_evp_sign"; "s2n_hash_digest"; "s2n_hash_digest_size_fn";
   "s2n_hash_alg_to_evp_md"; "s2n_libcrypto_is_awslc_fips";
   "s2n_hash_use_custom_md5_sha1"; "s2n_evp_hash_digest";
   "data_s2n_evp_hash"; "s2n_hash__digest"; "data_s2n_evp_mds";
   "data_s2n_fips_mode_enabled"; "got_EVP_PKEY_CTX_new";
   "got_EVP_PKEY_CTX_free"; "got_EVP_PKEY_sign_init"; "got_EVP_PKEY_sign";
   "got_EVP_PKEY_CTX_set_signature_md"; "got_EVP_PKEY_CTX_set_rsa_padding";
   "got_EVP_PKEY_CTX_set_rsa_pss_saltlen"; "got_EVP_MD_CTX_set_pkey_ctx";
   "got_EVP_DigestSignFinal"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF"; "S2N_ERR_NULL";
   "S2N_ERR_PKEY_CTX_INIT"; "S2N_ERR_HASH_DIGEST_FAILED"; "S2N_ERR_SIGN"];;

(* ------------------------------------------------------------------------- *)
(* The value of the pkey context that signs: the key k, the signature digest *)
(* alg (none for ML-DSA, 226), and for RSA-PSS (224 and 225) the padding PSS *)
(* (6) with the salt length -1 (that of the digest); otherwise the padding   *)
(* and the salt length dps k of a new context.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_pkey_evp_sign_ctx_gcc13_O2 = new_definition
 `s2n_pkey_evp_sign_ctx_gcc13_O2 (dps:num->int32#int32) k (sig_alg:int32)
                                 alg =
    Evp_sign_ctx k (if val sig_alg = 226 then 0 else alg)
     (if val sig_alg = 224 \/ val sig_alg = 225 then word 6
      else FST(dps k))
     (if val sig_alg = 224 \/ val sig_alg = 225 then word 0xffffffff
      else SND(dps k))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey sig_alg st sig epk k ctx alg bs sd ssz fips mds
   (H:num->byte list->byte list) HL
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32) m
   pc returnaddress stackpointer tga cnf cff sif sgf smf spf slf mpf dsf
   mdf szf fnf xff sk ka kl (pkv:num->int64->num option)
   (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_ctx_new_sign_contract cnf ea el ev sk ka kl pkv scv mdr ko
       dps /\
     evp_pkey_ctx_free_sign_contract cff ea el ev sk ka kl pkv scv mdr ko /\
     evp_pkey_sign_init_contract sif ea el ev sk ka kl pkv scv mdr ko /\
     evp_pkey_sign_contract sgf ea el ev sk ka kl pkv scv mdr ko SIGN /\
     evp_pkey_ctx_set_signature_md_contract smf ea el ev sk ka kl pkv scv mdr
       ko mds /\
     evp_pkey_ctx_set_rsa_padding_contract spf ea el ev sk ka kl pkv scv mdr
       ko /\
     evp_pkey_ctx_set_rsa_pss_saltlen_contract slf ea el ev sk ka kl pkv scv
       mdr ko /\
     evp_md_ctx_set_pkey_ctx_contract mpf ea el ev sk ka kl pkv scv mpc mdr
       ko /\
     evp_digestsignfinal_contract dsf ea el ev sk ka kl pkv scv mpc mdr ko H
       SIGN /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 224)),sk + 224))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(pkey = word 0) /\ ~(st = word 0) /\ ~(sig = word 0) /\
     ~(sd = word 0) /\
     nonoverlapping (pkey,8)
       (word_sub stackpointer (word(sk + 224)),sk + 224) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 224)),sk + 224;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (sig,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 224)),sk + 224;
          tlsb,libs2n_tls_size; ea,el; ka,kl; st,56] /\
     ALL (nonoverlapping (sd,val ssz))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 224)),sk + 224;
          tlsb,libs2n_tls_size; ea,el; ka,kl; st,56; sig,12] /\
     (~(epk = word 0) ==> pkv m epk = SOME k) /\
     ~(alg = 0) /\ HL alg = EL alg s2n_hash_digest_sizes_gcc13_O2 /\
     (bit 0 fips /\ ~(val sig_alg = 226) ==> alg <= 7)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_pkey_evp_sign) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read W1 s = sig_alg /\ read X2 s = st /\
               read X3 s = sig /\
               read (memory :> bytes64 pkey) s = epk /\
               s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T bs s /\
               read (memory :> bytes64 sig) s = sd /\
               read (memory :> bytes32(word_add sig (word 8))) s = ssz /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_sign_init))) s =
               sif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_sign))) s =
               sgf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_signature_md))) s =
               smf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_rsa_padding))) s = spf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_rsa_pss_saltlen))) s =
               slf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_MD_CTX_set_pkey_ctx))) s = mpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestSignFinal))) s =
               dsf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if epk = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       mdr m' ctx 0 [] /\
                       evp_sign_frame pkv scv mdr ko m (word 0) ctx m' /\
                       ((read X0 s = word 0 /\
                         ?sg rnd.
                           sg = SIGN (s2n_pkey_evp_sign_ctx_gcc13_O2 dps k
                                       sig_alg alg) (H alg bs) rnd /\
                           LENGTH sg <= val ssz /\
                           read (memory :> bytes32(word_add sig (word 8))) s =
                           word(LENGTH sg) /\
                           read (memory :> bytelist(sd,LENGTH sg)) s = sg) \/
                        (read X0 s = word 0xffffffff /\
                         read (memory :> bytes32(word_add sig (word 8))) s =
                         ssz /\
                         MEM (read (memory :> bytes32
                                     (word_add tlsb (word tls_s2n_errno))) s)
                             [word S2N_ERR_NULL; word S2N_ERR_PKEY_CTX_INIT;
                              word S2N_ERR_HASH_DIGEST_FAILED;
                              word S2N_ERR_SIGN]))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 224)),
                                      sk + 224);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if epk = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add st (word 12),12);
                            memory :> bytes(word_add sig (word 8),4);
                            memory :> bytes(sd,val ssz);
                            memory :> bytes(ka,kl)]))`;;

let S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
