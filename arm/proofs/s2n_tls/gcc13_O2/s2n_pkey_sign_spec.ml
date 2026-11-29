(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_pkey_sign(pkey, sig_alg, digest, signature) in the image, for the     *)
(* struct s2n_pkey at pkey (as in s2n_pkey_evp_size_spec.ml): if its sign    *)
(* function signfn (the pointer at s2n_pkey__sign) is NULL, the error        *)
(* S2N_ERR_NULL is reported and the result is -1; otherwise it tail-calls    *)
(* signfn(pkey, sig_alg, digest, signature). The sign function of every key  *)
(* of this build is s2n_pkey_evp_sign (s2n_pkey_evp_init sets it), which the *)
(* precondition takes it to be when it is not NULL, so that the outcome is   *)
(* then that of s2n_pkey_evp_sign_spec.ml, with the same hypotheses (pkey is *)
(* not NULL: the code reads its sign function without a test). The NULL path *)
(* uses 16 bytes of stack; the tail call uses that of s2n_pkey_evp_sign.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_sign_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_pkey_sign"; "s2n_pkey_evp_sign"; "s2n_pkey__sign"; "S2N_ERR_NULL"];;

let S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pkey sig_alg st sig signfn epk k ctx alg bs sd ssz fips mds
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
     nonoverlapping (pkey,24)
       (word_sub stackpointer (word(sk + 224)),sk + 224) /\
     (signfn = word 0 \/ signfn = word(pc + s2n_pkey_evp_sign)) /\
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
               read PC s = word(pc + s2n_pkey_sign) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pkey /\ read W1 s = sig_alg /\ read X2 s = st /\
               read X3 s = sig /\
               read (memory :> bytes64 pkey) s = epk /\
               read (memory :> bytes64(word_add pkey (word 16))) s = signfn /\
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
               (if signfn = word 0 \/ epk = word 0 then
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
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 224)),
                                      sk + 224);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if signfn = word 0 \/ epk = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add st (word 12),12);
                            memory :> bytes(word_add sig (word 8),4);
                            memory :> bytes(sd,val ssz);
                            memory :> bytes(ka,kl)]))`;;

let S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
