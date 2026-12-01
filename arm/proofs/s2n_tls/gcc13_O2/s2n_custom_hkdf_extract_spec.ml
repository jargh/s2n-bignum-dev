(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_custom_hkdf_extract(hmac, alg, salt, key, prk) in the image: s2n's    *)
(* own HKDF-Extract (RFC 5869, 2.2) with its HMAC, for the struct            *)
(* s2n_hmac_state at st whose hash states have the AWS-LC contexts ictx,     *)
(* ikctx, octx and okctx (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml),   *)
(* the 32-bit HMAC algorithm alg and the structs s2n_blob at salt, key and   *)
(* prk (data pointer at 0 and 32-bit size at 8), where salt has the ssize    *)
(* bytes sb at sdata, key the ksize bytes kb (the input keying material) at  *)
(* kdata and prk the buffer of psize bytes at pdata:                         *)
(*                                                                           *)
(*  - s2n_hmac_digest_size (see s2n_hmac_digest_size_spec.ml) gives the      *)
(*    length hl of the digests of alg (EL alg s2n_hmac_digest_sizes_gcc13_O2 *)
(*    below), or reports S2N_ERR_HMAC_INVALID_ALGORITHM for an alg above 8   *)
(*    (result -1);                                                           *)
(*  - if hl is more than psize the error S2N_ERR_HKDF_OUTPUT_SIZE is         *)
(*    reported (result -1); otherwise the size of prk becomes hl;            *)
(*  - s2n_hmac_init with the salt as the key, s2n_hmac_update with kb,       *)
(*    s2n_hmac_digest of hl bytes into the buffer of prk and s2n_hmac_reset  *)
(*    (see their spec files) follow, and the result is -1 as soon as one     *)
(*    fails (they call AWS-LC, which may fail);                              *)
(*  - so on success the result is 0, the hl bytes at pdata are               *)
(*    HKDF-Extract(salt, IKM) = HMAC-Hash(salt, IKM), tls_hkdf_extract of    *)
(*    common/tls13_hkdf.ml with the hash function and the block size of alg  *)
(*    (s2n_hmac_hash_gcc13_O2 and s2n_hmac_block_gcc13_O2 of                 *)
(*    s2n_hmac_new_spec.ml), and the HMAC state is the HMAC of the salt      *)
(*    under alg with no message (s2n_hmac_state_gcc13_O2), with only the     *)
(*    four contexts of AWS-LC's objects changed (s2n_hmac_frame).            *)
(*                                                                           *)
(* On failure the hash states of the HMAC state still have their             *)
(* implementations and contexts, each still a context of AWS-LC              *)
(* (s2n_hmac_ctxs_gcc13_O2), with only those four contexts changed           *)
(* (s2n_hmac_frame), so that s2n_hmac_free can free them.                    *)
(*                                                                           *)
(* As for s2n_hmac_init, the SSLv3 algorithms 7 and 8 are excluded and the   *)
(* lengths HL of the digests of AWS-LC are assumed to be s2n's; the          *)
(* statement also has the relocated slots of data_s2n_evp_hash, the table    *)
(* data_s2n_evp_mds and the contracts of the AWS-LC functions and of memmove *)
(* as preconditions. The state, the blobs and the salt must not be NULL (the *)
(* callers check them; the salt and the buffer of prk do not contain the     *)
(* address 0), and the stack region does not contain the address 0. The      *)
(* function uses 80 bytes of stack for its frame, and its callees 208 + sk   *)
(* below it.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_custom_hkdf_extract"; "s2n_hmac_digest_size_fn"; "s2n_hmac_init";
   "s2n_hmac_update"; "s2n_hmac_digest"; "s2n_hmac_reset";
   "s2n_evp_hash_init"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "s2n_evp_hash_copy"; "data_s2n_evp_hash"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__copy";
   "data_s2n_evp_mds"; "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_md";
   "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_copy_ex"; "got_memmove";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"; "S2N_ERR_HKDF_OUTPUT_SIZE"];;

let S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!st alg salt key prk sdata ssize sb kdata ksize kb pdata psize
   ictx ikctx octx okctx mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga dif mdf duf szf fnf xff cpf mmf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~(st = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 288)),sk + 288))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (st,432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (prk,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ea,el; ka,kl; st,432] /\
     ALL (nonoverlapping (salt,12))
         [word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ka,kl; st,432; word_add prk (word 8),4] /\
     ALL (nonoverlapping (key,12))
         [word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ka,kl; st,432; word_add prk (word 8),4] /\
     ALL (nonoverlapping (sdata,val ssize))
         [word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ka,kl; st,432; word_add prk (word 8),4;
          word 0,1] /\
     ALL (nonoverlapping (kdata,val ksize))
         [word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ka,kl; st,432; word_add prk (word 8),4] /\
     ALL (nonoverlapping (pdata,val psize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 288)),sk + 288;
          tlsb,libs2n_tls_size; ea,el; ka,kl; st,432; prk,12; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_custom_hkdf_extract) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = alg /\ read X2 s = salt /\
               read X3 s = key /\ read X4 s = prk /\
               s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s /\
               read (memory :> bytes64 salt) s = sdata /\
               read (memory :> bytes32(word_add salt (word 8))) s = ssize /\
               read (memory :> bytelist(sdata,val ssize)) s = sb /\
               read (memory :> bytes64 key) s = kdata /\
               read (memory :> bytes32(word_add key (word 8))) s = ksize /\
               read (memory :> bytelist(kdata,val ksize)) s = kb /\
               read (memory :> bytes64 prk) s = pdata /\
               read (memory :> bytes32(word_add prk (word 8))) s = psize /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if 8 < val alg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else if val psize <
                        EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HKDF_OUTPUT_SIZE /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                         okctx s /\
                       s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'
                else
                  read (memory :> bytes32(word_add prk (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  ((read X0 s = word 0 /\
                    read (memory :> bytelist
                           (pdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                         s =
                    tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                      (s2n_hmac_block_gcc13_O2 (val alg)) sb kb /\
                    ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx
                           octx okctx (val alg) sb [] s /\
                         s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                           m') \/
                   (read X0 s = word 0xffffffff /\
                    ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx
                           okctx s /\
                         s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                           m'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 288)),
                                      sk + 288);
                      memory :> bytes(word_add prk (word 8),4);
                      memory :> bytes(pdata,val psize);
                      memory :> bytes(st,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
