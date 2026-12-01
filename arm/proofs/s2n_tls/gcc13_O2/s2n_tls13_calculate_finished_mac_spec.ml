(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_calculate_finished_mac(keys, finished_key, hash_state,          *)
(* finished_verify) in the image: the verify_data of a Finished message of   *)
(* RFC 8446, 4.4.4,                                                          *)
(*                                                                           *)
(*   verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context,     *)
(*                                    Certificate, CertificateVerify))       *)
(*                                                                           *)
(* (the last two when they are sent),                                        *)
(*                                                                           *)
(* for the struct s2n_tls13_keys at keys (see s2n_tls13_keys_init_spec.ml),  *)
(* the finished key in the struct s2n_blob at fk, the struct s2n_hash_state  *)
(* at st (a copy of the transcript hash) and the struct s2n_blob at fv for   *)
(* the result:                                                               *)
(*                                                                           *)
(*  - if the length kz of the digests of the keys (the byte at 8) is more    *)
(*    than 48 the error S2N_ERR_SAFETY is reported and the result is -1;     *)
(*  - otherwise a blob in the frame over a zeroed buffer of 48 bytes is set  *)
(*    up with s2n_blob_init with the size kz, s2n_hash_digest writes the     *)
(*    digest of the hash state into it (see s2n_hash_digest_spec.ml: for a   *)
(*    state ready for input with the algorithm halg and the bytes bs, the    *)
(*    digest H halg bs when kz is the length of the digests of halg), and    *)
(*    s2n_hkdf_extract (see its spec file) is called with the HMAC state of  *)
(*    the keys (at 160), their 32-bit HMAC algorithm alg (at 0), fk as the   *)
(*    salt, the blob of the digest as the key and fv as the output; the      *)
(*    result is -1 as soon as a call fails, and 0 otherwise.                 *)
(*                                                                           *)
(* HKDF-Extract(salt, IKM) is HMAC(salt, IKM), so, outside FIPS mode (a      *)
(* precondition, as for s2n_hkdf_extract), for the fsize bytes fb of the     *)
(* finished key at fdata and the buffer of vsize bytes at the data vdata of  *)
(* fv: on success the size of fv is hl, the length of the digests of alg     *)
(* (EL alg s2n_hmac_digest_sizes_gcc13_O2), and its hl bytes at vdata are    *)
(* tls_hmac (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) fb  *)
(* (H halg bs) of common/tls13_hkdf.ml, the verify_data when bs is the       *)
(* transcript; on failure the result is -1. On every outcome the context ctx *)
(* of the hash state is still a context of AWS-LC, the hash states of the    *)
(* HMAC state of the keys still have their implementation and contexts       *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), and only those five     *)
(* contexts changed (s2n_hmac_frame), so that callers can free the keys and  *)
(* the hash state.                                                           *)
(*                                                                           *)
(* The statement assumes that fk, st and fv are not NULL (the callers' are   *)
(* in their frames, the keys and the handshake hashes of the connection),    *)
(* that the hash algorithm halg is one of 1 to 6 with its digests of s2n's   *)
(* length (as the PRFs of TLS 1.3, SHA-256 and SHA-384), that ctx is not one *)
(* of the contexts of the HMAC state, and the memory read apart from the     *)
(* memory written. The function uses 144 bytes of stack for its frame, and   *)
(* s2n_hkdf_extract 352 + sk below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_extract_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_calculate_finished_mac"; "s2n_blob_init"; "s2n_hash_digest";
   "s2n_hkdf_extract"; "data_s2n_fips_mode_enabled"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "s2n_hash__init"; "s2n_hash__update";
   "s2n_hash__digest"; "s2n_hash__copy"; "got_memmove"; "S2N_ERR_SAFETY"];;

let S2N_TLS13_CALCULATE_FINISHED_MAC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys fk st fv alg kz ictx ikctx octx okctx fdata fsize fb ctx halg ready
   bs vdata vsize fips mds (H:num->byte list->byte list) HL m pc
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
     ~(halg = 0) /\ halg <= 6 /\
     HL halg = EL halg s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(fk = word 0) /\ ~(st = word 0) /\ ~(fv = word 0) /\
     ~(ctx = ictx) /\ ~(ctx = ikctx) /\ ~(ctx = octx) /\ ~(ctx = okctx) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 496)),sk + 496))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (keys,592))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (st,56))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592] /\
     ALL (nonoverlapping (fk,12))
       [word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ka,kl; keys,592; st,56;
        word_add fv (word 8),4] /\
     ALL (nonoverlapping (fdata,val fsize))
       [word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ka,kl; keys,592; st,56;
        word_add fv (word 8),4; word 0,1] /\
     ALL (nonoverlapping (fv,12))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; st,56] /\
     ALL (nonoverlapping (vdata,val vsize))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; fv,12; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_calculate_finished_mac) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = fk /\ read X2 s = st /\
               read X3 s = fv /\
               read (memory :> bytes32 keys) s = alg /\
               read (memory :> bytes8(word_add keys (word 8))) s = kz /\
               s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add keys (word 160))
                 ictx ikctx octx okctx s /\
               read (memory :> bytes64 fk) s = fdata /\
               read (memory :> bytes32(word_add fk (word 8))) s = fsize /\
               read (memory :> bytelist(fdata,val fsize)) s = fb /\
               s2n_hash_state_gcc13_O2 pc mds mdr m st ctx halg ready bs s /\
               read (memory :> bytes64 fv) s = vdata /\
               read (memory :> bytes32(word_add fv (word 8))) s = vsize /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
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
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     mdr m' ctx 0 [] /\
                     s2n_hmac_ctxs_gcc13_O2 pc mdr m'
                       (word_add keys (word 160)) ictx ikctx octx okctx s /\
                     s2n_hmac_frame mdr ko m [ctx; ictx; ikctx; octx; okctx]
                       m') /\
               (if 48 < val kz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add fv (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (vdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_hmac (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg)) fb (H halg bs) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 496)),
                                      sk + 496);
                      memory :> bytes(word_add st (word 12),12);
                      memory :> bytes(word_add fv (word 8),4);
                      memory :> bytes(vdata,val vsize);
                      memory :> bytes(word_add keys (word 160),432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_CALCULATE_FINISHED_MAC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_CALCULATE_FINISHED_MAC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
