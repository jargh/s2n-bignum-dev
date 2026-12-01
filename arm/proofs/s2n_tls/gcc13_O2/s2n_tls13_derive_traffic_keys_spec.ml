(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_derive_traffic_keys(keys, secret, key, iv) in the image: the    *)
(* traffic key and IV of RFC 8446, 7.3,                                      *)
(*                                                                           *)
(*   [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)   *)
(*   [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)     *)
(*                                                                           *)
(* for the struct s2n_tls13_keys at keys (see s2n_tls13_keys_init_spec.ml)   *)
(* and the structs s2n_blob at secret, key and iv, with the lengths the      *)
(* sizes of the blobs key and iv:                                            *)
(*                                                                           *)
(*  - if keys, secret, key or iv is NULL (tested in this order) the error    *)
(*    S2N_ERR_NULL is reported and the result is -1;                         *)
(*  - otherwise s2n_hkdf_expand_label (see its spec file) is called with the *)
(*    HMAC state of the keys (at 160), their 32-bit HMAC algorithm alg (at   *)
(*    0), the secret, the label s2n_tls13_label_traffic_secret_key (the      *)
(*    blob of the 3 bytes "key" in the library's data), the context          *)
(*    zero_length_blob (a blob in the image with NULL data and size 0) and   *)
(*    key as the output; if its result is negative the result is -1;         *)
(*    otherwise it is called again with the label                            *)
(*    s2n_tls13_label_traffic_secret_iv (the 2 bytes "iv") and iv as the     *)
(*    output, and the result is -1 if its result is negative and 0           *)
(*    otherwise.                                                             *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_expand_label),     *)
(* for the ssize bytes sb of the secret at sdata, the buffer of ksize bytes  *)
(* at the data kdata of key and that of isize bytes at the data idata of iv: *)
(* on success the ksize bytes at kdata are tls_hkdf_expand_label             *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) hl sb        *)
(* (tls_ascii "key") [] ksize of common/tls13_hkdf.ml, with hl the length of *)
(* the digests of alg (EL alg s2n_hmac_digest_sizes_gcc13_O2), and the isize *)
(* bytes at idata are those with the label tls_ascii "iv" and the length     *)
(* isize; on failure the result is -1. On every outcome for non-NULL         *)
(* pointers the hash states of the HMAC state still have their               *)
(* implementation and contexts, each still a context of AWS-LC               *)
(* (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only those four    *)
(* contexts changed (s2n_hmac_frame), so that callers can free the keys      *)
(* with s2n_tls13_keys_free.                                                 *)
(*                                                                           *)
(* The two label blobs are in the library's writable data (.data.rel.ro),    *)
(* their data pointers set by RELATIVE relocations (to the bytes in .data):  *)
(* the statement has their contents as preconditions, the pointers with the  *)
(* values of tools/reloc.py and the sizes and bytes as in the binary. The    *)
(* preconditions about the keys and the blobs are those for non-NULL         *)
(* pointers, and the frame is conditional (for a NULL pointer only the stack *)
(* and the thread-local block are written). The function uses 64 bytes of    *)
(* stack for its frame, and s2n_hkdf_expand_label 1072 + sk below it.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_derive_traffic_keys"; "s2n_hkdf_expand_label";
   "data_s2n_tls13_label_traffic_secret_key";
   "data_s2n_tls13_label_traffic_secret_key_data";
   "data_s2n_tls13_label_traffic_secret_iv";
   "data_s2n_tls13_label_traffic_secret_iv_data";
   "rodata_zero_length_blob"; "data_s2n_fips_mode_enabled";
   "data_s2n_evp_hash"; "data_s2n_evp_mds"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__copy";
   "got_memset"; "got_memmove"; "S2N_ERR_NULL"];;

let S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys secret key iv alg sdata ssize sb kdata ksize idata isize fips ictx
   ikctx octx okctx mds (H:num->byte list->byte list) HL m pc returnaddress
   stackpointer tga dif mdf duf szf fnf xff cpf mmf msf sk ka kl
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
     memset_contract msf ea el ev /\
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~bit 0 fips /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1136)),sk + 1136))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(keys = word 0) /\ ~(secret = word 0) /\ ~(key = word 0) /\
      ~(iv = word 0)
      ==> ALL (nonoverlapping (keys,592))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          ALL (nonoverlapping (secret,12))
            [word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ka,kl; keys,592; kdata,val ksize;
             idata,val isize] /\
          ALL (nonoverlapping (key,12))
            [word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ka,kl; keys,592; kdata,val ksize] /\
          ALL (nonoverlapping (iv,12))
            [word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ka,kl; keys,592; kdata,val ksize;
             idata,val isize] /\
          ALL (nonoverlapping (sdata,val ssize))
            [word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ka,kl; keys,592; kdata,val ksize;
             idata,val isize; word 0,1] /\
          ALL (nonoverlapping (kdata,val ksize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; idata,val isize;
             word 0,1] /\
          ALL (nonoverlapping (idata,val isize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1136)),sk + 1136;
             tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_derive_traffic_keys) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = secret /\ read X2 s = key /\
               read X3 s = iv /\
               (~(keys = word 0) /\ ~(secret = word 0) /\ ~(key = word 0) /\
                ~(iv = word 0)
                ==> read (memory :> bytes32 keys) s = alg /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add keys (word 160))
                      ictx ikctx octx okctx s /\
                    read (memory :> bytes64 secret) s = sdata /\
                    read (memory :> bytes32(word_add secret (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb /\
                    read (memory :> bytes64 key) s = kdata /\
                    read (memory :> bytes32(word_add key (word 8))) s =
                    ksize /\
                    read (memory :> bytes64 iv) s = idata /\
                    read (memory :> bytes32(word_add iv (word 8))) s =
                    isize) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_key +
                            8))) s = word 3 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_key_data),
                       3)) s = tls_ascii "key" /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv +
                            8))) s = word 2 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv_data),
                       2)) s = tls_ascii "iv" /\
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
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if keys = word 0 \/ secret = word 0 \/ key = word 0 \/
                   iv = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_hmac_ctxs_gcc13_O2 pc mdr m'
                          (word_add keys (word 160)) ictx ikctx octx okctx s /\
                        s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                          m') /\
                  (read X0 s = word 0 /\
                   read (memory :> bytelist(kdata,val ksize)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                     (s2n_hmac_block_gcc13_O2 (val alg))
                     (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                     (tls_ascii "key") [] (val ksize) /\
                   read (memory :> bytelist(idata,val isize)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                     (s2n_hmac_block_gcc13_O2 (val alg))
                     (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                     (tls_ascii "iv") [] (val isize) \/
                   read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1136)),
                                      sk + 1136)] ,,
           (if keys = word 0 \/ secret = word 0 \/ key = word 0 \/
               iv = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(kdata,val ksize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(word_add keys (word 160),432);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
