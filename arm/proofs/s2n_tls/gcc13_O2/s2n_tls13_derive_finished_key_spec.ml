(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_derive_finished_key(keys, secret, output) in the image: the     *)
(* finished_key of RFC 8446, 4.4.4, with the HMAC state of the keys,         *)
(*                                                                           *)
(*   finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)  *)
(*                                                                           *)
(* for the struct s2n_tls13_keys at keys (see s2n_tls13_keys_init_spec.ml),  *)
(* the base key in the struct s2n_blob at secret and the struct s2n_blob at  *)
(* out (output), whose size is the length: it calls s2n_hkdf_expand_label    *)
(* (see its spec file) with the HMAC state of the keys (at 160), their       *)
(* 32-bit HMAC algorithm alg (at 0), the secret, the label                   *)
(* s2n_tls13_label_finished (the blob of the 8 bytes "finished" in the       *)
(* library's data), the context zero_length_blob (a blob in the image with   *)
(* NULL data and size 0) and out, and the result is -1 if that result is     *)
(* negative and 0 otherwise. The keys are read without a test.               *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_expand_label),     *)
(* for the ssize bytes sb of the secret at sdata and the buffer of osize     *)
(* bytes at the data odata of out: on success the osize bytes at odata are   *)
(* tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H alg)                      *)
(* (s2n_hmac_block_gcc13_O2 alg) hl sb (tls_ascii "finished") [] osize of    *)
(* common/tls13_hkdf.ml, with hl the length of the digests of alg (EL alg    *)
(* s2n_hmac_digest_sizes_gcc13_O2), the finished_key when osize is hl; on    *)
(* failure the result is -1. On every outcome the hash states of the HMAC    *)
(* state still have their implementation and contexts, each still a context  *)
(* of AWS-LC (s2n_hmac_ctxs_gcc13_O2 of s2n_hmac_new_spec.ml), with only     *)
(* those four contexts changed (s2n_hmac_frame), so that callers can free    *)
(* the keys.                                                                 *)
(*                                                                           *)
(* The statement assumes that keys, secret and out are not NULL (the         *)
(* callers' are in their frames) and the memory read apart from the memory   *)
(* written. The label blob is in the library's writable data (.data.rel.ro), *)
(* its data pointer set by a RELATIVE relocation (to the bytes in .data):    *)
(* the statement has its contents as preconditions, the pointer with the     *)
(* value of tools/reloc.py and the size and bytes as in the binary. The      *)
(* function uses 16 bytes of stack for its frame, and s2n_hkdf_expand_label  *)
(* 1072 + sk below it.                                                       *)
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
  ["s2n_tls13_derive_finished_key"; "s2n_hkdf_expand_label";
   "data_s2n_tls13_label_finished"; "data_s2n_tls13_label_finished_data";
   "rodata_zero_length_blob"; "data_s2n_fips_mode_enabled";
   "data_s2n_evp_hash"; "data_s2n_evp_mds"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__copy";
   "got_memset"; "got_memmove"];;

let S2N_TLS13_DERIVE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys secret out alg sdata ssize sb odata osize fips ictx ikctx octx
   okctx mds (H:num->byte list->byte list) HL m pc returnaddress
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
     ~bit 0 fips /\ ~(secret = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1088)),sk + 1088))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (keys,592))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 1088)),sk + 1088;
        tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (secret,12))
       [word_sub stackpointer (word(sk + 1088)),sk + 1088;
        tlsb,libs2n_tls_size; ka,kl; keys,592; odata,val osize] /\
     ALL (nonoverlapping (out,12))
       [word_sub stackpointer (word(sk + 1088)),sk + 1088;
        tlsb,libs2n_tls_size; ka,kl; keys,592; odata,val osize] /\
     ALL (nonoverlapping (sdata,val ssize))
       [word_sub stackpointer (word(sk + 1088)),sk + 1088;
        tlsb,libs2n_tls_size; ka,kl; keys,592; odata,val osize; word 0,1] /\
     ALL (nonoverlapping (odata,val osize))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 1088)),sk + 1088;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_derive_finished_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = secret /\ read X2 s = out /\
               read (memory :> bytes32 keys) s = alg /\
               s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add keys (word 160))
                 ictx ikctx octx okctx s /\
               read (memory :> bytes64 secret) s = sdata /\
               read (memory :> bytes32(word_add secret (word 8))) s = ssize /\
               read (memory :> bytelist(sdata,val ssize)) s = sb /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_finished))) s =
               word(pc + data_s2n_tls13_label_finished_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_finished + 8))) s =
               word 8 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_finished_data),8)) s =
               tls_ascii "finished" /\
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
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_hmac_ctxs_gcc13_O2 pc mdr m'
                       (word_add keys (word 160)) ictx ikctx octx okctx s /\
                     s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m') /\
               (read X0 s = word 0 /\
                read (memory :> bytelist(odata,val osize)) s =
                tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                  (s2n_hmac_block_gcc13_O2 (val alg))
                  (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                  (tls_ascii "finished") [] (val osize) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1088)),
                                      sk + 1088);
                      memory :> bytes(odata,val osize);
                      memory :> bytes(word_add keys (word 160),432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_DERIVE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_DERIVE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
