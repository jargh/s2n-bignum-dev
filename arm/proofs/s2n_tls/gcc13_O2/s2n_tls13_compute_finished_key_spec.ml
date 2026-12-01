(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_compute_finished_key(conn, input_secret, output) in the image:  *)
(* the finished_key of RFC 8446, 4.4.4,                                      *)
(*                                                                           *)
(*   finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)  *)
(*                                                                           *)
(* for the struct s2n_connection at conn, the base key in the struct         *)
(* s2n_blob at secret (input_secret) and the struct s2n_blob at out          *)
(* (output), whose size is the length:                                       *)
(*                                                                           *)
(*  - if conn or secret is NULL the error S2N_ERR_NULL is reported and the   *)
(*    result is -1;                                                          *)
(*  - otherwise the low byte len of the size osize of out is recorded as the *)
(*    length of the verify_data of the connection with                       *)
(*    s2n_handshake_set_finished_len (see its spec file: the error           *)
(*    S2N_ERR_SAFETY if len is 0 or more than 48, or if the byte fl at       *)
(*    s2n_connection__handshake__finished_len is neither 0 nor len), and the *)
(*    result is -1 if that fails;                                            *)
(*  - otherwise an HMAC state of 432 bytes in the frame is zeroed (memset)   *)
(*    and set up with s2n_hmac_new, and s2n_hkdf_expand_label (see its spec  *)
(*    file) is called with it, the 32-bit PRF prf of the cipher suite cs of  *)
(*    the secure crypto parameters sec of the connection (the pointers at    *)
(*    s2n_connection__secure and s2n_crypto_parameters__cipher_suite and the *)
(*    PRF at s2n_cipher_suite__prf_alg, read without tests), the secret, the *)
(*    label s2n_tls13_label_finished (the blob of the 8 bytes "finished" in  *)
(*    the library's data, through its GOT slot), an empty blob in the frame  *)
(*    (NULL data, size 0) as the context, and out; the state is freed with   *)
(*    s2n_hmac_free (whose result is ignored) and the result is -1 if that   *)
(*    of s2n_hkdf_expand_label is negative and 0 otherwise (also -1 if       *)
(*    s2n_hmac_new fails).                                                   *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_expand_label),     *)
(* for the ssize bytes sb of the secret at sdata and the buffer of osize     *)
(* bytes at the data odata of out: when the length is recorded, the byte at  *)
(* s2n_connection__handshake__finished_len is len, and on success the osize  *)
(* bytes at odata are tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H prf)   *)
(* (s2n_hmac_block_gcc13_O2 prf) hl sb (tls_ascii "finished") [] osize of    *)
(* common/tls13_hkdf.ml, with hl the length of the digests of prf (EL prf    *)
(* s2n_hmac_digest_sizes_gcc13_O2), the finished_key when osize is hl, as    *)
(* its callers make it; for non-NULL pointers every relation of a context of *)
(* AWS-LC that held before still holds (the contexts of the HMAC state are   *)
(* new, and freed at the end), as for s2n_derive_secret.                     *)
(*                                                                           *)
(* The statement assumes that out is not NULL (the callers' blobs are in     *)
(* their frames), and the memory read apart from the memory written. The     *)
(* label blob and its data are in the library's writable data (the pointers  *)
(* set by RELATIVE relocations, with the values of tools/reloc.py): the      *)
(* statement has their contents as preconditions. The frame is conditional   *)
(* (for NULL conn or secret only the stack and the thread-local block are    *)
(* written). The function uses 512 bytes of stack for its frame, and its     *)
(* callees 1072 + sk below it.                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_set_finished_len_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_compute_finished_key"; "s2n_handshake_set_finished_len";
   "s2n_hmac_new"; "s2n_hkdf_expand_label"; "s2n_hmac_free";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "s2n_cipher_suite__prf_alg"; "s2n_connection__handshake__finished_len";
   "got_s2n_tls13_label_finished"; "data_s2n_tls13_label_finished";
   "data_s2n_tls13_label_finished_data"; "got_memset";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

let S2N_TLS13_COMPUTE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secret out sec cs prf fl sdata ssize sb odata osize fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(val prf = 7) /\ ~(val prf = 8) /\
     (~(val prf = 0) /\ val prf <= 6
      ==> HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2) /\
     ~bit 0 fips /\ ~(out = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1584)),sk + 1584))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0) /\ ~(secret = word 0)
      ==> ALL (nonoverlapping
                (word_add conn (word s2n_connection__handshake__finished_len),
                 1))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ea,el; ka,kl] /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__secure),8))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl] /\
          ALL (nonoverlapping
                (word_add sec (word s2n_crypto_parameters__cipher_suite),8))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl;
             word_add conn (word s2n_connection__handshake__finished_len),1] /\
          ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl;
             word_add conn (word s2n_connection__handshake__finished_len),1] /\
          ALL (nonoverlapping (secret,12))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl; odata,val osize;
             word_add conn (word s2n_connection__handshake__finished_len),1] /\
          ALL (nonoverlapping (out,12))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl; odata,val osize;
             word_add conn (word s2n_connection__handshake__finished_len),1] /\
          ALL (nonoverlapping (sdata,val ssize))
            [word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ka,kl; odata,val osize;
             word_add conn (word s2n_connection__handshake__finished_len),1;
             word 0,1] /\
          ALL (nonoverlapping (odata,val osize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1584)),sk + 1584;
             tlsb,libs2n_tls_size; ea,el; ka,kl;
             word_add conn (word s2n_connection__handshake__finished_len),1;
             word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_compute_finished_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = secret /\ read X2 s = out /\
               (~(conn = word 0) /\ ~(secret = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                    cs /\
                    read (memory :> bytes32(word_add cs
                           (word s2n_cipher_suite__prf_alg))) s = prf /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__handshake__finished_len)))
                         s = fl /\
                    read (memory :> bytes64 secret) s = sdata /\
                    read (memory :> bytes32(word_add secret (word 8))) s =
                    ssize /\
                    read (memory :> bytelist(sdata,val ssize)) s = sb /\
                    read (memory :> bytes64 out) s = odata /\
                    read (memory :> bytes32(word_add out (word 8))) s =
                    osize) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_finished))) s =
               word(pc + data_s2n_tls13_label_finished) /\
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
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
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
               (if conn = word 0 \/ secret = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_md_ctx_frame mdr ko m (word 0) m') /\
                  (if word_zx osize = word 0:byte \/
                      48 < val(word_zx osize:byte) \/
                      ~(fl = word 0) /\ ~(fl = word_zx osize)
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SAFETY
                   else
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__handshake__finished_len)))
                          s = word_zx osize /\
                     (read X0 s = word 0 /\
                      read (memory :> bytelist(odata,val osize)) s =
                      tls_hkdf_expand_label
                        (s2n_hmac_hash_gcc13_O2 H (val prf))
                        (s2n_hmac_block_gcc13_O2 (val prf))
                        (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) sb
                        (tls_ascii "finished") [] (val osize) \/
                      read X0 s = word 0xffffffff))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1584)),
                                      sk + 1584)] ,,
           (if conn = word 0 \/ secret = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__finished_len),
                              1);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_COMPUTE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_COMPUTE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
