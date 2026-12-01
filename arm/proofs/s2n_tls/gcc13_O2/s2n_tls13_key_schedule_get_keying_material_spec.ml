(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_get_keying_material(conn, secret_type, mode, iv,   *)
(* key) in the image: the traffic key and IV of RFC 8446, 7.3, for a secret  *)
(* of the struct s2n_connection at conn,                                     *)
(*                                                                           *)
(*   [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)   *)
(*   [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)     *)
(*                                                                           *)
(* with key_length the key size of the cipher of the connection and          *)
(* iv_length 12, for the 32-bit secret type ty and mode md and the structs   *)
(* s2n_blob at iv and key:                                                   *)
(*                                                                           *)
(*  - if conn, its secure crypto parameters sec (the pointer at              *)
(*    s2n_connection__secure) or their cipher suite cs (the pointer at       *)
(*    offset 0 of sec) is NULL the error S2N_ERR_NULL is reported; then the  *)
(*    cipher ciph of the record algorithm ra of cs is read with              *)
(*    s2n_connection_get_secure_cipher (see its spec file; S2N_ERR_NULL if   *)
(*    ra is NULL) and S2N_ERR_NULL is reported if ciph is NULL; the result   *)
(*    is then -1;                                                            *)
(*  - otherwise a blob in the frame over a zeroed buffer of 48 bytes is set  *)
(*    up (s2n_blob_init) and s2n_tls13_secrets_get(conn, ty, md, blob) puts  *)
(*    the secret into it (see below); then an HMAC state of 432 bytes in the *)
(*    frame is zeroed (memset) and set up with s2n_hmac_new; if the size of  *)
(*    key is less than the key size kms of the cipher (the byte at           *)
(*    s2n_cipher__key_material_size) the error S2N_ERR_SAFETY is reported,   *)
(*    otherwise the size of key becomes kms and s2n_hkdf_expand_label (see   *)
(*    its spec file) writes the key, with the PRF prf of cs (at              *)
(*    s2n_cipher_suite__prf_alg), the secret, the label                      *)
(*    s2n_tls13_label_traffic_secret_key ("key", through its GOT slot) and   *)
(*    the empty context s2n_zero_length_context of the image; then likewise  *)
(*    the IV, with the size 12 (S2N_ERR_SAFETY if the size of iv is less)    *)
(*    and the label s2n_tls13_label_traffic_secret_iv ("iv"); the HMAC state *)
(*    is freed with s2n_hmac_free on every path after s2n_hmac_new, and the  *)
(*    result is -1 as soon as a step fails and 0 otherwise.                  *)
(*                                                                           *)
(* s2n_tls13_secrets_get is not yet proved: the statement has its behaviour  *)
(* as the hypothesis s2n_tls13_secrets_get_contract_gcc13_O2 below, for the  *)
(* address slot of the secret of the type ty and mode md in the connection:  *)
(* for the hl bytes sv at slot, hl the length of the digests of the PRF of   *)
(* the cipher suite of the connection, the call returns 0 with the size of   *)
(* the output blob hl and the hl bytes sv in its buffer of 48 bytes, or -1;  *)
(* it writes only its stack (176 bytes), the size and the buffer of the      *)
(* output and the thread-local block. The contract is stated for secrets of  *)
(* a type already extracted (ty at most the extract_secret_type est of the   *)
(* connection), so that the call does not depend on the handshake state,     *)
(* for the PRFs of TLS 1.3 (4 and 5, SHA-256 and SHA-384, so that hl is at   *)
(* most 48) and the modes 0 and 1.                                           *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_expand_label), on  *)
(* success kms is at most ksize, the size of key is kms and its kms bytes at *)
(* kdata are                                                                 *)
(* tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H prf)                      *)
(* (s2n_hmac_block_gcc13_O2 prf) hl sv (tls_ascii "key") [] kms of           *)
(* common/tls13_hkdf.ml, and the size of iv is 12 and its 12 bytes at idata  *)
(* are those with the label tls_ascii "iv" and the length 12; for non-NULL   *)
(* pointers every relation of a context of AWS-LC that held before still     *)
(* holds (the contexts of the HMAC state are new, and freed at the end).     *)
(*                                                                           *)
(* The statement assumes that iv and key are not NULL (they are read without *)
(* tests) and the memory read apart from the memory written (the fields      *)
(* read, the blobs iv and key and their buffers of isize and ksize bytes);   *)
(* the label blobs and their data are in the library's writable data (the    *)
(* pointers set by RELATIVE relocations, with the values of tools/reloc.py), *)
(* and the statement has their contents as preconditions.                    *)
(* The fields of struct s2n_cipher that offsets.ml does not have are         *)
(* installed below (from gen_offsets.py with the structure added). The frame *)
(* is conditional (for the NULL errors only the stack and the thread-local   *)
(* block are written). The function uses 592 bytes of stack for its frame,   *)
(* and its callees 1072 + sk below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_secure_cipher_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Fields of struct s2n_cipher (from gen_offsets.py with the structure       *)
(* added).                                                                   *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cipher__key_material_size",48;
  "s2n_cipher__key_material_size_size",1;
  "s2n_cipher__set_decryption_key",72;
  "s2n_cipher__set_decryption_key_size",8;
  "s2n_cipher__set_encryption_key",80;
  "s2n_cipher__set_encryption_key_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_key_schedule_get_keying_material"; "s2n_tls13_secrets_get";
   "s2n_connection_get_secure_cipher"; "s2n_blob_init"; "s2n_hmac_new";
   "s2n_hkdf_expand_label"; "s2n_hmac_free"; "s2n_connection__secure";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__cipher";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_record_algorithm_size"; "s2n_cipher_size";
   "got_s2n_tls13_label_traffic_secret_key";
   "got_s2n_tls13_label_traffic_secret_iv";
   "data_s2n_tls13_label_traffic_secret_key";
   "data_s2n_tls13_label_traffic_secret_key_data";
   "data_s2n_tls13_label_traffic_secret_iv";
   "data_s2n_tls13_label_traffic_secret_iv_data";
   "rodata_s2n_zero_length_context"; "got_memset"; "got_memmove";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0 &&
                 layout "s2n_record_algorithm__cipher" = 0);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_secrets_get (see the header).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_secrets_get_contract_gcc13_O2 = new_definition
 `s2n_tls13_secrets_get_contract_gcc13_O2 (pc:num) (conn:int64) (ty:int32)
     (md:int32) (slot:int64) (tga:int64) (tlsb:int64) (ea:int64) (el:num)
     (ev:num) <=>
    !out odata sec cs prf est sv mmf stackpointer returnaddress.
      aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
      aligned 16 stackpointer /\
      tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
      memmove_contract mmf ea el ev /\
      ~(conn = word 0) /\ ~(out = word 0) /\ ~(odata = word 0) /\
      ~(sec = word 0) /\ ~(cs = word 0) /\ val ty <= val est /\
      (val prf = 4 \/ val prf = 5) /\ val md <= 1 /\
      ALL (nonoverlapping (word_sub stackpointer (word 176),176))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; word 0,1; conn,s2n_connection_size;
         sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4; out,12;
         odata,48] /\
      ALL (nonoverlapping (tlsb,libs2n_tls_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el] /\
      ALL (nonoverlapping (odata,48))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; out,12; conn,s2n_connection_size] /\
      ALL (nonoverlapping (out,12))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el] /\
      ALL (nonoverlapping (conn,s2n_connection_size))
        [word pc,libs2n_size; tlsb,libs2n_tls_size; ea,el; word 0,1;
         out,12]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = word(pc + s2n_tls13_secrets_get) /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = conn /\ read W1 s = ty /\ read W2 s = md /\
                read X3 s = out /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__secure))) s = sec /\
                read (memory :> bytes64(word_add sec
                       (word s2n_crypto_parameters__cipher_suite))) s = cs /\
                read (memory :> bytes32(word_add cs
                       (word s2n_cipher_suite__prf_alg))) s = prf /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__secrets__extract_secret_type)))
                     s = est /\
                read (memory :> bytes64 out) s = odata /\
                read (memory :> bytelist
                       (slot,EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)) s =
                sv /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev)
           (\s. read PC s = returnaddress /\
                (read X0 s = word 0 /\
                 read (memory :> bytes32(word_add out (word 8))) s =
                 word(EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) /\
                 read (memory :> bytelist
                        (odata,EL (val prf) s2n_hmac_digest_sizes_gcc13_O2))
                      s = sv \/
                 read X0 s = word 0xffffffff))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176);
                       memory :> bytes(word_add out (word 8),4);
                       memory :> bytes(odata,48);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ty md iv key sec cs ra ciph prf kms est slot sv kdata ksize idata
   isize fips mds (H:num->byte list->byte list) HL m pc returnaddress
   stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty md slot tga tlsb ea
       el ev /\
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
     (val prf = 4 \/ val prf = 5) /\
     HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2 /\
     val ty <= val est /\ val md <= 1 /\ ~bit 0 fips /\
     ~(iv = word 0) /\ ~(key = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1664)),sk + 1664))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
            [word pc,libs2n_size;
             word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size; ea,el; word 0,1] /\
          (~(sec = word 0)
           ==> ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                 [word_sub stackpointer (word(sk + 1664)),sk + 1664;
                  tlsb,libs2n_tls_size] /\
               (~(cs = word 0)
                ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                      [word_sub stackpointer (word(sk + 1664)),sk + 1664;
                       tlsb,libs2n_tls_size] /\
                    (~(ra = word 0)
                     ==> ALL (nonoverlapping (ra,s2n_record_algorithm_size))
                           [word_sub stackpointer (word(sk + 1664)),
                            sk + 1664; tlsb,libs2n_tls_size] /\
                         (~(ciph = word 0)
                          ==> ALL (nonoverlapping (ciph,s2n_cipher_size))
                                [word_sub stackpointer (word(sk + 1664)),
                                 sk + 1664; tlsb,libs2n_tls_size]))))) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(cs = word 0) /\
      ~(ra = word 0) /\ ~(ciph = word 0)
      ==> ALL (nonoverlapping
                (slot,EL (val prf) s2n_hmac_digest_sizes_gcc13_O2))
            [word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
            [tlsb,libs2n_tls_size; ka,kl] /\
          ALL (nonoverlapping
                (word_add ciph (word s2n_cipher__key_material_size),1))
            [tlsb,libs2n_tls_size; ka,kl] /\
          ALL (nonoverlapping (key,12))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size; ea,el; ka,kl; kdata,val ksize; iv,12;
             idata,val isize] /\
          ALL (nonoverlapping (iv,12))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size; ea,el; ka,kl; kdata,val ksize;
             idata,val isize] /\
          ALL (nonoverlapping (kdata,val ksize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size; ea,el; ka,kl; idata,val isize;
             word 0,1] /\
          ALL (nonoverlapping (idata,val isize))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1664)),sk + 1664;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_tls13_key_schedule_get_keying_material) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = ty /\ read W2 s = md /\
               read X3 s = iv /\ read X4 s = key /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes32(word_add conn
                       (word s2n_connection__secrets__extract_secret_type)))
                         s = est /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                         cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__record_alg))) s =
                              ra /\
                              read (memory :> bytes32(word_add cs
                                     (word s2n_cipher_suite__prf_alg))) s =
                              prf /\
                              (~(ra = word 0)
                               ==> read (memory :> bytes64(word_add ra
                                          (word s2n_record_algorithm__cipher)))
                                        s = ciph /\
                                   (~(ciph = word 0)
                                    ==> read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__key_material_size)))
                                             s = kms /\
                                        read (memory :> bytelist(slot,
                                          EL (val prf)
                                            s2n_hmac_digest_sizes_gcc13_O2))
                                             s = sv /\
                                        read (memory :> bytes64 key) s =
                                        kdata /\
                                        read (memory :> bytes32
                                          (word_add key (word 8))) s =
                                        ksize /\
                                        read (memory :> bytes64 iv) s =
                                        idata /\
                                        read (memory :> bytes32
                                          (word_add iv (word 8))) s =
                                        isize))))) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key) /\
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
                      (word(pc + got_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv) /\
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
               (if conn = word 0 \/ sec = word 0 \/ cs = word 0 \/
                   ra = word 0 \/ ciph = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_md_ctx_frame mdr ko m (word 0) m') /\
                  (read X0 s = word 0 /\ val kms <= val ksize /\
                   read (memory :> bytes32(word_add key (word 8))) s =
                   word_zx kms /\
                   read (memory :> bytelist(kdata,val kms)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val prf))
                     (s2n_hmac_block_gcc13_O2 (val prf))
                     (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) sv
                     (tls_ascii "key") [] (val kms) /\
                   read (memory :> bytes32(word_add iv (word 8))) s =
                   word 12 /\
                   read (memory :> bytelist(idata,12)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val prf))
                     (s2n_hmac_block_gcc13_O2 (val prf))
                     (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) sv
                     (tls_ascii "iv") [] 12 \/
                   read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1664)),
                                      sk + 1664)] ,,
           (if conn = word 0 \/ sec = word 0 \/ cs = word 0 \/
               ra = word 0 \/ ciph = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add key (word 8),4);
                            memory :> bytes(word_add iv (word 8),4);
                            memory :> bytes(kdata,val ksize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
