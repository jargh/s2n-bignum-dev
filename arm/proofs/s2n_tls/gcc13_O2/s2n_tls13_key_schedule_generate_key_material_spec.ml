(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_generate_key_material(conn, mode, key_material) in *)
(* the image: the TLS 1.3 traffic key and IV of RFC 8446, 7.3 for the        *)
(* application traffic secret of the 32-bit mode md (1 for the client, 0 for *)
(* the server) of the struct s2n_connection at conn, in the struct           *)
(* s2n_key_material at km. First s2n_key_material_init(km, conn) (see its    *)
(* spec file) sets up the blobs of km over its key block; if it fails the    *)
(* result is -1 (with its error). Otherwise                                  *)
(* s2n_tls13_key_schedule_get_keying_material(conn, 3, md, iv, key) (see its *)
(* spec file; the secret type 3 is the master secret, whose secrets of md    *)
(* are its application traffic secrets) derives the key and the IV into the  *)
(* blobs of md set up by s2n_key_material_init (client_iv and client_key for *)
(* md 1, server_iv and server_key otherwise): the result is 0 if it succeeds *)
(* and -1 otherwise.                                                         *)
(*                                                                           *)
(* So, with the sizes mac, kms and iv of s2n_key_material_init_spec.ml and   *)
(* the preconditions of s2n_tls13_key_schedule_get_keying_material (the      *)
(* secret sv of the type 3 and md at slot, the hypothesis                    *)
(* s2n_tls13_secrets_get_contract_gcc13_O2 for it, 3 at most the extract     *)
(* secret type est of the connection, outside FIPS mode), the errors of      *)
(* s2n_key_material_init are as in its spec file, and otherwise, for         *)
(* non-NULL pointers, the relations of the digest contexts of AWS-LC are     *)
(* kept, and either the result is -1 or it is 0, the kms bytes of the key of *)
(* md (at 2 mac + kms bytes into the key block for the server, 2 mac for the *)
(* client) are tls_hkdf_expand_label ... sv (tls_ascii "key") [] kms, the 12 *)
(* bytes of the IV of md (2 mac + 2 kms + iv for the server, 2 mac + 2 kms   *)
(* for the client) are those with the label tls_ascii "iv" and the length    *)
(* 12, the size of the key blob is kms and that of the IV blob 12. The       *)
(* result is -1 in particular if the IV blob has fewer than 12 bytes.        *)
(*                                                                           *)
(* The statement assumes the memory read apart from the memory written; the  *)
(* frame is conditional (for the NULL errors and the error of the HMAC       *)
(* algorithm only the stack and the thread-local block are written). The     *)
(* function uses 48 bytes of stack for its frame, and its callees 1664 + sk  *)
(* below it.                                                                 *)
(* ========================================================================= *)


needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_material_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_get_keying_material_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_key_schedule_generate_key_material"; "s2n_key_material_init";
   "s2n_tls13_key_schedule_get_keying_material";
   "s2n_key_material__client_key__size";
   "s2n_key_material__server_key__size";
   "s2n_key_material__client_iv__size"; "s2n_key_material__server_iv__size";
   "s2n_key_material__key_block_size"; "s2n_key_material_size";
   "S2N_COMPOSITE"; "S2N_ERR_NULL"; "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn md km sec cs ra ciph ver halg ctype ivb mks kms mac iv prf est slot sv
   fips mds (H:num->byte list->byte list) HL m pc returnaddress stackpointer
   tga nwf fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn (word 3) md slot tga
       tlsb ea el ev /\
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
     3 <= val est /\ val md <= 1 /\ ~bit 0 fips /\
     s2n_key_material_mac_size_gcc13_O2 ctype mks halg = mac /\
     s2n_key_material_iv_size_gcc13_O2 ctype ver ivb = iv /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1712)),sk + 1712))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(km = word 0)
      ==> ALL (nonoverlapping (km,s2n_key_material_size))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1712)),sk + 1712;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]) /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
            [word pc,libs2n_size;
             word_sub stackpointer (word(sk + 1712)),sk + 1712;
             tlsb,libs2n_tls_size; ea,el; word 0,1;
             km,s2n_key_material_size] /\
          (~(sec = word 0)
           ==> ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                 [word_sub stackpointer (word(sk + 1712)),sk + 1712;
                  tlsb,libs2n_tls_size; km,s2n_key_material_size] /\
               (~(cs = word 0)
                ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                      [word_sub stackpointer (word(sk + 1712)),sk + 1712;
                       tlsb,libs2n_tls_size; ka,kl;
                       km,s2n_key_material_size] /\
                    (~(ra = word 0)
                     ==> ALL (nonoverlapping (ra,s2n_record_algorithm_size))
                           [word_sub stackpointer (word(sk + 1712)),
                            sk + 1712; tlsb,libs2n_tls_size;
                            km,s2n_key_material_size] /\
                         (~(ciph = word 0)
                          ==> ALL (nonoverlapping (ciph,s2n_cipher_size))
                                [word_sub stackpointer (word(sk + 1712)),
                                 sk + 1712; tlsb,libs2n_tls_size; ka,kl;
                                 km,s2n_key_material_size] /\
                              ALL (nonoverlapping
                                (slot,EL (val prf)
                                        s2n_hmac_digest_sizes_gcc13_O2))
                                [word_sub stackpointer (word(sk + 1712)),
                                 sk + 1712; tlsb,libs2n_tls_size;
                                 km,s2n_key_material_size])))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_tls13_key_schedule_generate_key_material) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = md /\ read X2 s = km /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes8(word_add conn
                       (word s2n_connection__actual_protocol_version))) s =
                    ver /\
                    read (memory :> bytes32(word_add conn
                       (word s2n_connection__secrets__extract_secret_type)))
                         s = est /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64 sec) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__record_alg))) s =
                              ra /\
                              read (memory :> bytes32(word_add cs
                                     (word s2n_cipher_suite__prf_alg))) s =
                              prf /\
                              (~(ra = word 0)
                               ==> read (memory :> bytes64 ra) s = ciph /\
                                   read (memory :> bytes32(word_add ra
                                     (word s2n_record_algorithm__hmac_alg)))
                                        s = halg /\
                                   (~(ciph = word 0)
                                    ==> read (memory :> bytes32 ciph) s =
                                        ctype /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__io__cbc__block_size)))
                                             s = ivb /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                         s2n_cipher__io__comp__mac_key_size)))
                                             s = mks /\
                                        read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__key_material_size)))
                                             s = kms /\
                                        read (memory :> bytelist(slot,
                                          EL (val prf)
                                            s2n_hmac_digest_sizes_gcc13_O2))
                                             s = sv))))) /\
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
               (if km = word 0 \/ conn = word 0 \/ sec = word 0 \/
                   cs = word 0 \/ ra = word 0 \/ ciph = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(val ctype = S2N_COMPOSITE) /\ 8 < val halg then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM
                else if s2n_key_material__key_block_size <
                        2 * mac + 2 * val kms + 2 * iv
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_md_ctx_frame mdr ko m (word 0) m') /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32(word_add km
                     (word(if val md = 1
                           then s2n_key_material__client_key__size
                           else s2n_key_material__server_key__size)))) s =
                   word_zx kms /\
                   read (memory :> bytelist(word_add km
                     (word(if val md = 1 then 2 * mac
                           else 2 * mac + val kms)),
                     val kms)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val prf))
                     (s2n_hmac_block_gcc13_O2 (val prf))
                     (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) sv
                     (tls_ascii "key") [] (val kms) /\
                   read (memory :> bytes32(word_add km
                     (word(if val md = 1
                           then s2n_key_material__client_iv__size
                           else s2n_key_material__server_iv__size)))) s =
                   word 12 /\
                   read (memory :> bytelist(word_add km
                     (word(if val md = 1 then 2 * mac + 2 * val kms
                           else 2 * mac + 2 * val kms + iv)),
                     12)) s =
                   tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val prf))
                     (s2n_hmac_block_gcc13_O2 (val prf))
                     (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2) sv
                     (tls_ascii "iv") [] 12 \/
                   read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1712)),
                                      sk + 1712)] ,,
           (if km = word 0 \/ conn = word 0 \/ sec = word 0 \/
               cs = word 0 \/ ra = word 0 \/ ciph = word 0 \/
               ~(val ctype = S2N_COMPOSITE) /\ 8 < val halg
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(km,s2n_key_material_size);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
