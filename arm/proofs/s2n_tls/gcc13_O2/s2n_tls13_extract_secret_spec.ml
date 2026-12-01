(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_extract_secret(conn, secret_type) in the image: the steps of    *)
(* the TLS 1.3 key schedule (RFC 8446, 7.1) that compute the extract secret  *)
(* of the struct s2n_connection at conn up to the 32-bit type stype (an      *)
(* s2n_extract_secret_type_t: 1 the Early Secret, 2 the Handshake Secret, 3  *)
(* the Master Secret). It tests conn, the crypto parameters sec (at          *)
(* s2n_connection__secure), their cipher suite cs and the handshake hashes   *)
(* (at s2n_connection__handshake__hashes) for NULL (S2N_ERR_NULL), and       *)
(* reports S2N_ERR_SAFETY for the types 0 and above 3. Then, from the type   *)
(* est + 1 after the current type est of the extract secret (at              *)
(* s2n_connection__secrets__extract_secret_type) up to stype, it calls the   *)
(* method of each type from the table data_extract_methods (relocated        *)
(* pointers: s2n_extract_early_secret_for_schedule,                          *)
(* s2n_extract_handshake_secret, s2n_extract_master_secret; a NULL entry is  *)
(* S2N_ERR_NULL), with the result -1 as soon as one returns non-zero, and    *)
(* after each success sets est to that type; the result is 0 (also when est  *)
(* is already at least stype, when nothing is written).                      *)
(*                                                                           *)
(* So, with the statements of s2n_extract_early_secret_for_schedule_spec.ml  *)
(* and s2n_extract_master_secret_spec.ml: for est 0 and stype 1 the extract  *)
(* secret is the Early Secret of that spec (HKDF-Extract(0, 0) without a     *)
(* pre-shared key, or the key's early secret) and est becomes 1; for est 2   *)
(* and stype 3 it is the Master Secret, tls_hkdf_extract of the              *)
(* Derive-Secret of the Handshake Secret sb with tls_ascii "derived", and of *)
(* the zeros, and est becomes 3 (on success). The statement does not cover   *)
(* the steps that compute the Handshake Secret (est below 2 and stype at     *)
(* least 2): s2n_extract_handshake_secret is not verified here (it needs the *)
(* shared secret of s2n_tls13_compute_shared_secret and the allocator). It   *)
(* assumes est at most 3, the slots of the table, and the assumptions of the *)
(* two methods (whose statements exclude the client with early data          *)
(* requested and are for the PRFs of TLS 1.3); the facts that only the       *)
(* extraction steps need (the slots, the mode, the early data state, the     *)
(* pre-shared key, the hashes of the empty string, the label "derived" and   *)
(* the zeros) are assumed only when est is below stype. The function uses 48 *)
(* bytes of stack for its frame, and its callees 1872 + sk below it.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_for_schedule_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_master_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_extract_secret"; "data_extract_methods";
   "s2n_extract_early_secret_for_schedule"; "s2n_extract_master_secret";
   "s2n_connection__handshake__hashes";
   "s2n_connection__secrets__extract_secret_type"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stype sec cs alg est hs sb mode eds psk palg edata esize eb fips mds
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
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(conn = word 0) /\ ~(sec = word 0) /\ ~(cs = word 0) /\
     ~(hs = word 0) /\ val est <= 3 /\
     ~(val est < 2 /\ 2 <= val stype /\ val stype <= 3) /\
     (val est < val stype ==> ~(mode = word S2N_CLIENT /\ eds = word 1)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1920)),sk + 1920))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     (val est < val stype /\ ~(psk = word 0)
      ==> val esize <= 48 /\ (~(esize = word 0) ==> ~(edata = word 0)) /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 1920)),
                               sk + 1920))
            [psk,s2n_psk_size; edata,val esize] /\
          ALL (nonoverlapping (edata,val esize))
            [tlsb,libs2n_tls_size; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_extract_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = stype /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               (val est < val stype
                ==> read (memory :> bytes64
                           (word(pc + data_extract_methods + 8))) s =
                    word(pc + s2n_extract_early_secret_for_schedule) /\
                    read (memory :> bytes64
                           (word(pc + data_extract_methods + 24))) s =
                    word(pc + s2n_extract_master_secret) /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk)))
                         s = psk /\
                    (~(psk = word 0)
                     ==> read (memory :> bytes32(word_add psk
                                (word s2n_psk__hmac_alg))) s = palg /\
                         read (memory :> bytes64(word_add psk
                                (word s2n_psk__early_secret__data))) s =
                         edata /\
                         read (memory :> bytes32(word_add psk
                                (word s2n_psk__early_secret__size))) s =
                         esize /\
                         read (memory :> bytelist(edata,val esize)) s =
                         eb) /\
                    s2n_tls13_empty_digests_gcc13_O2 H pc s /\
                    s2n_tls13_label_gcc13_O2 pc
                      got_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret_data "derived" s /\
                    read (memory :> bytes(word(pc + data_zero_value_bytes),
                                          48)) s = 0) /\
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
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (if val stype = 0 \/ 3 < val stype then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val stype <= val est then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__secrets__extract_secret_type))) s =
                  est /\
                  read (memory :> bytelist(word_add conn
                         (word s2n_tls13_secret_extract),
                         EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb
                else if val est = 0 then
                  (if psk = word 0 then
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__secrets__extract_secret_type)))
                          s = word 1 /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_tls13_secret_extract),
                            EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                     tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                       (s2n_hmac_block_gcc13_O2 (val alg))
                       (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                          (word 0))
                       (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                          (word 0)) \/
                     read X0 s = word 0xffffffff
                   else if ~(palg = alg) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SAFETY
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__secrets__extract_secret_type)))
                          s = word 1 /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_tls13_secret_extract),val esize)) s =
                     eb)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__secrets__extract_secret_type))) s =
                  word 3 /\
                  read (memory :> bytelist(word_add conn
                         (word s2n_tls13_secret_extract),
                         EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                  tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                      (s2n_hmac_block_gcc13_O2 (val alg))
                      (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                      (tls_ascii "derived") [])
                    (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                       (word 0)) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1920)),
                                      sk + 1920);
                      memory :> bytes(word_add conn
                                 (word s2n_tls13_secret_extract),48);
                      memory :> bytes(word_add conn (word
                        s2n_connection__secrets__extract_secret_type),4);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
