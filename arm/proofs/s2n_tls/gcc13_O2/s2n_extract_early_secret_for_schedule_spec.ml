(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extract_early_secret_for_schedule(conn) in the image: the Early       *)
(* Secret of the TLS 1.3 key schedule (RFC 8446, 7.1) into the extract       *)
(* secret of the struct s2n_connection at conn. For a NULL conn the error    *)
(* S2N_ERR_NULL is reported. The pre-shared key used is the chosen one (the  *)
(* pointer psk at s2n_connection__psk_params__chosen_psk), except for a      *)
(* client (mode S2N_CLIENT) whose early data state (at                       *)
(* s2n_connection__early_data_state) is 1 (S2N_EARLY_DATA_REQUESTED), which  *)
(* takes the first key of its list with s2n_array_get. Without a key (psk    *)
(* NULL) the early secret is HKDF-Extract(0, 0): s2n_extract_secret(alg,     *)
(* zeros, zeros, secret) for the PRF alg of the cipher suite, two blobs of   *)
(* the hl zero bytes that the library keeps at data_zero_value_bytes (hl the *)
(* length of the digests of alg, from s2n_hmac_digest_size) and the blob of  *)
(* hl bytes at the extract secret (s2n_tls13_secret_extract); the result is  *)
(* 0 if that returns 0 and -1 otherwise. With a key, its HMAC algorithm (at  *)
(* s2n_psk__hmac_alg) must be alg (S2N_ERR_SAFETY otherwise), and the esize  *)
(* bytes of the early secret of the key (the blob at s2n_psk__early_secret,  *)
(* which s2n_extract_early_secret computes) are copied to the extract secret *)
(* (s2n_ensure_memmove_trace, nothing for esize 0); the result is 0.         *)
(*                                                                           *)
(* So, with the statement of s2n_extract_secret_spec.ml, without a key and   *)
(* on success the hl bytes of the extract secret are tls_hkdf_extract        *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) (REPLICATE   *)
(* hl (word 0)) (REPLICATE hl (word 0)), and with a key of the PRF they are  *)
(* its early secret eb. Every relation of a context of AWS-LC that held      *)
(* before still holds.                                                       *)
(*                                                                           *)
(* The statement does not cover the client with early data requested (a      *)
(* precondition; s2n_array_get is not verified), and is for the PRFs of TLS  *)
(* 1.3, alg 4 or 5. It assumes that conn is not NULL, that the early secret  *)
(* of a key has at most 48 bytes (the size of the extract secret, as when    *)
(* s2n_extract_early_secret computed it for the PRF) and a data pointer if   *)
(* it has a size, the assumptions of the callees, that the 48 bytes at       *)
(* data_zero_value_bytes (zero when the library is loaded and never written) *)
(* are 0, and the connection apart from the library, the thread-local block  *)
(* and AWS-LC's region. The function uses 144 bytes of stack for its frame,  *)
(* and its callees 848 + sk below it.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of struct s2n_psk read (from gen_offsets.py with the structure *)
(* added).                                                                   *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_psk_size",168;
  "s2n_psk__secret",32;
  "s2n_psk__secret__data",32;
  "s2n_psk__secret__size",40;
  "s2n_psk__hmac_alg",56;
  "s2n_psk__hmac_alg_size",4;
  "s2n_psk__early_secret",72;
  "s2n_psk__early_secret__data",72;
  "s2n_psk__early_secret__size",80];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extract_early_secret_for_schedule"; "s2n_hmac_digest_size_fn";
   "s2n_extract_secret"; "s2n_ensure_memmove_trace"; "s2n_array_get";
   "data_zero_value_bytes"; "s2n_tls13_secret_extract";
   "s2n_connection__mode"; "s2n_connection__early_data_state";
   "s2n_connection__psk_params__chosen_psk"; "S2N_CLIENT";
   "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec cs alg mode eds psk palg edata esize eb fips mds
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
     ~bit 0 fips /\ ~(conn = word 0) /\
     ~(mode = word S2N_CLIENT /\ eds = word 1) /\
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
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 992)),sk + 992))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     (~(psk = word 0)
      ==> val esize <= 48 /\ (~(esize = word 0) ==> ~(edata = word 0)) /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 992)),
                               sk + 992))
            [psk,s2n_psk_size; edata,val esize] /\
          ALL (nonoverlapping (edata,val esize))
            [tlsb,libs2n_tls_size; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extract_early_secret_for_schedule) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__psk_params__chosen_psk))) s =
               psk /\
               (~(psk = word 0)
                ==> read (memory :> bytes32(word_add psk
                           (word s2n_psk__hmac_alg))) s = palg /\
                    read (memory :> bytes64(word_add psk
                           (word s2n_psk__early_secret__data))) s = edata /\
                    read (memory :> bytes32(word_add psk
                           (word s2n_psk__early_secret__size))) s = esize /\
                    read (memory :> bytelist(edata,val esize)) s = eb) /\
               read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s =
               0 /\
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
               (if psk = word 0 then
                  read X0 s = word 0 /\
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
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(word_add conn
                         (word s2n_tls13_secret_extract),val esize)) s =
                  eb))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 992)),
                                      sk + 992);
                      memory :> bytes(word_add conn
                                 (word s2n_tls13_secret_extract),48);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
