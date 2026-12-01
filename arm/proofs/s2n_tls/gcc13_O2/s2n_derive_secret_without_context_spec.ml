(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_derive_secret_without_context(conn, input_secret_type, output) in the *)
(* image: Derive-Secret(Secret, "derived", "") of the TLS 1.3 key schedule   *)
(* (RFC 8446, 7.1) for the struct s2n_connection at conn, from its current   *)
(* extract secret, into the struct s2n_blob at out (output). If the 32-bit   *)
(* extract_secret_type est of the connection (the step of the schedule that  *)
(* computed the extract secret) is not the 32-bit ist (input_secret_type),   *)
(* the error S2N_ERR_SECRET_SCHEDULE_STATE is reported and the result is -1. *)
(* Otherwise, with the 32-bit PRF alg of the cipher suite cs (the pointer at *)
(* s2n_crypto_parameters__cipher_suite of the parameters sec at              *)
(* s2n_connection__secure) and the length hl of its digests from             *)
(* s2n_hmac_digest_size (0 if that fails), it builds in its frame the blob   *)
(* of the hl bytes sb of the extract secret (at s2n_tls13_secret_extract of  *)
(* the connection) and the blob of the hl bytes of the hash of the empty     *)
(* string that the library keeps for SHA-256 (alg 4) and SHA-384 (alg 5) at  *)
(* data_sha256_empty_digest and data_sha384_empty_digest (NULL for other     *)
(* algorithms), and calls s2n_derive_secret(alg, secret, label, context,     *)
(* out) with the label blob s2n_tls13_label_derived_secret ("derived", read  *)
(* through its GOT slot); the result is 0 if that returns 0 and -1           *)
(* otherwise.                                                                *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_derive_secret), with    *)
(* the hashes of the empty string as the hypothesis of fixed form            *)
(* s2n_tls13_empty_digests_gcc13_O2 below (they are H 4 [] and H 5 [], where *)
(* H is the hash of crypto_contracts.ml), and the label blob, its string and *)
(* its GOT slot as s2n_tls13_label_gcc13_O2 below, on success the size of    *)
(* out is hl and its hl bytes are tls_derive_secret                          *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) hl sb        *)
(* (tls_ascii "derived") [] of common/tls13_hkdf.ml, Derive-Secret(Secret,   *)
(* "derived", ""); in every case every relation of a context of AWS-LC that  *)
(* held before still holds. The hashes of the empty string and the label are *)
(* in the writable data of the library (the hashes are computed when the     *)
(* library is initialized, the label blob and its string are data with       *)
(* relocated pointers): the hypotheses are to be discharged from the         *)
(* initialization and the loader.                                            *)
(*                                                                           *)
(* The statement is for the PRFs of the cipher suites of TLS 1.3, alg 4      *)
(* (HMAC-SHA256) or 5 (HMAC-SHA384); for the other algorithms the code would *)
(* pass a NULL context of hl bytes. It assumes that conn and out are not     *)
(* NULL (all callers pass their own), that the buffer of out (data odata,    *)
(* olen bytes; its old size is not read) has at least hl bytes, and that the *)
(* memory read is apart from the memory written; the library's writable data *)
(* do not contain the address 0. The function uses 112 bytes of stack for    *)
(* its frame, and s2n_derive_secret 1584 + sk below it.                      *)
(*                                                                           *)
(* The file also installs the offsets of the secrets of TLS 1.3 in the       *)
(* connection (struct s2n_tls13_secrets, the member tls13 of the union       *)
(* s2n_connection__secrets__version; gen_offsets.py with the structure       *)
(* added), with the short names s2n_tls13_secret_* for their offsets in the  *)
(* connection.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_tls13_secrets (from gen_offsets.py), and the     *)
(* offsets of its fields in the connection.                                  *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_tls13_secrets_size",388;
  "s2n_tls13_secrets__extract_secret",0;
  "s2n_tls13_secrets__extract_secret_size",48;
  "s2n_tls13_secrets__client_early_secret",48;
  "s2n_tls13_secrets__client_early_secret_size",48;
  "s2n_tls13_secrets__client_handshake_secret",96;
  "s2n_tls13_secrets__client_handshake_secret_size",48;
  "s2n_tls13_secrets__server_handshake_secret",144;
  "s2n_tls13_secrets__server_handshake_secret_size",48;
  "s2n_tls13_secrets__client_app_secret",192;
  "s2n_tls13_secrets__client_app_secret_size",48;
  "s2n_tls13_secrets__server_app_secret",240;
  "s2n_tls13_secrets__server_app_secret_size",48;
  "s2n_tls13_secrets__resumption_master_secret",288;
  "s2n_tls13_secrets__resumption_master_secret_size",48;
  "s2n_tls13_secrets__exporter_master_secret",336;
  "s2n_tls13_secrets__exporter_master_secret_size",48;
  "s2n_tls13_secret_extract",184;
  "s2n_tls13_secret_client_early",232;
  "s2n_tls13_secret_client_hs",280;
  "s2n_tls13_secret_server_hs",328;
  "s2n_tls13_secret_client_app",376;
  "s2n_tls13_secret_server_app",424;
  "s2n_tls13_secret_resumption",472;
  "s2n_tls13_secret_exporter",520];;

let () =
  let base = layout "s2n_connection__secrets__version" in
  List.iter (fun (s,f) ->
    if layout ("s2n_tls13_secret_" ^ s) <>
       base + layout ("s2n_tls13_secrets__" ^ f ^ "_secret")
    then failwith ("s2n_tls13_secret_" ^ s))
   ["extract","extract"; "client_early","client_early";
    "client_hs","client_handshake"; "server_hs","server_handshake";
    "client_app","client_app"; "server_app","server_app";
    "resumption","resumption_master"; "exporter","exporter_master"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_derive_secret_without_context"; "s2n_derive_secret";
   "s2n_hmac_digest_size_fn"; "s2n_connection__secure";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_connection_size"; "data_sha256_empty_digest";
   "data_sha384_empty_digest"; "got_s2n_tls13_label_derived_secret";
   "data_s2n_tls13_label_derived_secret";
   "data_s2n_tls13_label_derived_secret_data"; "got_memset";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of fixed form about the writable data: the hashes of the   *)
(* empty string for SHA-256 and SHA-384 (s2n_hash_algorithm 4 and 5), and a  *)
(* label of RFC 8446 (an s2n_blob at blob in the data, with its GOT slot at  *)
(* got, whose data pointer is the address data of the string str).           *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_empty_digests_gcc13_O2 = new_definition
 `s2n_tls13_empty_digests_gcc13_O2 (H:num->byte list->byte list) pc s <=>
    read (memory :> bytelist(word(pc + data_sha256_empty_digest),32)) s =
    H 4 [] /\
    read (memory :> bytelist(word(pc + data_sha384_empty_digest),48)) s =
    H 5 []`;;

let s2n_tls13_label_gcc13_O2 = new_definition
 `s2n_tls13_label_gcc13_O2 pc got blob data (str:string) s <=>
    read (memory :> bytes64(word(pc + got))) s = word(pc + blob) /\
    read (memory :> bytes64(word(pc + blob))) s = word(pc + data) /\
    read (memory :> bytes32(word_add (word(pc + blob)) (word 8))) s =
    word(LENGTH str) /\
    read (memory :> bytelist(word(pc + data),LENGTH str)) s = tls_ascii str`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ist out sec cs alg est sb odata osize olen fips mds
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
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen /\
     ~bit 0 fips /\
     ~(conn = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1696)),sk + 1696))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4; out,12;
          odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_derive_secret_without_context) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = ist /\ read X2 s = out /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
               s2n_tls13_empty_digests_gcc13_O2 H pc s /\
               s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret_data "derived" s /\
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
               (if est = ist then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                    (tls_ascii "derived") [] \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1696)),
                                      sk + 1696);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
