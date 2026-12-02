(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_find_name_matching_certs(conn) in the image: the certificates of *)
(* the configuration that match the server name that the client sent, for a  *)
(* server's struct s2n_connection at conn. The name is the bytes before the  *)
(* first NUL of the buffer of 256 bytes sn at s2n_connection__server_name    *)
(* (where s2n_client_server_name_recv copies the host name of the            *)
(* server_name extension of the ClientHello, RFC 6066, 3); strlen gives its  *)
(* length. If the name is empty, the result is 0 and nothing is written.     *)
(* Otherwise the name is copied to a buffer in the frame (by s2n_blob_init   *)
(* and s2n_ensure_memmove_trace) and put in lower case by                    *)
(* s2n_blob_char_to_lower, giving key = s2n_fnmc_key_gcc13_O2 sn below, and  *)
(* key is looked up, by s2n_find_cert_matches, in the configuration's map of *)
(* domain names (map, the pointer at s2n_config__domain_name_to_cert_map of  *)
(* the configuration config, the pointer at s2n_connection__config): if it   *)
(* is there, its 4 certificate pointers are copied to the array exact (the   *)
(* 32 bytes at s2n_connection__handshake_params__exact_sni_matches) and the  *)
(* byte exists (at ..._exact_sni_match_exists) becomes 1. If after that      *)
(* exists is 0 (the name is not in the map, and the byte was 0), the         *)
(* wildcard name wkey = s2n_cwh_wildcard_gcc13_O2 key is made by             *)
(* s2n_create_wildcard_hostname, from a stuffer on key (s2n_stuffer_init and *)
(* s2n_stuffer_skip_write) into a second buffer of 256 bytes in the frame    *)
(* (s2n_blob_init and s2n_stuffer_init): "*" followed by key from its first  *)
(* "." (the first label replaced by "*"). If key has no ".", the result is 0 *)
(* and nothing more is written; otherwise wkey is looked up, and if it is in *)
(* the map its certificates go to the array wc (..._wc_sni_matches) and the  *)
(* byte wcexists (..._wc_sni_match_exists) becomes 1. At the end (unless key *)
(* has no "."), the bit server_name_used (bit 5 of the first 32-bit word w0  *)
(* of the connection) is set if exists or wcexists is not 0 (it is never     *)
(* cleared). The result is 0, or -1 if a lookup fails.                       *)
(*                                                                           *)
(* The matching relates to RFC 6066, 3 and to the usual matching of DNS      *)
(* names (RFC 6125, 6.4) as follows: the name, with its ASCII letters put in *)
(* lower case, is compared as a string of bytes with the names in the map    *)
(* (those of the configured certificates), so when those are in lower case   *)
(* the comparison is case-insensitive for ASCII letters, as DNS names are    *)
(* compared (other bytes are compared exactly). A wildcard name              *)
(* "*.example.com" in the map matches the names whose first label (the bytes *)
(* up to the first dot) is any string and whose rest is equal, so "*" stands *)
(* for one whole first label (never part of a label, never several labels,   *)
(* and never a name with no dot). An exact match takes precedence over a     *)
(* wildcard one.                                                             *)
(*                                                                           *)
(* The callees' behaviour comes from their statements; s2n_map_lookup is the *)
(* contract s2n_fcm_lookup_contract_gcc13_O2 of                              *)
(* s2n_find_cert_matches_callees_spec.ml (the theorem of s2n_map_lookup with *)
(* its hypotheses about the library taken out) for the map, given by its     *)
(* representation s2n_map_gcc13_O2 of s2n_map_lookup_spec.ml, strlen the     *)
(* contract of s2n_alpn_send_spec.ml and __ctype_tolower_loc that of         *)
(* s2n_blob_char_to_lower_spec.ml (the "C" locale). The lookups may fail     *)
(* (the AWS-LC functions of the hash of the key may fail), with the result   *)
(* -1; the contexts of AWS-LC other than NULL keep their relations. The      *)
(* statement assumes a NUL in the buffer of the name (so it has at most 255  *)
(* bytes and the error S2N_ERR_SAFETY for a longer one cannot happen), that  *)
(* the values of the map have 32 bytes, apart from the two arrays, and that  *)
(* the frame and the stack of the callees (4880 bytes, 4096 of them for the  *)
(* lookup) are apart from the address 0 (the callees test the addresses of   *)
(* the frame for NULL). It uses 720 bytes of stack for its frame.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_char_to_lower_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_create_wildcard_hostname_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_conn_find_name_matching_certs"; "s2n_connection__config";
   "s2n_connection__server_name"; "s2n_connection__server_name_used";
   "s2n_connection__handshake_params__exact_sni_matches";
   "s2n_connection__handshake_params__wc_sni_matches";
   "s2n_connection__handshake_params__exact_sni_match_exists";
   "s2n_connection__handshake_params__wc_sni_match_exists";
   "s2n_config__domain_name_to_cert_map"; "s2n_connection_size";
   "s2n_config_size"; "got_strlen"; "got_memmove"; "got_ctype_tolower_loc"];;

let () = assert (layout "s2n_connection__server_name_used" = 0 &&
                 layout "s2n_connection__server_name_used_bit" = 5);;

(* Shorter names for the fields of the connection that the function writes  *)

install_layout
 ["s2n_fnmc_exact",
  layout "s2n_connection__handshake_params__exact_sni_matches";
  "s2n_fnmc_wc", layout "s2n_connection__handshake_params__wc_sni_matches";
  "s2n_fnmc_exists",
  layout "s2n_connection__handshake_params__exact_sni_match_exists";
  "s2n_fnmc_wcexists",
  layout "s2n_connection__handshake_params__wc_sni_match_exists"];;

(* ------------------------------------------------------------------------- *)
(* The name in the buffer sn (the bytes before its first NUL) and the key    *)
(* that is looked up (the name in lower case).                               *)
(* ------------------------------------------------------------------------- *)

let s2n_fnmc_name_gcc13_O2 = new_definition
 `s2n_fnmc_name_gcc13_O2 (sn:byte list) =
    SUB_LIST(0,s2n_stc_index (word 0) sn) sn`;;

let s2n_fnmc_key_gcc13_O2 = new_definition
 `s2n_fnmc_key_gcc13_O2 (sn:byte list) =
    MAP s2n_bctl_tolower (s2n_fnmc_name_gcc13_O2 sn)`;;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sn w0 e0 wc0 config map pc returnaddress stackpointer tga mmf slf
   tlf tl tt tlsb ea el ev ma ml mv mfound mdata mval mcf nwf dif mdf duf
   szf fnf xff fcf mds (H:num->byte list->byte list) ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) m.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf
       fnf xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval /\
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32)
                             (word_add conn (word s2n_fnmc_exact),64)) /\
     (?i. i < 256 /\ EL i sn = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4880) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4880))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_strlen),8;
          word(pc + got_ctype_tolower_loc),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; ma,ml; ka,kl;
          conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_strlen),8;
          word(pc + got_ctype_tolower_loc),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          ka,kl; conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_strlen),8;
          word(pc + got_ctype_tolower_loc),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml;
          conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_strlen),8;
          word(pc + got_ctype_tolower_loc),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ma,ml]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_find_name_matching_certs) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__server_name),256)) s = sn /\
               read (memory :> bytes32 conn) s = w0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_fnmc_exists))) s = e0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_fnmc_wcexists))) s = wc0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__domain_name_to_cert_map))) s = map /\
               read (memory :> bytes(ma,ml)) s = mv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes64(word(pc + got_ctype_tolower_loc))) s =
               tlf /\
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
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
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
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if HD sn = word 0 then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff \/
                  read X0 s = word 0 /\
                  (mfound(s2n_fnmc_key_gcc13_O2 sn)
                   ==> read (memory :> bytelist(word_add conn
                              (word s2n_fnmc_exact),32)) s =
                       mval(s2n_fnmc_key_gcc13_O2 sn) /\
                       read (memory :> bytes8(word_add conn
                              (word s2n_fnmc_exists))) s = word 1) /\
                  (if mfound(s2n_fnmc_key_gcc13_O2 sn) \/ ~(e0 = word 0)
                   then read (memory :> bytes32 conn) s = word_or w0 (word 32)
                   else if s2n_stc_index (word 46) (s2n_fnmc_key_gcc13_O2 sn) =
                           LENGTH(s2n_fnmc_key_gcc13_O2 sn)
                   then read (memory :> bytes32 conn) s = w0
                   else
                     (mfound(s2n_cwh_wildcard_gcc13_O2
                               (s2n_fnmc_key_gcc13_O2 sn))
                      ==> read (memory :> bytelist(word_add conn
                                 (word s2n_fnmc_wc),32)) s =
                          mval(s2n_cwh_wildcard_gcc13_O2
                                (s2n_fnmc_key_gcc13_O2 sn)) /\
                          read (memory :> bytes8(word_add conn
                                 (word s2n_fnmc_wcexists))) s = word 1) /\
                     read (memory :> bytes32 conn) s =
                     (if mfound(s2n_cwh_wildcard_gcc13_O2
                                  (s2n_fnmc_key_gcc13_O2 sn)) \/
                         ~(wc0 = word 0)
                      then word_or w0 (word 32) else w0))) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m (word 0) m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),
                                      4880)] ,,
           (if HD sn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4880),
                                            4880)]
            else MAYCHANGE [memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                             (word s2n_fnmc_exact),66);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(ka,kl)]))`;;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
