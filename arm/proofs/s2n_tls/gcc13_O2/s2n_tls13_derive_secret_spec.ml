(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_derive_secret(conn, secret_type, mode, secret) in the image: a  *)
(* traffic secret of the TLS 1.3 key schedule (RFC 8446, 7.1) of the struct  *)
(* s2n_connection at conn, for the 32-bit secret type stype (an              *)
(* s2n_extract_secret_type_t: 1 early, 2 handshake, 3 master) and the 32-bit *)
(* mode (S2N_SERVER 0 or S2N_CLIENT 1), into the struct s2n_blob at out      *)
(* (secret). It tests conn, out, the crypto parameters sec (at               *)
(* s2n_connection__secure), their cipher suite cs and the handshake hashes   *)
(* hs for NULL (S2N_ERR_NULL), reports S2N_ERR_SAFETY for the type 0, brings *)
(* the extract secret up to stype with s2n_tls13_extract_secret (see its     *)
(* spec; -1 if that fails), reports S2N_ERR_SAFETY for the types above 3,    *)
(* and calls the method for stype and mode from the table                    *)
(* data_derive_methods (relocated pointers, as preconditions:                *)
(* s2n_derive_client_early_traffic_secret for the type 1 in both modes,      *)
(* s2n_derive_server_handshake_traffic_secret and                            *)
(* s2n_derive_client_handshake_traffic_secret for the type 2,                *)
(* s2n_derive_server_application_traffic_secret and                          *)
(* s2n_derive_client_application_traffic_secret for the type 3; a NULL entry *)
(* is S2N_ERR_NULL) with conn and out. If that returns 0 it calls            *)
(* s2n_call_secret_callbacks(conn, out, t), with the type t of the secret    *)
(* for the callbacks from the table conversions in the image; the result is  *)
(* -1 if a call returns non-zero and otherwise that of                       *)
(* s2n_call_secret_callbacks (only its 32 bits W0 are known to be 0).        *)
(*                                                                           *)
(* s2n_call_secret_callbacks is the hypothesis                               *)
(* s2n_call_secret_callbacks_xcontract_gcc13_O2 of                           *)
(* s2n_call_secret_callbacks_spec.ml (the theorem of that function with its  *)
(* hypotheses about the image, the allocator and the library functions taken *)
(* out; S2N_CALL_SECRET_CALLBACKS_XCONTRACT_GCC13_O2 derives it), with the   *)
(* callbacks of the connection (scb at s2n_connection__secret_cb) and of its *)
(* configuration config (kcb at s2n_config__key_log_cb) stated, when not     *)
(* NULL, by the contracts of that spec and of                                *)
(* s2n_key_log_tls13_secret_spec.ml for any secret and line: they return,    *)
(* changing only a region (fr,frl) of their own and sk bytes of stack. The   *)
(* key log allocates its line, so the statement has the allocator of         *)
(* utils/alloc_contract.ml: the live blocks of h are kept, with their        *)
(* contents, and the state of the allocator after the call has the same     *)
(* live blocks.                                                              *)
(*                                                                           *)
(* The statement covers the secrets of types already extracted (stype at     *)
(* most the type est of the extract secret, so that s2n_tls13_extract_secret *)
(* returns 0 and writes nothing): with the statements of the five methods,   *)
(* the error S2N_ERR_SAFETY for the type 0, and otherwise, if est is stype   *)
(* and the current message is the one after which the secret is derived      *)
(* (s2n_tls13_derive_emt_gcc13_O2 below: CLIENT_HELLO, SERVER_HELLO or       *)
(* SERVER_FINISHED), on success the size of out is the length hl of the      *)
(* digests of the PRF alg and its hl bytes are tls_derive_secret             *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) hl sb        *)
(* (tls_ascii label) ms, Derive-Secret(Secret, Label, Messages), for the hl  *)
(* bytes sb of the extract secret, the label of RFC 8446 for the type and    *)
(* the mode (s2n_tls13_derive_label_gcc13_O2 below) and the messages ms      *)
(* whose Transcript-Hash the handshake hashes cache; for the handshake       *)
(* secrets the finished length of the connection is then hl and the first hl *)
(* bytes of the Finished field of the mode                                   *)
(* (s2n_tls13_derive_finished_gcc13_O2) are the finished_key of RFC 8446,    *)
(* 4.4.4, tls_hkdf_expand_label of the secret with tls_ascii "finished", an  *)
(* empty context and the length hl. If est is above stype or the message is  *)
(* another one, the error is S2N_ERR_SECRET_SCHEDULE_STATE.                  *)
(*                                                                           *)
(* The statement assumes that conn, out, sec, cs and hs are not NULL, the    *)
(* mode 0 or 1 (the code indexes the tables with 2 * stype + mode), est at   *)
(* most 3, the slots of the table of the methods, the assumptions of the     *)
(* methods (those of s2n_tls13_extract_secret for its extraction steps are   *)
(* not needed), the transcript digest apart from the connection and the      *)
(* field of the extract secret type apart from out and its buffer (which     *)
(* that function may write), the region of the callbacks apart from the      *)
(* image, the stack, AWS-LC's region, out, its buffer and the Finished       *)
(* fields, what the code writes (and the connection) apart from the owned    *)
(* regions, and the fields that s2n_call_secret_callbacks reads apart from   *)
(* what is written before. The function uses 48 bytes of stack for its       *)
(* frame, and its callees 1920 + sk below it.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_extract_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_early_traffic_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_server_handshake_traffic_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_handshake_traffic_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_server_application_traffic_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_application_traffic_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_call_secret_callbacks_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_derive_secret"; "s2n_tls13_extract_secret";
   "s2n_connection__secret_cb"; "s2n_connection__secret_cb_context";
   "s2n_connection__config"; "s2n_connection__client_hello__random";
   "s2n_config__key_log_cb"; "s2n_config__key_log_ctx";
   "data_s2n_in_unit_test_value";
   "s2n_call_secret_callbacks"; "data_derive_methods";
   "data_extract_methods"; "s2n_derive_client_early_traffic_secret";
   "s2n_derive_server_handshake_traffic_secret";
   "s2n_derive_client_handshake_traffic_secret";
   "s2n_derive_server_application_traffic_secret";
   "s2n_derive_client_application_traffic_secret";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__finished_len"; "CLIENT_HELLO";
   "SERVER_HELLO"; "SERVER_FINISHED"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The label of RFC 8446, 7.1 of the secret of a type and a mode, the type   *)
(* of the message after which it is derived, and the offset in the          *)
(* connection of the Finished field of a mode.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_derive_label_gcc13_O2 = new_definition
 `s2n_tls13_derive_label_gcc13_O2 stype mode =
    if stype = 1 then "c e traffic"
    else if stype = 2 then (if mode = 1 then "c hs traffic"
                            else "s hs traffic")
    else if mode = 1 then "c ap traffic" else "s ap traffic"`;;

let s2n_tls13_derive_emt_gcc13_O2 = new_definition
 `s2n_tls13_derive_emt_gcc13_O2 stype =
    if stype = 1 then CLIENT_HELLO
    else if stype = 2 then SERVER_HELLO else SERVER_FINISHED`;;

let s2n_tls13_derive_finished_gcc13_O2 = new_definition
 `s2n_tls13_derive_finished_gcc13_O2 mode =
    if mode = 1 then s2n_connection__handshake__client_finished
    else s2n_connection__handshake__server_finished`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stype mode out sec cs alg est hs sb ms odata osize olen sm htype mn
   hs12 fl fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   qflags scb sctx config fflags u kcb kctx cr h cont regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff fr frl.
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
     allocator_model regions align heap_repr live alloc free /\
     s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align heap_repr
       live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl /\
     (~(scb = word 0)
      ==> !t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl
                  t b) /\
     (~(kcb = word 0)
      ==> !l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l) /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen /\
     ~bit 0 fips /\ val htype < 256 /\ val mn < 32 /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(sec = word 0) /\
     ~(cs = word 0) /\ ~(hs = word 0) /\
     val stype <= val est /\ val est <= 3 /\ val mode <= 1 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__secure),8))
         [out,12; odata,olen] /\
     ALL (nonoverlapping (sec,8))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1968)),sk + 1968))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          word_add hs (word s2n_handshake_hashes__transcript_hash_digest),48;
          out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping
           (word_add hs (word s2n_handshake_hashes__transcript_hash_digest),
            48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (word_add conn
            (word s2n_connection__secrets__extract_secret_type),4))
         [out,12; odata,olen] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1] /\
     ALL (nonoverlapping (fr,frl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; word_sub stackpointer (word(sk + 1968)),sk + 1968;
          tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1;
          word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__client_hello__random),32] /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 1968)),sk + 1968;
       fr,frl; ka,kl; conn,s2n_connection_size; out,12; odata,olen]
      regions /\
     ALL (nonoverlapping (out,12))
         [conn,1; word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__secret_cb),16;
          word_add conn (word s2n_connection__client_hello__random),32] /\
     ALL (nonoverlapping (odata,olen))
         [conn,1; word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__secret_cb),16;
          word_add conn (word s2n_connection__client_hello__random),32;
          fr,frl] /\
     (~(config = word 0)
      ==> ALL (nonoverlapping (config,1))
           [word_sub stackpointer (word(sk + 1968)),sk + 1968;
            tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
            out,12; odata,olen] /\
          ALL (nonoverlapping
                (word_add config (word s2n_config__key_log_cb),16))
           (APPEND regions
            [word_sub stackpointer (word(sk + 1968)),sk + 1968;
             tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
             out,12; odata,olen; fr,frl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_derive_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = stype /\ read W2 s = mode /\
               read X3 s = out /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               read (memory :> bytelist(word_add hs
                      (word s2n_handshake_hashes__transcript_hash_digest),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
               tls_transcript_hash (s2n_hmac_hash_gcc13_O2 H (val alg)) ms /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__finished_len))) s =
               fl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 16))) s =
               word(pc + s2n_derive_client_early_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 24))) s =
               word(pc + s2n_derive_client_early_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 32))) s =
               word(pc + s2n_derive_server_handshake_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 40))) s =
               word(pc + s2n_derive_client_handshake_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 48))) s =
               word(pc + s2n_derive_server_application_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 56))) s =
               word(pc + s2n_derive_client_application_traffic_secret) /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_early_traffic_secret
                 data_s2n_tls13_label_client_early_traffic_secret
                 data_s2n_tls13_label_client_early_traffic_secret_data
                 "c e traffic" s /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret_data
                 "c hs traffic" s /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_server_handshake_traffic_secret
                 data_s2n_tls13_label_server_handshake_traffic_secret
                 data_s2n_tls13_label_server_handshake_traffic_secret_data
                 "s hs traffic" s /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_application_traffic_secret
                 data_s2n_tls13_label_client_application_traffic_secret
                 data_s2n_tls13_label_client_application_traffic_secret_data
                 "c ap traffic" s /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_server_application_traffic_secret
                 data_s2n_tls13_label_server_application_traffic_secret
                 data_s2n_tls13_label_server_application_traffic_secret_data
                 "s ap traffic" s /\
               s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_finished
                 data_s2n_tls13_label_finished
                 data_s2n_tls13_label_finished_data "finished" s /\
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
               read (memory :> bytes(ka,kl)) s = m /\
               read (memory :> bytes8 conn) s = qflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb))) s = scb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb_context))) s = sctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__client_hello__random),32)) s =
               cr /\
               (~(config = word 0)
                ==> read (memory :> bytes8 config) s = fflags /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_cb))) s = kcb /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_ctx))) s = kctx) /\
               read (memory :> bytes8(word(pc + data_s2n_in_unit_test_value)))
                    s = u /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (?h'. heap_repr h' s /\ live h' = live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if val stype = 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if est = stype /\
                        s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                          (val mn) =
                        s2n_tls13_derive_emt_gcc13_O2 (val stype)
                then
                  read W0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                    (tls_ascii(s2n_tls13_derive_label_gcc13_O2 (val stype)
                                 (val mode))) ms /\
                  (val stype = 2
                   ==> read (memory :> bytes8(word_add conn
                              (word s2n_connection__handshake__finished_len)))
                            s =
                       word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                       read (memory :> bytelist
                              (word_add conn
                                (word(s2n_tls13_derive_finished_gcc13_O2
                                        (val mode))),
                               EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                            s =
                       tls_hkdf_expand_label
                         (s2n_hmac_hash_gcc13_O2 H (val alg))
                         (s2n_hmac_block_gcc13_O2 (val alg))
                         (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                         (tls_derive_secret
                            (s2n_hmac_hash_gcc13_O2 H (val alg))
                            (s2n_hmac_block_gcc13_O2 (val alg))
                            (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                            (tls_ascii(s2n_tls13_derive_label_gcc13_O2
                                         (val stype) (val mode))) ms)
                         (tls_ascii "finished") []
                         (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1968)),
                                      sk + 1968);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(word_add conn
                                 (word s2n_tls13_secret_extract),48);
                      memory :> bytes(word_add conn (word
                        s2n_connection__secrets__extract_secret_type),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__client_finished),48);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__server_finished),48);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__finished_len),1);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(fr,frl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_TLS13_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
