(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_hello_retry_send(conn) in the image writes a HelloRetryRequest *)
(* (RFC 8446, 4.1.4: a ServerHello whose random is the constant              *)
(* tls_hello_retry_request_random of common/tls13.ml) for the struct         *)
(* s2n_connection at conn to its stuffer handshake.io, and prepares the      *)
(* connection for the second ClientHello. For a NULL conn the error          *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise:                 *)
(*                                                                           *)
(*  - the 32 bytes of the random of the connection                          *)
(*    (s2n_connection__handshake_params__server_random) become those of the  *)
(*    object hello_retry_req_random of the library (32 bytes of its          *)
(*    writable data, the constant of the RFC), copied with                   *)
(*    s2n_ensure_memmove_trace (whose error, for NULL pointers, cannot       *)
(*    happen);                                                               *)
(*  - the fields before the extensions are written with                      *)
(*    s2n_server_hello_write_message (see its spec; for a NULL secure, the   *)
(*    error S2N_ERR_NULL);                                                   *)
(*  - the extensions are written with s2n_server_extensions_send(conn,       *)
(*    &conn->handshake.io), whose keeping theorem                            *)
(*    (s2n_server_extensions_send_spec.ml, with ins true) gives the block of *)
(*    the extensions es of the list of extension types that it chooses      *)
(*    (s2n_els_exts_gcc13_O2 of s2n_extension_list_send_spec.ml, for the     *)
(*    data d that the callbacks choose), or its failure. The list is chosen  *)
(*    by the state of the handshake (the state machine sm, the TLS 1.2 table *)
(*    hs12, the handshake type htype and the message number mn) and the      *)
(*    actual protocol version av: for a HelloRetryRequest, the list          *)
(*    hello_retry_request_extensions. Its entry gives the array arr of the n *)
(*    types, the type j at tys j with its fields and callbacks, whose        *)
(*    behaviour is given as hypotheses: the generalized should_send contract *)
(*    of s2n_extension_send_gen_spec.ml and the send contract                *)
(*    s2n_shrs_send_contract_gcc13_O2 below, the keeping contract for the    *)
(*    identity decoder of AWS-LC's region (ka,kl) (the callback leaves that  *)
(*    region as it is) and no owned regions of an allocator (it allocates    *)
(*    nothing), for the bytes cc of the connection at the start with the     *)
(*    random of the HelloRetryRequest (s2n_shrs_conn_gcc13_O2 below) and the *)
(*    bitmap of the requests sent so far (the lemma of                       *)
(*    s2n_server_hello_retry_send_callbacks_spec.ml gives them for the       *)
(*    callbacks of hello_retry_request_extensions);                          *)
(*  - the transcript is rebuilt with                                         *)
(*    s2n_server_hello_retry_recreate_transcript(conn) (see its spec): for   *)
(*    the handshake hashes hs of the connection, on success the transcript   *)
(*    hash of the PRF's algorithm ha has absorbed the message_hash message   *)
(*    of the bytes that it had absorbed (the first ClientHello), as RFC      *)
(*    8446, 4.4.1 prescribes, or it fails; its hypotheses (the contracts of  *)
(*    AWS-LC's digest functions and of three functions of the image) are     *)
(*    those of this statement, and the extensions keep the contexts of the   *)
(*    hashes in AWS-LC's region, which it needs;                             *)
(*  - then the 3 bytes of the bitmap of the extension requests received      *)
(*    (s2n_connection__extension_requests_received) become 0, and the flags  *)
(*    client_hello_received of the handshake (bit 0 of the byte at           *)
(*    s2n_connection__handshake__client_hello_received) and parsed of the    *)
(*    ClientHello (bit 4 of the byte at s2n_connection__client_hello__parsed)*)
(*    are cleared, so that the second ClientHello is received and parsed     *)
(*    afresh; the result is 0.                                               *)
(*                                                                           *)
(* So, with the fields of handshake.io as in s2n_server_hello_send_spec.ml:  *)
(* if conn or secure is NULL the error is S2N_ERR_NULL; otherwise the result *)
(* is -1 if a callback fails, and else, for some data d of the types sent,   *)
(* the bytes at the write cursor are tls_server_hello (ServerHello v         *)
(* tls_hello_retry_request_random sid c (word 0)                             *)
(* (s2n_server_extensions_gcc13_O2 es)), with v the code of the smaller of   *)
(* the actual protocol version and 33, the cursors and the bitmap of the     *)
(* requests sent are as for s2n_server_hello_send, the kex_params satisfy PS *)
(* n, and the result of the transcript decides the rest: 0 with the hashes  *)
(* rebuilt and the stores above, or -1. In every case the contents of        *)
(* AWS-LC's region keep the relations of the digest contexts other than     *)
(* those of the hashes (and are unchanged before the transcript).            *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer, that the fields  *)
(* and all the extensions of the list fit (s2n_elsg_room_gcc13_O2 of the     *)
(* lengths l, below 2 EXP 16), that the connection, the cipher suite, the    *)
(* hashes and the stack do not wrap around the end of the address space, the *)
(* indices of the handshake in its table, the table of the ids as            *)
(* s2n_extension_type_init makes it, that the hashes are not NULL and that   *)
(* the memory read is separate from the memory written. It uses 32 bytes of  *)
(* stack for its frame and 65744 more for its callees (the transcript and    *)
(* AWS-LC may use sk + 880 of them).                                         *)
(*                                                                           *)
(* The version on the theorems of the callees (the CALLEES statement at the  *)
(* end) has, in place of the contracts of the three functions of the image   *)
(* that s2n_server_hello_retry_recreate_transcript calls                     *)
(* (s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                        *)
(* s2n_handshake_reset_hash_state), the hypotheses of the lemmas that derive *)
(* them from the theorems of those functions, as in                          *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml: the contracts of      *)
(* EVP_MD_CTX_new, EVP_MD_CTX_free, EVP_MD_CTX_reset and EVP_DigestInit_ex,  *)
(* and that ha is the hash algorithm of the PRF prf if prf is at most 8.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_write_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_hello_retry_send"; "s2n_server_hello_retry_recreate_transcript";
   "s2n_server_extensions_send"; "data_hello_retry_req_random";
   "s2n_connection__extension_requests_received";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__client_hello__parsed";
   "s2n_connection__handshake_params__server_random";
   "s2n_connection__handshake__io"; "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_handshake_hashes_size"; "s2n_handshake_hashes__hash_workspace";
   "data_extension_lists"; "s2n_extension_type_list__extension_types";
   "s2n_extension_type_list__count"; "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The bytes cc of the connection with the random of the HelloRetryRequest, *)
(* and the send contract of the callbacks: the keeping contract of           *)
(* s2n_extension_send_gen_spec.ml with the identity decoder of AWS-LC's      *)
(* region and no owned regions of an allocator, for the stuffer              *)
(* handshake.io.                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_shrs_conn_gcc13_O2 = new_definition
 `s2n_shrs_conn_gcc13_O2 (cc:num) =
    s2n_extension_send_put_gcc13_O2 cc
     s2n_connection__handshake_params__server_random 32
     (num_of_bytelist tls_hello_retry_request_random)`;;

let s2n_shrs_send_contract_gcc13_O2 = new_definition
 `s2n_shrs_send_contract_gcc13_O2 (g:int64) (pc:num) (tga:int64)
    (mmf:int64) (msf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (xa:int64) (xl:num) (xv:num) (dv:num) (ka:int64) (kl:num) (conn:int64)
    (cc:num) (P:num->bool) (Q:num->bool) (l:num) (D:byte list->bool) <=>
    s2n_extension_send_send_kcontract_gcc13_O2 g 65536 pc tga mmf msf tlsb
     ea el ev xa xl xv dv ka kl (\m:num. m) [] (\(h:num) (s:armstate). T)
     (\h:num. []) T conn cc P Q l D`;;

(* The model of an allocator that owns no memory, for the contract above   *)

let S2N_SHRS_NO_ALLOCATOR = prove
 (`allocator_model [] 16 (\(h:num) (s:armstate). T) (\h:num. [])
                   (\h n. word 0,h) (\h p:int64. h)`,
  REWRITE_TAC[allocator_model; ALL; PAIRWISE; MEM; FILTER; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__secure"; "s2n_cipher_suite__iana_value";
   "s2n_cipher_suite__prf_alg"; "s2n_cipher_suite_size";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"];;

let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs av sidlen sid c bdata bsize rc wc hwm fl chr chp cc
   sm htype mn hs12 n arr tys iana resp minv sendf shouldf b PS l D rcv snt
   hs prf ha rq ctx bss wa wr mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga mmf msf cpf mdf szf fnf xff duf rsf dif
   nwf fcf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb
   ea el ev xa xl xv dv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65776 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     s2n_shrrt_keys_from_conn_contract_gcc13_O2 pc conn secure cs prf ha tga
       nwf sk ka kl mdr ko tlsb ea el ev /\
     s2n_shrrt_keys_free_contract_gcc13_O2 pc tga fcf sk ka kl mdr ko tlsb
       ea el ev /\
     s2n_shrrt_reset_hash_state_contract_gcc13_O2 pc mds tga rsf dif sk ka
       kl mdr ko tlsb ea el ev /\
     ha <= 8 /\
     (1 <= ha /\ ha <= 7 ==> HL ha = EL ha s2n_hash_digest_sizes_gcc13_O2) /\
     sk + 880 <= 65744 /\
     (!j. j < n
          ==> s2n_extension_send_should_send_gcontract_gcc13_O2 (shouldf j)
               pc tga mmf msf tlsb ea el ev xa xl xv T conn
               (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (b j) /\
              s2n_shrs_send_contract_gcc13_O2 (sendf j) pc tga mmf msf tlsb
               ea el ev xa xl xv dv ka kl conn
               (s2n_extension_send_put_gcc13_O2 (s2n_shrs_conn_gcc13_O2 cc)
                 s2n_connection__extension_requests_sent 3
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j))
               (PS j) (PS (SUC j)) (l j) (D j) /\
              (!x. PS j x ==> PS (SUC j) x) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     PS 0 (s2n_extension_send_bytes_gcc13_O2 cc s2n_connection__kex_params
            s2n_connection__kex_params_size) /\
     cc < 2 EXP (8 * s2n_connection_size) /\
     ALL (nonoverlapping (word_sub stackpointer (word 65776),65776))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 65776),65776; tlsb,libs2n_tls_size;
            ea,el; xa,xl; ka,kl; arr,8 * n] /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 65776),65776; tlsb,libs2n_tls_size;
            ka,kl] /\
          (!j. j < n
               ==> ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 65776),65776;
                     tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(secure = word 0)
           ==> val cs + s2n_cipher_suite_size <= 2 EXP 64 /\
               ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 65776),65776;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size;
                 bdata,val bsize; ka,kl] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__iana_value),2))
                [word_sub stackpointer (word 65776),65776;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size;
                 bdata,val bsize; ka,kl] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__prf_alg),4))
                [word_sub stackpointer (word 65776),65776;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size;
                 bdata,val bsize; ka,kl] /\
               ~(bdata = word 0) /\
               val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\
               val wc + 38 + val sidlen + 2 + s2n_elsg_room_gcc13_O2 l n <=
               val bsize /\
               s2n_elsg_room_gcc13_O2 l n < 2 EXP 16 /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 65776),65776;
                 tlsb,libs2n_tls_size; ea,el; xa,xl; ka,kl;
                 conn,s2n_connection_size; arr,8 * n] /\
               (!j. j < n
                    ==> nonoverlapping (tys j,40) (bdata,val bsize)) /\
               ~(hs = word 0) /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 65776),65776;
                 tlsb,libs2n_tls_size; ea,el; ka,kl;
                 conn,s2n_connection_size; bdata,val bsize] /\
               ALL (\a. LENGTH(bss a) < 2 EXP 63) [1; 2; 3; 4; 5; 6; 7]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_hello_retry_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(word(pc + data_hello_retry_req_random),
                                     32)) s =
               num_of_bytelist tls_hello_retry_request_random /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__secure))) s =
               secure /\
               read (memory :> bytes64 secure) s = cs /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes8
                      (word_add conn (word s2n_connection__session_id_len)))
                    s = sidlen /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__session_id),
                       val sidlen)) s = sid /\
               read (memory :> bytelist
                      (word_add cs (word s2n_cipher_suite__iana_value),2)) s =
               tls_u16 c /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = prf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes8(word_add conn (word
                      s2n_connection__handshake__client_hello_received))) s =
               chr /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_hello__parsed))) s = chp /\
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
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
                            s2n_extension_type_list__count))) s =
               word n /\
               (!j. j < n
                    ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                             s = tys j /\
                        read (memory :> bytes16(tys j)) s = iana j /\
                        read (memory :> bytes8(word_add (tys j)
                               (word s2n_extension_type__is_response))) s =
                        resp j /\
                        read (memory :> bytes16(word_add (tys j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__send))) s =
                        sendf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__should_send))) s =
                        shouldf j) /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               ALL (\a. read (memory :> bytes8
                              (word_add conn
                 (word(s2n_connection__handshake__required_hash_algs + a))))
                             s = rq a)
                   [1; 2; 3; 4; 5; 6] /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                 s /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  (?d. (!j. j < n /\
                            s2n_els_sent_gcc13_O2 (iana j) (resp j) (minv j)
                             (b j) av rcv
                            ==> D j (d j) /\ LENGTH(d j) = l j) /\
                       read (memory :> bytelist(word_add conn (word
                              s2n_connection__handshake_params__server_random),
                              32)) s =
                       tls_hello_retry_request_random /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__handshake__io__read_cursor)))
                            s = rc /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__handshake__io__write_cursor)))
                            s =
                       word(val wc +
                            LENGTH(tls_server_hello
                             (ServerHello
                               (word(256 * (MIN (val av) 33 DIV 10) +
                                     MIN (val av) 33 MOD 10))
                               tls_hello_retry_request_random sid c (word 0)
                               (s2n_server_extensions_gcc13_O2
                                 (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                   rcv n))))) /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__handshake__io__high_water_mark)))
                            s =
                       word(MAX (val hwm)
                             (val wc + 38 + val sidlen +
                              LENGTH(tls_extensions
                               (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                 rcv n)))) /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                         LENGTH(tls_server_hello
                          (ServerHello
                            (word(256 * (MIN (val av) 33 DIV 10) +
                                  MIN (val av) 33 MOD 10))
                            tls_hello_retry_request_random sid c (word 0)
                            (s2n_server_extensions_gcc13_O2
                              (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                                n)))))) s =
                       tls_server_hello
                        (ServerHello
                          (word(256 * (MIN (val av) 33 DIV 10) +
                                MIN (val av) 33 MOD 10))
                          tls_hello_retry_request_random sid c (word 0)
                          (s2n_server_extensions_gcc13_O2
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n))) /\
                       read (memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3)) s =
                       s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n /\
                       (?kx'. read (memory :> bytes(word_add conn
                                 (word s2n_connection__kex_params),
                                 s2n_connection__kex_params_size)) s = kx' /\
                              PS n kx') /\
                       (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                             s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                              (CONS (word 0)
                                (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)) m' /\
                             (read X0 s = word 0 /\ 1 <= ha /\ ha <= 7 /\
                              s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs
                                ctx (s2n_shrrt_bss_gcc13_O2 rq ha
                                      (tls_message_hash (H ha) (bss ha)) bss)
                                ha F s /\
                              read (memory :> bytes(word_add conn (word
                                s2n_connection__extension_requests_received),
                                3)) s = 0 /\
                              read (memory :> bytes8(word_add conn (word
                               s2n_connection__handshake__client_hello_received
                                ))) s = word_and chr (word 254) /\
                              read (memory :> bytes8(word_add conn (word
                                s2n_connection__client_hello__parsed))) s =
                              word_and chp (word 239) \/
                              read X0 s = word 0xffffffff))) \/
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes(ka,kl)) s = m))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65776),
                                      65776)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn (word
                     s2n_connection__handshake_params__server_random),32);
                   memory :> bytes(word_add bdata (word(val wc)),
                                   val bsize - val wc);
                   memory :> bytes(word_add conn (word
                     s2n_connection__handshake__io__read_cursor),13);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_sent),6);
                   memory :> bytes(word_add conn (word
                     s2n_connection__handshake__client_hello_received),1);
                   memory :> bytes(word_add conn
                     (word s2n_connection__client_hello__parsed),1);
                   memory :> bytes(word_add conn
                     (word s2n_connection__kex_params),
                     s2n_connection__kex_params_size);
                   memory :> bytes(hs,392);
                   memory :> bytes(word_add hs
                     (word s2n_handshake_hashes__hash_workspace),24);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees, with the hypotheses of        *)
(* s2n_shrrt_callee_hyps of                                                  *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml for the pointer        *)
(* secure.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_RETRY_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_shrrt_replace_hyps
   S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   (s2n_shrrt_callee_hyps `secure:int64`);;

let () = assert
  (s2n_shrrt_nhyps
    S2N_SERVER_HELLO_RETRY_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   s2n_shrrt_nhyps
    S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 2);;

let S2N_SERVER_HELLO_RETRY_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_RETRY_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
