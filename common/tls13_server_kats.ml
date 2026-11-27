(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Known-answer tests of the server state machine of common/tls13_server.ml *)
(* on the example handshakes of RFC 8448: the handshake messages that the   *)
(* server receives (T) and sends (F) in each, as the bytes given there, have *)
(* the events listed, and these form a handshake of the server               *)
(* (tls_server_handshake). The early data of the resumed 0-RTT handshake is *)
(* an application_data record, not a handshake message, so its event is     *)
(* added to the list by hand. The change_cipher_spec records of the         *)
(* compatibility mode handshake are not handshake messages either, and are  *)
(* left out.                                                                 *)
(* ========================================================================= *)

needs "common/tls13_server.ml";;
needs "common/tls13_kats.ml";;

let TLS_SERVER_KAT_TAC kats witnesses =
  CONJ_TAC THENL
   [REWRITE_TAC[MAP; tls_server_event_of] THEN
    REWRITE_TAC(kats @
                [tls_server_handshake_event; tls_server_hello_event;
                 tls_server_ee_event; tls_server_certificate_event]) THEN
    REWRITE_TAC[MAP; FST; MEM; CONS_11; NOT_CONS_NIL] THEN
    CONV_TAC TLS_EVAL_CONV THEN
    REWRITE_TAC[tls_hello_retry_request_random; CONS_11] THEN
    CONV_TAC TLS_EVAL_CONV;
    REWRITE_TAC[TLS_SERVER_HANDSHAKE] THEN
    MAP_EVERY EXISTS_TAC witnesses THEN
    REWRITE_TAC[tls_server_retries; tls_server_flight1;
                tls_server_flight2_events; REPLICATE; ITLIST; APPEND]];;

(* ------------------------------------------------------------------------- *)
(* The simple 1-RTT handshake (RFC 8448, 3).                                 *)
(* ------------------------------------------------------------------------- *)

let RFC8448_1RTT_SERVER_HANDSHAKE = prove
 (`MAP (\(recv,m). tls_server_event_of recv m)
       [T,rfc8448_1rtt_client_hello;
        F,rfc8448_1rtt_server_hello;
        F,rfc8448_1rtt_encrypted_extensions;
        F,rfc8448_1rtt_server_certificate;
        F,rfc8448_1rtt_server_certificate_verify;
        F,rfc8448_1rtt_server_finished;
        T,rfc8448_1rtt_client_finished] =
   MAP SOME
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificate; SendCertificateVerify; SendFinished;
        RecvFinished] /\
   tls_server_handshake
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificate; SendCertificateVerify; SendFinished;
        RecvFinished]`,
  TLS_SERVER_KAT_TAC
   [RFC8448_1RTT_CLIENT_HELLO; RFC8448_1RTT_SERVER_HELLO;
    RFC8448_1RTT_ENCRYPTED_EXTENSIONS; RFC8448_1RTT_SERVER_CERTIFICATE;
    RFC8448_1RTT_SERVER_CERTIFICATE_VERIFY; RFC8448_1RTT_SERVER_FINISHED;
    RFC8448_1RTT_CLIENT_FINISHED]
   [`0`; `F`; `F`; `T`; `0`; `F`]);;

(* ------------------------------------------------------------------------- *)
(* The resumed 0-RTT handshake (RFC 8448, 4), with one early data record.    *)
(* ------------------------------------------------------------------------- *)

let RFC8448_0RTT_SERVER_HANDSHAKE = prove
 (`MAP (\(recv,m). tls_server_event_of recv m)
       [T,rfc8448_0rtt_client_hello;
        F,rfc8448_0rtt_server_hello;
        F,rfc8448_0rtt_encrypted_extensions;
        F,rfc8448_0rtt_server_finished;
        T,rfc8448_0rtt_end_of_early_data;
        T,rfc8448_0rtt_client_finished] =
   MAP SOME
       [RecvClientHello; SendServerHello; SendEncryptedExtensions T;
        SendFinished; RecvEndOfEarlyData; RecvFinished] /\
   tls_server_handshake
       [RecvClientHello; SendServerHello; SendEncryptedExtensions T;
        SendFinished; RecvEarlyData; RecvEndOfEarlyData; RecvFinished]`,
  TLS_SERVER_KAT_TAC
   [RFC8448_0RTT_CLIENT_HELLO; RFC8448_0RTT_SERVER_HELLO;
    RFC8448_0RTT_ENCRYPTED_EXTENSIONS; RFC8448_0RTT_SERVER_FINISHED;
    RFC8448_0RTT_END_OF_EARLY_DATA; RFC8448_0RTT_CLIENT_FINISHED]
   [`0`; `T`; `F`; `F`; `SUC 0`; `F`]);;

(* ------------------------------------------------------------------------- *)
(* The handshake with a HelloRetryRequest (RFC 8448, 5).                     *)
(* ------------------------------------------------------------------------- *)

let RFC8448_HRR_SERVER_HANDSHAKE = prove
 (`MAP (\(recv,m). tls_server_event_of recv m)
       [T,rfc8448_hrr_client_hello_1;
        F,rfc8448_hrr_hello_retry_request;
        T,rfc8448_hrr_client_hello_2;
        F,rfc8448_hrr_server_hello;
        F,rfc8448_hrr_encrypted_extensions;
        F,rfc8448_hrr_server_certificate;
        F,rfc8448_hrr_server_certificate_verify;
        F,rfc8448_hrr_server_finished;
        T,rfc8448_hrr_client_finished] =
   MAP SOME
       [RecvClientHello; SendHelloRetryRequest; RecvClientHello;
        SendServerHello; SendEncryptedExtensions F; SendCertificate;
        SendCertificateVerify; SendFinished; RecvFinished] /\
   tls_server_handshake
       [RecvClientHello; SendHelloRetryRequest; RecvClientHello;
        SendServerHello; SendEncryptedExtensions F; SendCertificate;
        SendCertificateVerify; SendFinished; RecvFinished]`,
  TLS_SERVER_KAT_TAC
   [RFC8448_HRR_CLIENT_HELLO_1; RFC8448_HRR_HELLO_RETRY_REQUEST;
    RFC8448_HRR_CLIENT_HELLO_2; RFC8448_HRR_SERVER_HELLO;
    RFC8448_HRR_ENCRYPTED_EXTENSIONS; RFC8448_HRR_SERVER_CERTIFICATE;
    RFC8448_HRR_SERVER_CERTIFICATE_VERIFY; RFC8448_HRR_SERVER_FINISHED;
    RFC8448_HRR_CLIENT_FINISHED]
   [`SUC 0`; `F`; `F`; `T`; `0`; `F`]);;

(* ------------------------------------------------------------------------- *)
(* The handshake with client authentication (RFC 8448, 6).                   *)
(* ------------------------------------------------------------------------- *)

let RFC8448_AUTH_SERVER_HANDSHAKE = prove
 (`MAP (\(recv,m). tls_server_event_of recv m)
       [T,rfc8448_auth_client_hello;
        F,rfc8448_auth_server_hello;
        F,rfc8448_auth_encrypted_extensions;
        F,rfc8448_auth_certificate_request;
        F,rfc8448_auth_server_certificate;
        F,rfc8448_auth_server_certificate_verify;
        F,rfc8448_auth_server_finished;
        T,rfc8448_auth_client_certificate;
        T,rfc8448_auth_client_certificate_verify;
        T,rfc8448_auth_client_finished] =
   MAP SOME
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificateRequest; SendCertificate; SendCertificateVerify;
        SendFinished; RecvCertificate F; RecvCertificateVerify;
        RecvFinished] /\
   tls_server_handshake
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificateRequest; SendCertificate; SendCertificateVerify;
        SendFinished; RecvCertificate F; RecvCertificateVerify;
        RecvFinished]`,
  TLS_SERVER_KAT_TAC
   [RFC8448_AUTH_CLIENT_HELLO; RFC8448_AUTH_SERVER_HELLO;
    RFC8448_AUTH_ENCRYPTED_EXTENSIONS; RFC8448_AUTH_CERTIFICATE_REQUEST;
    RFC8448_AUTH_SERVER_CERTIFICATE; RFC8448_AUTH_SERVER_CERTIFICATE_VERIFY;
    RFC8448_AUTH_SERVER_FINISHED; RFC8448_AUTH_CLIENT_CERTIFICATE;
    RFC8448_AUTH_CLIENT_CERTIFICATE_VERIFY; RFC8448_AUTH_CLIENT_FINISHED]
   [`0`; `F`; `T`; `T`; `0`; `T`]);;

(* ------------------------------------------------------------------------- *)
(* The compatibility mode handshake (RFC 8448, 7), without its               *)
(* change_cipher_spec records.                                               *)
(* ------------------------------------------------------------------------- *)

let RFC8448_COMPAT_SERVER_HANDSHAKE = prove
 (`MAP (\(recv,m). tls_server_event_of recv m)
       [T,rfc8448_compat_client_hello;
        F,rfc8448_compat_server_hello;
        F,rfc8448_compat_encrypted_extensions;
        F,rfc8448_compat_server_certificate;
        F,rfc8448_compat_server_certificate_verify;
        F,rfc8448_compat_server_finished;
        T,rfc8448_compat_client_finished] =
   MAP SOME
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificate; SendCertificateVerify; SendFinished;
        RecvFinished] /\
   tls_server_handshake
       [RecvClientHello; SendServerHello; SendEncryptedExtensions F;
        SendCertificate; SendCertificateVerify; SendFinished;
        RecvFinished]`,
  TLS_SERVER_KAT_TAC
   [RFC8448_COMPAT_CLIENT_HELLO; RFC8448_COMPAT_SERVER_HELLO;
    RFC8448_COMPAT_ENCRYPTED_EXTENSIONS; RFC8448_COMPAT_SERVER_CERTIFICATE;
    RFC8448_COMPAT_SERVER_CERTIFICATE_VERIFY; RFC8448_COMPAT_SERVER_FINISHED;
    RFC8448_COMPAT_CLIENT_FINISHED]
   [`0`; `F`; `F`; `T`; `0`; `F`]);;

(* ------------------------------------------------------------------------- *)
(* The records of the compatibility mode handshake (RFC 8448, 7), whose      *)
(* ClientHello has a non-empty legacy_session_id, with the                   *)
(* change_cipher_spec records of the server (after its ServerHello) and of   *)
(* the client (before its Finished).                                         *)
(* ------------------------------------------------------------------------- *)

let RFC8448_COMPAT_SERVER_RECORDS = prove
 (`(?v r s c m e.
      tls_decode tls_get_client_hello rfc8448_compat_client_hello_body =
      SOME(ClientHello v r s c m e) /\ ~(s = [])) /\
   tls_server_handshake_records T
    [HandshakeEvent RecvClientHello; HandshakeEvent SendServerHello;
     SendChangeCipherSpec; HandshakeEvent (SendEncryptedExtensions F);
     HandshakeEvent SendCertificate; HandshakeEvent SendCertificateVerify;
     HandshakeEvent SendFinished; RecvChangeCipherSpec;
     HandshakeEvent RecvFinished]`,
  CONJ_TAC THENL
   [REWRITE_TAC[RFC8448_COMPAT_CLIENT_HELLO; injectivity "option";
                injectivity "tls_client_hello"] THEN
    MESON_TAC[NOT_CONS_NIL];
    ALL_TAC] THEN
  REWRITE_TAC[tls_server_handshake_records; tls_server_handshake_events;
              MAP; tls_server_record_handshake; ITLIST; APPEND] THEN
  REWRITE_TAC[CONJUNCT2 RFC8448_COMPAT_SERVER_HANDSHAKE] THEN
  REWRITE_TAC[tls_server_ccs_window; tls_server_ccs_first; MEM; HD;
              NOT_CONS_NIL; TLS_SERVER_RECORD_EVENT_DISTINCT;
              TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE]);;
