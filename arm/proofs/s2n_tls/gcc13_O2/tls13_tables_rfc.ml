(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The TLS 1.3 handshakes of the tables of libs2n.so (gcc13_O2, see          *)
(* tls13_tables.ml) as handshakes of the server state machine of RFC 8446,   *)
(* Appendix A.2 (common/tls13_server.ml).                                    *)
(*                                                                           *)
(* The events of a handshake type t are those of the message types in its    *)
(* row of tls13_handshakes before the first APPLICATION_DATA, by the entries *)
(* of tls13_state_machine: a message written by the client ('C') is received *)
(* by the server and one written by the server ('S') is sent, as given by    *)
(* the type of the handshake message (common/tls13.ml); a HELLO_RETRY_MSG    *)
(* (a ServerHello in the record) is the HelloRetryRequest. The facts that    *)
(* the diagram takes from the bodies of messages come from the flags of t:   *)
(* the EncryptedExtensions accepts early data if t has WITH_EARLY_DATA, a    *)
(* Certificate received is empty if t has NO_CLIENT_CERT, and the            *)
(* EndOfEarlyData follows m records of early data, for any m. The            *)
(* change_cipher_spec records (record type TLS_CHANGE_CIPHER_SPEC, the       *)
(* message types SERVER_CHANGE_CIPHER_SPEC and CLIENT_CHANGE_CIPHER_SPEC)    *)
(* are not handshake messages and have no events. Any other entry before     *)
(* APPLICATION_DATA would have no events at all (NONE).                      *)
(*                                                                           *)
(* The results:                                                              *)
(*                                                                           *)
(*  - the table has a complete handshake (an APPLICATION_DATA) for 27        *)
(*    handshake types (TLS13_RFC_COMPLETE_LIST_GCC13_O2), exactly those t <  *)
(*    256 with NEGOTIATED for which CLIENT_AUTH implies FULL_HANDSHAKE,      *)
(*    NO_CLIENT_CERT implies CLIENT_AUTH, WITH_EARLY_DATA excludes           *)
(*    FULL_HANDSHAKE and HELLO_RETRY_REQUEST, and EARLY_CLIENT_CCS implies   *)
(*    MIDDLEBOX_COMPAT (TLS13_RFC_COMPLETE_GCC13_O2);                        *)
(*                                                                           *)
(*  - the events of each of them are the handshake of TLS_SERVER_HANDSHAKE   *)
(*    with one retry if t has HELLO_RETRY_REQUEST (none otherwise), early    *)
(*    data if WITH_EARLY_DATA, a CertificateRequest if CLIENT_AUTH, the      *)
(*    server's Certificate and CertificateVerify if FULL_HANDSHAKE, and a    *)
(*    client's CertificateVerify unless NO_CLIENT_CERT                       *)
(*    (TLS13_RFC_EVENTS_GCC13_O2), so they form a server handshake           *)
(*    (TLS13_RFC_GCC13_O2);                                                  *)
(*                                                                           *)
(*  - four other types have entries that are not all 0, the prefixes of the  *)
(*    handshakes before the type is known: INITIAL and MIDDLEBOX_COMPAT +    *)
(*    EARLY_CLIENT_CCS end with the ServerHello, HELLO_RETRY_REQUEST and     *)
(*    HELLO_RETRY_REQUEST + MIDDLEBOX_COMPAT + EARLY_CLIENT_CCS with the     *)
(*    HelloRetryRequest, each a prefix of the entries of the type with       *)
(*    NEGOTIATED added (TLS13_RFC_PREFIX_LIST_GCC13_O2,                      *)
(*    TLS13_RFC_PREFIXES_GCC13_O2, TLS13_RFC_PREFIX_RUNS_GCC13_O2); the      *)
(*    other 225 types have no entries in the table                           *)
(*    (TLS13_RFC_UNUSED_GCC13_O2), and their rows are all CLIENT_HELLO, all  *)
(*    bytes 0 (TLS13_HANDSHAKE_DEFAULT_GCC13_O2);                            *)
(*                                                                           *)
(*  - no row has a CertificateRequest without the server's Certificate       *)
(*    (TLS13_RFC_CERT_REQ_GCC13_O2), as RFC 8446, 4.3.2 requires for         *)
(*    handshakes authenticated with a PSK; in the complete handshakes each   *)
(*    flag means what its name says (TLS13_RFC_FLAGS_GCC13_O2); and every    *)
(*    entry is a message type that has an entry in the state machine         *)
(*    (TLS13_RFC_STATES_GCC13_O2).                                           *)
(*                                                                           *)
(* With the change_cipher_spec records as the record events of               *)
(* tls_server_handshake_records (SERVER_CHANGE_CIPHER_SPEC sent and          *)
(* CLIENT_CHANGE_CIPHER_SPEC received), the sequence of each complete type t *)
(* also satisfies tls_server_handshake_records with compat = whether t has   *)
(* MIDDLEBOX_COMPAT (TLS13_RFC_RECORDS_GCC13_O2).                            *)
(* ========================================================================= *)

needs "common/tls13_server.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["APPLICATION_DATA"; "HELLO_RETRY_MSG"; "SERVER_CERT"; "SERVER_CERT_REQ";
   "CLIENT_CERT_VERIFY"; "END_OF_EARLY_DATA"; "SERVER_CHANGE_CIPHER_SPEC";
   "CLIENT_CHANGE_CIPHER_SPEC"; "TLS_CHANGE_CIPHER_SPEC"; "TLS_HANDSHAKE";
   "INITIAL"; "NEGOTIATED"; "FULL_HANDSHAKE"; "CLIENT_AUTH";
   "NO_CLIENT_CERT"; "HELLO_RETRY_REQUEST"; "MIDDLEBOX_COMPAT";
   "WITH_EARLY_DATA"; "EARLY_CLIENT_CCS"];;

(* ------------------------------------------------------------------------- *)
(* The events of the message type i in a handshake of type t with m records  *)
(* of early data (67 is 'C' and 83 is 'S').                                  *)
(* ------------------------------------------------------------------------- *)

let tls13_rfc_message_events_gcc13_O2 = new_definition
 `tls13_rfc_message_events_gcc13_O2 t m i =
    let mt = word(tls13_sm_message_type_gcc13_O2 i):byte in
    if tls13_sm_record_type_gcc13_O2 i = TLS_CHANGE_CIPHER_SPEC then SOME []
    else if ~(tls13_sm_record_type_gcc13_O2 i = TLS_HANDSHAKE) then NONE
    else if tls13_sm_writer_gcc13_O2 i = 67 then
      (if mt = tls_msg_client_hello then SOME [RecvClientHello]
       else if mt = tls_msg_end_of_early_data
       then SOME (APPEND (REPLICATE m RecvEarlyData) [RecvEndOfEarlyData])
       else if mt = tls_msg_certificate
       then SOME [RecvCertificate (ODD(t DIV NO_CLIENT_CERT))]
       else if mt = tls_msg_certificate_verify
       then SOME [RecvCertificateVerify]
       else if mt = tls_msg_finished then SOME [RecvFinished]
       else NONE)
    else if tls13_sm_writer_gcc13_O2 i = 83 then
      (if mt = tls_msg_server_hello
       then SOME [if i = HELLO_RETRY_MSG then SendHelloRetryRequest
                  else SendServerHello]
       else if mt = tls_msg_encrypted_extensions
       then SOME [SendEncryptedExtensions (ODD(t DIV WITH_EARLY_DATA))]
       else if mt = tls_msg_certificate_request
       then SOME [SendCertificateRequest]
       else if mt = tls_msg_certificate then SOME [SendCertificate]
       else if mt = tls_msg_certificate_verify
       then SOME [SendCertificateVerify]
       else if mt = tls_msg_finished then SOME [SendFinished]
       else NONE)
    else NONE`;;

(* The events of a list of message types, up to the first APPLICATION_DATA,  *)
(* and those of the row of the handshake type t.                             *)

let tls13_rfc_append_gcc13_O2 = define
 `(tls13_rfc_append_gcc13_O2 NONE (u:(A list)option) = NONE) /\
  (tls13_rfc_append_gcc13_O2 (SOME (x:A list)) NONE = NONE) /\
  (tls13_rfc_append_gcc13_O2 (SOME x) (SOME y) = SOME (APPEND x y))`;;

let tls13_rfc_events_of_gcc13_O2 = define
 `(tls13_rfc_events_of_gcc13_O2 t m [] = SOME []) /\
  (tls13_rfc_events_of_gcc13_O2 t m (CONS i l) =
     if i = APPLICATION_DATA then SOME []
     else tls13_rfc_append_gcc13_O2 (tls13_rfc_message_events_gcc13_O2 t m i)
                                    (tls13_rfc_events_of_gcc13_O2 t m l))`;;

let tls13_rfc_events_gcc13_O2 = new_definition
 `tls13_rfc_events_gcc13_O2 t m =
    tls13_rfc_events_of_gcc13_O2 t m (tls13_handshake_row_gcc13_O2 t)`;;

(* The handshake of TLS_SERVER_HANDSHAKE given by the flags of t.            *)

let tls13_rfc_handshake_gcc13_O2 = new_definition
 `tls13_rfc_handshake_gcc13_O2 t m =
    ITLIST APPEND
     [tls_server_retries (if ODD(t DIV HELLO_RETRY_REQUEST) then 1 else 0);
      [RecvClientHello];
      tls_server_flight1 (ODD(t DIV WITH_EARLY_DATA)) (ODD(t DIV CLIENT_AUTH))
                         (ODD(t DIV FULL_HANDSHAKE));
      tls_server_flight2_events (ODD(t DIV WITH_EARLY_DATA)) m
                                (ODD(t DIV CLIENT_AUTH))
                                (~ODD(t DIV NO_CLIENT_CERT))] []`;;

(* The records of the message type i, with the change_cipher_spec records:   *)
(* the server's sent and the client's received.                              *)

let tls13_rfc_map_gcc13_O2 = define
 `(tls13_rfc_map_gcc13_O2 (f:A->B) NONE = NONE) /\
  (tls13_rfc_map_gcc13_O2 f (SOME l) = SOME (MAP f l))`;;

let tls13_rfc_message_records_gcc13_O2 = new_definition
 `tls13_rfc_message_records_gcc13_O2 t m i =
    if tls13_sm_record_type_gcc13_O2 i = TLS_CHANGE_CIPHER_SPEC then
      (if tls13_sm_writer_gcc13_O2 i = 83 then SOME [SendChangeCipherSpec]
       else if tls13_sm_writer_gcc13_O2 i = 67
       then SOME [RecvChangeCipherSpec] else NONE)
    else tls13_rfc_map_gcc13_O2 HandshakeEvent
           (tls13_rfc_message_events_gcc13_O2 t m i)`;;

let tls13_rfc_records_of_gcc13_O2 = define
 `(tls13_rfc_records_of_gcc13_O2 t m [] = SOME []) /\
  (tls13_rfc_records_of_gcc13_O2 t m (CONS i l) =
     if i = APPLICATION_DATA then SOME []
     else tls13_rfc_append_gcc13_O2
           (tls13_rfc_message_records_gcc13_O2 t m i)
           (tls13_rfc_records_of_gcc13_O2 t m l))`;;

let tls13_rfc_records_gcc13_O2 = new_definition
 `tls13_rfc_records_gcc13_O2 t m =
    tls13_rfc_records_of_gcc13_O2 t m (tls13_handshake_row_gcc13_O2 t)`;;

(* ------------------------------------------------------------------------- *)
(* Evaluation, and proofs by cases on the handshake type: one of the types   *)
(* of the table, or another one, whose row is all CLIENT_HELLO.              *)
(* ------------------------------------------------------------------------- *)

let TLS13_RFC_CONV_GCC13_O2 =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   ([ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL; EL; LET_END_DEF;
     NOT_CONS_NIL;
     tls13_handshake_gcc13_O2; tls13_handshake_row_gcc13_O2;
     tls13_handshake_types_gcc13_O2; tls13_sm_entry_gcc13_O2;
     tls13_sm_types_gcc13_O2; tls13_sm_record_type_gcc13_O2;
     tls13_sm_message_type_gcc13_O2; tls13_sm_writer_gcc13_O2;
     tls13_rfc_message_events_gcc13_O2; tls13_rfc_append_gcc13_O2;
     tls13_rfc_events_of_gcc13_O2; tls13_rfc_events_gcc13_O2;
     tls13_rfc_handshake_gcc13_O2; tls13_rfc_map_gcc13_O2;
     tls13_rfc_message_records_gcc13_O2; tls13_rfc_records_of_gcc13_O2;
     tls13_rfc_records_gcc13_O2; tls_server_retries; tls_server_flight1;
     tls_server_flight2_events; SUB_LIST] @ TLS_MSG_TYPES) cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`(=):byte->byte->bool`,2,WORD_RED_CONV) cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`SUB_LIST:num#num->A list->A list`,2,SUB_LIST_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs THENC
  REWRITE_CONV[GSYM APPEND_ASSOC; APPEND; TLS_SERVER_EVENT_DISTINCT;
               TLS_SERVER_EVENT_INJECTIVE];;

let TLS13_RFC_CASES_TAC_GCC13_O2 conv =
  X_GEN_TAC `t:num` THEN
  ASM_CASES_TAC `MEM (t:num) (MAP FST tls13_handshake_types_gcc13_O2)` THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TLS13_HANDSHAKE_KEYS_GCC13_O2; MEM])
    THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC(DEPTH_CONV TLS13_HANDSHAKE_ROW_CONV_GCC13_O2) THEN
    CONV_TAC conv;
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP TLS13_HANDSHAKE_DEFAULT_GCC13_O2 th]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[TLS13_HANDSHAKE_KEYS_GCC13_O2; MEM; DE_MORGAN_THM]) THEN
    CONV_TAC conv THEN ASM_REWRITE_TAC[MEM]];;

(* ------------------------------------------------------------------------- *)
(* The handshake types of the complete handshakes, and their events.         *)
(* ------------------------------------------------------------------------- *)

let TLS13_RFC_COMPLETE_LIST_GCC13_O2 = prove
 (`!t. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t) <=>
       MEM t [1; 3; 7; 15; 17; 19; 23; 31; 33; 35; 39; 47; 49; 51; 55; 63;
              65; 97; 161; 163; 167; 175; 177; 179; 183; 191; 225]`,
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_COMPLETE_GCC13_O2 = prove
 (`!t. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t) <=>
       t < 256 /\ ODD(t DIV NEGOTIATED) /\
       (ODD(t DIV CLIENT_AUTH) ==> ODD(t DIV FULL_HANDSHAKE)) /\
       (ODD(t DIV NO_CLIENT_CERT) ==> ODD(t DIV CLIENT_AUTH)) /\
       (ODD(t DIV WITH_EARLY_DATA)
        ==> ~ODD(t DIV FULL_HANDSHAKE) /\ ~ODD(t DIV HELLO_RETRY_REQUEST)) /\
       (ODD(t DIV EARLY_CLIENT_CCS) ==> ODD(t DIV MIDDLEBOX_COMPAT))`,
  REWRITE_TAC[TLS13_RFC_COMPLETE_LIST_GCC13_O2] THEN GEN_TAC THEN
  ASM_CASES_TAC `t < 256` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `t < 256` THEN SPEC_TAC(`t:num`,`t:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC TLS13_RFC_CONV_GCC13_O2);
    REWRITE_TAC[MEM; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THEN
    ASM_ARITH_TAC]);;

let TLS13_RFC_EVENTS_GCC13_O2 = prove
 (`!t m. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)
         ==> tls13_rfc_events_gcc13_O2 t m =
             SOME(tls13_rfc_handshake_gcc13_O2 t m)`,
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_GCC13_O2 = prove
 (`!t m. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)
         ==> ?es. tls13_rfc_events_gcc13_O2 t m = SOME es /\
                  tls_server_handshake es`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `tls13_rfc_handshake_gcc13_O2 t m` THEN
  ASM_SIMP_TAC[TLS13_RFC_EVENTS_GCC13_O2] THEN
  REWRITE_TAC[TLS_SERVER_HANDSHAKE; tls13_rfc_handshake_gcc13_O2] THEN
  MAP_EVERY EXISTS_TAC
   [`if ODD(t DIV HELLO_RETRY_REQUEST) then 1 else 0`;
    `ODD(t DIV WITH_EARLY_DATA)`; `ODD(t DIV CLIENT_AUTH)`;
    `ODD(t DIV FULL_HANDSHAKE)`; `m:num`; `~ODD(t DIV NO_CLIENT_CERT)`] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The other types with entries: prefixes of handshakes, which end with the  *)
(* server's first message.                                                   *)
(* ------------------------------------------------------------------------- *)

let TLS13_RFC_PREFIX_LIST_GCC13_O2 = prove
 (`!t. ~(tls13_handshake_gcc13_O2 t = []) /\
       ~MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t) <=>
       MEM t [INITIAL; HELLO_RETRY_REQUEST;
              MIDDLEBOX_COMPAT + EARLY_CLIENT_CCS;
              HELLO_RETRY_REQUEST + MIDDLEBOX_COMPAT + EARLY_CLIENT_CCS]`,
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_PREFIXES_GCC13_O2 = prove
 (`!t m. ~(tls13_handshake_gcc13_O2 t = []) /\
         ~MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)
         ==> tls13_handshake_gcc13_O2 t =
             SUB_LIST(0,LENGTH(tls13_handshake_gcc13_O2 t))
                     (tls13_handshake_gcc13_O2 (t + NEGOTIATED)) /\
             tls13_rfc_events_of_gcc13_O2 t m (tls13_handshake_gcc13_O2 t) =
             SOME [RecvClientHello;
                   if ODD(t DIV HELLO_RETRY_REQUEST)
                   then SendHelloRetryRequest else SendServerHello]`,
  REWRITE_TAC[TLS13_RFC_PREFIX_LIST_GCC13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[MEM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_PREFIX_RUNS_GCC13_O2 = prove
 (`tls_server_run S_START [RecvClientHello; SendServerHello] S_SENT_SH /\
   tls_server_run S_START [RecvClientHello; SendHelloRetryRequest] S_START`,
  MESON_TAC[tls_server_run_RULES; tls_server_step_RULES]);;

(* The other rows: all CLIENT_HELLO.                                         *)

let TLS13_RFC_UNUSED_GCC13_O2 = prove
 (`!t. tls13_handshake_gcc13_O2 t = [] <=>
       ~MEM t [0; 1; 3; 7; 15; 16; 17; 19; 23; 31; 33; 35; 39; 47; 49; 51;
               55; 63; 65; 97; 160; 161; 163; 167; 175; 176; 177; 179; 183;
               191; 225]`,
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

(* ------------------------------------------------------------------------- *)
(* Facts about the tables beyond the diagram: no CertificateRequest without  *)
(* the server's Certificate, the meanings of the flags in the complete       *)
(* handshakes, and every entry with a state.                                 *)
(* ------------------------------------------------------------------------- *)

let TLS13_RFC_CERT_REQ_GCC13_O2 = prove
 (`!t. MEM SERVER_CERT_REQ (tls13_handshake_row_gcc13_O2 t)
       ==> MEM SERVER_CERT (tls13_handshake_row_gcc13_O2 t)`,
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_FLAGS_GCC13_O2 = prove
 (`!t. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)
       ==> (MEM HELLO_RETRY_MSG (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV HELLO_RETRY_REQUEST)) /\
           (MEM SERVER_CERT_REQ (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV CLIENT_AUTH)) /\
           (MEM SERVER_CERT (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV FULL_HANDSHAKE)) /\
           (MEM CLIENT_CERT_VERIFY (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV CLIENT_AUTH) /\ ~ODD(t DIV NO_CLIENT_CERT)) /\
           (MEM END_OF_EARLY_DATA (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV WITH_EARLY_DATA)) /\
           (MEM SERVER_CHANGE_CIPHER_SPEC (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV MIDDLEBOX_COMPAT)) /\
           (MEM CLIENT_CHANGE_CIPHER_SPEC (tls13_handshake_row_gcc13_O2 t) <=>
            ODD(t DIV MIDDLEBOX_COMPAT))`,
  TLS13_RFC_CASES_TAC_GCC13_O2 TLS13_RFC_CONV_GCC13_O2);;

let TLS13_RFC_STATES_GCC13_O2 = prove
 (`!t. ALL (\i. ~(tls13_sm_record_type_gcc13_O2 i = 0))
           (tls13_handshake_row_gcc13_O2 t)`,
  GEN_TAC THEN
  REWRITE_TAC[tls13_handshake_row_gcc13_O2; ALL_APPEND;
              TLS13_TABLES_ALL_REPLICATE] THEN
  CONJ_TAC THENL [ALL_TAC; DISJ2_TAC THEN CONV_TAC TLS13_RFC_CONV_GCC13_O2]
  THEN REWRITE_TAC[tls13_handshake_gcc13_O2] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\l. ALL (\i. ~(tls13_sm_record_type_gcc13_O2 i = 0)) l`
   TLS13_TABLES_LOOKUP)) THEN
  CONV_TAC TLS13_RFC_CONV_GCC13_O2);;

(* ------------------------------------------------------------------------- *)
(* With the change_cipher_spec records: the records of each complete type t  *)
(* satisfy tls_server_handshake_records, with compat if t has                *)
(* MIDDLEBOX_COMPAT. Their handshake events are the events above             *)
(* (TLS13_RFC_RECORDS_EVENTS_GCC13_O2, for any list of message types); the   *)
(* conditions on the change_cipher_spec records are evaluated, the m         *)
(* records of early data being skipped by TLS13_RFC_CCS_WINDOW_EARLY.        *)
(* ------------------------------------------------------------------------- *)

let TLS13_RFC_HANDSHAKE_EVENTS = prove
 (`tls_server_handshake_events [] = [] /\
   (!a b. tls_server_handshake_events (APPEND a b) =
          APPEND (tls_server_handshake_events a)
                 (tls_server_handshake_events b)) /\
   (!es. tls_server_handshake_events (MAP HandshakeEvent es) = es) /\
   tls_server_handshake_events [SendChangeCipherSpec] = [] /\
   tls_server_handshake_events [RecvChangeCipherSpec] = []`,
  REWRITE_TAC[tls_server_handshake_events] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP; ITLIST];
    REWRITE_TAC[MAP_APPEND; ITLIST_APPEND] THEN REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [TLS13_TABLES_ITLIST_APPEND] THEN REFL_TAC;
    LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[MAP; ITLIST; tls_server_record_handshake; APPEND];
    REWRITE_TAC[MAP; ITLIST; tls_server_record_handshake; APPEND];
    REWRITE_TAC[MAP; ITLIST; tls_server_record_handshake; APPEND]]);;

let TLS13_RFC_APPEND_SOME = prove
 (`!(x:(A list)option) y z.
        tls13_rfc_append_gcc13_O2 x y = SOME z <=>
        ?a b. x = SOME a /\ y = SOME b /\ z = APPEND a b`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(A list)option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `y:(A list)option` (cases "option")) THEN
  REWRITE_TAC[tls13_rfc_append_gcc13_O2; distinctness "option";
              injectivity "option"] THEN
  MESON_TAC[]);;

let TLS13_RFC_MESSAGE_RECORDS_GCC13_O2 = prove
 (`!t m i a. tls13_rfc_message_records_gcc13_O2 t m i = SOME a
             ==> tls13_rfc_message_events_gcc13_O2 t m i =
                 SOME(tls_server_handshake_events a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls13_rfc_message_records_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `tls13_rfc_message_events_gcc13_O2 t m i = SOME []`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[tls13_rfc_message_events_gcc13_O2; LET_DEF;
                      LET_END_DEF];
      ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS13_RFC_HANDSHAKE_EVENTS];
    SPEC_TAC(`tls13_rfc_message_events_gcc13_O2 t m i`,
             `x:(tls_server_event list)option`) THEN
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `x:(tls_server_event list)option`
                       (cases "option")) THEN
    REWRITE_TAC[tls13_rfc_map_gcc13_O2; distinctness "option";
                injectivity "option"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[TLS13_RFC_HANDSHAKE_EVENTS]]);;

let TLS13_RFC_RECORDS_EVENTS_GCC13_O2 = prove
 (`!t m l rs. tls13_rfc_records_of_gcc13_O2 t m l = SOME rs
              ==> tls13_rfc_events_of_gcc13_O2 t m l =
                  SOME(tls_server_handshake_events rs)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls13_rfc_records_of_gcc13_O2; tls13_rfc_events_of_gcc13_O2;
              injectivity "option"] THENL
   [MESON_TAC[TLS13_RFC_HANDSHAKE_EVENTS]; ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THENL
   [MESON_TAC[TLS13_RFC_HANDSHAKE_EVENTS]; ALL_TAC] THEN
  REWRITE_TAC[TLS13_RFC_APPEND_SOME; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:tls_server_record_event list`;
                       `b:tls_server_record_event list`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`tls_server_handshake_events a`;
                        `tls_server_handshake_events b`] THEN
  ASM_SIMP_TAC[TLS13_RFC_MESSAGE_RECORDS_GCC13_O2;
               TLS13_RFC_HANDSHAKE_EVENTS]);;

let TLS13_RFC_MAP_REPLICATE = prove
 (`!(f:A->B) n x. MAP f (REPLICATE n x) = REPLICATE n (f x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; MAP]);;

let TLS13_RFC_CCS_WINDOW_EARLY = prove
 (`!seen m rs.
        tls_server_ccs_window seen
         (APPEND (REPLICATE m (HandshakeEvent RecvEarlyData)) rs) <=>
        tls_server_ccs_window seen rs`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; APPEND; tls_server_ccs_window;
                  TLS_SERVER_RECORD_EVENT_DISTINCT;
                  TLS_SERVER_RECORD_EVENT_INJECTIVE;
                  TLS_SERVER_EVENT_DISTINCT]);;

let TLS13_RFC_RECORDS_GCC13_O2 = prove
 (`!t m. MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)
         ==> ?rs. tls13_rfc_records_gcc13_O2 t m = SOME rs /\
                  tls_server_handshake_records
                   (ODD(t DIV MIDDLEBOX_COMPAT)) rs`,
  let conv =
    TLS13_RFC_CONV_GCC13_O2 THENC
    REWRITE_CONV[injectivity "option"; UNWIND_THM1; MAP_APPEND;
                 TLS13_RFC_MAP_REPLICATE; MAP; GSYM APPEND_ASSOC; APPEND;
                 tls_server_ccs_window; tls_server_ccs_first;
                 TLS13_RFC_CCS_WINDOW_EARLY; MEM; MEM_APPEND; MEM_REPLICATE;
                 HD; NOT_CONS_NIL; TLS_SERVER_RECORD_EVENT_DISTINCT;
                 TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_SERVER_EVENT_DISTINCT;
                 TLS_SERVER_EVENT_INJECTIVE] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?rs. tls13_rfc_records_gcc13_O2 t m = SOME rs /\
         tls_server_ccs_window F rs /\
         (ODD(t DIV MIDDLEBOX_COMPAT) ==> tls_server_ccs_first rs)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2 t)` THEN
    SPEC_TAC(`m:num`,`m:num`) THEN SPEC_TAC(`t:num`,`t:num`) THEN
    TLS13_RFC_CASES_TAC_GCC13_O2 conv;
    EXISTS_TAC `rs:tls_server_record_event list` THEN
    ASM_REWRITE_TAC[tls_server_handshake_records]] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS13_RFC_RECORDS_EVENTS_GCC13_O2 o
    REWRITE_RULE[tls13_rfc_records_gcc13_O2]) THEN
  REWRITE_TAC[GSYM tls13_rfc_events_gcc13_O2] THEN
  MP_TAC(SPECL [`t:num`; `m:num`] TLS13_RFC_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;
