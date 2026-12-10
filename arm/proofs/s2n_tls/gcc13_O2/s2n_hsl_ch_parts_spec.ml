(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE POST CONVERSION of the handler of the ClientHello,                    *)
(* s2n_establish_session (message type 1), package D3a: for each part of     *)
(* the internal and memory invariant that the chain changes, the lemma that  *)
(* the part holds at the state s1 at the return of the handler, from the     *)
(* part at the entry state s0 (the entry invariant), the bytes of the        *)
(* connection that the chain leaves as they were (S2N_HCP_AGREE) and the     *)
(* facts of the post of the chain about the bytes that it writes. The facts  *)
(* are VALUE-LEVEL: equations about reads of the state s1 and relations      *)
(* between ghost values, as the instance of the chain gives them (the        *)
(* post of s2n_establish_session_gen_spec.ml with the numbers cc of the      *)
(* connection, and the decoders QC and QK of the chain); the lemmas of the   *)
(* instance (a195, a198) turn that post into these facts.                    *)
(*                                                                           *)
(* The parts: s2n_srv_fields_in (the handshake type, the state machine, a    *)
(* finite lemma over the handshake types of the tables), s2n_int_sid,        *)
(* s2n_int_ch (the stored hello), s2n_int_misc, s2n_int_hashes,              *)
(* s2n_int_kex, s2n_int_heap, s2n_int_fresh, s2n_int_suite,                  *)
(* s2n_int_scheme and s2n_int_out. The choices (s2n_int_choice, the abstract *)
(* part) are D3b's, the parts that the chain keeps D4's.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_kem_srv_pkey";
   "s2n_connection__handshake_params__peer_sig_scheme_list__len";
   "s2n_connection__ktls_recv_enabled";
   "s2n_connection__ktls_recv_enabled_bit";
   "s2n_connection__early_data_expected";
   "s2n_connection__early_data_expected_bit";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit";
   "s2n_connection__actual_protocol_version_established";
   "s2n_crypto_parameters__client_record_mac"; "data_s2n_null_cipher_suite"];;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that the chain leaves as they were (the       *)
(* complement in the connection of S2N_CHV2_TOUCHED_LIST of                  *)
(* s2n_hsl_ch_spec.ml, as (offset,length) pieces), and the agreement of two  *)
(* states on them.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_GAPS = new_definition
 `S2N_HCP_GAPS : (num#num)list =
    [(4,79); (89,39); (164,436); (608,8); (680,72); (760,8); (912,96);
     (1020,136); (1413,3); (1506,80); (1588,12); (1604,253); (1858,38);
     (1900,20); (1929,99); (2032,16); (2057,3); (2066,22); (2089,39);
     (2644,28); (2676,76); (3592,528); (4124,156)]`;;

let S2N_HCP_AGREE = new_definition
 `S2N_HCP_AGREE (conn:int64) (s0:armstate) (s1:armstate) <=>
    ALL (\(a,b). read (memory :> bytes(word_add conn (word a),b)) s1 =
                 read (memory :> bytes(word_add conn (word a),b)) s0)
        S2N_HCP_GAPS`;;

(* a range (k,l) lies in one of the pieces *)

let S2N_HCP_GAPEX = new_definition
 `S2N_HCP_GAPEX (k:num) (l:num) <=>
    EX (\(a,b). a <= k /\ k + l <= a + b) S2N_HCP_GAPS`;;

(* ------------------------------------------------------------------------- *)
(* The shape of the trace at a ClientHello: the events of the trace without  *)
(* the client's change_cipher_spec records are none (the first hello), or    *)
(* those of the first hello and the HelloRetryRequest, with the server's     *)
(* change_cipher_spec record if it was sent (the compatibility mode). The    *)
(* messages of such a trace are none, or a ClientHello and a                 *)
(* HelloRetryRequest.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_TR_SHAPE = new_definition
 `S2N_HCP_TR_SHAPE (tr:tls_ev list) <=>
    tls_no_rccs (MAP tls_ev_event tr) = [] \/
    tls_no_rccs (MAP tls_ev_event tr) =
      [SOME(HandshakeEvent RecvClientHello);
       SOME(HandshakeEvent SendHelloRetryRequest)] \/
    tls_no_rccs (MAP tls_ev_event tr) =
      [SOME(HandshakeEvent RecvClientHello);
       SOME(HandshakeEvent SendHelloRetryRequest);
       SOME SendChangeCipherSpec]`;;

let S2N_HCP_MS_SHAPE = new_definition
 `S2N_HCP_MS_SHAPE (ms:(byte list)list) <=>
    ms = [] \/
    ?c h. ms = [c; h] /\ ~(c = []) /\ HD c = tls_msg_client_hello /\
          ~(h = []) /\ tls_hello_retry_request h`;;

(* ------------------------------------------------------------------------- *)
(* The two shapes follow from the position in the table row of the          *)
(* handshake type (s2n_rel_progress 2: the events of the trace, without the  *)
(* client's change_cipher_spec records, are those of the first mn records of *)
(* the row), the order of the events (tls_srv_order tr st) and the fact that *)
(* a ClientHello may come next (tls_srv_next_event, which the contract of    *)
(* the handler gives for the message type 1): the machine of RFC 8446, A.2   *)
(* is in its start state after the events of the trace, which are then a     *)
(* sequence of pairs (ClientHello, HelloRetryRequest); a finite check over   *)
(* the rows of the handshake types of full handshakes with the middlebox     *)
(* compatibility mode (12 of the 31 types of the table) shows that the       *)
(* sequence has at most one pair. A HelloRetryRequest is not a ServerHello   *)
(* that the server sent (tls_sent_sh).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_SHAPE_STMT =
 `!t0 mn (tr:tls_ev list) (st:tls_server_state).
    ~(tls13_handshake_gcc13_O2 t0 = []) /\
    ODD(t0 DIV FULL_HANDSHAKE) /\ ODD(t0 DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
    s2n_rel_progress 2 t0 mn tr /\
    tls_srv_order tr st /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> S2N_HCP_TR_SHAPE tr /\
        S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
        ~tls_sent_sh (tls_ev_msgs tr)`;;

(* The same from the fields of the entry state (s2n_srv_fields_in: at the    *)
(* state machine 2 the type and the message number of the table row, and at  *)
(* the others the empty trace).                                              *)

let S2N_HCP_SHAPE_FIELDS_STMT =
 `!(conn:int64) (tr:tls_ev list) (st:tls_server_state) (s0:armstate).
    s2n_srv_fields_in conn tr s0 /\
    tls_srv_order tr st /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> S2N_HCP_TR_SHAPE tr /\
        S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
        ~tls_sent_sh (tls_ev_msgs tr)`;;

(* ------------------------------------------------------------------------- *)
(* PART 1. s2n_srv_fields_in: the state machine 2 (TLS 1.3), the handshake   *)
(* type of the TLS 1.3 handshake of the table (a finite lemma over the types *)
(* of the table, TYPES and TYPES0 below), which is 35 or 51 (a full          *)
(* handshake in the compatibility mode, without or with the                  *)
(* HelloRetryRequest), and the actual protocol version.                      *)
(* ------------------------------------------------------------------------- *)

(* u is the handshake type that s2n_conn_set_handshake_type reads (the one   *)
(* after the callbacks of the extensions, which keep it or add the HRR bit   *)
(* 16); the new type is its bits 128, 32 and 16 and the bits 35 of a full    *)
(* handshake without PSK, early data and client authentication, with the     *)
(* middlebox compatibility mode.                                             *)

let S2N_HCP_TYPES_STMT =
 `!t0 (u:int32) mn (tr:tls_ev list).
    S2N_HCP_TR_SHAPE tr /\
    ~(tls13_handshake_gcc13_O2 t0 = []) /\
    ODD(t0 DIV FULL_HANDSHAKE) /\ ODD(t0 DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t0) /\
    s2n_rel_progress 2 t0 mn tr /\
    (u = word t0 \/ u = word_or (word t0) (word 16))
    ==> val(word_or (word_and u (word 176)) (word 35):int32) < 256 /\
        s2n_rel_progress 2
         (val(word_or (word_and u (word 176)) (word 35):int32)) mn tr /\
        ~(tls13_handshake_gcc13_O2
           (val(word_or (word_and u (word 176)) (word 35):int32)) = []) /\
        ODD(val(word_or (word_and u (word 176)) (word 35):int32)
            DIV FULL_HANDSHAKE) /\
        ODD(val(word_or (word_and u (word 176)) (word 35):int32)
            DIV MIDDLEBOX_COMPAT) /\
        mn < LENGTH(tls13_handshake_gcc13_O2
               (val(word_or (word_and u (word 176)) (word 35):int32)))`;;

let S2N_HCP_TYPES0_STMT =
 `!(u:int32) mn (tr:tls_ev list).
    mn = 0 /\ tr = [] /\ (u = word 0 \/ u = word_or (word 0) (word 16))
    ==> val(word_or (word_and u (word 176)) (word 35):int32) < 256 /\
        s2n_rel_progress 2
         (val(word_or (word_and u (word 176)) (word 35):int32)) mn tr /\
        ~(tls13_handshake_gcc13_O2
           (val(word_or (word_and u (word 176)) (word 35):int32)) = []) /\
        ODD(val(word_or (word_and u (word 176)) (word 35):int32)
            DIV FULL_HANDSHAKE) /\
        ODD(val(word_or (word_and u (word 176)) (word 35):int32)
            DIV MIDDLEBOX_COMPAT) /\
        mn < LENGTH(tls13_handshake_gcc13_O2
               (val(word_or (word_and u (word 176)) (word 35):int32)))`;;

let S2N_HCP_FIELDS_IN_STMT =
 `!(conn:int64) (tr:tls_ev list) (u:int32) (s0:armstate) (s1:armstate).
    s2n_srv_fields_in conn tr s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_TR_SHAPE tr /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__state_machine)))
         s1 = word 2 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__handshake_type)))
         s1 = word_or (word_and u (word 176)) (word 35) /\
    (u = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__handshake_type)))
          s0 \/
     u = word_or (read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__handshake_type)))
          s0) (word 16)) /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__actual_protocol_version)))
         s1 = word 34
    ==> s2n_srv_fields_in conn tr s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 1b. s2n_srv_fl_pos: the position of the handshake with the hello in  *)
(* flight (D1b-xiii (b), the post of the receive handler                     *)
(* s2n_hs_recv_contract_rep). The state machine is 2 and the type is that of *)
(* S2N_HCP_FIELDS_IN, the message number is the entry's (the chain keeps     *)
(* it), and the entries of the row of the new type up to the message number  *)
(* + 1 have the events of the trace and of the hello (s2n_rel_progress). It  *)
(* holds when the entry of the row of the entry type at the message number   *)
(* is the ClientHello (message type 1: the premise of the dispatch, which    *)
(* the contract of the handler has to give; without it a second hello after  *)
(* a HelloRetryRequest whose change_cipher_spec record is not sent yet would *)
(* not be at its place in the row); at the first hello (the state machine of *)
(* TLS 1.2) the trace is empty and the message number 0.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_FL_POS_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (ch:tls_client_hello)
   (u:int32) (s0:armstate) (s1:armstate).
    s2n_srv_fields_in conn tr s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_TR_SHAPE tr /\
    (val(read (memory :> bytes32
            (word_add conn (word s2n_connection__handshake__state_machine)))
          s0) = 2
     ==> tls13_sm_message_type_gcc13_O2
           (EL (val(read (memory :> bytes32
                   (word_add conn
                     (word s2n_connection__handshake__message_number))) s0))
               (tls13_handshake_row_gcc13_O2
                 (val(read (memory :> bytes32
                   (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s0))))
         = 1) /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__state_machine)))
         s1 = word 2 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__handshake_type)))
         s1 = word_or (word_and u (word 176)) (word 35) /\
    (u = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__handshake_type)))
          s0 \/
     u = word_or (read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__handshake_type)))
          s0) (word 16))
    ==> s2n_srv_fl_pos conn tr [EvMsg T (tls_handshake (word 1:byte,body))]
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 2. s2n_int_misc: the early data state is 2 once a hello is in the    *)
(* messages processed; the counters and the pointers are kept; the protocol  *)
(* version is established only once a ServerHello is in the messages (a      *)
(* hello is not a ServerHello and the trace has none yet, so the byte is 0   *)
(* at the entry and at the exit: the entry invariant gives it).              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_MISC_STMT =
 `!(conn:int64) (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
   (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
   (inp:byte list) (m:byte list) (s0:armstate) (s1:armstate).
    s2n_int_misc conn (TlsGhost ss tr [] ri ro R rest S inp) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__early_data_state))) s1 =
    word 2
    ==> s2n_int_misc conn (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 3. s2n_int_sid: the session id of the connection is that of the      *)
(* hello (the parse of s2n_parse_client_hello wrote it).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_SID_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (ch:tls_client_hello)
   (s1:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    val(read (memory :> bytes8
          (word_add conn (word s2n_connection__session_id_len))) s1) =
    LENGTH (tls_ch_sid ch) /\
    read (memory :> bytelist
          (word_add conn (word s2n_connection__session_id),
           LENGTH (tls_ch_sid ch))) s1 = tls_ch_sid ch
    ==> s2n_int_sid conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 4. s2n_int_ch: the stored hello. The block (p,n) of the raw message  *)
(* is the new block of the chain, holding the body with the 32 bytes of the *)
(* random zeroed; the random is in its field; the blobs of the parsed hello  *)
(* and of the table of the parsed extensions are empty or inside the block   *)
(* (s2n_pch_in, the post of the parse); the bits of the extensions received  *)
(* in the bitmap (the server name and ALPN: CL-BM of the closure facts) and  *)
(* the bits 43 and 51 of supported_versions and key_share, which every hello *)
(* in scope has (D1b-iii: the clause is for every hello but the first one    *)
(* of a HelloRetryRequest, which the shape of the trace excludes here). The  *)
(* view of the stored struct (the version, the random, the blobs and the     *)
(* table of the 21 entries, s2n_pch_view) is that of the decoded hello       *)
(* (D1b-v: s2n_pch_hview hello, hello from s2n_get_client_hello body).       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_CH_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h1:H) (tr:tls_ev list)
   (body:byte list) (ch:tls_client_hello) (p:int64) (alc:num)
   (hello:tls_client_hello) (hrest:byte list) (s1:armstate).
    34 <= LENGTH body /\ LENGTH body < 2 EXP 24 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s1 = p /\
    val(read (memory :> bytes32
      (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s1) =
    LENGTH body /\
    val(read (memory :> bytes32
      (word_add conn
        (word s2n_connection__client_hello__raw_message__allocated))) s1) =
    alc /\
    LENGTH body <= alc /\
    MEM (p,LENGTH body) (live h1) /\ MEM (p,alc) (live h1) /\
    bit 0 (read (memory :> bytes8
      (word_add conn
        (word s2n_connection__client_hello__raw_message__growable))) s1) /\
    s2n_blob_within conn s2n_connection__client_hello__extensions__raw
      (p,LENGTH body) s1 /\
    s2n_blob_within conn s2n_connection__client_hello__cipher_suites
      (p,LENGTH body) s1 /\
    s2n_blob_within conn s2n_connection__client_hello__session_id
      (p,LENGTH body) s1 /\
    s2n_blob_within conn s2n_connection__client_hello__compression_methods
      (p,LENGTH body) s1 /\
    read (memory :> bytelist(p,LENGTH body)) s1 =
    APPEND (SUB_LIST(0,2) body)
           (APPEND (REPLICATE 32 (word 0))
                   (SUB_LIST(34,LENGTH body - 34) body)) /\
    read (memory :> bytelist
          (word_add conn (word s2n_connection__client_hello__random),32))
         s1 = SUB_LIST(2,32) body /\
    s2n_pch_in_gcc13_O2 (word_add conn (word s2n_connection__client_hello))
      p (LENGTH body) (read memory s1) /\
    ODD(read (memory :> bytes
           (word_add conn (word s2n_connection__extension_requests_received),
            3)) s1 DIV
        2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
    ODD(read (memory :> bytes
           (word_add conn (word s2n_connection__extension_requests_received),
            3)) s1 DIV
        2 EXP s2n_extension_id_gcc13_O2 (word 51)) /\
    (ODD(read (memory :> bytes
           (word_add conn (word s2n_connection__extension_requests_received),
            3)) s1 DIV
         2 EXP s2n_extension_id_gcc13_O2 (word 0))
     ==> ~(tls_ch_ext ch (word 0) = NONE)) /\
    (ODD(read (memory :> bytes
           (word_add conn (word s2n_connection__extension_requests_received),
            3)) s1 DIV
         2 EXP s2n_extension_id_gcc13_O2 (word 16))
     ==> ~(tls_ch_ext ch (word 16) = NONE)) /\
    s2n_get_client_hello_gcc13_O2 body = SOME(hello,hrest) /\
    s2n_pch_view_gcc13_O2
      (word_add conn (word s2n_connection__client_hello)) (read memory s1) =
    s2n_pch_hview hello /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) =
    SOME (tls_ch_repair hello)
    ==> s2n_int_ch conn live h1
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 5. s2n_int_hashes: the hash states are those of the entry (the block *)
(* of the handshake hashes, the table of the digests and the contexts of     *)
(* AWS-LC are kept, and so is the block of the initial crypto parameters,    *)
(* which holds the keyed HMAC of the record MAC); the required hash          *)
(* algorithms are those that the function stored (the PRF of the suite, one- *)
(* hot), and the second hello keeps the suite.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_HASHES_STMT =
 `!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
   (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (tr:tls_ev list)
   (m:byte list) (hs:int64) (ini:int64) (s0:armstate) (s1:armstate).
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs tr) [] s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    hs = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s0 /\
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s1 =
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s0 /\
    ini = read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s0 /\
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s1 =
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s0 /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s1 =
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s0 /\
    (!q a bs. ~(q = word 0) /\
              mdr (read (memory :> bytes(ka,kl)) s0) q a bs
              ==> mdr (read (memory :> bytes(ka,kl)) s1) q a bs) /\
    (~(tls_ev_msgs tr = [])
     ==> s2n_conn_suite conn s1 = s2n_conn_suite conn s0) /\
    ALL (\a. ~(read (memory :> bytes8
                 (word_add conn
                   (word (s2n_connection__handshake__required_hash_algs +
                          a)))) s1 = word 0) <=>
              a = tls_suite_prf (s2n_conn_suite conn s1))
        [1; 2; 3; 4; 5; 6; 7]
    ==> s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs tr)
          [EvMsg T m] s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 6. s2n_int_kex: the key of the client at the end of the handler is   *)
(* that of a share of the hello for the group of the server's curve (the     *)
(* key tie of the callback of the key share, and the closure over the        *)
(* extensions); the key pair of the server does not exist yet; and the curve *)
(* of the client is NULL when its key is, and the key of the hybrid curve of *)
(* the server (the slot at 760) is NULL: two facts of the chain's post, the  *)
(* key share handler sets curve and key together, and never writes the       *)
(* hybrid slot.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_KEX_STMT =
 `!(P:tls_prims) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
   (conn:int64) (tr:tls_ev list) (body:byte list) (ss:byte list)
   (ch:tls_client_hello) (s0:armstate) (s1:armstate).
    s2n_int_kex P ka kl kv conn (tls_ev_msgs tr) [] ss s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    (let peer = read (memory :> bytes64
                  (word_add conn (word
                    (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)))) s1
     and grp = read (memory :> bytes16
                (read (memory :> bytes64
                  (word_add conn (word
                    (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)))) s1)) s1 in
     let kp = kv (read (memory :> bytes(ka,kl)) s1) peer in
     let pp = s2n_kex_pub kp in
     (peer = word 0
      ==> read (memory :> bytes64
            (word_add conn (word
              (s2n_connection__kex_params__client_ecc_evp_params +
               s2n_ecc_evp_params__negotiated_curve)))) s1 = word 0) /\
     read (memory :> bytes64
       (word_add conn (word
         (s2n_connection__kex_params__server_kem_group_params__ecc_params +
          s2n_ecc_evp_params__evp_pkey)))) s1 = word 0 /\
     (peer = word 0 <=> ~tls_has_share ch grp) /\
     (~(peer = word 0)
      ==> tls_opt_all
           (\ks. EX (\(h,cx).
                       h = grp /\
                       kp = SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                                                          pp)) /\
                       pp = tls_p_pt P (tls_group_nid h) cx) ks)
           (tls_ch_shares ch)))
    ==> s2n_int_kex P ka kl kv conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          [EvMsg T (tls_handshake (word 1:byte,body))] ss s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 7. s2n_int_heap: the connection owns the same blocks but the stored  *)
(* hello (the new block), the other live blocks are those of the entry, the  *)
(* regions that the invariant reads through the pointers of the connection   *)
(* are those of the entry and the static objects that the choices point to.  *)
(* S2N_HCP_BLOBS_APART: a stuffer that owns its blob does not point to the   *)
(* block of the hello that the chain frees (a second hello): the regions of  *)
(* s2n_owned use the sizes, not the allocated sizes of the blobs, so the     *)
(* pairwise apartness of the owned regions does not say it alone: see        *)
(* S2N_HCP_ENTRY_APART_STMT below, which derives it from the entry.          *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_BLOBS_APART = new_definition
 `S2N_HCP_BLOBS_APART (conn:int64) (cdata:int64) (s:armstate) <=>
    ALL (\off. let st = word_add conn (word off) in
               bit 0 (read (memory :> bytes8 (word_add st (word 36))) s) /\
               ~(read (memory :> bytes64 st) s = word 0)
               ==> ~(read (memory :> bytes64 st) s = cdata))
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out; s2n_connection__alert_in;
         s2n_connection__handshake__io]`;;

(* What the entry invariant says of the stored hello and of the blobs of    *)
(* the stuffers (so that D4 does not have to): every owning stuffer with a   *)
(* data pointer has a size > 0 (buffer_in: 16384, out: MIN mfl 16384 + 22,   *)
(* handshake.io: 17413, in: owning means empty and NULL, header_in and       *)
(* alert_in are views), and the stored hello has at least 32 bytes (the      *)
(* content equation of s2n_int_ch has the 32 zeroed bytes of the random), so *)
(* the owned regions of s2n_owned, which are pairwise apart, exclude that a  *)
(* stuffer points to the block of the hello. With the live blocks at         *)
(* distinct non-NULL addresses (the allocator model), the only live block at *)
(* the address of the stored hello is the stored hello, and there is none if *)
(* there is no stored hello (S2N_HCP_OLD_ONLY).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_OLD_ONLY = new_definition
 `S2N_HCP_OLD_ONLY (live:H->(int64#num)list) (h:H) (cdata:int64) (size0:num)
    <=> !b. MEM b (live h) /\ FST b = cdata
            ==> ~(cdata = word 0) /\ b = (cdata,size0)`;;

let S2N_HCP_ENTRY_APART_STMT =
 `!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
   (ms:(byte list)list) (g0:tls_ghost) (s0:armstate).
    s2n_int_heap pc cfg conn live h ms s0 /\
    s2n_int_ch conn live h ms s0 /\
    s2n_int_out pc conn live h g0 s0 /\
    s2n_int_hio conn live h ms s0 /\
    ALL (\(p,n). ~(p = word 0)) (live h) /\
    PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h)
    ==> S2N_HCP_BLOBS_APART conn
          (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0)
          s0 /\
        (~(read (memory :> bytes64
             (word_add conn
               (word s2n_connection__client_hello__raw_message__data))) s0 =
           word 0)
         ==> 32 <= val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__size)))
               s0)) /\
        S2N_HCP_OLD_ONLY live h
          (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0)
          (val(read (memory :> bytes32
            (word_add conn
              (word s2n_connection__client_hello__raw_message__size))) s0))`;;

(* The part of s2n_int_heap that says that the regions behind the            *)
(* configuration are apart from its block (the domain-name map and the       *)
(* default certificates), as a list; and the foreign regions of the entry    *)
(* state that the invariant reads through the configuration, the policy and  *)
(* the certificates, the same at the end of the handler as at its entry      *)
(* (the chain writes only the connection, its owned blocks, the thread-local *)
(* block and the stack: the blindness of the invariant to them, to be shown  *)
(* by the chain's frame, one equality for each list and the private key      *)
(* pointers of the default certificates).                                    *)

let S2N_HCP_CFG_AP = new_definition
 `S2N_HCP_CFG_AP (cfg:tls_cfg) (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
    let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
    let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
    and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
    APPEND (s2n_fp_certs (s2n_default_certs config s) (tls_cfg_certs cfg) s)
           (if map = word 0 then []
            else APPEND [map,24; tbl,48 * cap]
                        (s2n_fp_map_only tbl cap s))`;;

let S2N_HCP_FOREIGN_SAME = new_definition
 `S2N_HCP_FOREIGN_SAME (cfg:tls_cfg) (conn:int64) (s0:armstate)
                       (s1:armstate) <=>
    s2n_fp_config conn s1 = s2n_fp_config conn s0 /\
    s2n_fp_cfg_rel cfg conn s1 = s2n_fp_cfg_rel cfg conn s0 /\
    s2n_fp_cfg_ok conn s1 = s2n_fp_cfg_ok conn s0 /\
    s2n_pol_regions conn s1 = s2n_pol_regions conn s0 /\
    S2N_HCP_CFG_AP cfg conn s1 = S2N_HCP_CFG_AP cfg conn s0 /\
    s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s1) s1 =
    s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0) s0 /\
    ALL (\p. read (memory :> bytes64
                (word_add (SND p) (word s2n_cert_chain_and_key__private_key)))
                s1 =
             read (memory :> bytes64
                (word_add (SND p) (word s2n_cert_chain_and_key__private_key)))
                s0)
        (s2n_default_certs (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s0) s0)`;;

let S2N_HCP_INT_HEAP_STMT =
 `!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H)
   (tr:tls_ev list) (body:byte list) (cdata:int64) (cdata1:int64)
   (s0:armstate) (s1:armstate).
    ~(conn = word 0) /\
    s2n_int_heap pc cfg conn live h (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    S2N_HCP_OLD_ONLY live h cdata
      (val(read (memory :> bytes32
        (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s0)) /\
    ALL (\b. EX (contained b) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size]
             ==> SND b = 0) (live h) /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    cdata1 = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s1 /\
    val(read (memory :> bytes32
      (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s1) =
    LENGTH body /\
    MEM (cdata1,LENGTH body) (live h1) /\
    (!b. MEM b (live h) /\ ~(FST b = cdata)
         ==> nonoverlapping b (cdata1,LENGTH body)) /\
    S2N_HCP_FOREIGN_SAME cfg conn s0 s1 /\
    LENGTH (s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0) s0) =
    LENGTH (tls_cfg_certs cfg) /\
    ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size])
        (APPEND (s2n_fp_suite conn s1)
          (APPEND (s2n_fp_kex conn s1)
            (s2n_fp_choice
              (tls_ev_msgs (APPEND tr
                [EvMsg T (tls_handshake (word 1:byte,body))])) conn s1)))
    ==> s2n_int_heap pc cfg conn live h1
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 8. s2n_int_fresh: what a ClientHello handler finds in the            *)
(* connection, after the hello: the facts of the chain about the curves, the *)
(* protocol version, the server name, the matches of the server name and the *)
(* async state of early data; a trace of the shape of S2N_HCP_MS_SHAPE has   *)
(* at most the first hello and the HelloRetryRequest before this hello. The  *)
(* SNI state (D1b-v): the flags of a match are clear when the server name is *)
(* empty, and a name that is not empty comes from a server_name extension    *)
(* with data in the hello.                                                   *)
(*                                                                           *)
(* D1b-xv, item 4: the last conjunct of s2n_int_fresh (the blobs and the     *)
(* key slots of the KEM parameters are zero while the trace without its      *)
(* last message has no ServerHello) holds after the hello: the server's      *)
(* blobs (conn + 680) and slot (conn + 760) are kept by the agreement (they  *)
(* lie in its gaps) and are zero at the entry; the last two hypotheses are   *)
(* the client's blobs (conn + 784) and the key slot of its group (conn +     *)
(* 864) in s1, which the callbacks keep (S2N_HSL_CH_KEMB).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_FRESH_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (ch:tls_client_hello)
   (s0:armstate) (s1:armstate).
    s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    ~bit 2 (read (memory :> bytes8
         (word_add conn
           (word s2n_connection__client_hello__callback_invoked))) s1) /\
    ~bit 5 (read (memory :> bytes8
         (word_add conn
           (word s2n_connection__client_hello__callback_invoked))) s1) /\
    (let msc = s2n_connection__kex_params__mutually_supported_curves in
     ALL (\j. let p = read (memory :> bytes64
                         (word_add conn (word(msc + 8 * j)))) s1 in
              p = word 0 \/
              (j < LENGTH (s2n_pol_curve_list conn s1) /\
               p = EL j (s2n_pol_curve_list conn s1) /\
               tls_opt_all
                (\ch. tls_opt_all
                      (\gs. MEM (read (memory :> bytes16 p) s1) gs)
                      (tls_ch_groups ch))
                (tls_msg_ch (tls_handshake (word 1:byte,body)))))
         [0;1;2;3]) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__actual_protocol_version))) s1 =
    word 34 /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__server_protocol_version))) s1 =
    word 34 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__server_name),
           s2n_connection__server_name_size)) s1) /\
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__handshake__early_data_async_state__conn))) s1 =
    word 0 /\
    ALL (\k. s2n_sni_ptr conn k s1 = word 0 \/
             s2n_sni_ptr conn k s1 =
             read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word s2n_connection__config))) s1)
                 (word(s2n_config__default_certs_by_type + 8 * (k MOD 4)))))
               s1)
        [0;1;2;3;4;5;6;7] /\
    (read (memory :> bytes8
       (word_add conn (word s2n_connection__server_name))) s1 = word 0
     ==> read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s1 = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s1 = word 0) /\
    (~(read (memory :> bytes8
         (word_add conn (word s2n_connection__server_name))) s1 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\
                  read (memory :> bytes8
                    (word_add conn (word s2n_connection__server_name))) s1 =
                  HD h) /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    val(read (memory :> bytes8
      (word_add conn
        (word s2n_connection__handshake_params__peer_sig_scheme_list__len)))
      s1) <= 128 /\
    read (memory :> bytes8
      (word_add conn (word(s2n_connection__server_name + 255)))) s1 = word 0 /\
    read (memory :> bytes
      (word_add conn
        (word (s2n_connection__kex_params__client_kem_group_params + 16)),
       72)) s1 = 0 /\
    read (memory :> bytes64
      (word_add conn
        (word (s2n_connection__kex_params__client_kem_group_params + 96))))
      s1 = word 0
    ==> s2n_int_fresh conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 9. s2n_int_suite: the suite stored in the secure parameters is one   *)
(* of the policy (a static object of the data of the image with a record     *)
(* algorithm that the cipher is available for), or the entry's; the curves   *)
(* of the server and of the client are NULL or curves of the policy. The     *)
(* record algorithm, the limit and the extent come from the tables of the    *)
(* library state at the end (s2n_srv_env), for a static suite (the policy is *)
(* closed: s2n_cfg_ok at the end), and the stored suite is static (the new   *)
(* conjunct). The record algorithm is not NULL (a fact of the choice of the  *)
(* suite: it is available, and a suite that is available has a record        *)
(* algorithm, the last conjunct of s2n_lib_init). The initial crypto         *)
(* parameters keep the null suite (the block is kept and the pointer to it   *)
(* is the entry's).                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_SUITE_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (conn:int64)
   (ini:int64) (s0:armstate) (s1:armstate).
    s2n_int_suite pc conn s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    ini = read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s0 /\
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s1 =
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s0 /\
    s2n_cfg_ok pc conn s1 /\
    s2n_srv_env pc imp hs12 sm12 s1 /\
    (let su1 = read (memory :> bytes64
                (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__secure))) s1)
                          (word s2n_crypto_parameters__cipher_suite))) s1 in
     let su0 = read (memory :> bytes64
                (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__secure))) s0)
                          (word s2n_crypto_parameters__cipher_suite))) s0 in
     (su1 = su0 \/ MEM su1 (s2n_pol_suite_list conn s1)) /\
     ~(read (memory :> bytes64
          (word_add su1 (word s2n_cipher_suite__record_alg))) s1 = word 0)) /\
    ALL (\off. let p = read (memory :> bytes64
                         (word_add conn (word off))) s1 in
               p = word 0 \/ MEM p (s2n_pol_curve_list conn s1))
        [s2n_connection__kex_params__server_ecc_evp_params;
         s2n_connection__kex_params__client_ecc_evp_params]
    ==> s2n_int_suite pc conn s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 10. s2n_int_scheme: after the hello the stored signature scheme is   *)
(* one of the static schemes of the image, not the null one, with a hash     *)
(* algorithm that is not 0 and a signature algorithm that is not 226.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_SCHEME_STMT =
 `!(pc:num) (conn:int64) (tr:tls_ev list) (body:byte list) (s1:armstate).
    EX (\(a,iana,hash,sigalg,minv,maxv,nid).
          read (memory :> bytes64
            (word_add conn
              (word s2n_connection__handshake_params__server_cert_sig_scheme)))
            s1 = word(pc + a) /\ ~(a = data_s2n_null_sig_scheme) /\
          ~(hash = 0) /\ ~(sigalg = 226))
       s2n_static_schemes_gcc13_O2
    ==> s2n_int_scheme pc conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* PART 11. s2n_int_out: the output buffer and the first send are those of   *)
(* the entry (the chain does not write out, and keeps the fragment length    *)
(* that the buffer was allocated for: CL-MFL).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_INT_OUT_STMT =
 `!(pc:num) (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H)
   (g0:tls_ghost) (g1:tls_ghost) (cdata:int64) (ini:int64) (s0:armstate)
   (s1:armstate).
    s2n_int_out pc conn live h g0 s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    tls_g_S g1 = tls_g_S g0 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    ini = read (memory :> bytes64
      (word_add conn (word s2n_connection__initial))) s0 /\
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s1 =
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    read (memory :> bytes16
      (word_add conn (word s2n_connection__max_outgoing_fragment_length)))
      s1 =
    read (memory :> bytes16
      (word_add conn (word s2n_connection__max_outgoing_fragment_length)))
      s0
    ==> s2n_int_out pc conn live h1 g1 s1`;;

(* ------------------------------------------------------------------------- *)
(* PARTS KEPT WITH A KNOWN CHANGE. The conjuncts of s2n_cfg_ok that read the *)
(* bytes of the connection that the chain writes (the bits of the first word *)
(* that the callbacks keep, the flags byte of the handshake, the fragment    *)
(* code, the NUL of the application protocol, the KEM slots, and the three   *)
(* flags that only a client or the early data set), and the one of           *)
(* s2n_int_bufs that reads the read cursor of handshake.io (the parse of the *)
(* hello moves it): the rest of both parts is D4's. The first word of the    *)
(* connection holds bits that the chain writes (the name used, bit 5, set by *)
(* the match of the server name, and the bits 3, 4, 12 and 16 that the       *)
(* callbacks write) and the bits that the invariant reads: the mask 3590021  *)
(* has the bits 0 (corked_io), 2 (quic_enabled), 7 and 8 (the managed io), 9 *)
(* (early_data_expected), 10 (the early data size overridden), 14            *)
(* (multirecord_send), 15 (dynamic_buffers), 17 (ktls_send_enabled), 18      *)
(* (ktls_recv_enabled), 20 (deserialized_conn) and 21 (recv_buffering). The  *)
(* renegotiation flag is bit 3 of the flags byte of the handshake, the byte  *)
(* that the chain sets the bit 0 (client_hello_received) of.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_CFG_T = new_definition
 `S2N_HCP_CFG_T (conn:int64) (s:armstate) <=>
    ~bit 2 (read (memory :> bytes8
              (word_add conn (word s2n_connection__quic_enabled))) s) /\
    ~bit 7 (read (memory :> bytes8
              (word_add conn (word s2n_connection__dynamic_buffers))) s) /\
    ~bit 2 (read (memory :> bytes8
              (word_add conn
                (word s2n_connection__server_max_early_data_size_overridden)))
            s) /\
    ~bit 5 (read (memory :> bytes8
              (word_add conn (word s2n_connection__recv_buffering))) s) /\
    ~bit 4 (read (memory :> bytes8
              (word_add conn (word s2n_connection__deserialized_conn))) s) /\
    ~bit s2n_connection__multirecord_send_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__multirecord_send))) s) /\
    ~bit s2n_connection__ktls_send_enabled_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__ktls_send_enabled))) s) /\
    ~bit s2n_connection__corked_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__corked_io))) s) /\
    ~bit s2n_connection__managed_send_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__managed_send_io))) s) /\
    ~bit s2n_connection__managed_recv_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__managed_recv_io))) s) /\
    ~bit 1 (read (memory :> bytes8
              (word_add conn (word s2n_connection__handshake__paused))) s) /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiated_mfl_code))) s =
    word 0 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__application_protocol),
           s2n_connection__application_protocol_size)) s) /\
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s = word 0)
        [s2n_connection__kex_params__server_kem_group_params;
         s2n_connection__kex_params__server_kem_group_params__kem_params;
         s2n_connection__kex_params__server_kem_group_params__ecc_params;
         s2n_connection__kex_params__client_kem_group_params;
         s2n_connection__kex_params__client_kem_group_params__kem_params;
         s2n_connection__kex_params__client_kem_group_params__ecc_params] /\
    ~bit s2n_connection__ktls_recv_enabled_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__ktls_recv_enabled))) s) /\
    ~bit s2n_connection__early_data_expected_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__early_data_expected))) s) /\
    ~bit s2n_connection__handshake__renegotiation_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__handshake__renegotiation))) s)`;;

let S2N_HCP_CFG_OK_T_STMT =
 `!(pc:num) (conn:int64) (s0:armstate) (s1:armstate).
    s2n_cfg_ok pc conn s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    word_and (read (memory :> bytes32 conn) s1) (word 3590021) =
    word_and (read (memory :> bytes32 conn) s0) (word 3590021) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__handshake__client_hello_received)))
      s1 =
    word_or (read (memory :> bytes8
      (word_add conn (word s2n_connection__handshake__client_hello_received)))
      s0) (word 1) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__negotiated_mfl_code))) s1 =
    word 0 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__application_protocol),
           s2n_connection__application_protocol_size)) s1) /\
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s1 =
               word 0)
        [s2n_connection__kex_params__server_kem_group_params;
         s2n_connection__kex_params__server_kem_group_params__kem_params;
         s2n_connection__kex_params__server_kem_group_params__ecc_params;
         s2n_connection__kex_params__client_kem_group_params;
         s2n_connection__kex_params__client_kem_group_params__kem_params;
         s2n_connection__kex_params__client_kem_group_params__ecc_params]
    ==> S2N_HCP_CFG_T conn s1`;;

let S2N_HCP_INT_BUFS_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64)
   (s0:armstate) (s1:armstate).
    s2n_int_bufs conn live h s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    val(read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__io__read_cursor))) s1)
    <= val(read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__io__write_cursor))) s1)
    ==> s2n_int_bufs conn live h1 s1`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                  *)
(* s2n_hsl_ch_parts_proof.ml are linked).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCP_SHAPE = assume_spec S2N_HCP_SHAPE_STMT;;

let S2N_HCP_SHAPE_FIELDS = assume_spec S2N_HCP_SHAPE_FIELDS_STMT;;

let S2N_HCP_ENTRY_APART = assume_spec S2N_HCP_ENTRY_APART_STMT;;

let S2N_HCP_TYPES = assume_spec S2N_HCP_TYPES_STMT;;

let S2N_HCP_TYPES0 = assume_spec S2N_HCP_TYPES0_STMT;;

let S2N_HCP_FIELDS_IN = assume_spec S2N_HCP_FIELDS_IN_STMT;;

let S2N_HCP_FL_POS = assume_spec S2N_HCP_FL_POS_STMT;;

let S2N_HCP_INT_MISC = assume_spec S2N_HCP_INT_MISC_STMT;;

let S2N_HCP_INT_SID = assume_spec S2N_HCP_INT_SID_STMT;;

let S2N_HCP_INT_CH = assume_spec S2N_HCP_INT_CH_STMT;;

let S2N_HCP_INT_HASHES = assume_spec S2N_HCP_INT_HASHES_STMT;;

let S2N_HCP_INT_KEX = assume_spec S2N_HCP_INT_KEX_STMT;;

let S2N_HCP_INT_HEAP = assume_spec S2N_HCP_INT_HEAP_STMT;;

let S2N_HCP_INT_FRESH = assume_spec S2N_HCP_INT_FRESH_STMT;;

let S2N_HCP_INT_SUITE = assume_spec S2N_HCP_INT_SUITE_STMT;;

let S2N_HCP_INT_SCHEME = assume_spec S2N_HCP_INT_SCHEME_STMT;;

let S2N_HCP_INT_OUT = assume_spec S2N_HCP_INT_OUT_STMT;;

let S2N_HCP_CFG_OK_T = assume_spec S2N_HCP_CFG_OK_T_STMT;;

let S2N_HCP_INT_BUFS = assume_spec S2N_HCP_INT_BUFS_STMT;;
