(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Traces and the wire for the top-level theorem: a trace is the sequence of *)
(* the handshake messages and change_cipher_spec records of a run, legal     *)
(* when it is a run of the state machine of RFC 8446, A.2 with legal         *)
(* messages and records in the windows of RFC 8446, 5 and D.4; the records   *)
(* read and written and the bytes of the wire; and the conformance relation  *)
(* between the bytes read and sent and a legal trace (tls_srv_view,          *)
(* tls_srv_conforms, the exit classes of the bytes that the server does not  *)
(* answer).                                                                  *)
(* ========================================================================= *)

needs "common/tls13_server_policy.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 6. Traces and the wire. The abstract state of the server is a trace  *)
(* tr of events in the order in which they happened: handshake messages      *)
(* received (EvMsg T m) or sent (EvMsg F m), and change_cipher_spec records  *)
(* (EvCcs). The trace is legal (tls_srv_trace) if every message is legal     *)
(* given the messages before it, its events are those of a run of the state  *)
(* machine of RFC 8446, A.2 in which a Finished is sent only after a         *)
(* Certificate and a CertificateVerify (4.4.2, 4.4.3: no PSK in scope), and  *)
(* the change_cipher_spec records are in the windows of RFC 8446, 5 and D.4. *)
(* ------------------------------------------------------------------------- *)

let tls_ev_INDUCT,tls_ev_RECURSION = define_type
 "tls_ev = EvMsg bool (byte list) | EvCcs bool";;

let tls_opt_map = define
 `tls_opt_map (f:A->B) NONE = NONE /\ tls_opt_map f (SOME x) = SOME (f x)`;;

let tls_ev_event = define
 `tls_ev_event (EvMsg r m) =
    tls_opt_map HandshakeEvent (tls_server_event_of r m) /\
  tls_ev_event (EvCcs T) = SOME RecvChangeCipherSpec /\
  tls_ev_event (EvCcs F) = SOME SendChangeCipherSpec`;;

let tls_ev_msgs = define
 `tls_ev_msgs [] = []:(byte list)list /\
  tls_ev_msgs (CONS (EvMsg r m) tr) = CONS m (tls_ev_msgs tr) /\
  tls_ev_msgs (CONS (EvCcs r) tr) = tls_ev_msgs tr`;;

(* The legality of the messages, with the messages ms before each.           *)

let tls_srv_legal = define
 `(tls_srv_legal P cfg ss ms [] <=> T) /\
  (tls_srv_legal P cfg ss ms (CONS (EvMsg r m) tr) <=>
     tls_srv_ok P cfg ss ms r m /\
     tls_srv_legal P cfg ss (APPEND ms [m]) tr) /\
  (tls_srv_legal P cfg ss ms (CONS (EvCcs r) tr) <=>
     tls_srv_legal P cfg ss ms tr)`;;

(* The change_cipher_spec windows (RFC 8446, 5: "at any time after the first *)
(* ClientHello message has been sent or received and before the peer's      *)
(* Finished message has been received"). The receiver of the server's       *)
(* record is the client, and its peer's Finished is the server's: the       *)
(* server's record comes before the server's Finished (SendFinished); the   *)
(* client's comes before the client's Finished (RecvFinished). Both need a  *)
(* ClientHello (RecvClientHello) before.                                     *)

let tls_srv_ccs_ok = define
 `(tls_srv_ccs_ok seen sfin cfin [] <=> T) /\
  (tls_srv_ccs_ok seen sfin cfin (CONS r rs) <=>
     (r = SendChangeCipherSpec ==> seen /\ ~sfin) /\
     (r = RecvChangeCipherSpec ==> seen /\ ~cfin) /\
     tls_srv_ccs_ok (seen \/ r = HandshakeEvent RecvClientHello)
                    (sfin \/ r = HandshakeEvent SendFinished)
                    (cfin \/ r = HandshakeEvent RecvFinished) rs)`;;

(* Compatibility mode (D.4): if the legacy_session_id of the first          *)
(* ClientHello is not empty the server sends its change_cipher_spec record  *)
(* right after its first ServerHello or HelloRetryRequest.                   *)

let tls_srv_ccs_first = define
 `(tls_srv_ccs_first [] <=> T) /\
  (tls_srv_ccs_first (CONS r rs) <=>
     if r = HandshakeEvent SendServerHello \/
        r = HandshakeEvent SendHelloRetryRequest
     then rs = [] \/ HD rs = SendChangeCipherSpec
     else tls_srv_ccs_first rs)`;;

(* A Finished is sent only after a Certificate and a CertificateVerify: a   *)
(* server using a certificate sends them (4.4.2, 4.4.3), and the PSK arc of  *)
(* A.2 (EncryptedExtensions to Finished) is out of scope.                    *)

let tls_srv_auth_ok = define
 `(tls_srv_auth_ok c v [] <=> T) /\
  (tls_srv_auth_ok c v (CONS r rs) <=>
     (r = HandshakeEvent SendFinished ==> c /\ v) /\
     tls_srv_auth_ok (c \/ r = HandshakeEvent SendCertificate)
                     (v \/ r = HandshakeEvent SendCertificateVerify) rs)`;;

let tls_srv_trace = new_definition
 `tls_srv_trace P cfg ss (tr:tls_ev list) st <=>
    tls_srv_legal P cfg ss [] tr /\
    ?rs. MAP tls_ev_event tr = MAP SOME rs /\
         tls_server_run S_START (tls_server_handshake_events rs) st /\
         tls_srv_ccs_ok F F F rs /\ tls_srv_auth_ok F F rs /\
         (tls_opt_all (\ch. ~(tls_ch_sid ch = []))
                      (tls_ms_ch1 (tls_ev_msgs tr))
          ==> tls_srv_ccs_first rs)`;;

(* ------------------------------------------------------------------------- *)
(* The records. A record of the abstract state is its content type, its      *)
(* content (the fragment, or the inner plaintext's content) and whether it   *)
(* is protected. RFC 8446, 5.1 lets a sender split a handshake message into  *)
(* records of 1 to 2^14 bytes and put several messages in a record, as long  *)
(* as a record has the messages of one key epoch and no record of another    *)
(* type comes between the fragments of a message. The server's output        *)
(* records ro are those of the items of its trace (tls_items): the           *)
(* change_cipher_spec records (one byte 1, unprotected) and, for each run of *)
(* consecutive messages sent in one epoch (the ServerHello and the           *)
(* HelloRetryRequest unprotected, the others protected: 5.2), any records of *)
(* type 22 and the epoch whose fragments are, in order, the bytes of the    *)
(* run. No other record is sent: the server sends no alert, and no           *)
(* application data before the end of the handshake. A message being sent   *)
(* (the last run, part) may have only a prefix of its bytes in records.      *)
(* ------------------------------------------------------------------------- *)

let tls_rec_INDUCT,tls_rec_RECURSION = define_type
 "tls_rec = TlsRec byte (byte list) bool";;

let tls_item_INDUCT,tls_item_RECURSION = define_type
 "tls_item = ItCcs | ItRun bool (byte list)";;

let tls_msg_prot = new_definition
 `tls_msg_prot (m:byte list) <=> ~(HD m = tls_msg_server_hello)`;;

(* The items of a trace, from the open run (b,d) (d empty if there is none). *)

let tls_flush = define
 `tls_flush (b:bool) (d:byte list) =
    if d = [] then [] else [ItRun b d]`;;

let tls_items = define
 `(tls_items b d ([]:tls_ev list) = tls_flush b d) /\
  (tls_items b d (CONS (EvMsg r m) tr) =
     if r then APPEND (tls_flush b d) (tls_items b [] tr)
     else if d = [] then tls_items (tls_msg_prot m) m tr
     else if tls_msg_prot m = b then tls_items b (APPEND d m) tr
     else APPEND (tls_flush b d) (tls_items (tls_msg_prot m) m tr)) /\
  (tls_items b d (CONS (EvCcs r) tr) =
     if r then APPEND (tls_flush b d) (tls_items b [] tr)
     else APPEND (tls_flush b d) (CONS ItCcs (tls_items b [] tr)))`;;

(* d' is what is left of the bytes d after the bytes x, if d starts with x.  *)

let tls_strip = define
 `(tls_strip ([]:byte list) (d:byte list) = SOME d) /\
  (tls_strip (CONS a x) ([]:byte list) = NONE) /\
  (tls_strip (CONS a x) (CONS b d) =
     if a = b then tls_strip x d else NONE)`;;

(* The records ro carry the items: part says that the last item may be       *)
(* carried only in part (a message in flight), or not carried yet (the       *)
(* change_cipher_spec record of the server, which is in flight from the exit *)
(* of the handler that makes it: the driver writes the record afterwards).   *)

let tls_ro_ok = define
 `(tls_ro_ok part ([]:tls_item list) ([]:tls_rec list) <=> T) /\
  (tls_ro_ok part ([]:tls_item list) (CONS r rs) <=> F) /\
  (tls_ro_ok part (CONS ItCcs its) ([]:tls_rec list) <=> part /\ its = []) /\
  (tls_ro_ok part (CONS (ItRun b d) its) ([]:tls_rec list) <=>
     part /\ its = []) /\
  (tls_ro_ok part (CONS ItCcs its) (CONS (TlsRec t x p) rs) <=>
     t = word 20 /\ x = [word 1] /\ ~p /\ tls_ro_ok part its rs) /\
  (tls_ro_ok part (CONS (ItRun b d) its) (CONS (TlsRec t x p) rs) <=>
     t = word 22 /\ p = b /\ 1 <= LENGTH x /\ LENGTH x <= 2 EXP 14 /\
     tls_opt_all
      (\d'. tls_ro_ok part
              (if d' = [] then its else CONS (ItRun b d') its) rs)
      (tls_strip x d))`;;

(* The handshake data (type 22) of the records of the given protection, and  *)
(* the number of change_cipher_spec records, of a list of records.           *)

let tls_in_ccs = define
 `tls_in_ccs [] = 0 /\
  tls_in_ccs (CONS (TlsRec t d prot) rs) =
    (if t = word 20 then 1 else 0) + tls_in_ccs rs`;;

(* The keys of the server's and the client's handshake traffic, from the     *)
(* shared secret ss and the messages ms_sh up to the ServerHello.            *)

let tls_s_hs_key = new_definition
 `tls_s_hs_key P c ss ms_sh =
    tls_traffic_key (tls_p_H P) c (tls_s_hs_secret (tls_p_H P) c ss ms_sh)`;;
let tls_s_hs_iv = new_definition
 `tls_s_hs_iv P c ss ms_sh =
    tls_traffic_iv (tls_p_H P) c (tls_s_hs_secret (tls_p_H P) c ss ms_sh)`;;
let tls_c_hs_key = new_definition
 `tls_c_hs_key P c ss ms_sh =
    tls_traffic_key (tls_p_H P) c (tls_c_hs_secret (tls_p_H P) c ss ms_sh)`;;
let tls_c_hs_iv = new_definition
 `tls_c_hs_iv P c ss ms_sh =
    tls_traffic_iv (tls_p_H P) c (tls_c_hs_secret (tls_p_H P) c ss ms_sh)`;;

(* The bytes of the server's records: protected ones are numbered from sn.   *)

let tls_wire_out = define
 `(tls_wire_out P c ss ms_sh sn ([]:tls_rec list) = []) /\
  (tls_wire_out P c ss ms_sh sn (CONS (TlsRec t d prot) rs) =
     if prot then
       APPEND (tls_protect (tls_p_SEAL P) (tls_suite_aead c)
                 (tls_s_hs_key P c ss ms_sh) (tls_s_hs_iv P c ss ms_sh)
                 sn t d)
              (tls_wire_out P c ss ms_sh (sn + 1) rs)
     else APPEND (tls_plain t d) (tls_wire_out P c ss ms_sh sn rs))`;;

(* The bytes of the client's records R that the server has read: they are    *)
(* the records ri, of the types that the handshake accepts: handshake        *)
(* records, change_cipher_spec records with the single byte 1, and alert     *)
(* records [level, 90] (user_canceled, any level byte: RFC 8446, 6 says the  *)
(* level is ignored, 6.1 lets the receiver go on, and the library ignores    *)
(* them from its ServerHello on: tls_ri_epochs; probe R-058 of the oracle),  *)
(* protected or not (the library drops a protected CCS                       *)
(* although RFC 8446, 5 asks for an abort: FINDINGS 56; relaxations that     *)
(* change nothing that the server sends). A record of another type or an     *)
(* alert of another description is not accepted: the call fails with it      *)
(* unread (rest). The plaintext ones have ANY legacy_record_version (the     *)
(* library ignores it until its ServerHello, RFC 8446, 5.1: "MUST be         *)
(* ignored for all purposes") and up to 17535 bytes (REL_RECLEN; RFC 8446,   *)
(* 5.1 asks for at most 2^14); the protected ones are opened with the client *)
(* handshake traffic key at the sequence numbers from sn (every protected    *)
(* record takes one), to an inner plaintext of type 22, 20 or 21.            *)

let tls_wire_in = define
 `(tls_wire_in P c ss ms_sh sn ([]:tls_rec list) (R:byte list) <=> R = []) /\
  (tls_wire_in P c ss ms_sh sn (CONS (TlsRec t d prot) rs) R <=>
     ?r R'. R = APPEND r R' /\
            (t = word 22 \/ t = word 20 /\ d = [word 1] \/
             t = word 21 /\ LENGTH d = 2 /\ EL 1 d = word 90) /\
            (if prot then
               tls_unprotect (tls_p_OPEN P) (tls_suite_aead c)
                 (tls_c_hs_key P c ss ms_sh) (tls_c_hs_iv P c ss ms_sh)
                 sn r t d /\
               tls_wire_in P c ss ms_sh (sn + 1) rs R'
             else
               (?v. r = tls_record (t,v,d) /\ LENGTH d <= 17535) /\
               tls_wire_in P c ss ms_sh sn rs R'))`;;

(* The epochs of the records read: protected records only once the           *)
(* ServerHello has been sent (the client's keys exist after it), and alert   *)
(* records (user_canceled) only once the ServerHello has been sent (before   *)
(* it, and after a HelloRetryRequest, the library fails on any alert). The   *)
(* order of plaintext and protected records is free: the library reads a     *)
(* plaintext change_cipher_spec or alert record after a protected one (probe *)
(* R-046 of the record oracle: the first draft required every                *)
(* record after the first protected one to be protected).                    *)

let tls_rec_prot = define
 `tls_rec_prot (TlsRec t d prot) = prot`;;

let tls_ri_epochs = define
 `(tls_ri_epochs sent_sh ([]:tls_rec list) <=> T) /\
  (tls_ri_epochs sent_sh (CONS (TlsRec t d prot) rs) <=>
     (prot ==> sent_sh) /\
     (t = word 21 ==> sent_sh) /\
     tls_ri_epochs sent_sh rs)`;;

(* What is left of the bytes read that is not yet a record, and not yet a    *)
(* handshake message.                                                        *)

let tls_rec_incomplete = new_definition
 `tls_rec_incomplete (rest:byte list) <=>
    LENGTH rest < 5 \/
    LENGTH rest < 5 + tls_num [EL 3 rest; EL 4 rest]`;;

(* At most one record: the bytes read after the records accepted when a     *)
(* call fails (the library reads one record at a time, with receive          *)
(* buffering off: s2n_cfg_ok).                                               *)

let tls_rec_atmost_one = new_definition
 `tls_rec_atmost_one (rest:byte list) <=>
    LENGTH rest < 5 \/
    LENGTH rest <= 5 + tls_num [EL 3 rest; EL 4 rest]`;;

let tls_hs_incomplete = new_definition
 `tls_hs_incomplete (hb:byte list) <=>
    LENGTH hb < 4 \/
    LENGTH hb < 4 + tls_num [EL 1 hb; EL 2 hb; EL 3 hb]`;;

(* The handshake fragments of the records, and the messages received.        *)

let tls_in_hs = define
 `tls_in_hs [] = []:byte list /\
  tls_in_hs (CONS (TlsRec t d prot) rs) =
    if t = word 22 then APPEND d (tls_in_hs rs) else tls_in_hs rs`;;

let tls_ev_recv_msgs = define
 `tls_ev_recv_msgs [] = []:(byte list)list /\
  tls_ev_recv_msgs (CONS (EvMsg r m) tr) =
    (if r then CONS m (tls_ev_recv_msgs tr) else tls_ev_recv_msgs tr) /\
  tls_ev_recv_msgs (CONS (EvCcs r) tr) = tls_ev_recv_msgs tr`;;

let tls_ev_recv_ccs = define
 `tls_ev_recv_ccs [] = 0 /\
  tls_ev_recv_ccs (CONS (EvMsg r m) tr) = tls_ev_recv_ccs tr /\
  tls_ev_recv_ccs (CONS (EvCcs r) tr) =
    (if r then 1 else 0) + tls_ev_recv_ccs tr`;;

(* The POSITIONS of the change_cipher_spec records read (item 2.1 of the     *)
(* third review: the first four revisions tied only their number to the      *)
(* events, so that a record before the ClientHello, between two fragments of *)
(* a message or after the client Finished had a legal trace, which RFC 8446, *)
(* 5.1 forbids and the image rejects). A position is the number of bytes of  *)
(* handshake data (records of type 22, in the order of the wire) before the  *)
(* record, and for an event the number of bytes of the received messages     *)
(* before it: tls_in_ccs_off n ri lists the positions of the records of type *)
(* 20 of ri (n the bytes before ri), tls_ev_ccs_off n tr those of the        *)
(* received change_cipher_spec events of tr; the view (tls_srv_view) says    *)
(* that the two lists are equal. A record then lies at a message boundary of *)
(* the messages accepted, between the same two messages as its event, and    *)
(* the window of the event (tls_srv_ccs_ok: after a ClientHello, before the  *)
(* client Finished) is the window of the record. Alert records are left      *)
(* free (the library ignores a user_canceled alert in the middle of a        *)
(* message, tls_ri_epochs), and so are the plaintext handshake records.      *)

let tls_in_ccs_off = define
 `tls_in_ccs_off (n:num) ([]:tls_rec list) = ([]:num list) /\
  tls_in_ccs_off n (CONS (TlsRec t d prot) rs) =
    if t = word 22 then tls_in_ccs_off (n + LENGTH d) rs
    else if t = word 20 then CONS n (tls_in_ccs_off n rs)
    else tls_in_ccs_off n rs`;;

let tls_ev_ccs_off = define
 `tls_ev_ccs_off (n:num) ([]:tls_ev list) = ([]:num list) /\
  tls_ev_ccs_off n (CONS (EvMsg r m) tr) =
    (if r then tls_ev_ccs_off (n + LENGTH m) tr else tls_ev_ccs_off n tr) /\
  tls_ev_ccs_off n (CONS (EvCcs r) tr) =
    (if r then CONS n (tls_ev_ccs_off n tr) else tls_ev_ccs_off n tr)`;;

let tls_is_prefix = new_definition
 `tls_is_prefix (a:A list) (b:A list) <=> ?c. APPEND a c = b`;;

let tls_sent_sh = new_definition
 `tls_sent_sh (ms:(byte list)list) <=>
    ?sh. tls_ms_sh ms = SOME sh /\ ~tls_sh_is_hrr sh`;;

(* The bytes of the records ro of a trace tr (the ones that the keys of the  *)
(* trace protect), for the shared secret ss.                                 *)

let tls_srv_wire = new_definition
 `tls_srv_wire P (tr:tls_ev list) ss (ro:tls_rec list) =
    tls_wire_out P (tls_ms_suite (tls_ev_msgs tr)) ss
      (tls_sh_prefix (tls_ev_msgs tr)) 0 ro`;;

(* THE CONFORMANCE RELATION. The server, configured as cfg, with the         *)
(* primitives P, has read the bytes R (the last rest of which is not yet a   *)
(* record) and has sent the bytes S, if there are a shared secret ss, a      *)
(* legal trace tr that ends in the state st of A.2, a list ri of the records *)
(* read and a list ro of records written such that: the records read are     *)
(* those of ri; the messages and change_cipher_spec records that they carry  *)
(* are the ones that tr has as received (then comes the complete message     *)
(* pend, if any, that has been read and not yet processed, and an unfinished *)
(* message hb, and the change_cipher_spec records of ri are at the places of *)
(* the received change_cipher_spec events of tr: tls_in_ccs_off); the        *)
(* records written are those of the items of tr (part: the                   *)
(* last message of the trace may be only partly written); and S is a prefix  *)
(* of their bytes (a record may be partly sent). tls_srv_view has the        *)
(* witnesses as arguments (a state of the invariant), tls_srv_conforms       *)
(* hides them.                                                               *)

let tls_srv_view = new_definition
 `tls_srv_view P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
               (ro:tls_rec list) (R:byte list) (rest:byte list)
               (S:byte list) (pend:byte list) (st:tls_server_state)
               (part:bool) <=>
    ?R0 hb.
       tls_srv_trace P cfg ss tr st /\
       R = APPEND R0 rest /\
       tls_wire_in P (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr)) 0 ri R0 /\
       tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr)) ri /\
       tls_in_hs ri = APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) [])
                             (APPEND pend hb) /\
       tls_hs_incomplete hb /\
       tls_in_ccs_off 0 ri = tls_ev_ccs_off 0 tr /\
       tls_ro_ok part (tls_items T [] tr) ro /\
       tls_is_prefix S (tls_srv_wire P tr ss ro)`;;

let tls_srv_conforms = new_definition
 `tls_srv_conforms P cfg (R:byte list) (rest:byte list) (S:byte list) <=>
    ?ss tr ri ro st part.
       tls_srv_view P cfg ss tr ri ro R rest S [] st part /\
       tls_rec_incomplete rest`;;
