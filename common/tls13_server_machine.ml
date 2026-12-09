(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The abstract machine of the top-level theorem: the ghost state of a       *)
(* connection (the shared secret, the trace, the records and bytes read and  *)
(* sent, the bytes that the peer has still to deliver), the invariant        *)
(* (tls_inv_st: the view conforms), one call of s2n_negotiate as a step with *)
(* an outcome (done, blocked on read, blocked on write, failed, exit), and   *)
(* the runs (tls_runs). The statements of the sanity theorems (complete      *)
(* handshakes, C1, a legal trace is a run of A.2) are at the end; they are   *)
(* proved in tls13_server_sanity.ml.                                         *)
(* ========================================================================= *)

needs "common/tls13_server_trace.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 7. The abstract invariant, the step and the runs. The state of a     *)
(* connection between two calls of s2n_negotiate is related to a ghost       *)
(* state g (the shared secret, the trace done and the events of the message  *)
(* in flight, the records read and written, the bytes read, the unprocessed  *)
(* rest of them, the bytes sent and the bytes that the peer has still to     *)
(* deliver) by the conformance of the bytes (tls_inv_abs, a view of part 6)  *)
(* and by relations of ghost values that the committed specs use (the        *)
(* secrets at their slots, the bytes absorbed by the hash, the choices       *)
(* stored); the memory part of the invariant is in part 8. One call of       *)
(* s2n_negotiate is a step of the ghost state (tls_step) with an outcome;    *)
(* a run is a sequence of calls with the peer's steps between them           *)
(* (tls_runs).                                                               *)
(* ------------------------------------------------------------------------- *)

(* The number of Finished messages of a transcript (the server's, then the   *)
(* client's) and the messages up to the server's Finished.                   *)

let tls_nfin = new_definition
 `tls_nfin (ms:(byte list)list) =
    LENGTH (FILTER (\m. ~(m = []) /\ HD m = tls_msg_finished) ms)`;;

let tls_ms_to_sfin = new_definition
 `tls_ms_to_sfin (ms:(byte list)list) =
    SUB_LIST(0,LENGTH ms - (if tls_nfin ms = 2 then 1 else 0)) ms`;;

(* The secrets of the key schedule at their slots, sec ty d (ty 2 handshake, *)
(* 3 master; d 0 the server's, 1 the client's, as in s2n_server_key_         *)
(* schedule_spec.ml). secrets_update runs after each message is processed:   *)
(* the handshake traffic secrets are in their slots once the ServerHello is  *)
(* in the transcript, until the handshake is complete: s2n_tls13_secrets_    *)
(* clean, which negotiate calls at the end, zeroes them (and the extract     *)
(* secret and the early secrets); the application traffic secrets are in     *)
(* their slots from the server's Finished on.                                *)

let s2n_rel_secrets = new_definition
 `s2n_rel_secrets P (ss:byte list) (ms:(byte list)list)
                  (sec:num->num->byte list) <=>
    let H = tls_p_H P and c = tls_ms_suite ms in
    (tls_sent_sh ms /\ tls_nfin ms < 2
     ==> sec 2 0 = tls_s_hs_secret H c ss (tls_sh_prefix ms) /\
         sec 2 1 = tls_c_hs_secret H c ss (tls_sh_prefix ms)) /\
    (tls_nfin ms = 2
     ==> sec 2 0 = tls_zeros (tls_suite_hl c) /\
         sec 2 1 = tls_zeros (tls_suite_hl c)) /\
    (1 <= tls_nfin ms
     ==> sec 3 0 = tls_s_ap_secret H c ss (tls_ms_to_sfin ms) /\
         sec 3 1 = tls_c_ap_secret H c ss (tls_ms_to_sfin ms))`;;

(* The bytes absorbed by the transcript hash of the algorithm of the chosen  *)
(* suite cs are those of the transcript (4.4.1, with the HelloRetryRequest   *)
(* rule), as s2n_tls13_cert_verify_send_spec.ml and the finished specs use.  *)

let s2n_rel_hash = new_definition
 `s2n_rel_hash P (cs:int16) (ms:(byte list)list) (bss:num->byte list) <=>
    ~(ms = []) ==>
    bss (tls_suite_prf cs) =
    tls_transcript (tls_p_H P (tls_suite_prf cs)) ms`;;

(* The choices of the server that the connection stores between the          *)
(* processing of the ClientHello and the ServerHello: suite, group,          *)
(* certificate and signature scheme are legal (section 4 of the design).     *)

let s2n_rel_choice = new_definition
 `s2n_rel_choice cfg (ms:(byte list)list) (cs:int16) (g:int16)
                 (cert:tls_cert) (sg:int16) <=>
    ~(ms = []) ==>
    ?ch. tls_ms_ch ms = SOME ch /\ tls_suite_legal cfg ch cs /\
         tls_group_legal cfg ch g /\ tls_cert_legal cfg ch cert sg /\
         (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = cs)`;;

(* ------------------------------------------------------------------------- *)
(* The ghost state: the shared secret ss, the trace tr, the events fl of the *)
(* message being sent (not yet hashed or advanced over: empty at the head of *)
(* the loop of the driver), the records read ri and written ro, the bytes    *)
(* read R and their last rest that is not yet a record, the bytes sent S     *)
(* (the output of the send callback) and the bytes inp that the receive      *)
(* callback has still to deliver.                                            *)
(* ------------------------------------------------------------------------- *)

let tls_ghost_INDUCT,tls_ghost_RECURSION = define_type
 "tls_ghost = TlsGhost (byte list) (tls_ev list) (tls_ev list)
                       (tls_rec list) (tls_rec list) (byte list)
                       (byte list) (byte list) (byte list)";;

let tls_g_ss = define `tls_g_ss (TlsGhost ss tr fl ri ro r rest s inp) = ss`;;
let tls_g_tr = define `tls_g_tr (TlsGhost ss tr fl ri ro r rest s inp) = tr`;;
let tls_g_fl = define `tls_g_fl (TlsGhost ss tr fl ri ro r rest s inp) = fl`;;
let tls_g_ri = define `tls_g_ri (TlsGhost ss tr fl ri ro r rest s inp) = ri`;;
let tls_g_ro = define `tls_g_ro (TlsGhost ss tr fl ri ro r rest s inp) = ro`;;
let tls_g_R = define `tls_g_R (TlsGhost ss tr fl ri ro r rest s inp) = r`;;
let tls_g_rest = define
 `tls_g_rest (TlsGhost ss tr fl ri ro r rest s inp) = rest`;;
let tls_g_S = define `tls_g_S (TlsGhost ss tr fl ri ro r rest s inp) = s`;;
let tls_g_inp = define
 `tls_g_inp (TlsGhost ss tr fl ri ro r rest s inp) = inp`;;

(* THE ABSTRACT INVARIANT between calls: the bytes conform (the view of the  *)
(* trace and the events in flight, whose message may be only partly in the   *)
(* records written), the state of A.2 is st, and the rest of the bytes read  *)
(* is less than a record.                                                    *)

let tls_inv_st = new_definition
 `tls_inv_st P cfg (g:tls_ghost) (st:tls_server_state) <=>
    tls_srv_view P cfg (tls_g_ss g) (APPEND (tls_g_tr g) (tls_g_fl g))
      (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) []
      st (~(tls_g_fl g = [])) /\
    tls_rec_incomplete (tls_g_rest g)`;;

let tls_inv_abs = new_definition
 `tls_inv_abs P cfg (g:tls_ghost) <=> ?st. tls_inv_st P cfg g st`;;

(* The bytes of the records written, for the trace with its events in flight *)

let tls_g_wire = new_definition
 `tls_g_wire P (g:tls_ghost) =
    tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g)
      (tls_g_ro g)`;;

(* The state of A.2 in which the server waits for the client: before its     *)
(* ClientHello (also after a HelloRetryRequest), or before its Finished.     *)

let tls_srv_waits = new_definition
 `tls_srv_waits (st:tls_server_state) <=>
    st = S_START \/ st = S_WAIT_FINISHED`;;

(* THE VIEW WITH UNPROCESSED BYTES: tls_srv_view with the handshake data of  *)
(* the records read beyond the messages of the trace any bytes u (not        *)
(* necessarily an incomplete tail: inside the driver, between the reading of *)
(* a record and the processing of its messages).                             *)

let tls_view_mid = new_definition
 `tls_view_mid P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
               (ro:tls_rec list) (R:byte list) (rest:byte list)
               (S:byte list) (u:byte list) (st:tls_server_state)
               (part:bool) <=>
    ?R0.
       tls_srv_trace P cfg ss tr st /\
       R = APPEND R0 rest /\
       tls_wire_in P (tls_ms_suite (tls_ev_msgs tr)) ss
         (tls_sh_prefix (tls_ev_msgs tr)) 0 ri R0 /\
       tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr)) ri /\
       tls_in_hs ri = APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) u /\
       tls_in_ccs_off 0 ri = tls_ev_ccs_off 0 tr /\
       tls_ro_ok part (tls_items T [] tr) ro /\
       tls_is_prefix S (tls_srv_wire P tr ss ro)`;;

(* A complete handshake message: the 4 bytes of its header (the type and the *)
(* 24-bit length of the body) and as many bytes of body as the header says.  *)

let tls_hs_complete = new_definition
 `tls_hs_complete (m:byte list) <=>
    4 <= LENGTH m /\ LENGTH m = 4 + tls_num [EL 1 m; EL 2 m; EL 3 m]`;;

(* EXIT. Either the next record to read starts with a byte that has the bit  *)
(* 7 set (class X0, tls_x0), or a ClientHello is followed in its record by   *)
(* the beginning of another message (X7, tls_x7), or a change_cipher_spec    *)
(* record follows an incomplete handshake message (X8, tls_x8), or a         *)
(* handshake record holds, after the messages of the trace, a complete       *)
(* message followed by at least one more byte (X9, tls_x9), or the first     *)
(* message of the handshake bytes that follow the messages of the trace has  *)
(* a complete header and is larger than the capacity of handshake.io (X10,   *)
(* tls_x10), or a record of the bytes read does not fit in buffer_in with    *)
(* its header (5 + its length field is above the size of buffer_in, a limit  *)
(* of the scope: X11, tls_x11), or the records accepted are followed by an   *)
(* alert record that is a close_notify (X13, tls_x13), or the records        *)
(* accepted include 2^64 protected ones or more (X14, tls_x14), or the bytes *)
(* read R contain a complete ClientHello in one of the classes X1 to X6, X12 *)
(* (tls_exit_ch) after a legal exchange that is MAXIMAL: the server owes     *)
(* nothing at that point (its state of A.2 is one in which it waits for the  *)
(* client, S_START or S_WAIT_FINISHED, tls_srv_waits: the driver reads only  *)
(* there) and the bytes sent up to then (S0) are all those of the trace (the *)
(* driver flushes before it reads), and the bytes sent S extend them.        *)
(* Nothing is said of what is sent after that message. (The first draft did  *)
(* not ask for the maximal exchange: a ClientHello followed by an exit-class *)
(* ClientHello in the stream excused any bytes sent: item 1.1 of the second  *)
(* review.)                                                                  *)

let tls_x0 = new_definition
 `tls_x0 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri ro rest st S0.
      tls_srv_view P cfg ss tr ri ro R rest S0 [] st F /\
      ~(rest = []) /\ 128 <= val (HD rest) /\ tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

let tls_x7 = new_definition
 `tls_x7 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri' d ro rest junk S0.
      tls_srv_view P cfg ss tr (APPEND ri' [TlsRec (word 22) d F]) ro R rest
                   S0 [] S_RECVD_CH F /\
      ~(junk = []) /\ tls_hs_incomplete junk /\ LENGTH junk < LENGTH d /\
      tls_in_hs (APPEND ri' [TlsRec (word 22) d F]) =
        APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) junk /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* X8: the view is that of the records before a change_cipher_spec record,   *)
(* in a state in which the server waits for the client (tls_srv_waits:       *)
(* before a ClientHello, after a HelloRetryRequest or before the client      *)
(* Finished), with an incomplete message among the handshake bytes of those  *)
(* records (they are not exactly the messages of the trace). What is left of *)
(* the bytes read after them (its rest) begins with the change_cipher_spec   *)
(* record (tls_ccs_rec), and anything may follow it: a plaintext record of   *)
(* any version whose single byte is ANY value, not only 1, or a protected    *)
(* one that opens, under the client's handshake traffic key and the sequence *)
(* number that follows the protected records of the view (tls_n_prot), to    *)
(* the inner type 20 and a fragment of one byte. The library accepts such a  *)
(* record after an incomplete handshake tail that begins with the byte 1:    *)
(* its handler for the record looks at that byte of handshake.io and at      *)
(* nothing else, not at the byte of the record or at its protection, and the *)
(* type of a message is checked only when its four header bytes are there.   *)
(* It drops the fragment, advances the message number and returns 0, so the  *)
(* memory is not that of the view. The class asks of the tail only that it   *)
(* is not empty, and also holds where the library then fails: nothing is     *)
(* claimed after an exit, so that costs nothing. The record is not an event  *)
(* of the trace, so it is not a place that the view allows (item 2.1 of the  *)
(* third review: the positions of the records read are tied to the events,   *)
(* tls_in_ccs_off). The first version of the class was for the second        *)
(* ClientHello after a HelloRetryRequest only (the state S_START and a       *)
(* HelloRetryRequest in the trace) and for a plaintext record with the byte  *)
(* 1.                                                                        *)

(* The number of protected records of a list: the sequence number of the     *)
(* next protected record (tls_wire_in numbers them from 0).                  *)

let tls_n_prot = define
 `tls_n_prot ([]:tls_rec list) = 0 /\
  tls_n_prot (CONS (TlsRec t d prot) rs) =
    (if prot then 1 else 0) + tls_n_prot rs`;;

(* The record of a change_cipher_spec that the library accepts after an      *)
(* incomplete handshake tail (class X8): a plaintext record of the type 20   *)
(* of any version with ONE byte u, of any value, or a protected record that  *)
(* opens to the inner type 20 and the fragment [u], under the client's       *)
(* handshake traffic key of the trace and the sequence number tls_n_prot ri  *)
(* that follows the protected records ri of the view. No condition on the    *)
(* ServerHello is asked: the protected form needs keys that exist only after *)
(* it, so the cases before it, which the class adds, cannot occur in a run   *)
(* of the image; a larger class only claims less after an exit.              *)

let tls_ccs_rec = new_definition
 `tls_ccs_rec P ss (tr:tls_ev list) (ri:tls_rec list) (r:byte list) <=>
    ?u. (?v. r = tls_record (word 20,v,[u])) \/
        tls_unprotect (tls_p_OPEN P)
          (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
          (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs tr)) ss
             (tls_sh_prefix (tls_ev_msgs tr)))
          (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs tr)) ss
             (tls_sh_prefix (tls_ev_msgs tr)))
          (tls_n_prot ri) r (word 20) [u]`;;

let tls_x8 = new_definition
 `tls_x8 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri' ro r rest st S0.
      tls_srv_view P cfg ss tr ri' ro R (APPEND r rest) S0 [] st F /\
      tls_ccs_rec P ss tr ri' r /\
      tls_srv_waits st /\
      ~(tls_in_hs ri' = ITLIST APPEND (tls_ev_recv_msgs tr) []) /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* X9: the last record read is a handshake record (plaintext or protected)   *)
(* whose fragment d ends a complete message m that follows the messages of   *)
(* the trace and is followed, in the same record, by at least one more byte  *)
(* (junk: ANY bytes, complete messages or not). The loop of                  *)
(* s2n_handshake_message_process takes the messages of a record one at a     *)
(* time and calls the handler of m as soon as m is complete, with the bytes  *)
(* of the record that follow it still unread: the contracts of the handlers  *)
(* need the record consumed, and nothing is said of the handlers on such a   *)
(* record. In the scope no conformant client sends one (its flight is a      *)
(* ClientHello alone, then its Finished alone: RFC 8446, 5.1 lets a sender   *)
(* put several messages in a record, but that needs client authentication or *)
(* post-handshake messages, which the scope excludes) and the image fails on *)
(* it (BAD_MESSAGE at the entry of the table that follows the first          *)
(* message; the echo of X7 for the beginning of a message after a            *)
(* ClientHello). The witness is the view BEFORE the messages of the          *)
(* record are processed (tls_view_mid: the unprocessed bytes are m and       *)
(* junk), after a maximal exchange: the server waits for the client and the  *)
(* bytes sent are those of the trace. Like X7 the class is a property of the *)
(* bytes read and sent and holds as soon as the record has been read, before *)
(* any message of it is processed. X7 stays a class of its own: its witness  *)
(* has the ClientHello in the trace (RECVD_CH), the view at the LATER states *)
(* of the same record (the loop of message_process after the handler of the  *)
(* ClientHello, the head of the next pass of the driver, the postcondition   *)
(* of message_process), where the trace before the message is not the ghost  *)
(* state's own.                                                              *)

let tls_x9 = new_definition
 `tls_x9 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri' d p ro rest st m junk S0.
      tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest
                   S0 (APPEND m junk) st F /\
      tls_hs_complete m /\ ~(junk = []) /\ LENGTH junk < LENGTH d /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* ------------------------------------------------------------------------- *)
(* X10: the capacity of handshake.io. The loop of                            *)
(* s2n_handshake_message_process copies the bytes of the message that it     *)
(* takes from the record (the stuffer in) into handshake.io, which           *)
(* s2n_stuffer_copy grows (a reallocation) when they do not fit; the         *)
(* statement of that function excludes the growth, and the invariant of the  *)
(* image (s2n_int_hio of toplevel_internal.ml) gives handshake.io the        *)
(* capacity tls_hio_cap = 17413 bytes (S2N_LARGE_RECORD_LENGTH, the size     *)
(* that s2n_connection_wipe gives it) and no more. A message whose size, 4 + *)
(* its declared length, is above it is out of scope (the item `messages      *)
(* below the size of the buffers' of the design): the class is that of the   *)
(* unprocessed handshake bytes u (the view BEFORE the messages of the last   *)
(* record are processed, as for X9) that begin with the complete header of a *)
(* message with such a declared length. The message need not be complete:    *)
(* the copy that does not fit may be that of a later record of the same      *)
(* message. Like X9 the class is a property of the bytes read and sent,      *)
(* decided on the bytes of the wire, and holds as soon as the record that    *)
(* completes the header has been read; the proofs of the drivers show the    *)
(* escape right after the read, and with ~tls_srv_exit the first message     *)
(* fits in handshake.io (TLS_HS_FITS_OF_MID), which is the room for the      *)
(* copies. tls_hio_cap is tied to the invariant of the image by              *)
(* S2N_INT_HIO_CAP (toplevel_drivers.ml), proved from the definition of      *)
(* s2n_int_hio: the two numerals cannot diverge.                             *)
(* ------------------------------------------------------------------------- *)

let tls_hio_cap = new_definition `tls_hio_cap = 17413`;;

let tls_x10 = new_definition
 `tls_x10 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri' d p ro rest st u S0.
      tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest
                   S0 u st F /\
      4 <= LENGTH u /\
      tls_hio_cap < 4 + tls_num [EL 1 u; EL 2 u; EL 3 u] /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* ------------------------------------------------------------------------- *)
(* X11: the size of buffer_in. The receive path of the image                 *)
(* (s2n_recv_buffer_in, s2n_read_full_record) gives buffer_in the size       *)
(* tls_rec_cap = 16384 bytes (s2n_stuffer_resize_if_empty at the first       *)
(* receive) and reads a record, its five-byte header and its fragment, in    *)
(* place in it: the data of the stuffer in of the connection, which holds    *)
(* the fragment, is at the offset 5 of the data of buffer_in (the parts      *)
(* s2n_int_bufs and s2n_srv_in_rel of the invariant of the read driver).     *)
(* When the header and the fragment together, 5 + the length field, do not   *)
(* fit in tls_rec_cap bytes, the image compacts buffer_in                    *)
(* (s2n_stuffer_shift: the data of the record is then at the offset 0) and   *)
(* that layout no longer holds. So a record of the bytes read whose header   *)
(* (the first five bytes of what is left of the bytes read after the records *)
(* accepted, as for X0) has tls_rec_cap < 5 + its length field is out of     *)
(* scope. THIS IS A LIMIT OF THE SCOPE OF THE VERIFICATION, NOT A RULE OF    *)
(* THE PROTOCOL: RFC 8446, 5.1 allows a plaintext fragment of up to 2^14 =   *)
(* 16384 bytes and 5.2 an encrypted record of up to 2^14 + 256 = 16640 bytes *)
(* (tls_plaintext_wf, tls_ciphertext_wf), so the records with a length field *)
(* from 16380 up to 16384 (plaintext) or 16640 (encrypted) are legal, and    *)
(* the class claims nothing after them (the handshake messages of a client   *)
(* are far below). The class is decided on the bytes read as soon as the     *)
(* header has been read, before the fragment, like X0, and is monotone in    *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let tls_rec_cap = new_definition `tls_rec_cap = 16384`;;

let tls_x11 = new_definition
 `tls_x11 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri ro rest st S0.
      tls_srv_view P cfg ss tr ri ro R rest S0 [] st F /\
      5 <= LENGTH rest /\ tls_rec_cap < 5 + tls_num [EL 3 rest; EL 4 rest] /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* ------------------------------------------------------------------------- *)
(* X13: a close_notify. What follows the records of the view begins with an  *)
(* alert record of two bytes whose description is 0 (close_notify) at any    *)
(* level (tls_close_notify_rec): a plaintext record of any version, or a     *)
(* protected one (it opens, under the client's handshake traffic key and the *)
(* sequence number that follows the protected records of the view, to the    *)
(* content [level; 0] of type 21). No condition on the ServerHello is asked: *)
(* the protected form needs keys that exist only after it, so the cases      *)
(* before it, which the class adds, cannot occur in a run of the image; a    *)
(* larger class only claims less after an exit. The library handles such a   *)
(* fragment before any test of the protocol version or of the level of the   *)
(* alert: it marks the connection as closed for reading, wipes the record    *)
(* and returns 0, whereas the wire of the model has only the alerts with the *)
(* description 90 (user_canceled: tls_wire_in), so that no state of the      *)
(* invariant has the record. RFC 8446, 6.1 lets a client close its side      *)
(* during the handshake, so the class is a scope limit, not a failure. As X0 *)
(* it is decided on the bytes read as soon as the record has been read, in a *)
(* state in which the server waits for the client, and is monotone in them.  *)
(* ------------------------------------------------------------------------- *)

let tls_close_notify_rec = new_definition
 `tls_close_notify_rec P ss (tr:tls_ev list) (ri:tls_rec list)
                       (r:byte list) <=>
    ?lv. (?v. r = tls_record (word 21,v,[lv; word 0])) \/
         tls_unprotect (tls_p_OPEN P)
           (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
           (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs tr)) ss
              (tls_sh_prefix (tls_ev_msgs tr)))
           (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs tr)) ss
              (tls_sh_prefix (tls_ev_msgs tr)))
           (tls_n_prot ri) r (word 21) [lv; word 0]`;;

let tls_x13 = new_definition
 `tls_x13 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri ro r rest st S0.
      tls_srv_view P cfg ss tr ri ro R (APPEND r rest) S0 [] st F /\
      tls_close_notify_rec P ss tr ri r /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* ------------------------------------------------------------------------- *)
(* X14: the sequence number of the record layer. The model numbers the       *)
(* protected records that the server reads from 0 with a number              *)
(* (tls_wire_in; tls_n_prot ri is the number of the next one), the library   *)
(* with a 64-bit counter: they agree below 2^64 records. The image counts    *)
(* the bytes read modulo 2^64 as well (wire_bytes_in is LENGTH R MOD 2^64),  *)
(* so no invariant bounds the number of records that were read. A view that  *)
(* has 2^64 protected records or more is out of scope: a scope limit that    *)
(* costs nothing, since no run of the image reads that many records (they    *)
(* are at least 2^64 times 22 bytes). As X9 to X13 the class is decided on   *)
(* the bytes read as soon as the last of the records has been read, in a     *)
(* state in which the server waits for the client, and is monotone in them.  *)
(* ------------------------------------------------------------------------- *)

let tls_x14 = new_definition
 `tls_x14 P cfg (R:byte list) (S:byte list) <=>
    ?ss tr ri ro rest st S0.
      tls_srv_view P cfg ss tr ri ro R rest S0 [] st F /\
      2 EXP 64 <= tls_n_prot ri /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

let tls_srv_exit = new_definition
 `tls_srv_exit P cfg (R:byte list) (S:byte list) <=>
    tls_x0 P cfg R S \/ tls_x7 P cfg R S \/ tls_x8 P cfg R S \/
    tls_x9 P cfg R S \/ tls_x10 P cfg R S \/ tls_x11 P cfg R S \/
    tls_x13 P cfg R S \/ tls_x14 P cfg R S \/
    ?ss tr ri ro rest pend st S0.
      tls_srv_view P cfg ss tr ri ro R rest S0 pend st F /\
      ~(pend = []) /\ tls_exit_msg P cfg (tls_ev_msgs tr) pend /\
      tls_srv_waits st /\
      S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S`;;

(* ------------------------------------------------------------------------- *)
(* The exit predicate is monotone in the bytes read and the bytes sent: more *)
(* bytes after the ones of a class are in the class (the witnesses are those *)
(* of the shorter bytes, the longer R only lengthens their rest). Nothing is *)
(* claimed after an exit, and the exit does not go away.                     *)
(* ------------------------------------------------------------------------- *)

let TLS_VIEW_MID_MORE = prove
 (`!P cfg ss tr ri ro R rest S u st part (more:byte list).
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_view_mid P cfg ss tr ri ro (APPEND R more) (APPEND rest more)
           S u st part`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `R0:byte list` THEN ASM_REWRITE_TAC[APPEND_ASSOC]);;

let TLS_VIEW_MORE = prove
 (`!P cfg ss tr ri ro R rest S pend st part (more:byte list).
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
     ==> tls_srv_view P cfg ss tr ri ro (APPEND R more) (APPEND rest more)
           S pend st part`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  ASM_REWRITE_TAC[APPEND_ASSOC]);;

let TLS_IS_PREFIX_APPEND_R = prove
 (`!(a:A list) b c. tls_is_prefix a b ==> tls_is_prefix a (APPEND b c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A list` (SUBST1_TAC o SYM)) THEN
  EXISTS_TAC `APPEND d (c:A list)` THEN REWRITE_TAC[APPEND_ASSOC]);;

let TLS_X0_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x0 P cfg R S
     ==> tls_x0 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x0] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `APPEND (rest:byte list) more`; `st:tls_server_state`;
    `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[APPEND_EQ_NIL];
    ASM_REWRITE_TAC[HD_APPEND];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X7_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x7 P cfg R S
     ==> tls_x7 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x7] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `ro:tls_rec list` (X_CHOOSE_THEN `rest:byte list`
    (X_CHOOSE_THEN `junk:byte list` (X_CHOOSE_THEN `S0:byte list`
    STRIP_ASSUME_TAC)))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `ro:tls_rec list`;
    `APPEND (rest:byte list) more`; `junk:byte list`; `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X8_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x8 P cfg R S
     ==> tls_x8 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x8] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `rest:byte list`
    (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `S0:byte list`
    STRIP_ASSUME_TAC)))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `ro:tls_rec list`; `r:byte list`;
    `APPEND (rest:byte list) more`; `st:tls_server_state`;
    `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `more:byte list` o MATCH_MP TLS_VIEW_MORE) THEN
    REWRITE_TAC[APPEND_ASSOC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X9_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x9 P cfg R S
     ==> tls_x9 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x9] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `m:byte list` (X_CHOOSE_THEN `junk:byte list`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC)))))))))))  THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `p:bool`; `ro:tls_rec list`;
    `APPEND (rest:byte list) more`; `st:tls_server_state`; `m:byte list`;
    `junk:byte list`; `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MID_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X10_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x10 P cfg R S
     ==> tls_x10 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x10] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `u:byte list` (X_CHOOSE_THEN `S0:byte list`
    STRIP_ASSUME_TAC)))))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `p:bool`; `ro:tls_rec list`;
    `APPEND (rest:byte list) more`; `st:tls_server_state`; `u:byte list`;
    `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MID_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_EL_APPEND_LT = prove
 (`!(l:A list) m i. i < LENGTH l ==> EL i (APPEND l m) = EL i l`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EL_APPEND]);;

let TLS_X11_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x11 P cfg R S
     ==> tls_x11 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x11] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `APPEND (rest:byte list) more`; `st:tls_server_state`;
    `S0:byte list`] THEN
  SUBGOAL_THEN `EL 3 (APPEND (rest:byte list) more) = EL 3 rest /\
                EL 4 (APPEND rest more) = EL 4 rest` ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TLS_EL_APPEND_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X13_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x13 P cfg R S
     ==> tls_x13 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x13] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `rest:byte list`
    (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `S0:byte list`
    STRIP_ASSUME_TAC)))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri:tls_rec list`; `ro:tls_rec list`; `r:byte list`;
    `APPEND (rest:byte list) more`; `st:tls_server_state`;
    `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `more:byte list` o MATCH_MP TLS_VIEW_MORE) THEN
    REWRITE_TAC[APPEND_ASSOC];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_X14_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_x14 P cfg R S
     ==> tls_x14 P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_x14] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `APPEND (rest:byte list) more`; `st:tls_server_state`;
    `S0:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]);;

let TLS_SRV_EXIT_MONO = prove
 (`!P cfg R S (more:byte list) (more':byte list).
     tls_srv_exit P cfg R S
     ==> tls_srv_exit P cfg (APPEND R more) (APPEND S more')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_exit] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_MESON_TAC[TLS_X0_MONO];
    ASM_MESON_TAC[TLS_X7_MONO];
    ASM_MESON_TAC[TLS_X8_MONO];
    ASM_MESON_TAC[TLS_X9_MONO];
    ASM_MESON_TAC[TLS_X10_MONO];
    ASM_MESON_TAC[TLS_X11_MONO];
    ASM_MESON_TAC[TLS_X13_MONO];
    ASM_MESON_TAC[TLS_X14_MONO];
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
      (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `pend:byte list`
      (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `S0:byte list`
      STRIP_ASSUME_TAC)))))))) THEN
    MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
      `ri:tls_rec list`; `ro:tls_rec list`; `APPEND (rest:byte list) more`;
      `pend:byte list`; `st:tls_server_state`; `S0:byte list`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN ASM_REWRITE_TAC[]]]);;

let TLS_SRV_EXIT_MONO_PREFIX = prove
 (`!P cfg R S R2 S2.
     tls_srv_exit P cfg R S /\ tls_is_prefix R R2 /\ tls_is_prefix S S2
     ==> tls_srv_exit P cfg R2 S2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `more:byte list` (SUBST_ALL_TAC o SYM))
    (X_CHOOSE_THEN `more':byte list` (SUBST_ALL_TAC o SYM)))) THEN
  MATCH_MP_TAC TLS_SRV_EXIT_MONO THEN ASM_REWRITE_TAC[]);;

(* The class X13 from a view of the records before the record of the         *)
(* close_notify (the record and what follows it are the rest of the view),   *)
(* and the two forms of that record: a plaintext alert [level; 0], or an     *)
(* alert that the client's handshake traffic key opens to [level; 0] after   *)
(* the ServerHello, at the sequence number that follows the protected        *)
(* records of the view.                                                      *)

let TLS_X13_OF_VIEW = prove
 (`!P cfg ss tr ri ro R r rest S0 S st.
     tls_srv_view P cfg ss tr ri ro R (APPEND r rest) S0 [] st F /\
     tls_close_notify_rec P ss tr ri r /\ tls_srv_waits st /\
     S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[tls_x13] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `r:byte list`; `rest:byte list`;
    `st:tls_server_state`; `S0:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let TLS_CLOSE_NOTIFY_PLAIN = prove
 (`!P ss tr ri (v:int16) (lv:byte).
     tls_close_notify_rec P ss tr ri (tls_record (word 21,v,[lv; word 0]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_close_notify_rec] THEN
  EXISTS_TAC `lv:byte` THEN DISJ1_TAC THEN EXISTS_TAC `v:int16` THEN
  REFL_TAC);;

let TLS_CLOSE_NOTIFY_PROT = prove
 (`!P ss tr ri r (lv:byte).
     tls_unprotect (tls_p_OPEN P)
       (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
       (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs tr)) ss
          (tls_sh_prefix (tls_ev_msgs tr)))
       (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs tr)) ss
          (tls_sh_prefix (tls_ev_msgs tr)))
       (tls_n_prot ri) r (word 21) [lv; word 0]
     ==> tls_close_notify_rec P ss tr ri r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_close_notify_rec] THEN
  EXISTS_TAC `lv:byte` THEN DISJ2_TAC THEN ASM_REWRITE_TAC[]);;

(* The class X8 from a view of the records before the change_cipher_spec     *)
(* record r (and what follows it), and the two forms of that record: a       *)
(* plaintext record with any byte u, or a protected record that opens to     *)
(* the inner type 20 and the fragment [u].                                   *)

let TLS_X8_OF_VIEW = prove
 (`!P cfg ss tr ri' ro R r rest S0 S st.
     tls_srv_view P cfg ss tr ri' ro R (APPEND r rest) S0 [] st F /\
     tls_ccs_rec P ss tr ri' r /\ tls_srv_waits st /\
     ~(tls_in_hs ri' = ITLIST APPEND (tls_ev_recv_msgs tr) []) /\
     S0 = tls_srv_wire P tr ss ro /\ tls_is_prefix S0 S
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[tls_x8] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `ro:tls_rec list`; `r:byte list`; `rest:byte list`;
    `st:tls_server_state`; `S0:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let TLS_CCS_REC_PLAIN = prove
 (`!P ss tr ri (v:int16) (u:byte).
     tls_ccs_rec P ss tr ri (tls_record (word 20,v,[u]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ccs_rec] THEN
  EXISTS_TAC `u:byte` THEN DISJ1_TAC THEN EXISTS_TAC `v:int16` THEN
  REFL_TAC);;

let TLS_CCS_REC_PROT = prove
 (`!P ss tr ri r (u:byte).
     tls_unprotect (tls_p_OPEN P)
       (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
       (tls_c_hs_key P (tls_ms_suite (tls_ev_msgs tr)) ss
          (tls_sh_prefix (tls_ev_msgs tr)))
       (tls_c_hs_iv P (tls_ms_suite (tls_ev_msgs tr)) ss
          (tls_sh_prefix (tls_ev_msgs tr)))
       (tls_n_prot ri) r (word 20) [u]
     ==> tls_ccs_rec P ss tr ri r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_ccs_rec] THEN
  EXISTS_TAC `u:byte` THEN DISJ2_TAC THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The class X9 from the view before the messages of a record: the           *)
(* unprocessed handshake bytes u = hb ++ d (hb: the incomplete tail that the *)
(* earlier records left, d: the fragment of the last record, a handshake     *)
(* record) are either an incomplete message, or exactly one complete message *)
(* (and then the view has it as the pending message, nothing after it), or   *)
(* the bytes are in the class X9: the first complete message is followed by  *)
(* more bytes, all in the fragment d (hb is incomplete, so that the message  *)
(* ends in d). The server is supposed to wait (the A.2 state) with the bytes *)
(* sent those of the trace, as at the head of a read iteration.              *)
(*                                                                           *)
(* Where the hypotheses of TLS_X9_OF_PEND and TLS_X9_OF_MID come from, for   *)
(* the proof of s2n_handshake_read_io, which applies them after              *)
(* s2n_handshake_message_process returns: tls_srv_waits st and S =           *)
(* tls_srv_wire (the server waits and everything is sent) are NOT in the     *)
(* statement of message_process: rio supplies them from its own precondition *)
(* (tls_in_wait, tls_g_S g = tls_g_wire P g) and the position of the loop;   *)
(* the view tls_view_mid of the unprocessed bytes hb ++ d, with hb           *)
(* incomplete, is in s2n_drv_inv_mid at the entry of message_process (d is   *)
(* the fragment in the stuffer in, hb the incomplete tail in handshake.io);  *)
(* ~tls_srv_exit is the case in which the escape was not taken.              *)
(* ------------------------------------------------------------------------- *)

let TLS_HS_SPLIT = prove
 (`!u:byte list.
     ~tls_hs_incomplete u
     ==> ?m junk. u = APPEND m junk /\ tls_hs_complete m`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_incomplete; tls_hs_complete] THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN STRIP_TAC THEN
  EXISTS_TAC `SUB_LIST(0,4 + tls_num [EL 1 u; EL 2 u; EL 3 u]) u
              :byte list` THEN
  EXISTS_TAC `SUB_LIST(4 + tls_num [EL 1 u; EL 2 u; EL 3 u],
                       LENGTH u - (4 + tls_num [EL 1 u; EL 2 u; EL 3 u])) u
              :byte list` THEN
  ABBREV_TAC `k = 4 + tls_num [EL 1 (u:byte list); EL 2 u; EL 3 u]` THEN
  SUBGOAL_THEN `u:byte list =
    APPEND (SUB_LIST(0,k) u)
           (SUB_LIST(k,LENGTH u - k) u)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:byte list`; `k:num`; `LENGTH(u:byte list) - k`; `0`]
                  SUB_LIST_SPLIT) THEN
    SUBGOAL_THEN `k + LENGTH(u:byte list) - k = LENGTH u` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,k) (u:byte list)) = k` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < k ==> EL i (SUB_LIST(0,k) (u:byte list)) = EL i u`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `u:byte list` then
        GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EL 1 (SUB_LIST(0,k) (u:byte list)) = EL 1 u /\
                EL 2 (SUB_LIST(0,k) u) = EL 2 u /\
                EL 3 (SUB_LIST(0,k) u) = EL 3 u`
    (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `LENGTH(SUB_LIST(0,k) (u:byte list)) = k`
    then REWRITE_TAC[th] else NO_TAC) THEN
  ASM_ARITH_TAC);;

let TLS_HS_INCOMPLETE_SHORTER = prove
 (`!hb d m junk:byte list.
     tls_hs_incomplete hb /\ tls_hs_complete m /\
     APPEND hb d = APPEND m junk
     ==> LENGTH hb < LENGTH m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_hs_incomplete; tls_hs_complete] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `LENGTH(hb:byte list) < LENGTH(m:byte list)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i < 4 ==> EL i (hb:byte list) = EL i m` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < LENGTH(hb:byte list) /\ i < LENGTH(m:byte list)`
      ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `EL i (APPEND hb (d:byte list)) =
                  EL i (APPEND m (junk:byte list))` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[EL_APPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `EL 1 (hb:byte list) = EL 1 m /\ EL 2 hb = EL 2 m /\
                EL 3 hb = EL 3 m` MP_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_ARITH_TAC);;

let TLS_VIEW_OF_MID_ANY = prove
 (`!P cfg ss tr ri ro R rest S u st part.
     tls_view_mid P cfg ss tr ri ro R rest S u st part
     ==> tls_srv_view P cfg ss tr ri ro R rest S u st part`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid; tls_srv_view] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`R0:byte list`; `[]:byte list`] THEN
  ASM_REWRITE_TAC[APPEND_NIL; tls_hs_incomplete; LENGTH; ARITH]);;

let TLS_X9_OF_MID = prove
 (`!P cfg ss tr ri' d p ro R rest S hb st m junk.
     tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest S
       (APPEND hb d) st F /\
     tls_hs_incomplete hb /\ tls_srv_waits st /\
     S = tls_srv_wire P tr ss ro /\
     APPEND hb d = APPEND m junk /\ tls_hs_complete m /\ ~(junk = [])
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x9] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `p:bool`; `ro:tls_rec list`;
    `rest:byte list`; `st:tls_server_state`; `m:byte list`;
    `junk:byte list`; `S:byte list`] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) < LENGTH(m:byte list)` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_HS_INCOMPLETE_SHORTER THEN
    MAP_EVERY EXISTS_TAC [`d:byte list`; `junk:byte list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(junk:byte list) < LENGTH(d:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `APPEND hb d = APPEND m (junk:byte list)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN UNDISCH_TAC `LENGTH(hb:byte list) <
      LENGTH(m:byte list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_view_mid P cfg ss tr
      (APPEND ri' [TlsRec (word 22) d p]) ro R rest S (APPEND m junk) st F`
    ASSUME_TAC THENL
   [UNDISCH_TAC `tls_view_mid P cfg ss tr
      (APPEND ri' [TlsRec (word 22) d p]) ro R rest S (APPEND hb d) st F` THEN
    FIRST_ASSUM(fun th ->
      if concl th = `APPEND hb d = APPEND m (junk:byte list)`
      then REWRITE_TAC[th] else NO_TAC);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
         REWRITE_TAC[APPEND_NIL]]);;

let TLS_X9_OF_PEND = prove
 (`!P cfg ss tr ri' d p ro R rest S hb st.
     tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest S
       (APPEND hb d) st F /\
     tls_hs_incomplete hb /\ tls_srv_waits st /\
     S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S
     ==> tls_hs_incomplete (APPEND hb d) \/
         tls_hs_complete (APPEND hb d) /\
         tls_srv_view P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R
           rest S (APPEND hb d) st F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `tls_hs_incomplete (APPEND hb d:byte list)` THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(SPEC `APPEND hb d:byte list` TLS_HS_SPLIT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list`
    (X_CHOOSE_THEN `junk:byte list` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `junk:byte list = []` THENL
   [SUBGOAL_THEN `APPEND hb d:byte list = m` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = `junk:byte list = []` then SUBST_ALL_TAC th
        else NO_TAC) THEN
      UNDISCH_TAC `APPEND hb d = APPEND m ([]:byte list)` THEN
      REWRITE_TAC[APPEND_NIL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if concl th = `APPEND hb d:byte list = m`
                              then REWRITE_TAC[th] else NO_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC TLS_VIEW_OF_MID_ANY THEN FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `ri':tls_rec list`; `d:byte list`;
                  `p:bool`; `ro:tls_rec list`; `R:byte list`;
                  `rest:byte list`; `S:byte list`; `hb:byte list`;
                  `st:tls_server_state`; `m:byte list`; `junk:byte list`]
                 TLS_X9_OF_MID) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The class X10 from the view before the messages of a record: the          *)
(* unprocessed handshake bytes u = hb ++ d (hb: the incomplete tail that the *)
(* earlier records left, d: the fragment of the last record, a handshake     *)
(* record) whose header is complete and declares a message larger than       *)
(* handshake.io are in the class (TLS_X10_OF_MID), so that without it        *)
(* (~tls_srv_exit, the case of the proof of s2n_handshake_message_process in *)
(* which the escape was not taken) the first message, complete or not, fits  *)
(* in the capacity of handshake.io (TLS_HS_FITS_OF_MID): the bytes already   *)
(* in handshake.io (hb) and the bytes that the copies take from d (at most   *)
(* the rest of that message) are at most 4 + the declared length <=          *)
(* tls_hio_cap <= the size of the stuffer (S2N_INT_HIO_CAP of                *)
(* toplevel_drivers.ml). The hypotheses come from the invariant and the      *)
(* precondition as for TLS_X9_OF_MID. The class X11 is decided on the view   *)
(* of the bytes before the record: TLS_X11_OF_VIEW is the exit when what is  *)
(* left of the bytes read (rest) begins with a header whose length field     *)
(* makes 5 + it above tls_rec_cap, and TLS_REC_FITS_OF_VIEW the case in      *)
(* which the escape was not taken (the header and the fragment fit).         *)
(* ------------------------------------------------------------------------- *)

let TLS_X10_OF_MID = prove
 (`!P cfg ss tr ri' d p ro R rest S hb st.
     tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest S
       (APPEND hb d) st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     4 <= LENGTH (APPEND hb d) /\
     tls_hio_cap < 4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                                EL 3 (APPEND hb d)]
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x10] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri':tls_rec list`; `d:byte list`; `p:bool`; `ro:tls_rec list`;
    `rest:byte list`; `st:tls_server_state`; `APPEND (hb:byte list) d`;
    `S:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[APPEND_NIL]]);;

let TLS_HS_FITS_OF_MID = prove
 (`!P cfg ss tr ri' d p ro R rest S hb st.
     tls_view_mid P cfg ss tr (APPEND ri' [TlsRec (word 22) d p]) ro R rest S
       (APPEND hb d) st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S /\ 4 <= LENGTH (APPEND hb d)
     ==> 4 + tls_num [EL 1 (APPEND hb d); EL 2 (APPEND hb d);
                      EL 3 (APPEND hb d)] <= tls_hio_cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri':tls_rec list`; `d:byte list`;
                `p:bool`; `ro:tls_rec list`; `R:byte list`;
                `rest:byte list`; `S:byte list`; `hb:byte list`;
                `st:tls_server_state`] TLS_X10_OF_MID) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let TLS_X11_OF_VIEW = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     5 <= LENGTH rest /\ tls_rec_cap < 5 + tls_num [EL 3 rest; EL 4 rest]
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ1_TAC THEN REWRITE_TAC[tls_x11] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `rest:byte list`; `st:tls_server_state`;
    `S:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[APPEND_NIL]]);;

let TLS_REC_FITS_OF_VIEW = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S /\ 5 <= LENGTH rest
     ==> 5 + tls_num [EL 3 rest; EL 4 rest] <= tls_rec_cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`] TLS_X11_OF_VIEW) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* The class X14 from a view: the exit when the records read include 2^64    *)
(* protected ones or more (the sequence number of the next one is not the    *)
(* counter of the library), and the case in which the escape was not taken:  *)
(* the protected records of the view number less than 2^64.                  *)

let TLS_X14_OF_VIEW = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     2 EXP 64 <= tls_n_prot ri
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[tls_x14] THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
    `ro:tls_rec list`; `rest:byte list`; `st:tls_server_state`;
    `S:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[APPEND_NIL]]);;

let TLS_N_PROT_FITS_OF_VIEW = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S
     ==> tls_n_prot ri < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`] TLS_X14_OF_VIEW) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class pend from the view of the unprocessed bytes: if the unprocessed *)
(* bytes u of tls_view_mid (the message that a handler is about to receive,  *)
(* nothing after it) are an exit message after the messages of the trace,    *)
(* with the server waiting and everything sent, the bytes read and sent are  *)
(* in tls_srv_exit (TLS_EXIT_MSG_OF_MID); so a driver that has taken the     *)
(* escape when tls_srv_exit holds of the bytes read and sent (R and S of the *)
(* ghost state at the read of the record) knows that the message of its      *)
(* handler is not an exit message (TLS_NO_EXIT_MSG_OF_MID). Where the        *)
(* hypotheses come from, for the proof of s2n_handshake_message_process:     *)
(* tls_view_mid with u = hb ++ d is in s2n_drv_inv_mid at its entry; ~(u =   *)
(* []) because the message is complete (tls_hs_complete: at least 4 bytes)   *)
(* and u is the message of the handler (tls_handshake (mt,body) of its       *)
(* contract; TLS_X9_OF_PEND: one complete message and nothing after it, or   *)
(* the escape); tls_srv_waits st and S = tls_srv_wire come from the          *)
(* precondition of s2n_handshake_read_io, as for TLS_X9_OF_PEND;             *)
(* ~tls_srv_exit is the case of the proof in which the escape was not taken. *)
(* ------------------------------------------------------------------------- *)

let TLS_EXIT_MSG_OF_MID = prove
 (`!P cfg ss tr ri ro R rest S u st.
     tls_view_mid P cfg ss tr ri ro R rest S u st F /\
     ~(u = []) /\ tls_srv_waits st /\
     S = tls_srv_wire P tr ss ro /\
     tls_exit_msg P cfg (tls_ev_msgs tr) u
     ==> tls_srv_exit P cfg R S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`;
    `ri:tls_rec list`; `ro:tls_rec list`; `rest:byte list`; `u:byte list`;
    `st:tls_server_state`; `S:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_OF_MID_ANY THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[APPEND_NIL]]);;

let TLS_NO_EXIT_MSG_OF_MID = prove
 (`!P cfg ss tr ri ro R rest S u st.
     tls_view_mid P cfg ss tr ri ro R rest S u st F /\
     ~(u = []) /\ tls_srv_waits st /\
     S = tls_srv_wire P tr ss ro /\
     ~tls_srv_exit P cfg R S
     ==> ~tls_exit_msg P cfg (tls_ev_msgs tr) u`,
  MESON_TAC[TLS_EXIT_MSG_OF_MID]);;

(* The outcomes of a call: done (the handshake is complete and everything    *)
(* is sent), blocked on read (the callback has nothing more: the server      *)
(* waits for the client and everything is sent), blocked on write (the send  *)
(* callback did not take everything: only in an environment that is not      *)
(* fair_w, where the send callback may fail with EAGAIN), failed (any other  *)
(* error: the messages accepted are a legal exchange and what has been sent  *)
(* conforms to it; the bytes read after them are the rejected message and    *)
(* whatever followed it in its record (pend, any bytes) and at most one more *)
(* record (rest): the outcome has no cause, C2), exit (R starts with an      *)
(* SSL 2.0 format byte, or contains a ClientHello of a named class after a   *)
(* maximal exchange). The two fair variants (item 2.2 of the third review:   *)
(* the first four revisions had one flag for both, which no real socket can  *)
(* meet): fair_r, a receive callback that delivers something when it has     *)
(* input (the call is blocked on read only if it has none: a non-blocking    *)
(* socket is fair on this side), and fair_w, a send callback that never      *)
(* fails with EAGAIN (so that the call is never blocked on write: only a     *)
(* blocking socket is fair on this side). Without fair_r the null server     *)
(* that reads nothing and reports "blocked" satisfies the step (theorem      *)
(* NULL_STEP_UNFAIR_R of tests137.ml); without fair_w a call may stall on    *)
(* write (EX_STEP1_BW_UNFAIR).                                               *)

let tls_oc_INDUCT,tls_oc_RECURSION = define_type
 "tls_oc = OcDone | OcBlockedRead | OcBlockedWrite | OcFailed | OcExit";;

let tls_oc_post = define
 `(tls_oc_post P cfg (fair_r:bool) (fair_w:bool) OcDone (g:tls_ghost) <=>
     tls_g_fl g = [] /\ tls_inv_st P cfg g S_CONNECTED /\
     tls_g_S g = tls_g_wire P g) /\
  (tls_oc_post P cfg fair_r fair_w OcBlockedRead g <=>
     tls_g_fl g = [] /\ (?st. tls_inv_st P cfg g st /\ tls_srv_waits st) /\
     tls_g_S g = tls_g_wire P g /\ (fair_r ==> tls_g_inp g = [])) /\
  (tls_oc_post P cfg fair_r fair_w OcBlockedWrite g <=>
     ~fair_w /\ tls_inv_abs P cfg g /\ ~(tls_g_S g = tls_g_wire P g)) /\
  (tls_oc_post P cfg fair_r fair_w OcFailed g <=>
     ?pend st. tls_srv_view P cfg (tls_g_ss g)
            (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ri g) (tls_g_ro g)
            (tls_g_R g) (tls_g_rest g) (tls_g_S g) pend st
            (~(tls_g_fl g = [])) /\
         tls_rec_atmost_one (tls_g_rest g)) /\
  (tls_oc_post P cfg fair_r fair_w OcExit g <=>
     tls_srv_exit P cfg (tls_g_R g) (tls_g_S g))`;;

(* ONE CALL: the bytes read are a prefix of what the callback has to deliver *)
(* (what it delivered is gone from it), the trace, the records and the bytes *)
(* sent only grow, the shared secret is that of the ServerHello once it is   *)
(* sent (one secret explains the whole run), and the outcome holds.          *)

let tls_step = new_definition
 `tls_step P cfg fair_r fair_w (g:tls_ghost) (g':tls_ghost) (oc:tls_oc) <=>
    (?k. k <= LENGTH (tls_g_inp g) /\
         tls_g_R g' = APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
         tls_g_inp g' = SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)) /\
    tls_is_prefix (APPEND (tls_g_tr g) (tls_g_fl g))
                  (APPEND (tls_g_tr g') (tls_g_fl g')) /\
    tls_is_prefix (tls_g_ri g) (tls_g_ri g') /\
    tls_is_prefix (tls_g_ro g) (tls_g_ro g') /\
    tls_is_prefix (tls_g_S g) (tls_g_S g') /\
    (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
     ==> tls_g_ss g' = tls_g_ss g) /\
    tls_oc_post P cfg fair_r fair_w oc g'`;;

(* What the peer does between two calls: it delivers more bytes to the       *)
(* receive callback (and reads what has been sent, which changes nothing of  *)
(* the state of the connection or of the ghost state).                       *)

let tls_world = new_definition
 `tls_world (g:tls_ghost) (g':tls_ghost) <=>
    ?more. g' = TlsGhost (tls_g_ss g) (tls_g_tr g) (tls_g_fl g) (tls_g_ri g)
                         (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
                         (APPEND (tls_g_inp g) more)`;;

(* RUNS (the run lemma, abstract part): the ghost states at the boundaries   *)
(* of the calls of s2n_negotiate on a fresh connection, with the peer's      *)
(* steps in between. A call that ends blocked continues the run; one that    *)
(* ends done, failed or in an exit class ends it (done: the handshake is     *)
(* over; failed: the run ends, a later call is outside the theorem (H-APP:   *)
(* the connection is NOT always closed after a failure, finding 57: with a   *)
(* client Finished and surplus bytes in its record the handshake is complete *)
(* and the next call returns 0; the post-state of a failure says nothing of  *)
(* it); exit: no claim). The fresh connection has read and sent nothing.     *)

let tls_runs_RULES,tls_runs_INDUCT,tls_runs_CASES = new_inductive_definition
 `(!P cfg fair_r fair_w ss inp.
     tls_runs P cfg fair_r fair_w (TlsGhost ss [] [] [] [] [] [] [] inp)) /\
  (!P cfg fair_r fair_w g g'.
     tls_runs P cfg fair_r fair_w g /\ tls_world g g' ==> tls_runs P cfg fair_r
       fair_w g') /\
  (!P cfg fair_r fair_w g g' oc.
     tls_runs P cfg fair_r fair_w g /\ tls_step P cfg fair_r fair_w g g' oc /\
     (oc = OcBlockedRead \/ oc = OcBlockedWrite)
     ==> tls_runs P cfg fair_r fair_w g') /\
  (!P cfg fair_r fair_w g g'.
     tls_runs P cfg fair_r fair_w g /\ tls_step P cfg fair_r fair_w g g' OcDone
     ==> tls_runs P cfg fair_r fair_w g')`;;

(* ------------------------------------------------------------------------- *)
(* The empty exchange is legal (the fresh connection), and the run lemma:    *)
(* at every boundary of a call of a run the invariant holds, so that the     *)
(* bytes conform.                                                            *)
(* ------------------------------------------------------------------------- *)

let TLS_INV_ABS_INIT = prove
 (`!P cfg ss inp. tls_inv_abs P cfg (TlsGhost ss [] [] [] [] [] [] [] inp)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  EXISTS_TAC `S_START` THEN
  REWRITE_TAC[tls_srv_view] THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[tls_rec_incomplete; LENGTH; ARITH]] THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:byte list`] THEN
  REWRITE_TAC[tls_hs_incomplete; tls_wire_in; tls_wire_out; tls_in_hs;
              tls_in_ccs_off; tls_ev_recv_msgs; tls_ev_ccs_off;
              tls_items; tls_flush; tls_ro_ok; tls_ri_epochs; tls_ev_msgs;
              tls_is_prefix; tls_srv_wire; APPEND; ITLIST; MAP; FILTER;
              LENGTH; ALL; ARITH; EXISTS_REFL; tls_srv_trace; tls_srv_legal;
              NOT_CONS_NIL] THEN
  EXISTS_TAC `[]:tls_server_record_event list` THEN
  REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
              TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
              tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs]);;

let TLS_INV_ABS_CONFORMS = prove
 (`!P cfg g. tls_inv_abs P cfg g
             ==> tls_srv_conforms P cfg (tls_g_R g) (tls_g_rest g)
                                  (tls_g_S g)`,
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_conforms] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`tls_g_ss g`; `APPEND (tls_g_tr g) (tls_g_fl g)`;
                        `tls_g_ri g`; `tls_g_ro g`; `st:tls_server_state`;
                        `~(tls_g_fl g = [])`] THEN
  ASM_REWRITE_TAC[]);;

let TLS_OC_DISTINCT = distinctness "tls_oc";;

let TLS_OC_POST_INV = prove
 (`!P cfg fair_r fair_w g oc.
     (oc = OcDone \/ oc = OcBlockedRead \/ oc = OcBlockedWrite) /\
     tls_oc_post P cfg fair_r fair_w oc g
     ==> tls_inv_abs P cfg g`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (SPEC `oc:tls_oc` (cases "tls_oc")) THEN
  REWRITE_TAC[tls_oc_post; tls_inv_abs; TLS_OC_DISTINCT] THEN MESON_TAC[]);;

let TLS_RUNS_INV = prove
 (`!P cfg fair_r fair_w g. tls_runs P cfg fair_r fair_w g ==> tls_inv_abs P cfg
   g`,
  MATCH_MP_TAC tls_runs_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TLS_INV_ABS_INIT];
    REPEAT GEN_TAC THEN REWRITE_TAC[tls_world; tls_inv_abs; tls_inv_st] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
                    tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
    ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[tls_step] THEN STRIP_TAC THEN
    MATCH_MP_TAC TLS_OC_POST_INV THEN
    MAP_EVERY EXISTS_TAC [`fair_r:bool`; `fair_w:bool`; `oc:tls_oc`] THEN
      ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[tls_step] THEN STRIP_TAC THEN
    MATCH_MP_TAC TLS_OC_POST_INV THEN
    MAP_EVERY EXISTS_TAC [`fair_r:bool`; `fair_w:bool`; `OcDone`] THEN
      ASM_REWRITE_TAC[]]);;

let TLS_RUNS_CONFORMS = prove
 (`!P cfg fair_r fair_w g. tls_runs P cfg fair_r fair_w g
                  ==> tls_srv_conforms P cfg (tls_g_R g) (tls_g_rest g)
                                       (tls_g_S g)`,
  MESON_TAC[TLS_RUNS_INV; TLS_INV_ABS_CONFORMS]);;

(* ------------------------------------------------------------------------- *)
(* C1, NO SILENT STALL (design 3.2, item 2.2 of the third review). With the  *)
(* two flags: a fair send callback (fair_w) never fails with EAGAIN, so no   *)
(* call is blocked on write; a fair receive callback (fair_r) delivers when  *)
(* it has input, so a call that is blocked on read has read EVERYTHING that  *)
(* the peer had delivered, and the bytes read are then not the client's side *)
(* of a complete exchange with the keys of the server's choices: if they     *)
(* were, the machine of A.2 would be in the state CONNECTED and could not be *)
(* waiting for the client's Finished (tls_srv_waits). The statements are     *)
(* terms here (checked closed) and proved in sanity137.ml.                   *)
(* ------------------------------------------------------------------------- *)

let TLS_C1_WRITE_STMT =
 `!P cfg fair_r g g'. ~tls_step P cfg fair_r T g g' OcBlockedWrite`;;

let TLS_C1_READ_ALL_STMT =
 `!P cfg fair_w g g'.
     tls_step P cfg T fair_w g g' OcBlockedRead
     ==> tls_g_R g' = APPEND (tls_g_R g) (tls_g_inp g) /\ tls_g_inp g' = []`;;

let TLS_C1_READ_STMT =
 `!P cfg fair_w g g' tr2 ri2 ro2 rest2 S2 part2.
     tls_step P cfg T fair_w g g' OcBlockedRead /\
     tls_srv_view P cfg (tls_g_ss g') tr2 ri2 ro2
       (APPEND (tls_g_R g) (tls_g_inp g)) rest2 S2 [] S_CONNECTED part2 /\
     tls_rec_incomplete rest2 /\
     tls_sh_prefix (tls_ev_msgs tr2) =
       tls_sh_prefix (tls_ev_msgs (tls_g_tr g')) /\
     tls_ms_suite (tls_ev_msgs tr2) = tls_ms_suite (tls_ev_msgs (tls_g_tr g'))
     ==> F`;;

(* A legal trace is a run of the state machine of RFC 8446, A.2 (the events  *)
(* are those of tls13_server.ml, whose machine is deterministic).            *)

let TLS_SRV_TRACE_RUN_STMT =
 `!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st
     ==> ?rs. MAP tls_ev_event tr = MAP SOME rs /\
              tls_server_run S_START (tls_server_handshake_events rs) st`;;

(* Two predicates of the trace that are existential in their definitions    *)
(* are computable: the second message is a HelloRetryRequest, and a real     *)
(* ServerHello is in the trace (used to evaluate the memory definitions on  *)
(* the traces of real runs: the memory regression).                          *)

let HS_DEC = MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE;;
let TLS_HRR_EVAL = prove
 (`!m. tls_hello_retry_request m <=>
       tls_opt_all
         (\sh. tls_server_hello_random sh = tls_hello_retry_request_random)
         (tls_dec_typed tls_msg_server_hello tls_get_server_hello m)`,
  GEN_TAC THEN REWRITE_TAC[tls_hello_retry_request; tls_dec_typed] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `tls_decode tls_get_handshake m =
                  SOME(tls_msg_server_hello,tls_server_hello sh)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[HS_DEC] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tls_dec_typed_aux] THEN
    SUBGOAL_THEN `tls_decode tls_get_server_hello (tls_server_hello sh) =
                  SOME sh` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[tls_opt_all] THEN ASM_REWRITE_TAC[];
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:byte#byte list` ASSUME_TAC)
      (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
     [ASM_REWRITE_TAC[tls_dec_typed_aux; tls_opt_all];
      MP_TAC(ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
        ASSUME_TAC)) THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `a:byte#byte list`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[tls_dec_typed_aux] THEN
      ASM_CASES_TAC `u = tls_msg_server_hello` THEN
      ASM_REWRITE_TAC[tls_opt_all] THEN
      DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)
        (ISPEC `tls_decode tls_get_server_hello body` (cases "option")) THEN
      ASM_REWRITE_TAC[tls_opt_all] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        lhand(concl th) = `tls_decode tls_get_server_hello body`)) THEN
      REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        lhand(concl th) = `tls_decode tls_get_handshake m`)) THEN
      REWRITE_TAC[HS_DEC] THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `sh:tls_server_hello` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;

let TLS_SENT_SH_EVAL = prove
 (`!ms. tls_sent_sh ms <=>
         tls_opt_all (\sh. ~tls_sh_is_hrr sh) (tls_ms_sh ms)`,
  GEN_TAC THEN REWRITE_TAC[tls_sent_sh] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:tls_server_hello` ASSUME_TAC)
    (ISPEC `tls_ms_sh ms` (cases "option")) THEN
  ASM_REWRITE_TAC[tls_opt_all; option_DISTINCT; option_INJ; UNWIND_THM2] THEN
  MESON_TAC[]);;

(* A legal trace that ends in CONNECTED is a complete server handshake of    *)
(* tls13_server.ml with its change_cipher_spec records (RFC 8446, A.2 and    *)
(* D.4): the sanity statement that ties the prefix predicates of the draft   *)
(* (tls_srv_ccs_ok, tls_srv_ccs_first) to the predicate of complete          *)
(* handshakes. The compatibility mode is that of the FIRST ClientHello.      *)

let TLS_SRV_COMPLETE_HANDSHAKE_STMT =
 `!P cfg ss tr compat.
     tls_srv_trace P cfg ss tr S_CONNECTED /\
     (compat <=> tls_opt_all (\ch. ~(tls_ch_sid ch = []))
                             (tls_ms_ch1 (tls_ev_msgs tr)))
     ==> ?rs. MAP tls_ev_event tr = MAP SOME rs /\
              tls_server_handshake_records compat rs`;;

(* The statements are closed terms: no free variables, no invented type    *)
(* variables.                                                                *)

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then
        failwith ("tls13_server_machine.ml: " ^ n ^ " has frees");
      if type_vars_in_term t <> [] then
        failwith ("tls13_server_machine.ml: " ^ n ^ " has type variables"))
   ["TLS_SRV_COMPLETE_HANDSHAKE_STMT",TLS_SRV_COMPLETE_HANDSHAKE_STMT;
    "TLS_C1_WRITE_STMT",TLS_C1_WRITE_STMT;
    "TLS_C1_READ_ALL_STMT",TLS_C1_READ_ALL_STMT;
    "TLS_C1_READ_STMT",TLS_C1_READ_STMT;
    "TLS_SRV_TRACE_RUN_STMT",TLS_SRV_TRACE_RUN_STMT];;

let NOT_EQ_SYM' = MESON[] `!a b:A. ~(a = b) ==> ~(b = a)`;;

let TLS_OC_NE =
  let ths = CONJUNCTS TLS_OC_DISTINCT in
  end_itlist CONJ (ths @ map (MATCH_MP NOT_EQ_SYM') ths);;

(* A step to done or blocked leaves the abstract invariant.                  *)

let TLS_STEP_INV = prove
 (`!P cfg fair_r fair_w g g' oc.
     tls_step P cfg fair_r fair_w g g' oc /\
     (oc = OcDone \/ oc = OcBlockedRead \/ oc = OcBlockedWrite)
     ==> tls_inv_abs P cfg g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_step] THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_OC_POST_INV THEN
  MAP_EVERY EXISTS_TAC [`fair_r:bool`; `fair_w:bool`; `oc:tls_oc`] THEN
    ASM_REWRITE_TAC[]);;
