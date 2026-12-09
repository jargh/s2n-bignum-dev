(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The messages received by the server, for the lift of the handler of the   *)
(* ClientHello (s2n_establish_session, message type 1) to the contract      *)
(* s2n_hs_recv_contract_rep of s2n_hsl_defs.ml: the HELLO versions of the    *)
(* lemmas of s2n_hsl_recv.ml and s2n_hsl_msg.ml, which are for messages that *)
(* are not hellos (package D3b). A ClientHello appended to the messages      *)
(* changes the last hello of the messages (tls_ms_ch), and (for the first    *)
(* one) the prefix up to the ServerHello (tls_sh_prefix), but not the last   *)
(* ServerHello, the suite, the HelloRetryRequest test or the number of       *)
(* messages that tls_ev_recv_msgs counts differently: the bytes that keys    *)
(* of the handshake protect are none before the ServerHello, so that the     *)
(* records read and written before it do not depend on the suite or on the   *)
(* prefix (they are plain).                                                  *)
(*                                                                           *)
(*  - S2N_HCA_MS_FACTS: the last hello, ServerHello, suite, ServerHello sent *)
(*    and HelloRetryRequest test of the messages with a hello appended.      *)
(*  - S2N_HCA_EV_HELLO, S2N_HCA_SRV_OK: the event of the message and its     *)
(*    legality (tls_srv_ch_ok of the decoded hello).                         *)
(*  - S2N_HCA_WIRE_OUT_PLAIN, S2N_HCA_WIRE_IN_PLAIN, S2N_HCA_RO_PLAIN: the   *)
(*    plain records do not depend on the keys; the records written for a     *)
(*    trace of the shape of S2N_HCP_TR_SHAPE are plain.                      *)
(*  - S2N_HCA_SRV_WIRE: the bytes written do not change.                     *)
(*  - S2N_HCA_VIEW_RECV_HELLO, S2N_HCA_INV_ABS_RECV_HELLO: the view of the   *)
(*    trace with the received hello appended, and the abstract invariant of  *)
(*    the ghost with the hello in flight (TLS_VIEW_RECV_FLIGHT and           *)
(*    TLS_INV_ABS_RECV_FLIGHT for a hello).                                  *)
(*  - S2N_HCA_INT_HASHES_RECV: s2n_int_hashes with the hello in flight is    *)
(*    that without it (a received message is not absorbed yet), and for the  *)
(*    first hello also the narrowing of the required hash algorithms to the  *)
(*    one of the suite, which the invariant has once a message is in flight  *)
(*    (D1b-xii).                                                             *)
(*  - S2N_HCA_REST_RECV_HELLO: the rest of the invariant at the ghost with   *)
(*    the hello in flight, in its parts (S2N_HSL_REST_RECV for a hello).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_recv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;

let () = ignore(layout "s2n_connection__handshake__required_hash_algs");;

(* ------------------------------------------------------------------------- *)
(* The messages with a hello appended.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_MS_FACTS_STMT =
 `!(ms:(byte list)list) (m:byte list) (ch:tls_client_hello).
    tls_msg_ch m = SOME ch
    ==> tls_ms_ch (APPEND ms [m]) = SOME ch /\
        tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms /\
        tls_ms_suite (APPEND ms [m]) = tls_ms_suite ms /\
        (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms) /\
        (tls_has_hrr (APPEND ms [m]) <=> tls_has_hrr ms)`;;

let S2N_HCA_MS_FACTS = assume_spec S2N_HCA_MS_FACTS_STMT;;

(* the event of the message (a ClientHello is received) and its legality     *)

let S2N_HCA_EV_HELLO_STMT =
 `!(body:byte list).
    LENGTH body < 2 EXP 24
    ==> tls_ev_event (EvMsg T (tls_handshake (word 1:byte,body))) =
        SOME (HandshakeEvent RecvClientHello)`;;

let S2N_HCA_EV_HELLO = assume_spec S2N_HCA_EV_HELLO_STMT;;

let S2N_HCA_SRV_OK_STMT =
 `!P cfg (ss:byte list) (ms:(byte list)list) (body:byte list)
   (ch:tls_client_hello).
    LENGTH body < 2 EXP 24 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch
    ==> (tls_srv_ok P cfg ss ms T (tls_handshake (word 1:byte,body)) <=>
         tls_srv_ch_ok cfg ms ch)`;;

let S2N_HCA_SRV_OK = assume_spec S2N_HCA_SRV_OK_STMT;;

(* ------------------------------------------------------------------------- *)
(* Plain records do not depend on the keys, and the records of the trace     *)
(* before the ServerHello are plain.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_WIRE_OUT_PLAIN_STMT =
 `!P (c1:int16) (c2:int16) (ss:byte list) (p1:(byte list)list)
   (p2:(byte list)list) (sn:num) (ro:tls_rec list).
    ALL (\r. ~tls_rec_prot r) ro
    ==> tls_wire_out P c1 ss p1 sn ro = tls_wire_out P c2 ss p2 sn ro`;;

let S2N_HCA_WIRE_OUT_PLAIN = assume_spec S2N_HCA_WIRE_OUT_PLAIN_STMT;;

let S2N_HCA_WIRE_IN_PLAIN_STMT =
 `!P (c1:int16) (c2:int16) (ss:byte list) (p1:(byte list)list)
   (p2:(byte list)list) (sn:num) (ri:tls_rec list) (R0:byte list).
    ALL (\r. ~tls_rec_prot r) ri
    ==> (tls_wire_in P c1 ss p1 sn ri R0 <=>
         tls_wire_in P c2 ss p2 sn ri R0)`;;

let S2N_HCA_WIRE_IN_PLAIN = assume_spec S2N_HCA_WIRE_IN_PLAIN_STMT;;

let S2N_HCA_RO_PLAIN_STMT =
 `!(tr:tls_ev list) (part:bool) (ro:tls_rec list).
    S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    tls_ro_ok part (tls_items T [] tr) ro
    ==> ALL (\r. ~tls_rec_prot r) ro`;;

let S2N_HCA_RO_PLAIN = assume_spec S2N_HCA_RO_PLAIN_STMT;;

let S2N_HCA_SRV_WIRE_STMT =
 `!P (tr:tls_ev list) (ss:byte list) (ro:tls_rec list) (body:byte list)
   (ch:tls_client_hello).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    ALL (\r. ~tls_rec_prot r) ro
    ==> tls_srv_wire P (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])
          ss ro =
        tls_srv_wire P tr ss ro`;;

let S2N_HCA_SRV_WIRE = assume_spec S2N_HCA_SRV_WIRE_STMT;;

(* ------------------------------------------------------------------------- *)
(* The view of the trace with the received hello appended, and the abstract  *)
(* invariant of the ghost with the hello in flight. The hello is the first   *)
(* of the trace or the second after a HelloRetryRequest (S2N_HCP_TR_SHAPE,   *)
(* ~tls_sent_sh: S2N_HCP_SHAPE_FIELDS of s2n_hsl_ch_parts_spec.ml), and is   *)
(* legal (tls_srv_ch_ok: the choices, S2N_HCC_* of s2n_hsl_ch_choices_       *)
(* spec.ml).                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_VIEW_RECV_HELLO_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
   (R:byte list) (rest:byte list) (S:byte list) (st:tls_server_state)
   (body:byte list) (ch:tls_client_hello).
    tls_srv_view P cfg ss tr ri ro R rest S (tls_handshake (word 1:byte,body))
      st F /\
    LENGTH body < 2 EXP 24 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello) /\
    S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    tls_srv_ch_ok cfg (tls_ev_msgs tr) ch
    ==> ?st'. tls_srv_view P cfg ss
                (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])
                ri ro R rest S [] st' T`;;

let S2N_HCA_VIEW_RECV_HELLO = assume_spec S2N_HCA_VIEW_RECV_HELLO_STMT;;

let S2N_HCA_INV_ABS_RECV_HELLO_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
   (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
   (body:byte list) (ch:tls_client_hello).
    (?st. tls_srv_view P cfg ss tr ri ro R rest S
            (tls_handshake (word 1:byte,body)) st F) /\
    tls_rec_incomplete rest /\
    LENGTH body < 2 EXP 24 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello) /\
    S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    tls_srv_ch_ok cfg (tls_ev_msgs tr) ch
    ==> tls_inv_abs P cfg
          (TlsGhost ss tr [EvMsg T (tls_handshake (word 1:byte,body))]
                    ri ro R rest S inp)`;;

let S2N_HCA_INV_ABS_RECV_HELLO =
  assume_spec S2N_HCA_INV_ABS_RECV_HELLO_STMT;;

(* ------------------------------------------------------------------------- *)
(* The internal part with the hello in flight: the hashes absorb a received  *)
(* message only when the next message comes (s2n_fl_msg of a received event  *)
(* is empty), and the required hash algorithms are narrowed to that of the   *)
(* suite once a message is in the trace or in flight (the conjunct of        *)
(* s2n_int_hashes about required_hash_algs), so for the first hello (no      *)
(* message in the trace) the form with the hello in flight has that          *)
(* narrowing as an extra conjunct. The rest of the invariant in its parts:   *)
(* in the parts the ghost has no hello in flight but for the six that read   *)
(* it (the messages with the hello: sid, ch, choice, kex, heap, fresh,       *)
(* scheme; the flight: misc, hashes, kex, out): the bytes of the records     *)
(* written do not change (S2N_HCA_SRV_WIRE; the records are plain).          *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_INT_HASHES_RECV_STMT =
 `!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
   (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (ms:(byte list)list)
   (m:byte list) (s:armstate).
    s2n_int_hashes pc mds mdr ka kl P conn ms [EvMsg T m] s <=>
    s2n_int_hashes pc mds mdr ka kl P conn ms [] s /\
    (ms = []
     ==> ALL (\a. ~(read (memory :> bytes8
                    (word_add conn
                      (word (s2n_connection__handshake__required_hash_algs +
                             a)))) s = word 0) <=>
                  a = tls_suite_prf (s2n_conn_suite conn s))
             [1; 2; 3; 4; 5; 6; 7])`;;

let S2N_HCA_INT_HASHES_RECV = assume_spec S2N_HCA_INT_HASHES_RECV_STMT;;

let S2N_HCA_REST_RECV_HELLO_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
   (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
   (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
   (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
   (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
   (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
   (live:H->(int64#num)list) (h:H)
   (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
   (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
   (body:byte list) (ch:tls_client_hello) (s:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    ALL (\r. ~tls_rec_prot r) ro
    ==> (s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
           cfg conn recvf sendf rctx sctx io iol inpf outpf live h
           (TlsGhost ss tr [EvMsg T (tls_handshake (word 1:byte,body))]
                     ri ro R rest S inp) s <=>
         inpf (read (memory :> bytes(io,iol)) s) = inp /\
         outpf (read (memory :> bytes(io,iol)) s) = S /\
         s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
           cfg tr ri rest s /\
         s2n_srv_out conn
           (tls_g_out P (TlsGhost ss tr [] ri ro R rest S inp)) s /\
         s2n_rel_rec P conn tr ri ro ss s /\
         s2n_hsl_int_bufs_nohio conn live h s /\
         s2n_int_sid conn
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_ch conn live h
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_misc conn
           (TlsGhost ss tr [EvMsg T (tls_handshake (word 1:byte,body))]
                     ri ro R rest S inp) s /\
         s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs tr)
           [EvMsg T (tls_handshake (word 1:byte,body))] s /\
         s2n_int_secrets P conn ss (tls_ev_msgs tr) s /\
         s2n_int_choice cfg conn
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs tr) ss s /\
         s2n_int_kex P ka kl kv conn
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
           [EvMsg T (tls_handshake (word 1:byte,body))] ss s /\
         s2n_int_heap pc cfg conn live h
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_fresh conn
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_suite pc conn s /\
         s2n_int_scheme pc conn
           (tls_ev_msgs
             (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))])) s /\
         s2n_int_out pc conn live h
           (TlsGhost ss tr [EvMsg T (tls_handshake (word 1:byte,body))]
                     ri ro R rest S inp) s /\
         s2n_int_map P conn s /\
         s2n_srv_heap conn live h s)`;;

let S2N_HCA_REST_RECV_HELLO = assume_spec S2N_HCA_REST_RECV_HELLO_STMT;;
