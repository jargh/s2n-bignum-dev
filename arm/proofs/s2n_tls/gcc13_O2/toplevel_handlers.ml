(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE STATES INSIDE A CALL of s2n_negotiate: the invariant at the entry and *)
(* at the exit of a message handler, and the contracts of the handlers of    *)
(* the handshake of the server (the repair of the first draft of             *)
(* s2n_hs_send_contract and s2n_hs_recv_contract in toplevel_stmt.ml, whose  *)
(* invariant is that of the boundaries between two calls and is false of     *)
(* the image at the handlers: handler regression, regress/hs).               *)
(*                                                                           *)
(* What a state inside a call differs by, from the image (dumps at the       *)
(* entry and at the exit of 374 handler calls of 39 handshakes):             *)
(*  - negotiate_in_use is 1 (s2n_negotiate sets it and clears it on return): *)
(*    s2n_srv_fields_in;                                                     *)
(*  - while a receive handler runs, the record that holds the message has    *)
(*    been read and consumed: its 5 header bytes are still in header_in and  *)
(*    the stuffer `in` has its read cursor at its write cursor, at the       *)
(*    length of the content of the record (the driver wipes both when the    *)
(*    handler returns), so that nothing of it is pending:                    *)
(*    s2n_srv_record_consumed, s2n_srv_pending_in_h;                         *)
(*  - when a send handler returns, handshake.io holds the 4-byte header the  *)
(*    driver wrote, [mt; 0; 0; 0], and the body that the handler appended:   *)
(*    the driver writes the length of the message into the header after the  *)
(*    handler (the message of the trace, tls_handshake (mt,body), is in      *)
(*    handshake.io only once that has been done): s2n_srv_io_msg of the      *)
(*    header and the body, and no s2n_srv_io_state (the state at a boundary  *)
(*    with the message in flight, which has the finished message);           *)
(*  - the change_cipher_spec handlers: events EvCcs, not messages: the send  *)
(*    handler is called with nothing in handshake.io and leaves the byte 1,  *)
(*    the receive handler is called with the record read (its event is in    *)
(*    flight from the entry) and the byte 1 in handshake.io.                 *)
(* The views of the abstract part, the internal part and the heap part hold  *)
(* at those states as they are (regress/hs: s2n_srv_int_core, s2n_srv_heap,  *)
(* tls_inv_abs, tls_srv_view), once a change_cipher_spec record that the     *)
(* handler has not written yet may be missing from the records written       *)
(* while it is in flight (tls_ro_ok in common/tls13_server_trace.ml).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;

let s2n_srv_fields_in = new_definition
 `s2n_srv_fields_in (conn:int64) (tr:tls_ev list) (s:armstate) <=>
    read (memory :> bytes32 (word_add conn (word s2n_connection__mode))) s =
    word 0 /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiate_in_use))) s =
    word 1 /\
    (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
     and t = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s)
     and mn = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s) in
     t < 256 /\ mn < 30 /\ s2n_rel_progress sm t mn tr /\
     (sm = 2 ==> (t = 35 \/ t = 51) /\ ~(tls13_handshake_gcc13_O2 t = []) /\
                 ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT) /\
                 mn < LENGTH(tls13_handshake_gcc13_O2 t)) /\
     (~(sm = 2) ==> t = 0)) /\
    (tls_sent_sh (tls_ev_msgs tr)
     ==> read (memory :> bytes8
                (word_add conn
                  (word s2n_connection__actual_protocol_version))) s =
         word 34) /\
    tls_hrr_nocookie (tls_ev_msgs tr) /\
    (let apv = val(read (memory :> bytes8
                 (word_add conn
                   (word s2n_connection__actual_protocol_version))) s) in
     apv = 0 \/ apv = 33 \/ apv = 34)`;;

(* The record that the driver has read and consumed: its header is complete  *)
(* and the stuffer `in` has read all that is left of its fragment, which is  *)
(* the content of the last record read: the record is decrypted in place and *)
(* the tag, the padding and the inner content type are no longer in `in`.    *)

let s2n_rec_len = define
 `s2n_rec_len (TlsRec t (d:byte list) (p:bool)) = LENGTH d`;;

let s2n_srv_record_consumed = new_definition
 `s2n_srv_record_consumed (conn:int64) (ri:tls_rec list) (s:armstate) <=>
    ~(ri = []) /\
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__header_in__write_cursor))) s)
    = 5 /\
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__in__read_cursor))) s) =
    s2n_rec_len (LAST ri) /\
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__in__write_cursor))) s) =
    s2n_rec_len (LAST ri)`;;

let s2n_srv_pending_in_h = new_definition
 `s2n_srv_pending_in_h (conn:int64) (ri:tls_rec list) (rest:byte list)
                       (s:armstate) <=>
    s2n_srv_pending_in conn s = rest \/
    s2n_srv_record_consumed conn ri s /\ rest = []`;;

let s2n_srv_mem_in = new_definition
 `s2n_srv_mem_in (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (ri:tls_rec list) (rest:byte list)
    (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields_in conn tr s /\
    s2n_srv_pending_in_h conn ri rest s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s`;;

(* handshake.io after a send handler: the header [mt; 0; 0; 0] and the body  *)

let s2n_srv_io_hmsg = new_definition
 `s2n_srv_io_hmsg (conn:int64) (mt:byte) (body:byte list) (s:armstate) <=>
    s2n_srv_io_msg conn (APPEND [mt; word 0; word 0; word 0] body) s`;;

(* The invariant inside a call: the abstract part (with the events in flight *)
(* of g), the callbacks' region, the memory part of a state inside a call,   *)
(* the internal part without handshake.io (which the contracts state), the   *)
(* heap.                                                                     *)

let s2n_srv_inv_send_in = new_definition
 `s2n_srv_inv_send_in (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_inv_abs P cfg g /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s`;;

let s2n_srv_inv_pend_in = new_definition
 `s2n_srv_inv_pend_in (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (m:byte list) (s:armstate) <=>
    tls_g_fl g = [] /\ tls_rec_incomplete (tls_g_rest g) /\
    (?st. tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
            (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F) /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s`;;

(* ------------------------------------------------------------------------- *)
(* THE HANDLER CONTRACTS inside a call. A send handler for the message type  *)
(* mt is called with handshake.io holding the header [mt; 0; 0; 0]; it       *)
(* returns -1, or 0 with the header and the body that it appended in         *)
(* handshake.io and the message tls_handshake (mt,body) in flight. A receive *)
(* handler is called with the body of the message pending; it returns -1,    *)
(* or an exit class, or 0 with the message in flight. The change_cipher_spec *)
(* handlers: the send handler is called with handshake.io empty and leaves   *)
(* the byte 1 with the event EvCcs F in flight; the receive handler is       *)
(* called with the byte 1 in handshake.io and the event EvCcs T in flight    *)
(* (the record is in the records read), and keeps the state. The frame is    *)
(* that of s2n_hs_send_contract.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_hs_send_contract_in = new_definition
 `s2n_hs_send_contract_in (off:num) (mt:byte) (sh:bool) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = []
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_msg conn [mt; word 0; word 0; word 0] s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     ?ss' body.
                       (~sh ==> ss' = tls_g_ss g) /\
                       s2n_srv_io_hmsg conn mt body s /\
                       s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                         blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx
                         io iol inpf outpf live h'
                         (TlsGhost ss' (tls_g_tr g)
                                   [EvMsg F (tls_handshake (mt,body))]
                                   (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                   (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                         s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let s2n_hs_recv_contract_in = new_definition
 `s2n_hs_recv_contract_in (off:num) (mt:byte) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g body.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g (tls_handshake (mt,body)) s /\
               s2n_srv_io_body conn body s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g))
                       (tls_handshake (mt,body)) \/
                     read X0 s = word 0 /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g)
                                 [EvMsg T (tls_handshake (mt,body))]
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the change_cipher_spec record of the server: handshake.io is empty at the *)
(* entry (no header: the record has no handshake header), the byte 1 at the  *)
(* exit, the event EvCcs F in flight                                         *)

let s2n_hs_ccs_send_contract_in = new_definition
 `s2n_hs_ccs_send_contract_in (off:num) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = []
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_msg conn [] s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_srv_io_ccs conn s /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h'
                       (TlsGhost (tls_g_ss g) (tls_g_tr g) [EvCcs F]
                                 (tls_g_ri g) (tls_g_ro g) (tls_g_R g)
                                 (tls_g_rest g) (tls_g_S g) (tls_g_inp g))
                       s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the change_cipher_spec record of the client: read (it is in the records   *)
(* read) and its event in flight; the handler checks the record (the byte 1  *)
(* in handshake.io) and returns -1 or 0, keeping the state                   *)

let s2n_hs_ccs_recv_contract_in = new_definition
 `s2n_hs_ccs_recv_contract_in (off:num) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (conn:int64) (blocked:int64) (io:int64) (iol:num) (eloc:int64)
    (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64)
      (sctx:int64)
    (inpf:num->byte list) (outpf:num->byte list) (intr:num->num)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf)
    (kv:num->int64->kex_obj option) (kko:num->M) (pub:tls_pubf) (pt:tls_ptf)
    (dh:tls_dhf) (ptv:num->byte list->bool) (kct:num->byte list->num->byte
    list) (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N) (SIGN:evp_sign_ctx->byte list->num->byte
    list) (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) (tl:int64)
    (tt:int64) (P:tls_prims) (cfg:tls_cfg) <=>
    !stackpointer returnaddress (h:H) g.
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [EvCcs T]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + off) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
                 outpf live h g s /\
               s2n_srv_io_body conn [word 1] s)
          (\s. read PC s = returnaddress /\
               ?h'. heap_repr h' s /\
                    MEM (conn,s2n_connection_size) (live h') /\
                    (read X0 s = word 0xffffffff \/
                     read X0 s = word 0 /\
                     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr
                       blkv aeadv cipv kv P cfg conn recvf sendf rctx sctx io
                       iol inpf outpf live h' g s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
