(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE WRITE ITERATION OF s2n_negotiate_impl: what its proof assumes, and    *)
(* the statements of its parts (the proof is in                              *)
(* s2n_negotiate_impl_write_proof.ml).                                       *)
(*                                                                           *)
(* The iteration (the body of the loop when the writer of the current entry  *)
(* of the tables is this side, S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT) calls *)
(* s2n_flush, then, for a message that is not yet in handshake.io, writes    *)
(* its header (s2n_handshake_write_header), calls the handler of the entry   *)
(* through the table, completes the header (s2n_handshake_finish_header),    *)
(* sends the message (s2n_handshake_message_send), and calls the functions   *)
(* of the tail (the transcript update, the wipes of out and of handshake.io, *)
(* the updates of the secrets and of the key schedule, s2n_advance_message). *)
(* The proof is cut at the returns of those calls into lemmas that go from a *)
(* label of the code to the end of the iteration, with the postcondition of  *)
(* the statement (s2n_imw_post, defined below from the statement of          *)
(* s2n_negotiate_impl_spec.ml); each lemma is proved from the next ones.     *)
(*                                                                           *)
(* ASSUMED (to be proved by their owners; the proof file says which of them  *)
(* each step uses):                                                          *)
(*  - pure facts of the abstract machine and the tables: S2N_ENT_SEND of     *)
(*    s2n_entry_event_spec.ml (the entry of the table at a position where    *)
(*    this side writes has the record type and the handler of one of the     *)
(*    senders, the event may follow the trace, and the message sent has the  *)
(*    entry of the next position: the conjunct PS), ENTRY_FLIGHT (the record *)
(*    type of the entry for the event in flight), HB_NIL (no handshake bytes *)
(*    pend at such a position, outside the exit classes), IN_DONE (the end   *)
(*    of the table is the end of the handshake), FLIGHT_NONNIL (the message  *)
(*    in flight is not empty), CCS_PRE (the invariant of a head with nothing *)
(*    in flight and no bytes pending is that of a call of the handler of the *)
(*    change_cipher_spec record, with handshake.io empty) and NFIN_SW (at a  *)
(*    position where this side writes the trace has fewer than two Finished  *)
(*    messages: the handshake is not complete);                              *)
(*  - the blindness of the invariant, of its form inside a handler and of    *)
(*    the postcondition of the blocked outcome to the stack window, the TLS  *)
(*    block, *blocked and errno (the ENV_BLIND lemmas; ENV_BLIND_ENV: the    *)
(*    code, tables and imports of the image, to the whole frame of the       *)
(*    iteration), and the footprint of                                       *)
(*    the change_cipher_spec handler (KBLIND_CCS, the foot that its contract *)
(*    asks for): the callees that the iteration calls between two lifts      *)
(*    write nothing else;                                                    *)
(*  - the lifts to the invariant of the callees that change it: FLUSH,       *)
(*    WRITE_HEADER, FINISH_HEADER, MESSAGE_SEND (the three cases of          *)
(*    s2n_handshake_message_send of the statements K4, ob and ccs) and, as   *)
(*    a label lemma, L972, the tail from the transcript update to the        *)
(*    advance of the message number. Their failure outcomes are those the    *)
(*    drivers classify (s2n_drv_post of the blocked and failed outcomes, or  *)
(*    only the bytes sent, which s2n_drv_ufail needs).                       *)
(* The other label lemmas (L176, L1320, L848, L848C, L928, L944, L308,      *)
(* L1040, L1360) are stated here and assumed until the proof file proves    *)
(* them; the proof of the statement itself is the part of the code before    *)
(* the call of s2n_flush and the call of L176.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_flush"; "s2n_handshake_write_header"; "s2n_handshake_finish_header";
   "s2n_handshake_message_send"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection_size"; "S2N_ERR_IO"; "S2N_ERR_IO_BLOCKED";
   "APPLICATION_DATA"; "TLS_HANDSHAKE"; "TLS_CHANGE_CIPHER_SPEC"];;

let s2n_imw_flushed = new_definition
 `s2n_imw_flushed (P:tls_prims) (g:tls_ghost) : tls_ghost =
    s2n_imw_with_S g (tls_g_wire P g)`;;

(* the parts of the invariant of the drivers (s2n_drv_inv) that the          *)
(* invariant inside a call (s2n_srv_inv_send_in) does not have: the head of  *)
(* the ghost state (what is in flight is one message or record, and the      *)
(* handshake bytes pending are those of a reader or of an exit), the         *)
(* pending input bytes of the connection, the cursors of its input buffers   *)
(* and the position (the message number is at least 1 once the TLS 1.3      *)
(* machine is chosen), the status of the record in progress (none at a head  *)
(* state) and, with nothing in flight, the bytes sent are the wire (D1b-xi:  *)
(* the last conjuncts of s2n_drv_mem and s2n_drv_core), and the records      *)
(* written against the read cursor of handshake.io (D13: s2n_srv_io_ro, the  *)
(* last conjunct of s2n_drv_inv). The senders keep them (their contracts     *)
(* keep the words that these read; inside a send call something is in        *)
(* flight); the lifts and the label lemmas carry them from the invariant at  *)
(* the call to the invariant after it.                                       *)
let s2n_imw_drvonly = new_definition
 `s2n_imw_drvonly (P:tls_prims) (cfg:tls_cfg) (conn:int64) (g:tls_ghost)
                  (s:armstate) <=>
    tls_head_ok P cfg g /\
    s2n_srv_pending_in conn s = tls_g_rest g /\
    s2n_srv_in_rel conn s /\ s2n_srv_pos_ok conn s /\
    s2n_srv_in_status conn s /\
    (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g) /\
    s2n_srv_io_ro conn g s`;;

let s2n_imw_post = new_definition
 `s2n_imw_post (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (stackpointer:int64) (returnaddress:int64) (tlsb:int64) (ea:int64) (el:num)
   (ev:num) (ka:int64) (kl:num) (conn:int64) (blocked:int64) (io:int64)
   (iol:num) (eloc:int64) (fair_r:bool) (fair_w:bool) (recvf:int64)
   (sendf:int64) (rctx:int64) (sctx:int64) (inpf:num->(byte)list)
   (outpf:num->(byte)list) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (mdr:num->int64->num->(byte)list->bool)
   (mds:num->int64) (aeadv:num->int64->(num#(byte)list)option)
   (blkv:num->int64->(num)option) (cipv:num->int64->(C)option)
   (kv:num->int64->(kex_obj)option) (pkv:num->int64->(num)option)
   (P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (x29_0:int64) (x19_0:int64)
   (x20_0:int64) (x21_0:int64) (x22_0:int64) (x23_0:int64) (x24_0:int64)
   (x25_0:int64) (x26_0:int64) (x27_0:int64) (x28_0:int64) (n:num)
    (s:armstate) <=>
    (?h' g1.
                  heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  tls_cont P cfg g g1 /\ tls_wr_shape P g g1 /\
                  s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv
                    P cfg conn recvf sendf rctx sctx io iol inpf outpf live h'
                      g1 s /\
                  s2n_drv_measure conn g1 s < n /\
                  read SP s = word_sub stackpointer (word 128) /\
                  read X29 s = word_sub stackpointer (word 128) /\
                  read X28 s = x28_0 /\
                  read X19 s = conn /\ read X21 s = blocked /\
                  read X22 s = word(pc + data_tls13_handshakes) /\
                  read X23 s = word(pc + 1138688) /\
                  read X24 s = word(pc + data_tls13_state_machine + 504) /\
                  read X25 s = word(pc + data_tls13_state_machine) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 128))) s
                    =
                    x29_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 120))) s
                    =
                    returnaddress /\
                  read (memory :> bytes64 (word_sub stackpointer (word 112))) s
                    =
                    x19_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 104))) s
                    =
                    x20_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s
                    =
                    x21_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s
                    =
                    x22_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s
                    =
                    x23_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s
                    =
                    x24_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s
                    =
                    x25_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 56))) s
                    =
                    x26_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s
                    =
                    x27_0 /\
                  (read PC s = word(pc + s2n_negotiate_impl + 84) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   ~bit 0 (read X0 s) /\ ~tls_in_done P cfg g1 \/
                   read PC s = word(pc + s2n_negotiate_impl + 328) /\
                   read X6 s = word_zx(read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s) /\
                   read W7 s = read (memory :> bytes32 (word_add conn
                     (word s2n_connection__handshake__state_machine))) s /\
                   bit 0 (read X0 s) /\ tls_in_done P cfg g1)) \/
               (read PC s = returnaddress /\ read SP s = stackpointer /\
                read X29 s = x29_0 /\ read X30 s = returnaddress /\
                read X19 s = x19_0 /\ read X20 s = x20_0 /\
                read X21 s = x21_0 /\ read X22 s = x22_0 /\
                read X23 s = x23_0 /\ read X24 s = x24_0 /\
                read X25 s = x25_0 /\ read X26 s = x26_0 /\
                read X27 s = x27_0 /\ read X28 s = x28_0 /\
                ?h' g' oc.
                  s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                    cipv kv P
        cfg fair_r fair_w conn recvf sendf rctx sctx blocked tlsb eloc io iol
        inpf outpf heap_repr live h' g g' oc s /\
                  (oc = OcBlockedWrite \/ oc = OcFailed)) \/
               s2n_drv_escape P cfg fair_r fair_w io iol inpf outpf g s \/
               s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf
                 g s \/
               s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s`;;

let s2n_imw_regs = new_definition
 `s2n_imw_regs (pc:num) (conn:int64) (blocked:int64) (tlsb:int64) (eloc:int64)
   (stackpointer:int64) (returnaddress:int64) (x29_0:int64) (x19_0:int64)
   (x20_0:int64) (x21_0:int64) (x22_0:int64) (x23_0:int64) (x24_0:int64)
   (x25_0:int64) (x26_0:int64) (x27_0:int64) (x28_0:int64)
    (s:armstate) <=>
    aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
    read SP s = word_sub stackpointer (word 128) /\
    read X29 s = word_sub stackpointer (word 128) /\
    read X19 s = conn /\ read X21 s = blocked /\
    read X22 s = word(pc + data_tls13_handshakes) /\
    read X23 s = word(pc + 1138688) /\
    read X24 s = word(pc + data_tls13_state_machine + 504) /\
    read X25 s = word(pc + data_tls13_state_machine) /\
    read X26 s = eloc /\ read X27 s = word_add tlsb (word 32) /\
    read X28 s = x28_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 128))) s =
    x29_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 120))) s =
    returnaddress /\
    read (memory :> bytes64 (word_sub stackpointer (word 112))) s =
    x19_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 104))) s =
    x20_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 96))) s =
    x21_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 88))) s =
    x22_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 80))) s =
    x23_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 72))) s =
    x24_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 64))) s =
    x25_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 56))) s =
    x26_0 /\
    read (memory :> bytes64 (word_sub stackpointer (word 48))) s =
    x27_0`;;

let s2n_imw_bpost = new_definition
 `s2n_imw_bpost (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g s /\
    s2n_srv_heap conn live h s`;;

let S2N_IMW_ENTRY_FLIGHT_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list) (e:tls_ev).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [e]) /\
    ((?m. e = EvMsg F m) \/ e = EvCcs F) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83
    ==> ((?m. e = EvMsg F m) /\
         tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE \/
         e = EvCcs F /\
         tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) =
             TLS_CHANGE_CIPHER_SPEC)`;;

let () = if frees S2N_IMW_ENTRY_FLIGHT_STMT <> []
         then failwith "S2N_IMW_ENTRY_FLIGHT_STMT: free variables";;

let S2N_IMW_ENTRY_FLIGHT = assume_spec S2N_IMW_ENTRY_FLIGHT_STMT;;

let S2N_IMW_HB_NIL_STMT =
 `!P cfg (g:tls_ghost) (t:num) (mn:num).
    tls_head_ok P cfg g /\ tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83 /\
    ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
    ==> tls_g_hb g = [] /\
        ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`;;

let () = if frees S2N_IMW_HB_NIL_STMT <> []
         then failwith "S2N_IMW_HB_NIL_STMT: free variables";;

let S2N_IMW_HB_NIL = assume_spec S2N_IMW_HB_NIL_STMT;;

let S2N_IMW_IN_DONE_STMT =
 `!P cfg (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g)
    ==> (EL mn (tls13_handshake_row_gcc13_O2 t) = APPLICATION_DATA <=>
         tls_in_done P cfg g)`;;

let () = if frees S2N_IMW_IN_DONE_STMT <> []
         then failwith "S2N_IMW_IN_DONE_STMT: free variables";;

let S2N_IMW_IN_DONE = assume_spec S2N_IMW_IN_DONE_STMT;;

(* the message in flight is not empty: the test of the high water mark of    *)
(* handshake.io (non-zero: send the message in handshake.io) is decided by   *)
(* the invariant (s2n_srv_io_sending: the write cursor is the length of the  *)
(* message; s2n_int_bufs: write cursor <= high water mark) only for a        *)
(* message that is not empty                                                 *)
let S2N_IMW_FLIGHT_NONNIL_STMT =
 `!P cfg (g:tls_ghost) (m:byte list).
    tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m] ==> ~(m = [])`;;

let () = if frees S2N_IMW_FLIGHT_NONNIL_STMT <> []
         then failwith "S2N_IMW_FLIGHT_NONNIL_STMT: free variables";;

let S2N_IMW_FLIGHT_NONNIL = assume_spec S2N_IMW_FLIGHT_NONNIL_STMT;;

(* the change_cipher_spec handler is called at a head state with nothing in  *)
(* flight and no handshake bytes pending: the invariant of the drivers      *)
(* gives the invariant inside a call, the empty handshake.io and the room   *)
(* that the handler needs (the head of the call of a handler, as the lift   *)
(* S2N_IMW_WRITE_HEADER gives for a message, without writing a header)      *)
let S2N_IMW_CCS_PRE_STMT =
 `!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     tls_g_fl g = [] /\ tls_g_hb g = [] /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)
     ==> s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
           cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
           g s /\
         s2n_srv_io_msg conn [] s /\
         s2n_hsl_hio_ok conn live h (tls_g_tr g) s`;;

let () = if frees S2N_IMW_CCS_PRE_STMT <> []
         then failwith "S2N_IMW_CCS_PRE_STMT: free variables";;

let S2N_IMW_CCS_PRE = assume_spec S2N_IMW_CCS_PRE_STMT;;

(* at a position where this side writes the trace has fewer than two        *)
(* Finished messages: the handshake is not complete (a pure fact of the     *)
(* table: the entries that the server writes come before the Finished of   *)
(* the client; the lifts of the calls of the iteration have it as a         *)
(* premise)                                                                  *)
let S2N_IMW_NFIN_SW_STMT =
 `!P cfg (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83
    ==> ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`;;

let () = if frees S2N_IMW_NFIN_SW_STMT <> []
         then failwith "S2N_IMW_NFIN_SW_STMT: free variables";;

let S2N_IMW_NFIN_SW = assume_spec S2N_IMW_NFIN_SW_STMT;;

let S2N_IMW_ENV_BLIND_INV_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
              P cfg conn recvf sendf rctx sctx io iol inpf outpf
              live h g s
     ==> s2n_hsl_blind (\s'. s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr
       blkv aeadv cipv kv
              P cfg conn recvf sendf rctx sctx io iol inpf outpf
              live h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size; blocked,4; eloc,4] s`;;

let () = if frees S2N_IMW_ENV_BLIND_INV_STMT <> []
         then failwith "S2N_IMW_ENV_BLIND_INV_STMT: free variables";;

let S2N_IMW_ENV_BLIND_INV = assume_spec S2N_IMW_ENV_BLIND_INV_STMT;;

let S2N_IMW_ENV_BLIND_SINV_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
              cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
              outpf live h g s
     ==> s2n_hsl_blind (\s'. s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl
       mds mdr blkv aeadv
              cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
              outpf live h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size; blocked,4; eloc,4] s`;;

let () = if frees S2N_IMW_ENV_BLIND_SINV_STMT <> []
         then failwith "S2N_IMW_ENV_BLIND_SINV_STMT: free variables";;

let S2N_IMW_ENV_BLIND_SINV = assume_spec S2N_IMW_ENV_BLIND_SINV_STMT;;

let S2N_IMW_ENV_BLIND_BPOST_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
              conn recvf sendf rctx sctx live h g s
     ==> s2n_hsl_blind (\s'. s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr
       blkv aeadv cipv kv P cfg
              conn recvf sendf rctx sctx live h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size; blocked,4; eloc,4] s`;;

let () = if frees S2N_IMW_ENV_BLIND_BPOST_STMT <> []
         then failwith "S2N_IMW_ENV_BLIND_BPOST_STMT: free variables";;

let S2N_IMW_ENV_BLIND_BPOST = assume_spec S2N_IMW_ENV_BLIND_BPOST_STMT;;

let S2N_IMW_ENV_BLIND_ENV_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     s2n_srv_env pc imp hs12 sm12 s
     ==> s2n_hsl_blind (\s'. s2n_srv_env pc imp hs12 sm12 s')
          (APPEND [word_sub stackpointer (word(sk + n)),sk + n;
                   tlsb,libs2n_tls_size; blocked,4; ka,kl; io,iol;
                   eloc,4] regions) s`;;

let () = if frees S2N_IMW_ENV_BLIND_ENV_STMT <> []
         then failwith "S2N_IMW_ENV_BLIND_ENV_STMT: free variables";;

let S2N_IMW_ENV_BLIND_ENV = assume_spec S2N_IMW_ENV_BLIND_ENV_STMT;;

let S2N_IMW_KBLIND_CCS_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     heap_repr h s /\
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
       cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_srv_io_msg conn [] s /\
     s2n_hsl_hio_ok conn live h (tls_g_tr g) s
     ==> s2n_hsl_blind
          (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
                  cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                  live h g s')
          [word_sub stackpointer (word(sk + n)),sk + n;
           tlsb,libs2n_tls_size;
           read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__handshake__io__blob__data))) s,1;
           word_add conn (word s2n_connection__handshake__io__write_cursor),8]
          s`;;

let () = if frees S2N_IMW_KBLIND_CCS_STMT <> []
         then failwith "S2N_IMW_KBLIND_CCS_STMT: free variables";;

let S2N_IMW_KBLIND_CCS = assume_spec S2N_IMW_KBLIND_CCS_STMT;;

let S2N_IMW_FLUSH_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer returnaddress (h:H) g (ht:int32) (mn:int32) (sm:int32).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     128 + cbw <= n /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_flush) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X1 s = blocked /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s)
          (\s. read PC s = returnaddress /\
               heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
               read (memory :> bytes(ea,el)) s = ev /\
               (read X0 s = word 0 /\
                read (memory :> bytes32 blocked) s = word 0 /\
                read (memory :> bytes32 (word_add conn
                   (word s2n_connection__out__read_cursor))) s = word 0 /\
                read (memory :> bytes32 (word_add conn
                   (word s2n_connection__out__write_cursor))) s = word 0 /\
                read (memory :> bytes32 (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s = ht /\
                read (memory :> bytes32 (word_add conn
                  (word s2n_connection__handshake__message_number))) s = mn /\
                read (memory :> bytes32 (word_add conn
                  (word s2n_connection__handshake__state_machine))) s = sm /\
                s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                  kv
                  P cfg conn recvf sendf rctx sctx io iol inpf outpf
                  live h (s2n_imw_flushed P g) s \/
                read X0 s = word 0xffffffff /\
                ?gc oc. (oc = OcBlockedWrite \/ oc = OcFailed) /\
                        s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                          aeadv cipv
                  kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                  blocked tlsb eloc io iol inpf outpf heap_repr live
                  h g gc oc s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(blocked,4);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_FLUSH_STMT <> []
         then failwith "S2N_IMW_FLUSH_STMT: free variables";;

let S2N_IMW_FLUSH = assume_spec S2N_IMW_FLUSH_STMT;;

let S2N_IMW_WRITE_HEADER_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer returnaddress (h:H) g (mt:byte) (kepto:num list) (ht:int32)
      (mn:int32) (sm:int32).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [] /\ tls_g_hb g = [] /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\ 208 <= sk + n
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_write_header) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add conn (word s2n_connection__handshake__io)
                 /\
               read (W1 :> bottom_16 :> bottom_8) s = mt /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s /\
               s2n_hsl_keepo conn s = kepto)
          (\s. read PC s = returnaddress /\
               heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
               read (memory :> bytes(ea,el)) s = ev /\
               read X0 s = word 0 /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s /\
               s2n_imw_drvonly P cfg conn g s /\
               s2n_srv_io_msg conn [mt; word 0; word 0; word 0] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               s2n_hsl_keepo conn s = kepto)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_WRITE_HEADER_STMT <> []
         then failwith "S2N_IMW_WRITE_HEADER_STMT: free variables";;

let S2N_IMW_WRITE_HEADER = assume_spec S2N_IMW_WRITE_HEADER_STMT;;

let S2N_IMW_FINISH_HEADER_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer returnaddress (h:H) g (mt:byte) (body:byte list) (kepto:num
      list) (ht:int32) (mn:int32) (sm:int32).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [EvMsg F (tls_handshake (mt,body))] /\
     s2n_rel_progress (val sm) (val ht) (val mn + 1)
       (APPEND (tls_g_tr g) (tls_g_fl g)) /\
     tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) /\
     208 <= sk + n
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_finish_header) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add conn (word s2n_connection__handshake__io)
                 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s /\
               s2n_imw_drvonly P cfg conn g s /\
               s2n_srv_io_hmsg conn mt body s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr g) s /\
               s2n_hsl_keepo conn s = kepto)
          (\s. read PC s = returnaddress /\
               heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
               read (memory :> bytes(ea,el)) s = ev /\
               read X0 s = word 0 /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s /\
               s2n_hsl_keepo conn s = kepto)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_FINISH_HEADER_STMT <> []
         then failwith "S2N_IMW_FINISH_HEADER_STMT: free variables";;

let S2N_IMW_FINISH_HEADER = assume_spec S2N_IMW_FINISH_HEADER_STMT;;

let S2N_IMW_MESSAGE_SEND_STMT =
 `!(n:num) (cbw:num)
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
    (tt:int64) (P:tls_prims) (cfg:tls_cfg)
    stackpointer returnaddress (h:H) g (e:tls_ev) (ct:num) (ht:int32)
      (mn:int32) (sm:int32).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl
       conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf
       outpf intr regions align heap_repr live alloc free mdr mo mds H HL
       aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [e] /\
     ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20) /\
     4368 + cbw <= n /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4))
       [tlsb,libs2n_tls_size; blocked,4; eloc,4; ka,kl; io,iol;
        word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word 0,4096; ea,el] /\
     ALL (nonoverlapping (word_add stackpointer (word 120),4)) regions
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = word ct /\
               read X2 s = word_add stackpointer (word 120) /\
               read (memory :> bytes32
                 (word_add stackpointer (word 120))) s = word 0 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__handshake_type))) s = ht /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__read_cursor))) s = word 0 /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__write_cursor))) s = word 0 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h g s)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes(ea,el)) s = ev /\
               (read X0 s = word 0 /\
                (?h' gS. heap_repr h' s /\
                         MEM (conn,s2n_connection_size) (live h') /\
                         s2n_imw_mid g gS /\ tls_g_S gS = tls_g_wire P gS /\
                         read (memory :> bytes32
                           (word_add stackpointer (word 120))) s = word 0 /\
                         read (memory :> bytes32 (word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                             s = ht /\
                         read (memory :> bytes32 (word_add conn
                           (word s2n_connection__handshake__message_number)))
                             s = mn /\
                         read (memory :> bytes32 (word_add conn
                           (word s2n_connection__handshake__state_machine))) s
                             = sm /\
                         read (memory :> bytes32 (word_add conn
                           (word s2n_connection__handshake__io__read_cursor)))
                           s =
                         read (memory :> bytes32 (word_add conn
                           (word s2n_connection__handshake__io__write_cursor)))
                           s /\
                         s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv
                           aeadv cipv kv
                           P cfg conn recvf sendf rctx sctx io iol inpf outpf
                           live h' gS s) \/
                read X0 s = word 0xffffffff /\
                ((?h' gc. s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                  aeadv cipv
                  kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                  blocked tlsb eloc io iol inpf outpf heap_repr live
                  h' g gc OcBlockedWrite s) \/
                 (?h' gc. read (memory :> bytes32 (word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_IO /\
                          s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv
                            aeadv cipv
                  kv P cfg fair_r fair_w conn recvf sendf rctx sctx
                  blocked tlsb eloc io iol inpf outpf heap_repr live
                  h' g gc OcFailed s) \/
                 (?g'. tls_step P cfg fair_r fair_w g g' OcFailed /\
                       inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g'
                         /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + n)),
                                      sk + n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add stackpointer (word 120),4);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_MESSAGE_SEND_STMT <> []
         then failwith "S2N_IMW_MESSAGE_SEND_STMT: free variables";;

let S2N_IMW_MESSAGE_SEND = assume_spec S2N_IMW_MESSAGE_SEND_STMT;;

(* the state after s2n_flush returned 0: the check of the status of the      *)
(* connection, the tests of the position and the three ways on (the header   *)
(* of a handshake message, the change_cipher_spec handler, the message in    *)
(* flight of an earlier call)                                                *)
let S2N_IMW_L176_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gF:tls_ghost) (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_rel g gF /\
     t0 < 4294967296 /\ m0 < 4294967296 /\
     tls13_sm_writer_gcc13_O2
       (EL m0 (tls13_handshake_row_gcc13_O2 t0)) = 83
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 176) /\
               read X0 s = word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__read_cursor))) s = word 0 /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__write_cursor))) s = word 0 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h gF s /\
               s2n_drv_measure conn gF s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L176_STMT <> []
         then failwith "S2N_IMW_L176_STMT: free variables";;

let S2N_IMW_L176 = assume_spec S2N_IMW_L176_STMT;;

(* the state after s2n_handshake_write_header returned 0 for a handshake     *)
(* message of the table (6 handlers): the handler is called. PS, the last    *)
(* conjunct of each case, is that of S2N_ENT_SEND: with the event of the     *)
(* handler (its contract says the event of the message in flight) the        *)
(* table has the next position for the trace with the event appended         *)
let S2N_IMW_L1320_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gF:tls_ghost) (t0:num) (m0:num) (i:num) (kepto:num list).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_rel g gF /\
     tls_g_fl gF = [] /\
     tls_g_hb gF = [] /\
     t0 < 4294967296 /\ m0 < 4294967296 /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr gF)) = 2) /\
     i = EL m0 (tls13_handshake_row_gcc13_O2 t0) /\
     tls13_sm_record_type_gcc13_O2 i = TLS_HANDSHAKE /\
     (tls13_sm_message_type_gcc13_O2 i = 2 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_server_hello_retry_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 2) F) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 2) F)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e])) \/
      tls13_sm_message_type_gcc13_O2 i = 2 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_server_hello_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 2) T) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 2) T)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e])) \/
      tls13_sm_message_type_gcc13_O2 i = 8 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_encrypted_extensions_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 8) F) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 8) F)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e])) \/
      tls13_sm_message_type_gcc13_O2 i = 11 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_server_cert_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 11) F) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 11) F)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e])) \/
      tls13_sm_message_type_gcc13_O2 i = 15 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_tls13_cert_verify_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 15) F) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 15) F)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e])) \/
      tls13_sm_message_type_gcc13_O2 i = 20 /\
      tls13_sm_handler_offset_gcc13_O2 i 0 = s2n_tls13_server_finished_send /\
      tls_srv_next_event (tls_g_tr gF) (s2n_hsl_send_ev (word 20) F) /\
      (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 20) F)
           ==> s2n_rel_progress 2 t0 (m0 + 1)
                 (APPEND (tls_g_tr gF) [e]))) /\
     EL 4 kepto = 0 /\ EL 5 kepto = 0
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 1320) /\
               read X0 s = word 0 /\
               read X20 s = word 22 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes32 (word_add
                 (word_sub stackpointer (word 128)) (word 120))) s =
               word 0 /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h gF s /\
               s2n_imw_drvonly P cfg conn gF s /\
               s2n_srv_io_msg conn [word(tls13_sm_message_type_gcc13_O2 i);
                    word 0; word 0; word 0] s /\
               s2n_hsl_hio_ok conn live h (tls_g_tr gF) s /\
               s2n_hsl_keepo conn s = kepto /\
               s2n_drv_measure conn gF s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L1320_STMT <> []
         then failwith "S2N_IMW_L1320_STMT: free variables";;

let S2N_IMW_L1320 = assume_spec S2N_IMW_L1320_STMT;;

(* the state after the handler of a handshake message returned 0: the call   *)
(* of the checkpoint, s2n_handshake_finish_header. The conjunct with         *)
(* s2n_rel_progress is the position of the event in flight in the tables     *)
(* (the clause of s2n_srv_fl_pos, which the invariant without the flight     *)
(* does not have); D1b-xv: and the conjunct tls_hrr_nocookie of the trace    *)
(* with the message in flight (the second clause of s2n_srv_fl_pos, s2n_srv_ *)
(* fl_nc: it is the post F5 of the sender, s2n_hs_send_contract_rep).        *)
let S2N_IMW_L848_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (g1:tls_ghost) (mt:byte) (body:byte list) (kepto:num list) (h1:H)
    (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_mid g g1 /\
     t0 < 4294967296 /\ m0 < 4294967296 /\
     tls_g_fl g1 = [EvMsg F (tls_handshake (mt,body))] /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g1)) = 2) /\
     s2n_rel_progress 2 t0 (m0 + 1)
       (APPEND (tls_g_tr g1) (tls_g_fl g1)) /\
     tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr g1) (tls_g_fl g1))) /\
     EL 4 kepto = 0 /\ EL 5 kepto = 0
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 848) /\
               read X0 s = word 0 /\
               read X20 s = word 22 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h1 s /\
               MEM (conn,s2n_connection_size) (live h1) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes32 (word_add
                 (word_sub stackpointer (word 128)) (word 120))) s =
               word 0 /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h1 g1 s /\
               s2n_imw_drvonly P cfg conn g1 s /\
               s2n_srv_io_hmsg conn mt body s /\
               s2n_hsl_keepo conn s = kepto /\
               s2n_drv_measure conn g1 s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L848_STMT <> []
         then failwith "S2N_IMW_L848_STMT: free variables";;

let S2N_IMW_L848 = assume_spec S2N_IMW_L848_STMT;;

(* the state after the handler of the change_cipher_spec record returned 0   *)
(* (with the position of the event in flight in the tables, as for L848)     *)
let S2N_IMW_L848C_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (g1:tls_ghost) (kepto:num list) (h1:H) (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_mid g g1 /\
     t0 < 4294967296 /\ m0 < 4294967296 /\
     tls_g_fl g1 = [EvCcs F] /\
     s2n_rel_progress 2 t0 (m0 + 1)
       (APPEND (tls_g_tr g1) (tls_g_fl g1)) /\
     EL 4 kepto = 0 /\ EL 5 kepto = 0
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 848) /\
               read X0 s = word 0 /\
               read X20 s = word 20 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h1 s /\
               MEM (conn,s2n_connection_size) (live h1) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes32 (word_add
                 (word_sub stackpointer (word 128)) (word 120))) s =
               word 0 /\
               s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
                 aeadv
                 cipv kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h1 g1 s /\
               s2n_imw_drvonly P cfg conn g1 s /\
               s2n_srv_io_ccs conn s /\
               s2n_hsl_keepo conn s = kepto /\
               s2n_drv_measure conn g1 s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L848C_STMT <> []
         then failwith "S2N_IMW_L848C_STMT: free variables";;

let S2N_IMW_L848C = assume_spec S2N_IMW_L848C_STMT;;

(* the message is in handshake.io: s2n_handshake_message_send               *)
let S2N_IMW_L928_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (g1:tls_ghost) (e:tls_ev) (ct:num) (h1:H) (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_mid g g1 /\
     tls_g_fl g1 = [e] /\
     ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20)
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 928) /\
               read X20 s = word ct /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h1 s /\
               MEM (conn,s2n_connection_size) (live h1) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__read_cursor))) s = word 0 /\
               read (memory :> bytes32 (word_add conn
                  (word s2n_connection__out__write_cursor))) s = word 0 /\
               read (memory :> bytes32 blocked) s = word 2 /\
               read (memory :> bytes32 (word_add
                 (word_sub stackpointer (word 128)) (word 120))) s =
               word 0 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h1 g1 s /\
               s2n_drv_measure conn g1 s = n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L928_STMT <> []
         then failwith "S2N_IMW_L928_STMT: free variables";;

let S2N_IMW_L928 = assume_spec S2N_IMW_L928_STMT;;

(* the state after s2n_handshake_message_send returned 0                    *)
let S2N_IMW_L944_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gS:tls_ghost) (e:tls_ev) (ct:num) (h1:H) (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_mid g gS /\
     tls_g_fl gS = [e] /\
     tls_g_S gS = tls_g_wire P gS /\
     ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20)
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 944) /\
               read X0 s = word 0 /\
               read X20 s = word ct /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h1 s /\
               MEM (conn,s2n_connection_size) (live h1) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h1 gS s /\
               s2n_drv_measure conn gS s = n /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__read_cursor))) s =
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__write_cursor))) s)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L944_STMT <> []
         then failwith "S2N_IMW_L944_STMT: free variables";;

let S2N_IMW_L944 = assume_spec S2N_IMW_L944_STMT;;

(* THE TAIL OF THE PASS (assumed: the lift of the six calls that follow, the *)
(* transcript update for a handshake record, the wipes of out and of         *)
(* handshake.io, the secrets and key schedule updates and the advance of the *)
(* message number, to the invariant; its code is that of offsets 972 to      *)
(* 1036 of s2n_negotiate_impl): it ends at the test of the loop (offset 308) *)
(* with the invariant of the absorbed message and the message number         *)
(* advanced (s2n_advance_message_next_gcc13_O2: by one, or by two when the   *)
(* next entry of the row is the change_cipher_spec record of the client,     *)
(* which the image skips: after the server's Finished of the type 35 and     *)
(* after the server's change_cipher_spec record of the type 51), at the      *)
(* error exit (offset 1040) with an error that is not of the type blocked,   *)
(* or at a site of s2n_drv_ufail_sites (1012, 1024). The handshake bytes of  *)
(* the client beyond the messages of the trace are none (tls_g_hb gS = []):  *)
(* the wipe of handshake.io leaves it empty, which the state of handshake.io *)
(* of the invariant without a message in flight (s2n_srv_hs_in) says of      *)
(* those bytes; tls_head_ok has them only in an exit class, which the proof  *)
(* of the label lemma L944 sets apart (the escape of the iteration).         *)
let S2N_IMW_L972_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gS:tls_ghost) (e:tls_ev) (ct:num) (h1:H) (t0:num) (m0:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_mid g gS /\
     tls_g_fl gS = [e] /\
     tls_g_S gS = tls_g_wire P gS /\
     tls_g_hb gS = [] /\
     ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20)
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 972) /\
               read X20 s = word ct /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h1 s /\
               MEM (conn,s2n_connection_size) (live h1) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h1 gS s /\
               s2n_drv_measure conn gS s = n /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__read_cursor))) s =
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__write_cursor))) s)
          (\s. read (memory :> bytes(ea,el)) s = ev /\
               (read PC s = word(pc + s2n_negotiate_impl + 308) /\
                s2n_imw_regs pc conn blocked tlsb eloc stackpointer
                  returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0
                  x25_0 x26_0 x27_0 x28_0 s /\
                (?h2. heap_repr h2 s /\ MEM (conn,s2n_connection_size) (live
                  h2) /\
                      read (memory :> bytes32 (word_add conn
                        (word s2n_connection__handshake__handshake_type))) s =
                          word t0 /\
                      read (memory :> bytes32 (word_add conn
                        (word s2n_connection__handshake__message_number))) s =
                          word(s2n_advance_message_next_gcc13_O2
                                 (word 2) (word 0)
                                 (val(word t0:int32))
                                 (val(word m0:int32))) /\
                      read (memory :> bytes32 (word_add conn
                        (word s2n_connection__handshake__state_machine))) s =
                          word 2 /\
                      s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv
                        aeadv cipv kv
                        P cfg conn recvf sendf rctx sctx io iol inpf outpf
                        live h2 (s2n_imw_done gS) s /\
                      s2n_drv_measure conn (s2n_imw_done gS) s < n) \/
                read PC s = word(pc + s2n_negotiate_impl + 1040) /\
                s2n_imw_regs pc conn blocked tlsb eloc stackpointer
                  returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0
                  x25_0 x26_0 x27_0 x28_0 s /\
                (?h2. heap_repr h2 s /\ MEM (conn,s2n_connection_size) (live
                  h2) /\
                      ~s2n_drv_blocked_type
                         (read (memory :> bytes32 (word_add tlsb
                            (word tls_s2n_errno))) s) /\
                      (?g'. tls_step P cfg fair_r fair_w gS g' OcFailed /\
                            inpf (read (memory :> bytes(io,iol)) s) =
                              tls_g_inp g' /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g')) \/
                (read PC s = word(pc + s2n_negotiate_impl + 1012) \/
                 read PC s = word(pc + s2n_negotiate_impl + 1024)) /\
                s2n_imw_regs pc conn blocked tlsb eloc stackpointer
                  returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0
                  x25_0 x26_0 x27_0 x28_0 s /\
                bit 31 (read X0 s) /\
                (?g'. tls_step P cfg fair_r fair_w gS g' OcFailed /\
                      inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L972_STMT <> []
         then failwith "S2N_IMW_L972_STMT: free variables";;

let S2N_IMW_L972 = assume_spec S2N_IMW_L972_STMT;;

(* the test of the loop: s2n_handshake_is_complete                          *)
let S2N_IMW_L308_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gD:tls_ghost) (h2:H) (t0:num) (m1:num).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     tls_cont P cfg g gD /\
     tls_wr_shape P g gD
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 308) /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h2 s /\
               MEM (conn,s2n_connection_size) (live h2) /\
               read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s = word t0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s = word m1 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
               s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
                 kv
                 P cfg conn recvf sendf rctx sctx io iol inpf outpf
                 live h2 gD s /\
               s2n_drv_measure conn gD s < n)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L308_STMT <> []
         then failwith "S2N_IMW_L308_STMT: free variables";;

let S2N_IMW_L308 = assume_spec S2N_IMW_L308_STMT;;

(* THE ERROR EXIT (offset 1040): the error of the pass is read; if it is of  *)
(* the type blocked (the I/O callback blocked inside s2n_handshake_message_ *)
(* send) the pass returns -1 after s2n_set_blocked_error_from_errno, else    *)
(* it stops at offset 1076 (s2n_drv_wfail). The ghost state gc of a blocked  *)
(* write has the clause of the postcondition of the drivers: with nothing in *)
(* flight the bytes sent are the wire (D1b-xi; for a blocked write the       *)
(* message stays in flight, so that the clause is vacuous)                   *)
let S2N_IMW_L1040_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (h2:H).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     T
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 1040) /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h2 s /\
               MEM (conn,s2n_connection_size) (live h2) /\
               s2n_srv_env pc imp hs12 sm12 s /\
               ((~s2n_drv_blocked_type
         (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\
       (?g'. tls_step P cfg fair_r fair_w g g' OcFailed /\
             inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g')) \/
                (?gc. tls_step P cfg fair_r fair_w g gc OcBlockedWrite /\
         read X0 s = word 0xffffffff /\
         read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 eloc) s = word 11 /\
         read (memory :> bytes32 blocked) s = word 2 /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp gc /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S gc /\
         tls_head_ok P cfg gc /\
         (tls_g_fl gc = [] ==> tls_g_S gc = tls_g_wire P gc) /\
         s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
           P cfg conn recvf sendf rctx sctx live h2 gc s)))
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L1040_STMT <> []
         then failwith "S2N_IMW_L1040_STMT: free variables";;

let S2N_IMW_L1040 = assume_spec S2N_IMW_L1040_STMT;;

(* the report of the error S2N_ERR_CLOSED (offset 1360) and the return -1    *)
let S2N_IMW_L1360_STMT =
 `!pc imp hs12 sm12 sk cbw stackpointer returnaddress tlsb ea el ev ka kl
   conn blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
     regions
   align (heap_repr:H->armstate->bool) live alloc free (h:H)
   mdr (mo:num->K) mds H HL aeadv blkv (cipv:num->int64->C option) (ao:num->L)
   aeads SEAL OPEN kv (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz
   (sko:num->N) SIGN dps xv (xo:num->X) dhv (dho:num->D) (rko:num->R)
   (ro:num->Q) tl tt
   P cfg
   (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
   (ft_hrr:int64->H->tls_ghost->armstate->bool)
   (ft_sh:int64->H->tls_ghost->armstate->bool)
   (ft_ee:int64->H->tls_ghost->armstate->bool)
   (ft_cert:int64->H->tls_ghost->armstate->bool)
   (ft_cv:int64->H->tls_ghost->armstate->bool)
   (ft_fin:int64->H->tls_ghost->armstate->bool)
   g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0 x27_0 x28_0 (n:num)
    (gF:tls_ghost).
          s2n_srv_env_hyp pc imp sk 130960 cbw stackpointer tlsb ea el ev ka
            kl conn
            blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
              intr
              regions
            align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
            aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko
              SIGN
            dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     (256 <= cbw /\ cbw <= 120000) /\ s2n_drv_t12 hs12 sm12 /\
     s2n_drv_hyps_impl 130624 cbw pc imp hs12 sm12 sk tlsb ea el ev ka kl conn
           blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf
           intr regions align heap_repr live alloc free mdr mo mds H HL aeadv
           blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv
           mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
           ft_ch ft_cfin ft_hrr ft_sh ft_ee ft_cert ft_cv ft_fin /\
     s2n_imw_rel g gF
     ==> ensures arm
          (\s. s2n_imw_regs pc conn blocked tlsb eloc stackpointer
            returnaddress x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0
            x26_0 x27_0 x28_0 s /\
               read PC s = word(pc + s2n_negotiate_impl + 1360) /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               MEM (conn,s2n_connection_size) (live h) /\
               s2n_srv_env pc imp hs12 sm12 s /\
               tls_inv_abs P cfg gF /\
               inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp gF /\
                   outpf (read (memory :> bytes(io,iol)) s) = tls_g_S gF)
          (\s. s2n_imw_post pc imp hs12 sm12 stackpointer returnaddress tlsb
            ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
            rctx sctx inpf outpf heap_repr live mdr mds aeadv blkv cipv kv pkv
            P cfg g x29_0 x19_0 x20_0 x21_0 x22_0 x23_0 x24_0 x25_0 x26_0
            x27_0 x28_0 n s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130960)),sk + 130960);
                      memory :> bytes(blocked,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () = if frees S2N_IMW_L1360_STMT <> []
         then failwith "S2N_IMW_L1360_STMT: free variables";;

let S2N_IMW_L1360 = assume_spec S2N_IMW_L1360_STMT;;
