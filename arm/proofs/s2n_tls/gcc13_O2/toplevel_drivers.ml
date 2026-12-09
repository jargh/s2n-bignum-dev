(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE INSIDE OF A CALL of s2n_negotiate: the invariant of the drivers of    *)
(* the handshake (s2n_negotiate_impl, s2n_handshake_read_io,                 *)
(* s2n_handshake_message_process), the postconditions of their statements,   *)
(* and the hypotheses on the handlers that they call.                        *)
(*                                                                           *)
(* The invariant between two calls (s2n_srv_inv of toplevel_stmt.ml) holds   *)
(* inside a call at the head of the loop of s2n_negotiate_impl, with one     *)
(* difference in the memory part: s2n_negotiate has set the flag             *)
(* negotiate_in_use (s2n_srv_fields_in of toplevel_handlers.ml: 1 for 0) and *)
(* the fields of the timing and of the event that it also writes             *)
(* (start_time, total_time, end_time, error_code and the event, which no     *)
(* part of the invariant reads) hold other values: the wrapper's own fields. *)
(* The other difference is in the internal part: from the end of the handler *)
(* of the client's Finished to the tail of s2n_negotiate_impl the extract    *)
(* secret is not yet wiped (s2n_drv_secrets, s2n_drv_int_core).              *)
(* s2n_drv_inv is that invariant for a ghost state g (any events in flight:  *)
(* a call that was blocked on write resumes the message that it was          *)
(* sending); s2n_drv_head is the invariant at the head of an iteration with  *)
(* nothing in flight.                                                        *)
(*                                                                           *)
(* The postconditions:                                                       *)
(*  - s2n_drv_post: that of S2N_NEGOTIATE_STEP_STMT (s2n_neg_post) inside a  *)
(*    call: the abstract step tls_step with the outcome oc and, for done and *)
(*    blocked, the invariant with the flag set;                              *)
(*  - s2n_drv_rd_post (s2n_handshake_read_io): one record is read (result 0: *)
(*    the next head, tls_cont and tls_rd_shape), or the call is blocked on   *)
(*    read (result -1, s2n_errno IO_BLOCKED: the partial record is kept), or *)
(*    it failed (result -1, another kind of error);                          *)
(*  - s2n_drv_mp_post (s2n_handshake_message_process): the complete messages *)
(*    of the record are in the trace and the incomplete tail is in           *)
(*    handshake.io (result 0), or the call failed (result -1);               *)
(*  - s2n_drv_escape: the way out of a statement for the exit classes of     *)
(*    section 3.3 of the design: the handler of a ClientHello that is in a   *)
(*    class X1 to X6, a record that starts with a byte of 128 or more (X0),  *)
(*    a change_cipher_spec record after a fragment of a ClientHello (X8) and *)
(*    the echo of the bytes that follow a ClientHello in its record (X7), a  *)
(*    message followed by more bytes of its record (X9) and a message larger *)
(*    than the buffer of handshake.io (X10: the copies of its body would     *)
(*    grow the stuffer, which the statements of the stuffer functions        *)
(*    exclude) and a record whose length field is above the size of          *)
(*    buffer_in (X11: the receive path would grow it) leave the code in a    *)
(*    state that no spec of this image describes (a TLS 1.2 handshake goes   *)
(*    on), so that the statements cannot ask for the return of the call      *)
(*    there. A state in which the bytes read and sent (the contents of the   *)
(*    callbacks' region) satisfy the exit predicate tls_srv_exit (outcome    *)
(*    OcExit of tls_step) satisfies the postcondition at any PC: the exit    *)
(*    predicate does not change when more bytes are read and sent, so that   *)
(*    nothing more is claimed after it. If the escape is replaced by F the   *)
(*    statements are those with the outcome OcExit at the return             *)
(*    (S2N_DRV_ESCAPE_CONT, S2N_DRV_ESCAPE_NOT_AT_ENTRY say how it composes  *)
(*    and when it is not trivially true).                                    *)
(*  - s2n_drv_wfail, s2n_drv_wfail2: two more states that no statement      *)
(*    describes after them (the unclaimed continuations of a failure of the  *)
(*    write path, below): the state at which s2n_negotiate_impl has found    *)
(*    that the error of its pass is not of the type blocked (the code goes   *)
(*    on with one more s2n_handshake_read_io from a state that does not      *)
(*    satisfy the invariant), and the state right after the call of that     *)
(*    function in s2n_negotiate when it has returned a failure (the          *)
(*    connection is not described: the wrapper's frees and events follow     *)
(*    pointers in it). They hold when the step of the abstract machine from  *)
(*    the entry ghost state to a failed state agrees with the bytes read     *)
(*    and sent so far; nothing is claimed after them.                        *)
(*  - s2n_drv_ufail: one more state that no statement describes after it:    *)
(*    the state right after a call, in the body of a driver, of a callee     *)
(*    that returned a failure and whose statement does not give the error    *)
(*    code (the handler of a message, s2n_finish_read: the sites are listed  *)
(*    in s2n_drv_ufail_sites). The code goes on to an error block that reads *)
(*    s2n_errno. It holds when the step of the abstract machine from the     *)
(*    entry ghost state to a failed state agrees with the bytes read and     *)
(*    sent so far (the claim of wfail, without the error code); nothing is   *)
(*    claimed after it.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_stmt.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_handlers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;
needs "common/tls13_server_iter.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate"; "s2n_negotiate_impl"; "s2n_handshake_read_io";
   "s2n_handshake_message_process"; "s2n_establish_session";
   "s2n_server_hello_retry_send"; "s2n_server_hello_send"; "s2n_ccs_send";
   "s2n_basic_ccs_recv"; "s2n_encrypted_extensions_send";
   "s2n_server_cert_send"; "s2n_tls13_cert_verify_send";
   "s2n_tls13_server_finished_send"; "s2n_tls13_client_finished_recv";
   "s2n_connection__handshake__message_number"; "S2N_ERR_IO_BLOCKED";
   "S2N_ERR_EARLY_DATA_TRIAL_DECRYPT";
   "data_tls13_handshakes"; "data_tls13_state_machine";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection_size"; "tls_s2n_errno";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__in__blob__data"; "s2n_connection__in__alloced";
   "s2n_connection__in__read_cursor"; "s2n_connection__in__write_cursor";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__handshake__io__blob__size"];;

(* ------------------------------------------------------------------------- *)
(* The TLS 1.2 tables, which the invariant has as ghosts (hs12: the table of *)
(* handshakes, sm12: the table of message types): the first call of          *)
(* s2n_negotiate reads, with the TLS 1.2 state machine at the message number *)
(* 0, the first message type of the row of its handshake type (the first     *)
(* entry of every row of the table is CLIENT_HELLO, 0) and the entry of that *)
(* type in the table of message types (record type 22, message type 1,       *)
(* written by the client, 'C' = 67) to see that the next message is the      *)
(* client's and not the end of the handshake.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_t12 = new_definition
 `s2n_drv_t12 (hs12:num) (sm12:num) <=>
    (!t. t < 256 ==> (hs12 DIV 2 EXP (8 * (128 * t))) MOD 2 EXP 32 = 0) /\
    sm12 MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67`;;

(* ------------------------------------------------------------------------- *)
(* The invariant inside a call: the memory part with the flag of            *)
(* s2n_negotiate set, the abstract and internal parts as between calls.      *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_mem = new_definition
 `s2n_drv_mem (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (rest:byte list) (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields_in conn tr s /\
    s2n_srv_pending_in conn s = rest /\
    s2n_srv_in_rel conn s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s /\
    s2n_srv_pos_ok conn s /\
    s2n_srv_in_status conn s`;;

(* ------------------------------------------------------------------------- *)
(* The secrets inside the driver. Once the client's Finished is in the trace *)
(* (tls_nfin = 2) s2n_int_secrets, the part of the invariant between calls,  *)
(* says that the handshake traffic secrets and the extract secret have been  *)
(* wiped (zeros, type 0), but the driver wipes them only at the tail of      *)
(* s2n_negotiate_impl (s2n_tls13_secrets_clean): from the end of the handler *)
(* of the Finished (s2n_finish_read in message_process) to that call the     *)
(* handshake traffic secrets are those of the handshake and the extract slot *)
(* still holds the Master Secret (type 3), with every other secret as        *)
(* s2n_int_secrets has it (the resumption master secret is derived by that   *)
(* handler). The states of the driver in that window (the exit of            *)
(* message_process and of read_io, the head of the loop that ends the        *)
(* handshake, the tail) have either form: s2n_drv_secrets. The invariant     *)
(* between calls and the postconditions of s2n_negotiate_impl keep           *)
(* s2n_int_secrets (the tail has wiped them when the call returns).          *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__secrets__extract_secret_type";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__client_finished"];;

let s2n_drv_secrets = new_definition
 `s2n_drv_secrets (P:tls_prims) (conn:int64) (ss:byte list)
                  (ms:(byte list)list) (s:armstate) <=>
    s2n_int_secrets P conn ss ms s \/
    (tls_nfin ms = 2 /\
     (let H = tls_p_H P and c = tls_ms_suite ms in
      let hl = tls_suite_hl c in
      let slot = (\off. read (memory :> bytelist
                    (word_add conn (word off),hl)) s) in
      let sec = (\ty d. slot (s2n_tls13_secret_slot_gcc13_O2 ty d)) in
      let est = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__secrets__extract_secret_type))) s) in
      sec 2 0 = tls_s_hs_secret H c ss (tls_sh_prefix ms) /\
      sec 2 1 = tls_c_hs_secret H c ss (tls_sh_prefix ms) /\
      sec 3 0 = tls_s_ap_secret H c ss (tls_ms_to_sfin ms) /\
      sec 3 1 = tls_c_ap_secret H c ss (tls_ms_to_sfin ms) /\
      est = 3 /\
      slot s2n_tls13_secret_extract = tls_master_secret H c ss /\
      slot s2n_tls13_secret_exporter =
        tls_exp_master H c ss (tls_ms_to_sfin ms) /\
      slot s2n_tls13_secret_resumption = tls_res_master H c ss ms /\
      slot s2n_connection__handshake__server_finished =
        tls_finished_key H c (tls_s_hs_secret H c ss (tls_sh_prefix ms)) /\
      slot s2n_connection__handshake__client_finished =
        tls_finished_key H c (tls_c_hs_secret H c ss (tls_sh_prefix ms))))`;;

(* s2n_srv_int_core with s2n_drv_secrets in place of s2n_int_secrets         *)

let s2n_drv_int_core = new_definition
 `s2n_drv_int_core (pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_bufs conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_drv_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

(* ------------------------------------------------------------------------- *)
(* The capacity of the class X10 (tls_hio_cap of tls13_server_machine.ml) is *)
(* the size that the invariant of the image gives handshake.io until the     *)
(* handshake is complete (s2n_int_hio): the proofs of the drivers get the    *)
(* room for the copies of a message into it from TLS_HS_FITS_OF_MID and this *)
(* lemma. The numeral is in the definition of s2n_int_hio and in             *)
(* tls_hio_cap: the proof of the lemma unfolds both, so that they cannot     *)
(* diverge.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_INT_HIO_CAP = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate).
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2)
     ==> tls_hio_cap <=
         val(read (memory :> bytes32 (word_add conn
               (word s2n_connection__handshake__io__blob__size))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; tls_hio_cap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* the invariant without the state of handshake.io (which differs from that  *)
(* of a boundary while a message is being written: the header, the body);    *)
(* its last conjunct is the one of s2n_srv_inv: with nothing in flight the   *)
(* bytes sent are the wire                                                   *)

let s2n_drv_core = new_definition
 `s2n_drv_core (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_rest g) s /\
    s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s /\
    (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g)`;;

let s2n_drv_inv = new_definition
 `s2n_drv_inv (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_drv_core pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
    s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
    (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
    s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s /\
    s2n_srv_io_ro conn g s`;;

let s2n_drv_head = new_definition
 `s2n_drv_head (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (s:armstate) <=>
    tls_g_fl g = [] /\
    s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s`;;

(* ------------------------------------------------------------------------- *)
(* THE POSITION of the loop of s2n_negotiate_impl in the tables of the       *)
(* state machine: the loop reads when the writer of the current entry (the   *)
(* byte 2 of the entry of the state machine of TLS 1.3, which the entry of   *)
(* the row of the handshake type at the message number names) is the peer,   *)
(* 'C' = 67 for a server, and writes when it is this side, 'S' = 83. The     *)
(* first message (the TLS 1.2 state machine before the ClientHello) is the   *)
(* peer's (s2n_drv_t12). The abstract state of RFC 8446, A.2 does not say    *)
(* which: after a HelloRetryRequest it is the state before the ClientHello,  *)
(* but the image has the change_cipher_spec record of the server to write    *)
(* (tls_hrr_ccs_owed). The statements of the iterations are about the        *)
(* position: it is what the code branches on.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_entry_byte = new_definition
 `s2n_drv_entry_byte (pc:num) (conn:int64) (k:num) (s:armstate) : byte =
    read (memory :> bytes8
      (word(pc + data_tls13_state_machine + k +
            24 * val(read (memory :> bytes32
              (word(pc + data_tls13_handshakes +
                    4 * val(read (memory :> bytes32 (word_add conn
                      (word s2n_connection__handshake__message_number))) s) +
                    128 * val(read (memory :> bytes32 (word_add conn
                      (word s2n_connection__handshake__handshake_type)))
                      s)))) s)))) s`;;

let s2n_drv_peer_writes = new_definition
 `s2n_drv_peer_writes (pc:num) (conn:int64) (s:armstate) <=>
    (read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2
     ==> s2n_drv_entry_byte pc conn 2 s = word 67)`;;

let s2n_drv_self_writes = new_definition
 `s2n_drv_self_writes (pc:num) (conn:int64) (s:armstate) <=>
    read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s = word 2 /\
    s2n_drv_entry_byte pc conn 2 s = word 83`;;

(* ------------------------------------------------------------------------- *)
(* The measure of the loop of s2n_negotiate_impl (TOPLEVEL_DESIGN.md, 1.4):  *)
(* a write iteration raises the message number and does not read, a read     *)
(* iteration reads at least a byte.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_measure = new_definition
 `s2n_drv_measure (conn:int64) (g:tls_ghost) (s:armstate) : num =
    32 * LENGTH (tls_g_inp g) +
    (32 - val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s))`;;

(* ------------------------------------------------------------------------- *)
(* The error code of the call is of the type "blocked" (the 6 bits above the *)
(* 26 low ones: the code of s2n_error_get_type).                             *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_blocked_type = new_definition
 `s2n_drv_blocked_type (e:int32) <=> val e DIV 2 EXP 26 = 3`;;

(* ------------------------------------------------------------------------- *)
(* THE WAY OUT FOR THE EXIT CLASSES.                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_escape = new_definition
 `s2n_drv_escape (P:tls_prims) (cfg:tls_cfg) (fair_r:bool) (fair_w:bool)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (g:tls_ghost) (s:armstate) <=>
    ?g'. tls_step P cfg fair_r fair_w g g' OcExit /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g'`;;

(* What the escape is and is not (abstract, no code).                        *)
(*  - S2N_DRV_ESCAPE_CONT: a continuation g1 of g (tls_cont: a head of the   *)
(*    loop) whose escape holds is an escape of g: the statements of the      *)
(*    iterations compose with those of the calls that contain them.          *)
(*  - S2N_DRV_ESCAPE_NOT_AT_ENTRY: at a state whose callbacks' region holds  *)
(*    the input and the bytes sent that the ghost state g has (the ties of   *)
(*    every invariant), the escape holds only if the bytes read and sent of  *)
(*    g are already in an exit class: a statement that starts outside the    *)
(*    classes is not made true by the escape without a step of the code. The *)
(*    invariants cannot exclude the classes: tls_srv_view accepts, as a      *)
(*    prefix, a partial header with a first byte of 128 or more (class X0)   *)
(*    and a record with a ClientHello and the beginning of another message   *)
(*    (class X7), which a peer can send; from such a state a statement says  *)
(*    nothing that the escape does not already say. The tests of the design  *)
(*    check that the escape is false at the states of the legal runs and     *)
(*    true from the state at which a class is determined.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_DRV_ESCAPE_CONT = prove
 (`!P cfg fr fw io iol inpf outpf g g1 s.
     tls_cont P cfg g g1 /\
     s2n_drv_escape P cfg fr fw io iol inpf outpf g1 s
     ==> s2n_drv_escape P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_escape] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g':tls_ghost` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_CONT_STEP THEN EXISTS_TAC `g1:tls_ghost` THEN
  ASM_REWRITE_TAC[]);;

let S2N_DRV_ESCAPE_NOT_AT_ENTRY = prove
 (`!P cfg fr fw io iol inpf outpf g s.
     inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
     outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
     ==> ~s2n_drv_escape P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_drv_escape; tls_step] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':tls_ghost` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tls_g_inp g' = tls_g_inp g` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_S g' = tls_g_S g` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`tls_g_inp g`; `k:num`; `LENGTH(tls_g_inp g) - k`]
                  LENGTH_SUB_LIST) THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(k,LENGTH(tls_g_inp g) - k) (tls_g_inp g)) =
                  LENGTH(tls_g_inp g)` MP_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if rand(concl th) = `SUB_LIST(k,LENGTH(tls_g_inp g) - k) (tls_g_inp g)`
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `k <= LENGTH(tls_g_inp g)` then MP_TAC th else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `tls_oc_post P cfg fr fw OcExit g'` THEN
  REWRITE_TAC[tls_oc_post] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* THE UNCLAIMED CONTINUATIONS AFTER A FAILURE (the write path of            *)
(* s2n_negotiate_impl, and the wrapper after a failed call of it). An error  *)
(* of the pass of the loop that writes (a handler, s2n_flush or              *)
(* s2n_handshake_message_send fails, the key schedule fails) goes to one     *)
(* block of the driver: it reads s2n_errno, and if it is of the type blocked *)
(* the call returns -1 after s2n_set_blocked_error_from_errno (the blocked   *)
(* outcomes); otherwise (offset 1076 = 0x434 of s2n_negotiate_impl, the      *)
(* instruction after that test) the code calls s2n_handshake_read_io ONE     *)
(* MORE TIME, to find an alert of the peer, from a state that does not       *)
(* satisfy the invariant (a handler has failed halfway: no contract of a     *)
(* handler tells what it left), and returns -1 with the error as it was (or  *)
(* the alert error). No statement describes that read, nor the return value  *)
(* after it: the statements stop at the instruction of offset 1076, where    *)
(* s2n_drv_wfail holds.                                                      *)
(* ------------------------------------------------------------------------- *)

(* s2n_drv_wfail pc tlsb P cfg fair_r fair_w io iol inpf outpf g s: s is the *)
(* state at offset 1076 of s2n_negotiate_impl, s2n_errno is not of the type  *)
(* blocked (s2n_drv_blocked_type: the 6 bits above the 26 low ones are 3),   *)
(* and the bytes read and sent so far (the contents of the callbacks'        *)
(* region, as in s2n_drv_escape) are those of a ghost state g' that the      *)
(* entry ghost state g reaches by a step with the outcome failed: the        *)
(* messages accepted are legal, what has been sent conforms to them, at most *)
(* one record of input is not yet read into a record (rest), and the ties of *)
(* the region hold. It is false at the entry of every statement (the PC      *)
(* differs, S2N_DRV_WFAIL_NOT_AT_ENTRY) and at the heads of the loop (the    *)
(* state of an iteration that has not failed is at another instruction).     *)

let s2n_drv_wfail = new_definition
 `s2n_drv_wfail (pc:num) (tlsb:int64) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (g:tls_ghost)
    (s:armstate) <=>
    read PC s = word(pc + s2n_negotiate_impl + 1076) /\
    ~s2n_drv_blocked_type
       (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s) /\
    ?g'. tls_step P cfg fair_r fair_w g g' OcFailed /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g'`;;

(* s2n_drv_wfail2: the same for the state right after the call of            *)
(* s2n_negotiate_impl in s2n_negotiate (offset 88 = 0x58 of s2n_negotiate,   *)
(* the address that the call returns to), when the driver has returned a     *)
(* failure: the result is -1, s2n_errno is not S2N_ERR_IO_BLOCKED and the    *)
(* ghost state has a failed step with the ties. That is the failed clause of *)
(* s2n_drv_post (the postcondition of s2n_negotiate_impl: it says no more of *)
(* the error than that it is not IO_BLOCKED, and the wrapper knows no more), *)
(* stated at the return address inside the wrapper: the failure of the       *)
(* driver leaves the connection in a state that its postcondition does not   *)
(* describe (a handler may have failed halfway), and the code of the wrapper *)
(* after it (the frees of the buffers, the event populate and send) follows  *)
(* pointers in it, so that the wrapper's own return after such a call is not *)
(* claimed. The failures of the wrapper itself (its clock readings, the      *)
(* frees and the events after a call of the driver that returned done or     *)
(* blocked) stay claimed as returns with -1 and the flag set (the failed     *)
(* clause of s2n_neg_post).                                                  *)

let s2n_drv_wfail2 = new_definition
 `s2n_drv_wfail2 (pc:num) (tlsb:int64) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (g:tls_ghost)
    (s:armstate) <=>
    read PC s = word(pc + s2n_negotiate + 88) /\
    read X0 s = word 0xffffffff /\
    ~(read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_IO_BLOCKED) /\
    ?g'. tls_step P cfg fair_r fair_w g g' OcFailed /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g'`;;

(* What the continuations are and are not. S2N_DRV_WFAIL_CONT,               *)
(* S2N_DRV_WFAIL2_CONT: a continuation g1 of g (tls_cont: a head of the      *)
(* loop) whose continuation holds is one of g, as for the escape, so that    *)
(* the statements of the iterations compose with those that contain them.    *)
(* S2N_DRV_WFAIL_NOT_AT_ENTRY, S2N_DRV_WFAIL2_NOT_AT_ENTRY: at a state whose *)
(* PC is not the one of the continuation (the entry of a statement: offset   *)
(* 0, 84 and 328 of s2n_negotiate_impl, offset 0 of s2n_negotiate) the       *)
(* continuation is false, so that it does not make a statement trivially     *)
(* true.                                                                     *)

let S2N_DRV_WFAIL_CONT = prove
 (`!pc tlsb P cfg fr fw io iol inpf outpf g g1 s.
     tls_cont P cfg g g1 /\
     s2n_drv_wfail pc tlsb P cfg fr fw io iol inpf outpf g1 s
     ==> s2n_drv_wfail pc tlsb P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_wfail] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g':tls_ghost`
       STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_CONT_STEP THEN EXISTS_TAC `g1:tls_ghost` THEN
  ASM_REWRITE_TAC[]);;

let S2N_DRV_WFAIL2_CONT = prove
 (`!pc tlsb P cfg fr fw io iol inpf outpf g g1 s.
     tls_cont P cfg g g1 /\
     s2n_drv_wfail2 pc tlsb P cfg fr fw io iol inpf outpf g1 s
     ==> s2n_drv_wfail2 pc tlsb P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_wfail2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g':tls_ghost` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_CONT_STEP THEN EXISTS_TAC `g1:tls_ghost` THEN
  ASM_REWRITE_TAC[]);;

let S2N_DRV_WFAIL_NOT_AT_ENTRY = prove
 (`!pc tlsb P cfg fr fw io iol inpf outpf g s a.
     read PC s = word a /\ a < 2 EXP 64 /\
     pc + s2n_negotiate_impl + 1076 < 2 EXP 64 /\
     ~(a = pc + s2n_negotiate_impl + 1076)
     ==> ~s2n_drv_wfail pc tlsb P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_drv_wfail] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_DRV_WFAIL2_NOT_AT_ENTRY = prove
 (`!pc tlsb P cfg fr fw io iol inpf outpf g s a.
     read PC s = word a /\ a < 2 EXP 64 /\
     pc + s2n_negotiate + 88 < 2 EXP 64 /\
     ~(a = pc + s2n_negotiate + 88)
     ==> ~s2n_drv_wfail2 pc tlsb P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_drv_wfail2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* THE UNCLAIMED CONTINUATION AFTER A CALLEE THAT FAILED (the review of the  *)
(* statement of s2n_handshake_message_process: the failure of a handler). A  *)
(* callee of a driver whose statement says that it failed and no more (the   *)
(* result is -1: the contracts of the handlers of the state machine, and any *)
(* callee whose statement does not give s2n_errno) leaves the driver at the  *)
(* test of its result, from which the code goes to its error block. That     *)
(* block reads s2n_errno (the error blinding, the type of the error: blocked *)
(* or not), so that what comes after depends on a value that no statement    *)
(* fixes, and the postconditions of the drivers (s2n_drv_mp_post,            *)
(* s2n_drv_rd_post, s2n_drv_post) say of the error of a failed call that it  *)
(* is not of the type blocked or not IO_BLOCKED, which no proof of the       *)
(* statement can show after such a callee. The statements stop at the        *)
(* instruction right after the call, with s2n_drv_ufail, as for the escape   *)
(* and the continuations above: nothing is claimed after it.                 *)
(*                                                                           *)
(* s2n_drv_ufail_sites lists the offsets from pc of those instructions. Each *)
(* is the instruction after a bl or blr of a driver (it tests the result of  *)
(* the callee, which has bit 31 set when the callee failed with -1), except  *)
(* the site 564 of the read (below). The list is part of this definition and *)
(* not of the statements, so that the proof of a statement can add a site    *)
(* without changing any statement (the callee and the site are told to the   *)
(* main session; the lemmas below are then proved again:                     *)
(* S2N_DRV_UFAIL_SITES_SMALL and S2N_DRV_UFAIL_SITES_NOT_ENTRIES say what a  *)
(* site must satisfy). The sites now:                                        *)
(*  - 584 of s2n_handshake_message_process: after the call of the handler   *)
(*    of the message through the relocated pointer of the table (the blr at *)
(*    580);                                                                 *)
(*  - 680 of s2n_handshake_message_process: after s2n_finish_read (the bl   *)
(*    at 676);                                                              *)
(*  - 848 of s2n_negotiate_impl: after the call of the send handler through *)
(*    the relocated pointer of the table (the blr at 844);                  *)
(*  - 944, 1012 and 1024 of s2n_negotiate_impl: after s2n_handshake_message *)
(*    _send (the bl at 940), s2n_tls13_secrets_update (1008) and            *)
(*    s2n_tls13_key_schedule_update (1020) in the write pass: the statements *)
(*    of the first (the failures of the records before the flush, F1 and    *)
(*    F3) and of the other two give no error code (found by the first proof *)
(*    of that pass);                                                        *)
(*  - 564 of s2n_handshake_read_io: the first instruction that only the     *)
(*    trial decryption of early data executes, after the test of s2n_errno  *)
(*    against S2N_ERR_EARLY_DATA_TRIAL_DECRYPT (0x1400004f, the b.ne at     *)
(*    560): the failed header or record parse of s2n_read_full_record that  *)
(*    sets that error makes the function skip the record (s2n_stuffer_      *)
(*    reread, s2n_early_data_record_bytes, s2n_record_wipe) and return as   *)
(*    if it had been read: a path that no statement describes. The result  *)
(*    X0 of the callee at this site is the error code (it has no bit 31),   *)
(*    which is why s2n_drv_ufail has the second form of X0;                 *)
(*  - 1104 of s2n_handshake_read_io: after the call of the handler of the   *)
(*    change_cipher_spec record through the relocated pointer of the table  *)
(*    (entry 11, the blr at 1100): the function tests the result and        *)
(*    returns -1 without reading s2n_errno, and the contract of the handler  *)
(*    (s2n_hs_ccs_recv_contract_rep) says nothing of the code.              *)
(*                                                                           *)
(* s2n_drv_ufail pc P cfg fair_r fair_w io iol inpf outpf g s: s is at a     *)
(* site, the result X0 of the callee is negative (bit 31 set) or the code of *)
(* the trial decryption of early data (the site 564 of the read), and the    *)
(* bytes read and sent so far (the contents of the callbacks' region, as in  *)
(* s2n_drv_escape) are those of a ghost state g' that the entry ghost state  *)
(* g reaches by a step with the outcome failed: the messages accepted are    *)
(* legal, what has been sent conforms to them and the ties of the region     *)
(* hold. It says nothing of s2n_errno. It is false at the entry of every     *)
(* statement and at the heads of the loops (S2N_DRV_UFAIL_NOT_AT_ENTRY and   *)
(* S2N_DRV_UFAIL_SITES_NOT_ENTRIES: the PC is not a site), and a             *)
(* continuation of a ghost state is one of it (S2N_DRV_UFAIL_CONT: the       *)
(* statements of the iterations compose with those that contain them).       *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_ufail_sites = new_definition
 `(s2n_drv_ufail_sites:num list) =
    [s2n_handshake_message_process + 584;
     s2n_handshake_message_process + 680;
     s2n_negotiate_impl + 848;
     s2n_negotiate_impl + 944;
     s2n_negotiate_impl + 1012;
     s2n_negotiate_impl + 1024;
     s2n_handshake_read_io + 564;
     s2n_handshake_read_io + 1104]`;;

let s2n_drv_ufail = new_definition
 `s2n_drv_ufail (pc:num) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (g:tls_ghost)
    (s:armstate) <=>
    (?e. MEM e s2n_drv_ufail_sites /\ read PC s = word(pc + e)) /\
    (bit 31 (read X0 s) \/
     read X0 s = word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) /\
    ?g'. tls_step P cfg fair_r fair_w g g' OcFailed /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g'`;;

let S2N_DRV_UFAIL_CONT = prove
 (`!pc P cfg fr fw io iol inpf outpf g g1 s.
     tls_cont P cfg g g1 /\
     s2n_drv_ufail pc P cfg fr fw io iol inpf outpf g1 s
     ==> s2n_drv_ufail pc P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g':tls_ghost`
       STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_CONT_STEP THEN EXISTS_TAC `g1:tls_ghost` THEN
  ASM_REWRITE_TAC[]);;

let S2N_DRV_UFAIL_SITES_SMALL = prove
 (`!e. MEM e s2n_drv_ufail_sites ==> e < 2 EXP 24`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_DRV_UFAIL_SITES_NOT_ENTRIES = prove
 (`!e. MEM e s2n_drv_ufail_sites
       ==> ~(e = s2n_negotiate) /\
           ~(e = s2n_negotiate_impl) /\
           ~(e = s2n_negotiate_impl + 84) /\
           ~(e = s2n_negotiate_impl + 328) /\
           ~(e = s2n_handshake_read_io) /\
           ~(e = s2n_handshake_message_process) /\
           ~(e = s2n_handshake_message_process + 80)`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_DRV_UFAIL_NOT_AT_ENTRY = prove
 (`!pc P cfg fr fw io iol inpf outpf g s b.
     read PC s = word(pc + b) /\ pc + 2 EXP 24 <= 2 EXP 64 /\
     b < 2 EXP 24 /\ (!e. MEM e s2n_drv_ufail_sites ==> ~(b = e))
     ==> ~s2n_drv_ufail pc P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `e < 2 EXP 24` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_DRV_UFAIL_SITES_SMALL]; ALL_TAC] THEN
  SUBGOAL_THEN `pc + b < 2 EXP 64 /\ pc + e < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `pc + b = pc + e` ASSUME_TAC THENL
   [SUBGOAL_THEN `word(pc + b) = word(pc + e):int64` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:num) = e` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The postcondition of s2n_negotiate_impl: that of s2n_negotiate            *)
(* (s2n_neg_post) with the memory part of a state inside a call.             *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_post = new_definition
 `s2n_drv_post (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (blocked:int64) (tlsb:int64) (eloc:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (h':H)
    (g:tls_ghost) (g':tls_ghost) (oc:tls_oc) (s:armstate) <=>
    tls_step P cfg fair_r fair_w g g' oc /\
    heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
    ((oc = OcDone \/ oc = OcBlockedRead \/ oc = OcBlockedWrite)
     ==> tls_head_ok P cfg g' /\
         (tls_g_fl g' = [] ==> tls_g_S g' = tls_g_wire P g')) /\
    (oc = OcDone
     ==> read X0 s = word 0 /\ read (memory :> bytes32 blocked) s = word 0 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s /\
         s2n_rel_keys P aeadv ka kl conn (tls_ev_msgs (tls_g_tr g'))
           (tls_g_ss g') s) /\
    (oc = OcBlockedRead
     ==> read X0 s = word 0xffffffff /\
         read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 eloc) s = word 11 /\
         read (memory :> bytes32 blocked) s = word 1 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcBlockedWrite
     ==> read X0 s = word 0xffffffff /\
         read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
         word S2N_ERR_IO_BLOCKED /\
         read (memory :> bytes32 eloc) s = word 11 /\
         read (memory :> bytes32 blocked) s = word 2 /\
         s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
           (tls_g_tr g') (tls_g_rest g') s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h'
           g' s /\
         s2n_srv_heap conn live h' s) /\
    (oc = OcFailed
     ==> read X0 s = word 0xffffffff /\
         ~(read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
           word S2N_ERR_IO_BLOCKED))`;;

(* ------------------------------------------------------------------------- *)
(* The postcondition of s2n_handshake_read_io, for the ghost state g before  *)
(* the record and g' after it.                                               *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a221): the failed outcome of the read and of the message         *)
(* processor (s2n_drv_mp_post below) keeps the configuration: s2n_cfg_ok and *)
(* the block of the configuration live (the deletion of the session after a  *)
(* failed read reads it; nothing on those paths writes it).                  *)

let s2n_drv_rd_post = new_definition
 `s2n_drv_rd_post (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (tlsb:int64) (eloc:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (g:tls_ghost) (g':tls_ghost) (s:armstate) <=>
    ?h'. heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
         (read X0 s = word 0 /\ tls_cont P cfg g g' /\ tls_rd_shape g g' /\
          s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h' g' s \/
          read X0 s = word 0xffffffff /\
          (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
           word S2N_ERR_IO_BLOCKED /\
           read (memory :> bytes32 eloc) s = word 11 /\
           tls_step P cfg fair_r fair_w g g' OcBlockedRead /\
           tls_g_ss g' = tls_g_ss g /\ tls_g_tr g' = tls_g_tr g /\
           tls_g_ri g' = tls_g_ri g /\ tls_g_ro g' = tls_g_ro g /\
           tls_g_S g' = tls_g_S g /\
           s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
             P cfg conn recvf sendf rctx sctx io iol inpf outpf live h' g' s \/
           ~s2n_drv_blocked_type
              (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                    s) /\
           tls_step P cfg fair_r fair_w g g' OcFailed /\
           s2n_cfg_ok pc conn s /\
           MEM (read (memory :> bytes64
                 (word_add conn (word s2n_connection__config))) s,
                s2n_config_size) (live h')))`;;

(* ------------------------------------------------------------------------- *)
(* The postcondition of s2n_handshake_message_process, for the ghost state g *)
(* with the record read (and not processed: u are its unprocessed handshake  *)
(* bytes, the incomplete tail in handshake.io then the fragment in `in`).    *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_mp_post = new_definition
 `s2n_drv_mp_post (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (fair_r:bool) (fair_w:bool) (conn:int64) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (tlsb:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (g:tls_ghost) (u:byte list) (g':tls_ghost) (s:armstate) <=>
    ?h'. heap_repr h' s /\ MEM (conn,s2n_connection_size) (live h') /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g' /\
         (read X0 s = word 0 /\ tls_cont P cfg g g' /\ tls_mp_shape g u g' /\
          s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h' g' s \/
          read X0 s = word 0xffffffff /\
          ~s2n_drv_blocked_type
             (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                   s) /\
          tls_step P cfg fair_r fair_w g g' OcFailed /\
          s2n_cfg_ok pc conn s /\
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
               s2n_config_size) (live h'))`;;

(* ------------------------------------------------------------------------- *)
(* The state inside s2n_handshake_message_process: a record that the driver  *)
(* has read is in the stuffer `in` (the 5 bytes of its header are in         *)
(* header_in, its fragment d, of the length of the record, from the read     *)
(* cursor of `in`), and handshake.io holds the incomplete message hb that    *)
(* the earlier records left: the unprocessed handshake bytes are hb and d.   *)
(* The ghost state has the record in ri (and its bytes in R, nothing in      *)
(* rest) and nothing in flight; its view is tls_view_mid for the bytes u =   *)
(* hb ++ d, and hb is an incomplete message (a complete one is never left in *)
(* handshake.io between two records: the code would not process it). The     *)
(* messages already processed are in tr. At the head of the loop over the    *)
(* messages d is what is left in `in`.                                       *)
(*                                                                           *)
(* What the invariant says of the stuffers beyond the header and the bytes d *)
(* (the review of the first proof attempt: the statement had only irc <= iwc *)
(* and the bytes of d):                                                      *)
(*  - the write cursor of `in` is the length of the content of the last     *)
(*    record read, s2n_rec_len (LAST ri), and ri is not empty               *)
(*    (s2n_drv_in_rec). The contracts of the handlers state the record      *)
(*    consumed at their call (s2n_srv_pending_in_h:                         *)
(*    s2n_srv_record_consumed, the header complete and both cursors of `in` *)
(*    at s2n_rec_len (LAST ri), since the pending input with the header     *)
(*    complete is not the rest of the record); a driver calls a handler as  *)
(*    soon as its message is complete, so the cursors are equal to the      *)
(*    length of the record at that call only if the message ends the        *)
(*    record, and a message followed by more bytes of its record is the     *)
(*    class X9, which leaves through the escape;                            *)
(*  - the stuffer buffer_in has nothing left to read (s2n_drv_buf_in: read  *)
(*    cursor = write cursor): the bytes after the record that the callback  *)
(*    delivered would be in it, and the pending input after the wipe of the *)
(*    record (s2n_srv_pending_in: the unread bytes of buffer_in, once       *)
(*    header_in is empty) would not be empty, which the ghost state says    *)
(*    (rest is empty). It follows from the configuration, in which receive  *)
(*    buffering is off (the bit 5 of the byte                               *)
(*    s2n_connection__recv_buffering is 0: s2n_cfg_ok of toplevel_mem.ml):  *)
(*    the callback is asked for the bytes that the record lacks and no more *)
(*    (s2n_read_full_record_spec.ml);                                       *)
(*  - `in` is not alloced (the bit 0 of its flags byte, at conn + 1748: it  *)
(*    is a view of buffer_in), which the statement of s2n_record_wipe,      *)
(*    called at the end of the call, assumes (s2n_drv_in_rec).              *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_in_rec = new_definition
 `s2n_drv_in_rec (conn:int64) (ri:tls_rec list) (d:byte list)
                 (s:armstate) <=>
    ~(ri = []) /\
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__header_in__write_cursor))) s)
    = 5 /\
    (let idata = read (memory :> bytes64
                   (word_add conn (word s2n_connection__in__blob__data))) s
     and irc = val(read (memory :> bytes32
                   (word_add conn (word s2n_connection__in__read_cursor))) s)
     and iwc = val(read (memory :> bytes32
                   (word_add conn (word s2n_connection__in__write_cursor))) s)
     in irc <= iwc /\
        iwc = s2n_rec_len (LAST ri) /\
        read (memory :> bytelist(word_add idata (word irc),iwc - irc)) s =
        d) /\
    ~bit 0 (read (memory :> bytes8
          (word_add conn (word s2n_connection__in__alloced))) s)`;;

let s2n_drv_buf_in = new_definition
 `s2n_drv_buf_in (conn:int64) (s:armstate) <=>
    read (memory :> bytes32
      (word_add conn (word s2n_connection__buffer_in__read_cursor))) s =
    read (memory :> bytes32
      (word_add conn (word s2n_connection__buffer_in__write_cursor))) s`;;

let s2n_drv_mem_mid = new_definition
 `s2n_drv_mem_mid (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (ri:tls_rec list) (d:byte list)
    (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields_in conn tr s /\
    s2n_drv_in_rec conn ri d s /\
    s2n_drv_buf_in conn s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s`;;

let s2n_drv_inv_mid = new_definition
 `s2n_drv_inv_mid (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims)
    (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
    (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list) (live:H->(int64#num)list)
    (h:H) (g:tls_ghost) (hb:byte list) (d:byte list) (s:armstate) <=>
    tls_g_fl g = [] /\ tls_g_rest g = [] /\ tls_hs_incomplete hb /\
    (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
            (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
            (APPEND hb d) st F) /\
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_drv_mem_mid pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) d s /\
    s2n_srv_hs_in conn hb s /\
    s2n_drv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_heap conn live h s`;;


(* ------------------------------------------------------------------------- *)
(* The hypotheses of the statements on the handlers of the state machine of  *)
(* the server (TOPLEVEL_DESIGN.md, 6.1): the REPAIRED contracts of           *)
(* s2n_hsl_defs.ml (the forms _rep, which the lifts of the committed         *)
(* theorems of the handlers prove: s2n_contracts_discharged_hsfin.ml) for    *)
(* the stack window N of a handler (the window of the caller less its frame) *)
(* and the window cbw of the callbacks: the receive handlers that            *)
(* s2n_handshake_message_process calls through the relocated pointers of the *)
(* state machine (the ClientHello, the client's Finished); the same and the  *)
(* record of the client's change_cipher_spec, which s2n_handshake_read_io    *)
(* hands to s2n_basic_ccs_recv; and, for s2n_negotiate_impl, the send        *)
(* handlers (the HelloRetryRequest, the ServerHello, the                     *)
(* EncryptedExtensions, the Certificate, the CertificateVerify and the       *)
(* Finished) and the change_cipher_spec record of the server. A handler is   *)
(* called from each driver with at least n bytes of stack: n = 130624 is the *)
(* window of s2n_handshake_message_process (130720) less its frame.          *)
(*                                                                           *)
(* THE FOOT. The contract of a message handler has one more parameter, its   *)
(* foot (a predicate of the stack pointer, the allocator state, the ghost    *)
(* state, the body of a received message and the entry state: the hypothesis *)
(* of blindness of that handler, which says what the rest of the invariant   *)
(* does not depend on). The statements of the drivers do not define it: each *)
(* handler has a foot variable ft_* (ft_ch, ft_cfin for the receive          *)
(* handlers; ft_hrr, ft_sh, ft_ee, ft_cert, ft_cv, ft_fin for the send       *)
(* handlers), universally quantified in the statement, and two hypotheses:   *)
(* the contract with that foot and s2n_drv_footok, which says that the foot  *)
(* holds at every state that satisfies the antecedent of the contract (the   *)
(* invariant at the call, the next event of the abstract machine and the     *)
(* state of handshake.io: F1 and F2 of s2n_hsl_defs.ml, and for a receive    *)
(* handler that the message is not an exit message, ~tls_exit_msg of the     *)
(* messages of the trace and of the message: the driver has it from the case *)
(* split on tls_srv_exit at the read of the record, TLS_NO_EXIT_MSG_OF_MID)  *)
(* so that the proof of a driver gets the foot from the facts at the call.   *)
(* The final theorem instantiates ft_* with the foot of the lift of the      *)
(* handler and discharges the two hypotheses with the lift (the lemma        *)
(* S2N_HSL_*_CONTRACT of s2n_contracts_discharged_hsfin.ml) and a lemma that *)
(* the foot holds at those states. The two change_cipher_spec contracts have *)
(* the blindness hypothesis inside (s2n_hsl_blind in the precondition) and   *)
(* no foot parameter.                                                        *)
(*                                                                           *)
(* The numeric antecedent of the lemma of each lift (176 <= sk + n, 112 <=   *)
(* sk + n, 1248 <= n, 1280 <= n for the change_cipher_spec send, the         *)
(* change_cipher_spec receive, the Finished send and the Finished receive;   *)
(* 1360 <= n and 65888 <= sk + n for the ClientHello receive: sk <= 24576   *)
(* comes from the environment, s2n_srv_env_stack) is kept in the conjunct,   *)
(* as the lemmas state it; the handlers whose lifts are not committed yet    *)
(* (the HelloRetryRequest, the ServerHello, the EncryptedExtensions, the     *)
(* Certificate and the CertificateVerify) have none yet.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_drv_footok_send = new_definition
 `s2n_drv_footok_send (off:num) (mt:byte) (sh:bool) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num) (conn:int64)
    (blocked:int64) (io:int64) (iol:num) (eloc:int64) (fair_r:bool)
    (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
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
    (foot:int64->H->tls_ghost->armstate->bool) <=>
    !stackpointer returnaddress (h:H) g (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_g_fl g = [] /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_send_ev mt sh) /\
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read PC s = word(pc + off) /\
     read X30 s = returnaddress /\
     read SP s = stackpointer /\
     read X0 s = conn /\
     read (memory :> bytes(ea,el)) s = ev /\
     heap_repr h s /\
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
       aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
       outpf live h g s /\
     s2n_srv_io_msg conn [mt; word 0; word 0; word 0] s /\
     s2n_hsl_hio_ok conn live h (tls_g_tr g) s
     ==> foot stackpointer h g s`;;

let s2n_drv_footok_recv = new_definition
 `s2n_drv_footok_recv (off:num) (mt:byte) (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num) (conn:int64)
    (blocked:int64) (io:int64) (iol:num) (eloc:int64) (fair_r:bool)
    (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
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
    (foot:int64->H->tls_ghost->byte list->armstate->bool) <=>
    !stackpointer returnaddress (h:H) g body (s:armstate).
     s2n_srv_env_hyp pc imp sk n cbw stackpointer tlsb ea el ev ka kl conn
       blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
         regions
       align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv ao
       aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
       dps xv xo dhv dho rko ro tl tt /\
     P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps /\
     tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev mt) /\
     ~tls_exit_msg P cfg (tls_ev_msgs (tls_g_tr g))
       (tls_handshake (mt,body)) /\
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read PC s = word(pc + off) /\
     read X30 s = returnaddress /\
     read SP s = stackpointer /\
     read X0 s = conn /\
     read (memory :> bytes(ea,el)) s = ev /\
     heap_repr h s /\
     s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv
       aeadv cipv kv P cfg conn recvf sendf rctx sctx io iol inpf
       outpf live h g (tls_handshake (mt,body)) s /\
     s2n_srv_io_body conn body s /\
     s2n_hsl_hio_ok conn live h (tls_g_tr g) s
     ==> foot stackpointer h g body s`;;

let s2n_drv_hyps_mp = new_definition
 `s2n_drv_hyps_mp (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num) (conn:int64)
    (blocked:int64) (io:int64) (iol:num) (eloc:int64) (fair_r:bool)
    (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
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
    (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
    (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool) <=>
    (1360 <= n /\ 65888 <= sk + n ==>
     s2n_hs_recv_contract_rep s2n_establish_session (word 1) n cbw pc imp
       hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
       recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
       alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko
       pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro
       tl tt P cfg ft_ch) /\
    s2n_drv_footok_recv s2n_establish_session (word 1) n cbw pc imp hs12 sm12
      sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft_ch /\
    (1280 <= n ==>
     s2n_hs_recv_contract_rep s2n_tls13_client_finished_recv (word 20) n cbw pc
       imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
       fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr
       live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv
       kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko
       ro tl tt P cfg ft_cfin) /\
    s2n_drv_footok_recv s2n_tls13_client_finished_recv (word 20) n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_cfin`;;

let s2n_drv_hyps_rio = new_definition
 `s2n_drv_hyps_rio (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num) (conn:int64)
    (blocked:int64) (io:int64) (iol:num) (eloc:int64) (fair_r:bool)
    (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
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
    (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
    (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool) <=>
    (1360 <= n /\ 65888 <= sk + n ==>
     s2n_hs_recv_contract_rep s2n_establish_session (word 1) n cbw pc imp
       hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
       recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
       alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko
       pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro
       tl tt P cfg ft_ch) /\
    s2n_drv_footok_recv s2n_establish_session (word 1) n cbw pc imp hs12 sm12
      sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft_ch /\
    (1280 <= n ==>
     s2n_hs_recv_contract_rep s2n_tls13_client_finished_recv (word 20) n cbw pc
       imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
       fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr
       live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv
       kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko
       ro tl tt P cfg ft_cfin) /\
    s2n_drv_footok_recv s2n_tls13_client_finished_recv (word 20) n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_cfin /\
    (112 <= sk + n ==>
     s2n_hs_ccs_recv_contract_rep s2n_basic_ccs_recv n cbw pc imp hs12 sm12 sk
       tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
       rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
       mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
       pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg)`;;

let s2n_drv_hyps_impl = new_definition
 `s2n_drv_hyps_impl (n:num) (cbw:num)
    (pc:num) (imp:string->int64) (hs12:num) (sm12:num) (sk:num) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num) (conn:int64)
    (blocked:int64) (io:int64) (iol:num) (eloc:int64) (fair_r:bool)
    (fair_w:bool) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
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
    (ft_ch:int64->H->tls_ghost->byte list->armstate->bool)
    (ft_cfin:int64->H->tls_ghost->byte list->armstate->bool)
    (ft_hrr:int64->H->tls_ghost->armstate->bool)
    (ft_sh:int64->H->tls_ghost->armstate->bool)
    (ft_ee:int64->H->tls_ghost->armstate->bool)
    (ft_cert:int64->H->tls_ghost->armstate->bool)
    (ft_cv:int64->H->tls_ghost->armstate->bool)
    (ft_fin:int64->H->tls_ghost->armstate->bool) <=>
    (1360 <= n /\ 65888 <= sk + n ==>
     s2n_hs_recv_contract_rep s2n_establish_session (word 1) n cbw pc imp
       hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
       recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
       alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko
       pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro
       tl tt P cfg ft_ch) /\
    s2n_drv_footok_recv s2n_establish_session (word 1) n cbw pc imp hs12 sm12
      sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft_ch /\
    (1280 <= n ==>
     s2n_hs_recv_contract_rep s2n_tls13_client_finished_recv (word 20) n cbw pc
       imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
       fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr
       live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv
       kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko
       ro tl tt P cfg ft_cfin) /\
    s2n_drv_footok_recv s2n_tls13_client_finished_recv (word 20) n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_cfin /\
    (112 <= sk + n ==>
     s2n_hs_ccs_recv_contract_rep s2n_basic_ccs_recv n cbw pc imp hs12 sm12 sk
       tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
       rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
       mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
       pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg) /\
    s2n_hs_send_contract_rep s2n_server_hello_retry_send (word 2) F n cbw pc
      imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
      fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
      alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub
      pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt
      P cfg ft_hrr /\
    s2n_drv_footok_send s2n_server_hello_retry_send (word 2) F n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_hrr /\
    s2n_hs_send_contract_rep s2n_server_hello_send (word 2) T n cbw pc imp hs12
      sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf
      sendf rctx sctx inpf outpf intr regions align heap_repr live alloc free
      mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv
      kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_sh /\
    s2n_drv_footok_send s2n_server_hello_send (word 2) T n cbw pc imp hs12 sm12
      sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft_sh /\
    s2n_hs_send_contract_rep s2n_encrypted_extensions_send (word 8) F n cbw pc
      imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
      fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
      alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub
      pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt
      P cfg ft_ee /\
    s2n_drv_footok_send s2n_encrypted_extensions_send (word 8) F n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_ee /\
    s2n_hs_send_contract_rep s2n_server_cert_send (word 11) F n cbw pc imp hs12
      sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf
      sendf rctx sctx inpf outpf intr regions align heap_repr live alloc free
      mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv
      kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_cert /\
    s2n_drv_footok_send s2n_server_cert_send (word 11) F n cbw pc imp hs12 sm12
      sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf
      rctx sctx inpf outpf intr regions align heap_repr live alloc free mdr mo
      mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss
      pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg ft_cert /\
    s2n_hs_send_contract_rep s2n_tls13_cert_verify_send (word 15) F n cbw pc
      imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
      fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr live
      alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub
      pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt
      P cfg ft_cv /\
    s2n_drv_footok_send s2n_tls13_cert_verify_send (word 15) F n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_cv /\
    (1248 <= n ==>
     s2n_hs_send_contract_rep s2n_tls13_server_finished_send (word 20) F n cbw
       pc imp hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r
       fair_w recvf sendf rctx sctx inpf outpf intr regions align heap_repr
       live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv
       kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko
       ro tl tt P cfg ft_fin) /\
    s2n_drv_footok_send s2n_tls13_server_finished_send (word 20) F n cbw pc imp
      hs12 sm12 sk tlsb ea el ev ka kl conn blocked io iol eloc fair_r fair_w
      recvf sendf rctx sctx inpf outpf intr regions align heap_repr live alloc
      free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh
      ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg
      ft_fin /\
    (176 <= sk + n ==>
     s2n_hs_ccs_send_contract_rep s2n_ccs_send n cbw pc imp hs12 sm12 sk tlsb
       ea el ev ka kl conn blocked io iol eloc fair_r fair_w recvf sendf rctx
       sctx inpf outpf intr regions align heap_repr live alloc free mdr mo mds
       H HL aeadv blkv cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv
       scv mpc ksz sko SIGN dps xv xo dhv dho rko ro tl tt P cfg)`;;
