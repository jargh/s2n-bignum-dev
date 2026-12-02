(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_advance_message(conn) in the image: moves the handshake of the struct *)
(* s2n_connection at conn (not NULL: it is not tested) to its next message,  *)
(* and corks or uncorks the socket when the writer of the messages changes.  *)
(* With sm, htype, mn and mode the 32-bit state machine, handshake type,     *)
(* message number and mode (s2n_connection__handshake__state_machine,        *)
(* s2n_connection__handshake__handshake_type,                                *)
(* s2n_connection__handshake__message_number, s2n_connection__mode), the     *)
(* message types are those of the row htype of the table of handshakes of    *)
(* the state machine (see s2n_conn_get_current_message_type_spec.ml) and     *)
(* their writers (the byte 2 of their entries: 'C' 67, 'S' 83, ...) those of *)
(* its table of message types: tls13_state_machine (tls13_tables.ml) for sm  *)
(* = 2 and state_machine, the TLS 1.2 one whose 504 bytes are a ghost sm12,  *)
(* otherwise. The connection's own writer is 'C' for a client (mode 1,       *)
(* S2N_CLIENT) and 'S' otherwise. The function                               *)
(*                                                                           *)
(*  - sets the message number to s2n_advance_message_next_gcc13_O2: mn + 2   *)
(*    if sm = 2 and the message at mn + 1 is a change_cipher_spec record     *)
(*    (TLS_CHANGE_CIPHER_SPEC) of the peer (its writer is not the own one),  *)
(*    which is skipped, and mn + 1 otherwise;                                *)
(*                                                                           *)
(*  - calls s2n_socket_quickack(conn) (see its statement for the flags fl,   *)
(*    the receive IO context rctx and the byte qb), and returns -1 if that   *)
(*    fails (S2N_ERR_NULL, for a NULL rctx when bit 8 of fl is set);         *)
(*                                                                           *)
(*  - returns 0 unless corked_io (bit 0 of fl) is set; otherwise it calls    *)
(*    s2n_socket_was_corked(conn) (see its statement for sendf, the send IO  *)
(*    context sctx and the 32-bit value at its offset 8) and returns 0       *)
(*    unless that returns 0 (its error, for a NULL sctx when bit 7 of fl is  *)
(*    set and sendf is not NULL, is ignored, but s2n_errno is set);          *)
(*                                                                           *)
(*  - then, with w the writer of the message at the new message number,      *)
(*    returns 0 if w is 'A' (65) or the writer of the message at mn, and     *)
(*    otherwise calls s2n_connection_is_managed_corked(conn) (whether bits   *)
(*    0 and 7 of fl are set) and, if it returns 1,                           *)
(*    s2n_socket_write_cork(conn) when w is the own writer and               *)
(*    s2n_socket_write_uncork(conn) when it is not                           *)
(*    (s2n_advance_message_cork_call_gcc13_O2 below, 1 and 2, 0 for no       *)
(*    call); the result is -1 if that fails (S2N_ERR_NULL for a NULL sctx)   *)
(*    and 0 otherwise.                                                       *)
(*                                                                           *)
(* The effects of the socket calls (setsockopt) are outside the model, so    *)
(* the postcondition gives the observable ones: the result, the message      *)
(* number, s2n_errno after the errors, and the byte qb of the receive IO     *)
(* context, in which bit 0 may have been set (by a boolean ok, whether       *)
(* setsockopt succeeded in s2n_socket_quickack). The value that              *)
(* s2n_socket_was_corked reads only decides whether a corking call is made,  *)
(* which has no other effect, so the statement does not name it. s2n-tls's   *)
(* thread-local variables are written only for the errors, and that byte     *)
(* only for bit 8 of fl and a rctx that is not NULL, so the frame of the     *)
(* statement is conditional; errno (the 32-bit word at eloc), which          *)
(* setsockopt may set, is in the frame. The statement assumes mn < 30 and    *)
(* htype < 256, so that the entries read are in the row, and for the TLS 1.2 *)
(* machine that the entries at mn and mn + 1 are message types (at most      *)
(* APPLICATION_DATA, 20). The function uses 96 bytes of stack: 48 for its    *)
(* frame and up to 48 for those of the callees.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_quickack_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_was_corked_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_managed_corked_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_cork_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_uncork_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine"; "s2n_connection__mode";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__recv_io_context"; "data_tls13_handshakes";
   "data_tls13_state_machine"; "data_handshakes"; "data_state_machine";
   "TLS_CHANGE_CIPHER_SPEC"; "APPLICATION_DATA"; "got_setsockopt"];;

let () =
  if layout "data_state_machine_size" <> 0x1f8
  then failwith "s2n_advance_message: the size of state_machine";;

(* ------------------------------------------------------------------------- *)
(* The writer of the message type i by the state machine sm (2 for TLS 1.3;  *)
(* sm12 the bytes of the TLS 1.2 table), the connection's own writer by its  *)
(* mode, the message number after k in the row t, and the corking call (0    *)
(* none, 1 s2n_socket_write_cork, 2 s2n_socket_write_uncork) that follows    *)
(* when the connection manages corking and the socket was not corked.        *)
(* ------------------------------------------------------------------------- *)

let s2n_advance_message_writer_gcc13_O2 = new_definition
 `s2n_advance_message_writer_gcc13_O2 (sm:int32) sm12 i =
    if sm = word 2 then tls13_sm_writer_gcc13_O2 i
    else (sm12 DIV 2 EXP (8 * (24 * i + 2))) MOD 2 EXP 8`;;

let s2n_advance_message_own_writer_gcc13_O2 = new_definition
 `s2n_advance_message_own_writer_gcc13_O2 (mode:int32) =
    if mode = word 1 then 67 else 83`;;

let s2n_advance_message_next_gcc13_O2 = new_definition
 `s2n_advance_message_next_gcc13_O2 (sm:int32) (mode:int32) t k =
    if sm = word 2 /\
       ~(tls13_sm_writer_gcc13_O2 (EL (k + 1) (tls13_handshake_row_gcc13_O2 t))
         = s2n_advance_message_own_writer_gcc13_O2 mode) /\
       tls13_sm_record_type_gcc13_O2
         (EL (k + 1) (tls13_handshake_row_gcc13_O2 t)) =
       TLS_CHANGE_CIPHER_SPEC
    then k + 2 else k + 1`;;

let s2n_advance_message_cork_call_gcc13_O2 = new_definition
 `s2n_advance_message_cork_call_gcc13_O2 (sm:int32) hs12 sm12 (mode:int32)
    t k =
    let w = s2n_advance_message_writer_gcc13_O2 sm sm12
              (s2n_conn_message_type_gcc13_O2 sm hs12 t
                (s2n_advance_message_next_gcc13_O2 sm mode t k))
    and w0 = s2n_advance_message_writer_gcc13_O2 sm sm12
               (s2n_conn_message_type_gcc13_O2 sm hs12 t k) in
    if w = 65 \/ w = w0 then 0
    else if w = s2n_advance_message_own_writer_gcc13_O2 mode then 1
    else 2`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The stack frames, the connection and the byte of the       *)
(* receive IO context that may be written must not overlap the writable data *)
(* of the library (the GOT slots, the flag and the tables) or each other.    *)
(* ------------------------------------------------------------------------- *)

let S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sm htype mn mode fl sendf sctx rctx qb hs12 sm12 pc returnaddress
   stackpointer tga sof eloc tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     val htype < 256 /\ val mn < 30 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype) (val mn)
          <= APPLICATION_DATA /\
          s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn + 1) <= APPLICATION_DATA) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; eloc,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 96),96; tlsb,libs2n_tls_size; ea,el;
          eloc,4] /\
     (bit 8 fl /\ ~(rctx = word 0)
      ==> ALL (nonoverlapping (word_add rctx (word 4),1))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            conn,s2n_connection_size; word_sub stackpointer (word 96),96;
            tlsb,libs2n_tls_size; ea,el; eloc,4]) /\
     (bit 0 fl /\ bit 7 fl /\ ~(sendf = word 0) /\ ~(sctx = word 0)
      ==> nonoverlapping (word_add sctx (word 8),4)
                         (word_sub stackpointer (word 96),96))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_advance_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32 conn) s = fl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = sctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = rctx /\
               (bit 8 fl /\ ~(rctx = word 0)
                ==> read (memory :> bytes8(word_add rctx (word 4))) s = qb) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_setsockopt))) s = sof /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               word(s2n_advance_message_next_gcc13_O2 sm mode (val htype)
                     (val mn)) /\
               (if bit 8 fl /\ rctx = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (bit 8 fl
                   ==> ?ok. read (memory :> bytes8(word_add rctx (word 4))) s =
                            if ok then word_or qb (word 1) else qb) /\
                  (if bit 0 fl /\ bit 7 fl /\ sctx = word 0 /\
                      (~(sendf = word 0) \/
                       ~(s2n_advance_message_cork_call_gcc13_O2 sm hs12 sm12
                           mode (val htype) (val mn) = 0))
                   then
                     read X0 s =
                     (if sendf = word 0 then word 0xffffffff else word 0) /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else read X0 s = word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__handshake__message_number),4);
                      memory :> bytes(word_sub stackpointer (word 96),96);
                      memory :> bytes(eloc,4)] ,,
           (if bit 8 fl /\ ~(rctx = word 0)
            then MAYCHANGE [memory :> bytes(word_add rctx (word 4),1)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),
                                            96)]) ,,
           (if bit 8 fl /\ rctx = word 0 \/
               bit 0 fl /\ bit 7 fl /\ sctx = word 0 /\
               (~(sendf = word 0) \/
                ~(s2n_advance_message_cork_call_gcc13_O2 sm hs12 sm12 mode
                    (val htype) (val mn) = 0))
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),
                                            96)]))`;;

let S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
