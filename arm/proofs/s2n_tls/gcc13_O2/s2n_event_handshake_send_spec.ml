(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_event_handshake_send(conn, event) in the image: hands the handshake   *)
(* event at event (a struct s2n_event_handshake, layout below) of the struct *)
(* s2n_connection at conn to the subscriber of its configuration. For a NULL *)
(* conn, a NULL configuration config (the pointer at s2n_connection__config) *)
(* or a NULL event, the error S2N_ERR_NULL is reported (s2n_errno and the    *)
(* debug information are set and s2n_calculate_stacktrace is called) and the *)
(* result is -1. Otherwise the result is 0, and if the subscriber sub (the   *)
(* pointer at s2n_config__subscriber) and the event callback cb (the pointer *)
(* at s2n_config__on_handshake_event) of the configuration are not NULL and  *)
(* the start time start of the event (the 64-bit word at                     *)
(* s2n_event_handshake__handshake_start_ns) is not the value 2^63            *)
(* (0x8000000000000000), cb(conn, sub, event) is called and the start time   *)
(* then becomes 2^63; nothing is done otherwise.                             *)
(*                                                                           *)
(* The callback is called through a pointer, so the statement is generic in  *)
(* it: its behaviour is given by the contract below (in the style of those   *)
(* of contracts.ml), for a callback that is not NULL. The function uses 32   *)
(* bytes of stack for its frame and 256 more for the callback, and writes no *)
(* other memory than the stack, the start time of the event and the region   *)
(* of the callback, and on the error paths s2n-tls's thread-local variables. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_event_handshake, which offsets.ml does not   *)
(* have (from gen_offsets.py with the structure added).                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_event_handshake_size",64;
  "s2n_event_handshake__protocol_version",0;
  "s2n_event_handshake__protocol_version_size",4;
  "s2n_event_handshake__cipher",8;
  "s2n_event_handshake__cipher_size",8;
  "s2n_event_handshake__group",16;
  "s2n_event_handshake__group_size",8;
  "s2n_event_handshake__security_policy_label",24;
  "s2n_event_handshake__security_policy_label_size",8;
  "s2n_event_handshake__handshake_time_ns",32;
  "s2n_event_handshake__handshake_time_ns_size",8;
  "s2n_event_handshake__handshake_start_ns",40;
  "s2n_event_handshake__handshake_start_ns_size",8;
  "s2n_event_handshake__handshake_end_ns",48;
  "s2n_event_handshake__handshake_end_ns_size",8;
  "s2n_event_handshake__error_code",56;
  "s2n_event_handshake__error_code_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_event_handshake_send"; "s2n_connection__config";
   "s2n_config__subscriber"; "s2n_config__on_handshake_event";
   "s2n_connection_size"; "s2n_config_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a handshake event callback at f, using at most n bytes of *)
(* stack: called with a connection conn, a subscriber sub and an event in    *)
(* x0, x1 and x2, it returns (it has no result) having changed only a region *)
(* (fr,frl) of its own (e.g. the data of the subscriber) and n bytes of      *)
(* stack, relying on the region (ea,el) of fixed contents ev (as the         *)
(* contracts of contracts.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_event_handshake_send_callback_contract_gcc13_O2 = new_definition
 `s2n_event_handshake_send_callback_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (ea:int64) (el:num) (ev:num) (fr:int64)
    (frl:num) <=>
  !conn sub event returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; ea,el; fr,frl] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = sub /\ read X2 s = event /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

let S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn event config sub cb start pc returnaddress stackpointer tga tlsb ea
   el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(cb = word 0)
      ==> s2n_event_handshake_send_callback_contract_gcc13_O2 cb 256 pc
            ea el ev fr frl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 288),288))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 32),32))) /\
     (~(event = word 0)
      ==> ALL (nonoverlapping (event,s2n_event_handshake_size))
           [word pc,libs2n_size; word_sub stackpointer (word 288),288])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_event_handshake_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = event /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__subscriber))) s = sub /\
                         read (memory :> bytes64(word_add config
                                (word s2n_config__on_handshake_event))) s =
                         cb)) /\
               (~(event = word 0)
                ==> read (memory :> bytes64(word_add event
                      (word s2n_event_handshake__handshake_start_ns))) s =
                    start) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ config = word 0 \/ event = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add event
                         (word s2n_event_handshake__handshake_start_ns))) s =
                  (if ~(sub = word 0) /\ ~(cb = word 0)
                   then word 0x8000000000000000 else start)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ config = word 0 \/ event = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 288),
                                            288)]
            else if ~(sub = word 0) /\ ~(cb = word 0) /\
                    ~(start = word 0x8000000000000000)
            then MAYCHANGE [memory :> bytes(word_add event
                             (word s2n_event_handshake__handshake_start_ns),
                             8);
                            memory :> bytes(fr,frl);
                            memory :> bytes(word_sub stackpointer (word 288),
                                            288)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 288),
                                            288)]))`;;

let S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
