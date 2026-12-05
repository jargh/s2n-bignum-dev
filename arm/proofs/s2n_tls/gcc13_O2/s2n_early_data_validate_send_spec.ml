(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_validate_send(conn, size) in the image: whether the struct *)
(* s2n_connection at conn may send size bytes of the record it is writing    *)
(* now, as far as early data (0-RTT, RFC 8446, 4.2.10) are concerned. The    *)
(* 32-bit size is in w1.                                                     *)
(*                                                                           *)
(*  - If conn is NULL the error S2N_ERR_NULL is reported and the result is   *)
(*    -1.                                                                    *)
(*  - If the records are not early data (s2n_is_early_data_io, see its       *)
(*    statement and s2n_early_data_io_gcc13_O2, for the message type mt of   *)
(*    the handshake) the result is 0.                                        *)
(*  - Otherwise the connection must expect early data (the flag              *)
(*    early_data_expected, bit 9 of the 32-bit word fl at conn), be a        *)
(*    client (the 32-bit mode at s2n_connection__mode is S2N_CLIENT, 1) and  *)
(*    have requested or had them accepted (the 32-bit state eds at           *)
(*    s2n_connection__early_data_state is S2N_EARLY_DATA_REQUESTED, 1, or    *)
(*    S2N_EARLY_DATA_ACCEPTED, 3: the test is on eds with bit 1 cleared),    *)
(*    and the error S2N_ERR_EARLY_DATA_NOT_ALLOWED is reported (from three   *)
(*    places, for the three conditions) and the result is -1 if one fails.   *)
(*  - Then s2n_connection_get_remaining_early_data_size(conn, &remaining)    *)
(*    computes, in a local variable first set to 0, the amount of early data *)
(*    that may still be sent. The result is -1 if that fails; if the         *)
(*    remaining amount (a 32-bit unsigned number) is less than size, the     *)
(*    error S2N_ERR_MAX_EARLY_DATA_SIZE is reported and the result is -1;    *)
(*    otherwise it is 0.                                                     *)
(*                                                                           *)
(* The statement says what is decided before the call of the function that   *)
(* computes the remaining amount (which is not proved): it is a hypothesis,  *)
(* the contract s2n_edvs_remaining_contract_gcc13_O2 below, of a fixed form: *)
(* for any state, it returns 0 or -1 in w0, having changed only the 32-bit   *)
(* output, the thread-local block and a window of 224 bytes of the stack     *)
(* below its caller (the 48 bytes of its frame, 64 of s2n_connection_get_    *)
(* max_early_data_size and 112 of s2n_array_get); the result of the          *)
(* statement is then 0 or -1 for that last case. The statement assumes the   *)
(* bounds of the indices of the table of handshakes (as the statement of     *)
(* s2n_conn_get_current_message_type), that the connection is apart from the *)
(* stack, and the tables of handshakes (as s2n_early_data_validate_recv_     *)
(* spec.ml). The function uses 48 bytes of stack for its frame and below it  *)
(* the 224 bytes of its callees (32 for s2n_is_early_data_io). The frame has *)
(* the thread-local block only on the paths that report an error or call     *)
(* the function of the remaining amount.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_early_data_io_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_validate_send"; "s2n_is_early_data_io";
   "s2n_connection_get_remaining_early_data_size"; "s2n_connection_size";
   "s2n_connection__mode"; "s2n_connection__early_data_state";
   "libs2n_data"; "libs2n_data_size"; "S2N_CLIENT"; "S2N_ERR_NULL";
   "S2N_ERR_EARLY_DATA_NOT_ALLOWED"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_connection_get_remaining_early_data_size at f for the *)
(* connection conn, using at most n bytes of stack below the stack pointer:  *)
(* called with conn in x0 and the address outp of 4 bytes in x1, it returns  *)
(* 0 or -1 in w0 and may change only those 4 bytes, the thread-local block   *)
(* and the stack window.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_edvs_remaining_contract_gcc13_O2 = new_definition
 `s2n_edvs_remaining_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) <=>
  !outp returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; outp,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; outp,4] /\
     ALL (nonoverlapping (outp,4))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = outp /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 \/ read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(outp,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn size fl mode eds sm htype mn hs12 pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(conn = word 0)
      ==> s2n_edvs_remaining_contract_gcc13_O2
           (word(pc + s2n_connection_get_remaining_early_data_size)) 224 pc
           tga tlsb ea el ev conn) /\
     ALL (nonoverlapping (word_sub stackpointer (word 272),272))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 272),272))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_validate_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = size /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~s2n_early_data_io_gcc13_O2
                          (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn)) fl mode eds then
                  read X0 s = word 0
                else if ~bit 9 fl \/ ~(mode = word S2N_CLIENT) \/
                        ~(eds = word 1 \/ eds = word 3) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_EARLY_DATA_NOT_ALLOWED
                else read X0 s = word 0 \/ read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           (if ~(conn = word 0) /\
               ~s2n_early_data_io_gcc13_O2
                 (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))
                 fl mode eds
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word 272),272)]
            else MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                              (word 272),272)]))`;;

let S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
