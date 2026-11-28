(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_socket_was_corked(conn) in the image: whether the socket of the       *)
(* struct s2n_connection at conn was corked, as recorded in its send IO      *)
(* context. With fl the 32-bit word at the start of the structure (bit 7 is  *)
(* managed_send_io, s2n_connection__managed_send_io_bit of the byte 0),      *)
(* sendf the 64-bit send callback at s2n_connection__send and sctx the send  *)
(* IO context at s2n_connection__send_io_context: the result is 0 if bit 7   *)
(* of fl is clear or sendf is NULL; otherwise, for a NULL sctx the error     *)
(* S2N_ERR_NULL is reported, and for another the result is the 32-bit value  *)
(* cv at offset 8 of the context (zero-extended). For a NULL conn the error  *)
(* S2N_ERR_NULL is reported too. For an error s2n_errno and the debug        *)
(* information are set, s2n_calculate_stacktrace is called and the result is *)
(* -1; s2n-tls's thread-local variables are written only then, so the frame  *)
(* of the statement is conditional. The function uses 16 bytes of stack for  *)
(* its frame, which the fields read must not overlap.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__send"; "s2n_connection__send_io_context"];;

let () =
  if layout "s2n_connection__managed_send_io" <> 0 ||
     layout "s2n_connection__managed_send_io_bit" <> 7
  then failwith "s2n_socket_was_corked: the bit of managed_send_io";;

let S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl sendf sctx cv pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16)) /\
     (~(conn = word 0) /\ bit 7 fl /\ ~(sendf = word 0) /\ ~(sctx = word 0)
      ==> nonoverlapping (word_add sctx (word 8),4)
                         (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_socket_was_corked) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__send))) s = sendf /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__send_io_context))) s =
                    sctx) /\
               (~(conn = word 0) /\ bit 7 fl /\ ~(sendf = word 0) /\
                ~(sctx = word 0)
                ==> read (memory :> bytes32(word_add sctx (word 8))) s = cv) /\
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
                else if ~bit 7 fl \/ sendf = word 0 then read X0 s = word 0
                else if sctx = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else read X0 s = word_zx cv))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/
               (bit 7 fl /\ ~(sendf = word 0) /\ sctx = word 0)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
