(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_socket_quickack(conn) in the image: asks for quick acknowledgements   *)
(* on the socket of the struct s2n_connection at conn. With fl the 32-bit    *)
(* word at the start of the structure, whose bit 8 is managed_recv_io (bit 0 *)
(* of the byte 1, s2n_connection__managed_recv_io_bit), and rctx the receive *)
(* IO context at s2n_connection__recv_io_context: if bit 8 of fl is clear    *)
(* the result is 0 and nothing changes. Otherwise, for a NULL rctx the error *)
(* S2N_ERR_NULL is reported; for another, with qb the byte at offset 4 of    *)
(* the context, if bit 0 of qb is clear the function calls setsockopt(fd, 6, *)
(* 12, p, 4) through the PLT (IPPROTO_TCP, TCP_QUICKACK), with fd the 32-bit *)
(* value at offset 0 of the context and p the address of the 32-bit value 1  *)
(* in its stack frame, and if that returns 0 it sets bit 0 of the byte at    *)
(* offset 4; the result is 0. As the contract of setsockopt (that of         *)
(* s2n_socket_write_cork_spec.ml) leaves its result unspecified, the byte is *)
(* then qb with bit 0 set or qb, by a boolean ok (whether setsockopt         *)
(* succeeded). For a NULL conn the error S2N_ERR_NULL is reported too. For   *)
(* an error s2n_errno and the debug information are set,                     *)
(* s2n_calculate_stacktrace is called and the result is -1; s2n-tls's        *)
(* thread-local variables are written only then, so the frame of the         *)
(* statement is conditional. setsockopt may set errno (the 32-bit word at    *)
(* eloc), which is in the frame with the byte of the context. The function   *)
(* uses 48 bytes of stack for its frame.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_cork_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__recv_io_context"; "got_setsockopt"];;

let () =
  if layout "s2n_connection__managed_recv_io" <> 1 ||
     layout "s2n_connection__managed_recv_io_bit" <> 0
  then failwith "s2n_socket_quickack: the bit of managed_recv_io";;

let S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl rctx qb pc returnaddress stackpointer tga sof eloc tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_setsockopt),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (eloc,4)) [word pc,libs2n_size; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48)) /\
     (~(conn = word 0) /\ bit 8 fl /\ ~(rctx = word 0)
      ==> ALL (nonoverlapping (word_add rctx (word 4),1))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            eloc,4])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_socket_quickack) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__recv_io_context))) s =
                    rctx) /\
               (~(conn = word 0) /\ bit 8 fl /\ ~(rctx = word 0)
                ==> read (memory :> bytes8(word_add rctx (word 4))) s = qb) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_setsockopt))) s = sof /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~bit 8 fl then read X0 s = word 0
                else if rctx = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  ?ok. read (memory :> bytes8(word_add rctx (word 4))) s =
                       if ok then word_or qb (word 1) else qb))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if conn = word 0 \/ (bit 8 fl /\ rctx = word 0)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 8 fl
            then MAYCHANGE [memory :> bytes(word_add rctx (word 4),1);
                            memory :> bytes(eloc,4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),
                                            48)]))`;;

let S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
