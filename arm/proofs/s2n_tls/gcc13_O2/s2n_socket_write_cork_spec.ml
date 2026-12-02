(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_socket_write_cork(conn) in the image: corks the socket of the struct  *)
(* s2n_connection at conn. With sctx the send IO context at                  *)
(* s2n_connection__send_io_context, it calls setsockopt(fd, 6, 3, p, 4)      *)
(* through the PLT (IPPROTO_TCP, TCP_CORK), with fd the 32-bit value at      *)
(* offset 0 of the context and p the address of the 32-bit value 1 in its    *)
(* stack frame, ignores the result and returns 0. For a NULL conn or a NULL  *)
(* sctx the error S2N_ERR_NULL is reported (s2n_errno and the debug          *)
(* information are set, s2n_calculate_stacktrace is called) and the result   *)
(* is -1; s2n-tls's thread-local variables are written only then, so the     *)
(* frame of the statement is conditional. The function uses 32 bytes of      *)
(* stack for its frame. setsockopt may set errno (the 32-bit word at eloc),  *)
(* which is then in the frame too.                                           *)
(*                                                                           *)
(* The contract of setsockopt is below; the specs of s2n_socket_write_uncork *)
(* and s2n_socket_quickack use it too.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__send_io_context"; "got_setsockopt"];;

(* ------------------------------------------------------------------------- *)
(* The contract of setsockopt(fd, level, optname, optval, optlen), in the    *)
(* style of ../contracts.ml: it sets an option of the socket fd, whose state *)
(* is outside the model, from the optlen bytes at optval. So the contract    *)
(* only says that it returns, with an int result in w0 that is not specified *)
(* (0 for success, -1 for failure), and that it changes no memory but errno  *)
(* (the 32-bit word at eloc, outside the region (ea,el)), which it sets when *)
(* it fails.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_socket_write_cork_setsockopt_contract = new_definition
 `s2n_socket_write_cork_setsockopt_contract
    (f:int64) (eloc:int64) (ea:int64) (el:num) (ev:num) <=>
    !fd level optname optval optlen returnaddress.
        nonoverlapping (eloc,4) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [fd; level; optname; optval; optlen] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(eloc,4)])`;;

let S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sctx pc returnaddress stackpointer tga sof eloc tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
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
                         (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_socket_write_cork) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__send_io_context))) s =
                    sctx) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_setsockopt))) s = sof /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sctx = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if conn = word 0 \/ sctx = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(eloc,4)]))`;;

let S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
