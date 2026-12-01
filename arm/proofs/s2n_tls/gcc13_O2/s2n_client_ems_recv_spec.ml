(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_ems_recv(conn, extension) in the image: the recv callback of   *)
(* the extension type for the extended_master_secret extension (RFC 7627, 5) *)
(* of a ClientHello received by a server, for the struct s2n_connection at   *)
(* conn and the data of the extension, the bytes between the read cursor rc  *)
(* and the write cursor wc (the 32-bit fields at 24 and 28) of the struct    *)
(* s2n_stuffer at extension. If conn is NULL, the error S2N_ERR_NULL is      *)
(* reported. Otherwise the data must be empty (RFC 7627, 5.1): if the two    *)
(* cursors differ, the error S2N_ERR_UNSUPPORTED_EXTENSION is reported;      *)
(* otherwise the flag ems_negotiated of the connection (bit 4 of the byte at *)
(* s2n_connection__ems_negotiated, which is 1, i.e. bit 12 of the 32-bit     *)
(* word w at conn) is set, with a load and a store of that word, and the     *)
(* result is 0. For an error the result is -1, after s2n_errno and the debug *)
(* information are set and s2n_calculate_stacktrace is called; s2n-tls's     *)
(* thread-local variables are written only then, and the connection only on  *)
(* success. The function does not test extension for NULL. It uses 16 bytes  *)
(* of stack for its frame.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_ems_recv"; "S2N_ERR_NULL"; "S2N_ERR_UNSUPPORTED_EXTENSION"];;

let () =
  if 8 * layout "s2n_connection__ems_negotiated" +
     layout "s2n_connection__ems_negotiated_bit" <> 12
  then failwith "s2n_client_ems_recv: the bit of the flag";;

let S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension w rc wc pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> ALL (nonoverlapping (conn,4))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16] /\
          nonoverlapping (word_add extension (word 24),8)
                         (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_ems_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = w /\
                    read (memory :> bytes32(word_add extension (word 24))) s =
                    rc /\
                    read (memory :> bytes32(word_add extension (word 28))) s =
                    wc) /\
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
                else if ~(wc = rc) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 conn) s = word_or w (word 4096)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           (if conn = word 0 \/ ~(wc = rc)
            then MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(conn,4);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
