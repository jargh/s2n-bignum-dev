(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_send(&s2n_server_supported_versions_extension, conn, out)  *)
(* in the image: the theorem of s2n_extension_send_spec.ml for the extension *)
(* type of the supported_versions extension of a ServerHello (RFC 8446,      *)
(* 4.2.1), the data object data_s2n_server_supported_versions_extension of   *)
(* the library (40 bytes of its RELRO data). Its fields are the IANA value   *)
(* 43 (tls_ext_supported_versions of common/tls13.ml, internal id 11), a     *)
(* response (bit 0 of the byte at s2n_extension_type__is_response set) and   *)
(* no minimum version (0), and, in the slots that the loader relocates, the  *)
(* send callback s2n_server_supported_versions_send and the should_send      *)
(* callback s2n_extension_send_if_tls13_connection; the statement has these  *)
(* contents as preconditions, the pointers as the values that reloc.py       *)
(* gives for the slots (s2n_tls_libs2n_gcc13_O2_relocated of relocs.ml).     *)
(*                                                                           *)
(* So, with the fields of the connection and the stuffer as in               *)
(* s2n_extension_send_spec.ml (and those that                                *)
(* s2n_connection_get_protocol_version reads): for a NULL conn the error     *)
(* S2N_ERR_NULL is reported and the result is -1; if bit 11 of the bitmap of *)
(* the requests received is clear, or if the protocol version of the         *)
(* connection is not above TLS 1.2 (33), nothing is written and the result   *)
(* is 0; otherwise the extension is written as in s2n_extension_send_spec.ml *)
(* (or the errors S2N_ERR_NULL for a NULL out or data pointer of the blob    *)
(* and S2N_ERR_STUFFER_IS_FULL if its 6 bytes do not fit are reported, and   *)
(* the result is -1). The data of the extension is the version that the      *)
(* server selected, tls_supported_versions_server v with v the code 256 *    *)
(* (sv DIV 10) + sv MOD 10 of the server protocol version sv (as in          *)
(* s2n_server_supported_versions_send_spec.ml). The bitmap of the requests   *)
(* sent does not change (a response is not a request).                       *)
(*                                                                           *)
(* The stuffer out is either outside the connection (ins false) or its      *)
(* stuffer handshake.io (ins true), and the bytes of the connection are      *)
(* s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl, as in                    *)
(* s2n_extension_send_spec.ml. The callbacks' extended contracts of          *)
(* s2n_extension_send_spec.ml are proved, from the theorems of the two       *)
(* functions, in s2n_extension_send_supported_versions_proof.ml, for both    *)
(* locations of the stuffer (the send callback only reads the server         *)
(* protocol version of the connection, which is not in the stuffer).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_supported_versions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_if_tls13_connection_spec.ml";;

let () = ignore(layout "s2n_connection__handshake__io");;

let S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out ins cc actual mode cv sv rcv snt bdata bsize rc wc hwm fl
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 336 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          word(pc + data_s2n_server_supported_versions_extension),40;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_server_supported_versions_extension),40;
          ea,el; xa,xl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; xa,xl;
            word(pc + data_s2n_server_supported_versions_extension),40]) /\
     (~(conn = word 0) /\ ~(out = word 0)
      ==> val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          (val bsize < val wc + 6 ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          (if ins
           then out = word_add conn (word s2n_connection__handshake__io)
           else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; xa,xl;
            word(pc + data_s2n_server_supported_versions_extension),40] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; xa,xl;
            word(pc + data_s2n_server_supported_versions_extension),40])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s =
               word(pc + data_s2n_server_supported_versions_extension) /\
               read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes16
                 (word(pc + data_s2n_server_supported_versions_extension)))
                    s = tls_ext_supported_versions /\
               read (memory :> bytes8
                      (word(pc + data_s2n_server_supported_versions_extension +
                            s2n_extension_type__is_response))) s = word 1 /\
               read (memory :> bytes16
                      (word(pc + data_s2n_server_supported_versions_extension +
                            s2n_extension_type__minimum_version))) s =
               word 0 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_server_supported_versions_extension +
                            s2n_extension_type__send))) s =
               word(pc + s2n_server_supported_versions_send) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_server_supported_versions_extension +
                            s2n_extension_type__should_send))) s =
               word(pc + s2n_extension_send_if_tls13_connection) /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               actual /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~ODD(rcv DIV 2 EXP 11) \/
                        ~(33 < val(s2n_connection_protocol_version_gcc13_O2
                                    actual mode cv sv)) then
                  read X0 s = word 0
                else if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 6 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word 6) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 6)) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  word_and fl (word 251) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),6))
                       s =
                  tls_extension(tls_ext_supported_versions,
                                tls_supported_versions_server
                                 (word(256 * (val sv DIV 10) +
                                       val sv MOD 10))) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s = snt))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),336)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if ~ODD(rcv DIV 2 EXP 11) \/
                    ~(33 < val(s2n_connection_protocol_version_gcc13_O2
                                actual mode cv sv))
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),
                                            336)]
            else if out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add out (word 28),9);
                            memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
