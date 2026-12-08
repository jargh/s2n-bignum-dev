(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_flush(conn, blocked) in the image for a connection with no pending    *)
(* warning alert (the byte reader_warning_out of conn is 0): the case of     *)
(* s2n_handshake_message_send for the first record of a handshake and for    *)
(* the change_cipher_spec record, and of the driver. It is the statement of  *)
(* s2n_flush_spec.ml (read its header for what the function does: the bytes  *)
(* p pending in out are sent through the send callback while *blocked is 2,  *)
(* the cursors of out are then rewound, and *blocked becomes 0) for w = 0,   *)
(* with the facts that that statement leaves out: the high water mark of out *)
(* is not changed (ohwm) and, after a failed send, the read cursor of out is *)
(* the old one plus the number m of bytes that have been sent, the write     *)
(* cursor being unchanged. The hypotheses are those of that statement that   *)
(* the function uses without an alert: no crypto parameters, no cipher, no   *)
(* contract for the record writer (it is never called), 384 bytes of stack   *)
(* (64 for the frame, 320 for s2n_connection_send_stuffer and its callback). *)
(* The frame has the read and write cursors of out (8 bytes), the flags word *)
(* of the connection, the counter wire_bytes_out, *blocked, the region of    *)
(* the callback, errno, the stack and the thread-local block; the buffer of  *)
(* out is not written.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_flush"; "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__send_io_context"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "s2n_connection__out__high_water_mark";
   "s2n_connection__reader_warning_out"; "s2n_connection__wire_bytes_out";
   "S2N_ERR_NULL"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"];;

let S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl odata osize orc owc ohwm p wbo sendf ctx st pc
   returnaddress stackpointer tga errf eloc tlsb ea el ev io iol outp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 384 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     ALL (nonoverlapping (word_sub stackpointer (word 384),384))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word 384),384; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; io,iol; eloc,4;
            blocked,4] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 384),384; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; io,iol; eloc,4;
            blocked,4]
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_flush) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s =
               word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st) p /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__high_water_mark))) s =
                   ohwm /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo (word(LENGTH p)) /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes32 conn) s = cfl \/
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32 blocked) s = word 2 /\
                   ?m. m < LENGTH p /\
                       outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st) (SUB_LIST(0,m) p) /\
                       read (memory :> bytes32(word_add conn
                              (word s2n_connection__out__read_cursor))) s =
                       word(val orc + m) /\
                       read (memory :> bytes32(word_add conn
                              (word s2n_connection__out__write_cursor))) s =
                       owc /\
                       read (memory :> bytes32(word_add conn
                              (word s2n_connection__out__high_water_mark)))
                            s = ohwm /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       (if read (memory :> bytes32 eloc) s = word 11
                        then word S2N_ERR_IO_BLOCKED
                        else word S2N_ERR_IO))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 384),
                                            384);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 384),
                                            384);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),8);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)]))`;;

let () =
  if frees S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_IOW_FLUSH_..._STMT: free variables";;

let S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
