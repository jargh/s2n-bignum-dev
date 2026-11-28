(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_buffer_in(conn, msz) in the image makes the stuffer buffer_in of *)
(* the struct s2n_connection at conn hold at least msz bytes to read (msz is *)
(* 64-bit, below 2^32), receiving more from the peer if needed (bdata,       *)
(* bsize, brc, bwc, bhwm and bfl are the data pointer and the size of the    *)
(* blob of buffer_in, its read and write cursors, its high water mark and    *)
(* the byte of its flags):                                                   *)
(*                                                                           *)
(*  - s2n_stuffer_resize_if_empty(buffer_in, 16384) does nothing, as         *)
(*    buffer_in has its data (the statement assumes it is not NULL);         *)
(*  - if msz <= bwc - brc the result is 0;                                   *)
(*  - otherwise, s2n_stuffer_shift(buffer_in) would move the unread bytes to *)
(*    the start of the blob if fewer than brc + msz - bwc bytes of room were *)
(*    left after the write cursor; the statement covers only the cases where *)
(*    they are left (brc + msz <= bsize), so that it is not called. Then     *)
(*    s2n_read_in_bytes(conn, buffer_in, msz) receives the bytes (see        *)
(*    s2n_read_in_bytes_spec.ml, whose outcome is restated here: m bytes of  *)
(*    the input written after the write cursor, and the result 0 if then     *)
(*    msz bytes are left to read, -1 otherwise), and the result is 0 if it   *)
(*    returns 0 and -1 otherwise.                                            *)
(*                                                                           *)
(* The input stream is that of the receive callback of the connection, as   *)
(* in s2n_connection_recv_stuffer_spec.ml. The statement assumes the         *)
(* invariants of a valid buffer_in, and, as s2n_read_in_bytes, that the      *)
(* bytes fit (brc + msz <= bsize) or buffer_in is not growable. It uses 48   *)
(* bytes of stack for its frame and 400 more for its callees.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_recv_buffer_in"; "s2n_stuffer_resize_if_empty";
   "s2n_connection_size"; "s2n_connection__recv";
   "s2n_connection__recv_io_context"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark";
   "s2n_connection__buffer_in__alloced"; "got_errno_location";
   "S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"];;

let S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn msz bdata bsize brc bwc bhwm bfl cfl recvf ctx wb rcl st
   pc returnaddress stackpointer tga errf eloc tlsb ea el ev io iol
   inp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(bdata = word 0) /\ val(msz:int64) < 2 EXP 32 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     (val bsize < val brc + val msz ==> ~bit 1 bfl) /\
     (val bwc - val brc < val msz ==> val brc + val msz <= val bsize) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 448),448))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; conn,s2n_connection_size] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 448),448; tlsb,libs2n_tls_size;
          ea,el; eloc,4; io,iol; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_buffer_in) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = msz /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val msz <= val bwc - val brc then read X0 s = word 0
                else
                  ?m. m <= LENGTH(inp st) /\ val bwc + m <= val bsize /\
                      read (memory :> bytelist
                             (word_add bdata (word(val bwc)),m)) s =
                      SUB_LIST(0,m) (inp st) /\
                      inp(read (memory :> bytes(io,iol)) s) =
                      SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__write_cursor))) s =
                      word(val bwc + m) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__high_water_mark)))
                           s =
                      word(MAX (val bhwm) (val bwc + m)) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_in))) s =
                      word_add wb (word m) /\
                      (if val brc + val msz <= val bwc + m then
                         read X0 s = word 0 /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__read_closed))) s =
                         rcl /\
                         (~bit 21 cfl ==> val bwc + m = val brc + val msz)
                       else
                         read X0 s = word 0xffffffff /\
                         (read (memory :> bytes32(word_add conn
                                 (word s2n_connection__read_closed))) s =
                          word 1 /\
                          read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                          word S2N_ERR_CLOSED \/
                          read (memory :> bytes32(word_add conn
                                 (word s2n_connection__read_closed))) s =
                          rcl /\
                          read (memory :> bytes32
                                 (word_add tlsb (word tls_s2n_errno))) s =
                          (if read (memory :> bytes32 eloc) s = word 11
                           then word S2N_ERR_IO_BLOCKED
                           else word S2N_ERR_IO)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if val msz <= val bwc - val brc
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),
                                            96)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 448),
                                            448);
                            memory :> bytes(word_add bdata (word(val bwc)),
                                            val bsize - val bwc);
                            memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in__write_cursor),
                              8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__wire_bytes_in),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)]))`;;

let S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
