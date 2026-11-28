(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_in_bytes(conn, stuffer, len) in the image makes the struct       *)
(* s2n_stuffer at stuffer (bdata, size, rc, wc, hwm and fl are the data      *)
(* pointer and the size of its blob, its read and write cursors, its high    *)
(* water mark and the byte of its flags) hold at least len bytes to read,    *)
(* receiving them from the peer of the struct s2n_connection at conn:        *)
(*                                                                           *)
(*  - if len <= wc - rc the result is 0 at once;                             *)
(*  - otherwise it repeats, with errno set to 0 first, a call               *)
(*    s2n_connection_recv_stuffer(stuffer, conn, n) for the n = rc + len -   *)
(*    wc bytes still needed, or, if the flag recv_buffering (bit 21 of the   *)
(*    32-bit word cfl at conn) is set, for the larger of n and the space     *)
(*    size - wc left in the blob; after each call the sign-extended result r *)
(*    is checked by s2n_io_check_read_result (with s2n_atomic_flag_set of    *)
(*    the flag read_closed first when r = 0), and for r > 0 the 64-bit       *)
(*    counter wire_bytes_in is increased by r; it returns 0 once len bytes   *)
(*    are left before the write cursor, and -1 as soon as a call fails.      *)
(*                                                                           *)
(* With the input stream inp st of the receive callback (see                 *)
(* s2n_connection_recv_stuffer_spec.ml, whose contracts are used here), the  *)
(* outcome is: some number m of bytes of the input are received, the first m *)
(* bytes of inp st, written after the old write cursor, which advances by m  *)
(* (the high water mark rising with it), wire_bytes_in increases by m and m  *)
(* bytes are removed from the input; then either len bytes are left to read  *)
(* (wc + m >= rc + len, exactly so without recv_buffering) and the result is *)
(* 0, or the result is -1 with s2n_errno S2N_ERR_CLOSED and read_closed set  *)
(* (the end of the stream), or S2N_ERR_IO_BLOCKED if errno is EAGAIN (11)    *)
(* at the end, or S2N_ERR_IO otherwise (for a failed callback, a NULL        *)
(* callback or bytes that do not fit in a stuffer that is not growable).     *)
(*                                                                           *)
(* The code reads the fields without testing conn and stuffer, so the        *)
(* statement assumes that they are not NULL; it assumes the invariants of a  *)
(* valid stuffer, and covers only the cases where the len bytes fit in the   *)
(* blob (rc + len <= size) or the stuffer is not growable, as for            *)
(* s2n_stuffer_reserve_space. It uses 80 bytes of stack for its frame and    *)
(* 320 more for its callees.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_check_read_result_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_in_bytes"; "s2n_read_in_bytes_loop1"; "s2n_connection__recv";
   "s2n_connection__recv_io_context"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "got_errno_location";
   "plt_errno_location"; "S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED";
   "S2N_ERR_IO"];;

let S2N_READ_IN_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer len bdata size rc wc hwm fl cfl recvf ctx wb rcl st
   pc returnaddress stackpointer tga errf eloc tlsb ea el ev io iol
   inp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     ~(conn = word 0) /\ ~(stuffer = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val size /\
     (val size < val rc + val len ==> ~bit 1 fl) /\
     val bdata + val size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word 400),400))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4] /\
     ALL (nonoverlapping (bdata,val size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 400),400; tlsb,libs2n_tls_size;
          ea,el; eloc,4; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_read_in_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\ read W2 s = len /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val len <= val wc - val rc then read X0 s = word 0
                else
                  ?m. m <= LENGTH(inp st) /\ val wc + m <= val size /\
                      read (memory :> bytelist
                             (word_add bdata (word(val wc)),m)) s =
                      SUB_LIST(0,m) (inp st) /\
                      inp(read (memory :> bytes(io,iol)) s) =
                      SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                      read (memory :> bytes32(word_add stuffer (word 28))) s =
                      word(val wc + m) /\
                      read (memory :> bytes32(word_add stuffer (word 32))) s =
                      word(MAX (val hwm) (val wc + m)) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_in))) s =
                      word_add wb (word m) /\
                      (if val rc + val len <= val wc + m then
                         read X0 s = word 0 /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__read_closed))) s =
                         rcl /\
                         (~bit 21 cfl ==> val wc + m = val rc + val len)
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
           (if val len <= val wc - val rc
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),
                                            80)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 400),
                                            400);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add bdata (word(val wc)),
                                            val size - val wc);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__wire_bytes_in),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)]))`;;

let S2N_READ_IN_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_READ_IN_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
