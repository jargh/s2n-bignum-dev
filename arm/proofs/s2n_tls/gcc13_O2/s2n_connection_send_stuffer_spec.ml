(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_send_stuffer(stuffer, conn, len) in the image sends at     *)
(* most len bytes from the struct s2n_stuffer at stuffer (bdata, rc and wc   *)
(* are the data pointer of its blob and its read and write cursors, and x    *)
(* the len bytes at its read cursor) to the peer of the struct               *)
(* s2n_connection at conn, through the send callback of the connection (the  *)
(* pointer sendf at s2n_connection__send, called with the context ctx at     *)
(* s2n_connection__send_io_context):                                         *)
(*                                                                           *)
(*  - if conn or sendf is NULL, the error S2N_ERR_NULL is reported and the   *)
(*    result is -1;                                                          *)
(*  - if the flag write_fd_broken of the connection (bit 6 of its first      *)
(*    32-bit word cfl) is set, the error S2N_ERR_SEND_STUFFER_TO_CONN is     *)
(*    reported and the result is -1;                                         *)
(*  - if fewer than len bytes are left to read in the stuffer, the error     *)
(*    S2N_ERR_STUFFER_OUT_OF_DATA is reported and the result is -1;          *)
(*  - with the address of errno from __errno_location, errno is set to 0 and *)
(*    the callback is called as sendf(ctx, bdata + rc, len); while it        *)
(*    returns a negative value with errno EINTR (4), errno is set to 0 and   *)
(*    it is called again (through the pointer, read again); if it returns a  *)
(*    negative value with another errno, write_fd_broken is set if errno is  *)
(*    EPIPE (32), the error S2N_ERR_SEND_STUFFER_TO_CONN is reported and the *)
(*    result is -1 (errno keeps the value of the callback);                  *)
(*  - otherwise the callback has returned the number k of the bytes it has   *)
(*    sent, s2n_stuffer_skip_read(stuffer, k) advances the read cursor past  *)
(*    them, and the result is k.                                             *)
(*                                                                           *)
(* The callback is called through a pointer, so the statement is generic in  *)
(* it: its behaviour is given by the contract below, about an output stream  *)
(* that is a ghost of the statement, as in                                   *)
(* s2n_connection_recv_stuffer_spec.ml for the receive callback. The         *)
(* callback has its own state, the bytes st of a region (io,iol) of memory,  *)
(* and outp st is the output that it has sent in that state. A call either   *)
(* sends k bytes (at most the length asked for), the first k bytes of its    *)
(* buffer, which are appended to the output, or fails with a negative result *)
(* and some errno (EAGAIN when it would block, EINTR when interrupted, EPIPE *)
(* when the peer has closed, and so on), sending nothing. It makes progress: *)
(* it sends at least one byte when asked for some (a callback that returned  *)
(* 0 would make s2n_flush loop for ever), and it is interrupted only         *)
(* finitely often: a failure with errno EINTR decreases the measure intr of  *)
(* its state, so the retries end. errno is 0 when the callback is called     *)
(* (the function clears it before each call), so that a callback that fails  *)
(* without setting errno (as s2n_socket_write does for a NULL buffer) does   *)
(* not appear interrupted.                                                   *)
(*                                                                           *)
(* The code reads the cursors of the stuffer without testing it, so the      *)
(* statement assumes that stuffer is not NULL, and it assumes that the read  *)
(* cursor is at most the write cursor. It uses 64 bytes of stack for its     *)
(* frame and 256 more for its callees (the callback may use 256 bytes).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_send_stuffer"; "s2n_connection_send_stuffer_loop1";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "got_errno_location"; "plt_errno_location"; "S2N_ERR_NULL";
   "S2N_ERR_SEND_STUFFER_TO_CONN"; "S2N_ERR_STUFFER_OUT_OF_DATA"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a send callback at f, with the context ctx, using at most *)
(* n bytes of stack: called with ctx in x0, a buffer buf in x1 holding the   *)
(* bytes data and a 32-bit length len (the length of data) in w2, in a state *)
(* where its region (io,iol) has the bytes st and errno (the 32-bit word at  *)
(* eloc) is 0, which the caller ensures, it either returns (in w0) a number  *)
(* k of at most len, below 2^31 and not 0 if len is not 0, having appended   *)
(* the first k bytes of data to its output, or returns a negative value,     *)
(* with the output unchanged, and then if errno is EINTR (4) the measure     *)
(* intr of its region has decreased. It may change its region, errno,        *)
(* s2n-tls's thread-local variables and n bytes of stack, and may rely on    *)
(* the environment of the error reports, as the functions of the image do    *)
(* (s2n_socket_write_proof.ml shows that s2n_socket_write meets the          *)
(* contract).                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_connection_send_stuffer_send_contract_gcc13_O2 = new_definition
 `s2n_connection_send_stuffer_send_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (outp:num->byte list) (intr:num->num) <=>
  !buf len data st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     LENGTH data = val len /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          eloc,4; io,iol; buf,val len] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          io,iol; buf,val len] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          buf,val len]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytelist(buf,val len)) s = data /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k < 2 EXP 31 /\
                     (~(len = word 0) ==> ~(k = 0)) /\
                     read W0 s = word k /\
                     outp(read (memory :> bytes(io,iol)) s) =
                     APPEND (outp st) (SUB_LIST(0,k) data)) \/
                (bit 31 (read W0 s) /\
                 outp(read (memory :> bytes(io,iol)) s) = outp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer conn len sendf ctx cfl bdata rc wc x st pc returnaddress
   stackpointer tga errf eloc tlsb ea el ev io iol outp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     ~(stuffer = word 0) /\ val rc <= val wc /\ LENGTH x = val len /\
     ALL (nonoverlapping (word_sub stackpointer (word 320),320))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__send),24; conn,4;
          stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__send),24; conn,4] /\
     ALL (nonoverlapping (conn,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (val len <= val wc - val rc
      ==> ALL (nonoverlapping (word_add bdata (word(val rc)),val len))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_errno_location),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 320),320; tlsb,libs2n_tls_size;
            ea,el; eloc,4; io,iol])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_send_stuffer) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = conn /\ read W2 s = len /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val len)) s = x /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sendf = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 6 cfl then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SEND_STUFFER_TO_CONN
                else if val wc - val rc < val len then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  (?k. k <= val len /\ k < 2 EXP 31 /\
                       (~(len = word 0) ==> ~(k = 0)) /\
                       read X0 s = word k /\
                       read (memory :> bytes32(word_add stuffer (word 24)))
                            s = word(val rc + k) /\
                       read (memory :> bytes32 conn) s = cfl /\
                       outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st) (SUB_LIST(0,k) x)) \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_SEND_STUFFER_TO_CONN /\
                   ~(read (memory :> bytes32 eloc) s = word 4) /\
                   read (memory :> bytes32(word_add stuffer (word 24))) s =
                   rc /\
                   read (memory :> bytes32 conn) s =
                   (if read (memory :> bytes32 eloc) s = word 32
                    then word_or cfl (word 64) else cfl) /\
                   outp(read (memory :> bytes(io,iol)) s) = outp st)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 320),320);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if conn = word 0 \/ sendf = word 0 \/ bit 6 cfl \/
               val wc - val rc < val len
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(conn,4)]))`;;

let S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
