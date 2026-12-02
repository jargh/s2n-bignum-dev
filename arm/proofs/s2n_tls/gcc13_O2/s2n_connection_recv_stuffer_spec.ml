(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_recv_stuffer(stuffer, conn, len) in the image receives at  *)
(* most len bytes from the peer of the struct s2n_connection at conn into    *)
(* the struct s2n_stuffer at stuffer (bdata, size, wc, hwm and fl are the    *)
(* data pointer and the size of its blob, its write cursor, its high water   *)
(* mark and the byte of its flags), through the receive callback of the      *)
(* connection (the pointer recvf at s2n_connection__recv, called with the    *)
(* context ctx at s2n_connection__recv_io_context):                          *)
(*                                                                           *)
(*  - if recvf is NULL, the error S2N_ERR_NULL is reported and the result is *)
(*    -1;                                                                    *)
(*  - s2n_stuffer_reserve_space(stuffer, len) checks that the len bytes      *)
(*    after the write cursor fit in the blob (S2N_ERR_NULL for a NULL        *)
(*    stuffer, S2N_ERR_STUFFER_IS_FULL if they do not fit; the result is     *)
(*    then -1);                                                              *)
(*  - with the address of errno from __errno_location, errno is set to 0 and *)
(*    the callback is called as recvf(ctx, bdata + wc, len); while it        *)
(*    returns a negative value with errno EINTR (4), errno is set to 0 and   *)
(*    it is called again; if it returns a negative value with another errno, *)
(*    the error S2N_ERR_RECV_STUFFER_FROM_CONN is reported and the result is *)
(*    -1 (errno keeps the value of the callback);                            *)
(*  - otherwise the callback has returned the number k of the bytes it has   *)
(*    written, s2n_stuffer_skip_write(stuffer, k) advances the write cursor  *)
(*    past them (raising the high water mark), and the result is k.          *)
(*                                                                           *)
(* The callback is called through a pointer, so the statement is generic in  *)
(* it: its behaviour is given by the contract below, about an input stream   *)
(* that is a ghost of the statement. The callback has its own state, the     *)
(* bytes st of a region (io,iol) of memory (e.g. its context and buffers),   *)
(* and inp st is the input that is still to be received in that state. The   *)
(* initial state st is a ghost of the statement, and inp st the input. A     *)
(* call either receives k bytes (at most the length asked for), which are    *)
(* the first k bytes of the input and are removed from it, or fails with a   *)
(* negative result and some errno (EAGAIN when no data is available, EINTR   *)
(* when interrupted, and so on), receiving nothing; k = 0 means the end of   *)
(* the stream. The callback is interrupted only finitely often: a failure    *)
(* with errno EINTR decreases the measure intr of its state, so the retries  *)
(* end. errno is 0 when the callback is called (the function clears it       *)
(* before each call), so that a callback that fails without setting errno    *)
(* (as s2n_socket_read does for a NULL buffer) does not appear interrupted.  *)
(*                                                                           *)
(* The code reads the fields of the connection without testing conn, so the  *)
(* statement assumes that conn is not NULL. It covers only the cases where   *)
(* the bytes fit or the stuffer is not growable, as for                      *)
(* s2n_stuffer_reserve_space, and assumes that the write cursor is at most   *)
(* the size of the blob. It uses 64 bytes of stack for its frame and 256     *)
(* more for its callees (the callback may use 256 bytes).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_recv_stuffer"; "s2n_connection__recv";
   "s2n_connection__recv_io_context"; "got_errno_location";
   "plt_errno_location"; "S2N_ERR_NULL"; "S2N_ERR_STUFFER_IS_FULL";
   "S2N_ERR_RECV_STUFFER_FROM_CONN"];;

(* ------------------------------------------------------------------------- *)
(* The contract of __errno_location of the C library, at f (read from the    *)
(* GOT), in the style of those of contracts.ml: it returns the address eloc  *)
(* of the 32-bit errno of the current thread and changes no memory.          *)
(* ------------------------------------------------------------------------- *)

let s2n_connection_recv_stuffer_errno_location_contract = new_definition
 `s2n_connection_recv_stuffer_errno_location_contract
    (f:int64) (eloc:int64) (ea:int64) (el:num) (ev:num) <=>
    !returnaddress.
        ensures arm
         (\s. read PC s = f /\
              read X30 s = returnaddress /\
              read (memory :> bytes(ea,el)) s = ev)
         (\s. read PC s = returnaddress /\
              read X0 s = eloc)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X30])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of a receive callback at f, with the context ctx, using at   *)
(* most n bytes of stack: called with ctx in x0, a buffer buf in x1 and a    *)
(* 32-bit length len in w2, in a state where its region (io,iol) has the     *)
(* bytes st and errno (the 32-bit word at eloc) is 0, which the caller       *)
(* ensures, it either returns (in w0) a number k of at most len and at most  *)
(* the length of the input inp st, below 2^31, having written the first k    *)
(* bytes of inp st at buf and changed its region so that the rest of the     *)
(* input is the rest of inp st, or returns a negative value, with the input  *)
(* unchanged, and then if errno is EINTR (4) the measure intr of its region  *)
(* has decreased. It may change the bytes of buf, its region, errno,         *)
(* s2n-tls's thread-local variables and n bytes of stack, and may rely on    *)
(* the environment of the error reports, as the functions of the image do    *)
(* (s2n_socket_read_proof.ml shows that s2n_socket_read meets the contract). *)
(* ------------------------------------------------------------------------- *)

let s2n_connection_recv_stuffer_recv_contract_gcc13_O2 = new_definition
 `s2n_connection_recv_stuffer_recv_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (eloc:int64) (ctx:int64) (io:int64) (iol:num)
    (inp:num->byte list) (intr:num->num) <=>
  !buf len st returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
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
          buf,val len] /\
     ALL (nonoverlapping (buf,val len))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               read (memory :> bytes32 eloc) s = word 0 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((?k. k <= val len /\ k <= LENGTH(inp st) /\ k < 2 EXP 31 /\
                     read W0 s = word k /\
                     read (memory :> bytelist(buf,k)) s =
                     SUB_LIST(0,k) (inp st) /\
                     inp(read (memory :> bytes(io,iol)) s) =
                     SUB_LIST(k,LENGTH(inp st) - k) (inp st)) \/
                (bit 31 (read W0 s) /\
                 inp(read (memory :> bytes(io,iol)) s) = inp st /\
                 (read (memory :> bytes32 eloc) s = word 4
                  ==> intr(read (memory :> bytes(io,iol)) s) < intr st))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(buf,val len);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer conn len recvf ctx bdata size wc hwm fl st pc returnaddress
   stackpointer tga errf eloc tlsb ea el ev io iol inp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 320),320))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          word_add conn (word s2n_connection__recv),24] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          word_add conn (word s2n_connection__recv),24] /\
     (~(stuffer = word 0)
      ==> val wc <= val size /\
          (val size < val wc + val len ==> ~bit 1 fl) /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word_sub stackpointer (word 320),320;
            tlsb,libs2n_tls_size; eloc,4; io,iol] /\
          (val wc + val len <= val size
           ==> ALL (nonoverlapping (word_add bdata (word(val wc)),val len))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + got_errno_location),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1;
                 word_sub stackpointer (word 320),320; tlsb,libs2n_tls_size;
                 ea,el; eloc,4; io,iol;
                 word_add conn (word s2n_connection__recv),24; stuffer,40]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_recv_stuffer) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = conn /\ read W2 s = len /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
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
               (if recvf = word 0 \/ stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val size < val wc + val len then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  (?k. k <= val len /\ k <= LENGTH(inp st) /\ k < 2 EXP 31 /\
                       read X0 s = word k /\
                       read (memory :> bytelist
                              (word_add bdata (word(val wc)),k)) s =
                       SUB_LIST(0,k) (inp st) /\
                       read (memory :> bytes32(word_add stuffer (word 28)))
                            s = word(val wc + k) /\
                       read (memory :> bytes32(word_add stuffer (word 32)))
                            s = word(MAX (val hwm) (val wc + k)) /\
                       inp(read (memory :> bytes(io,iol)) s) =
                       SUB_LIST(k,LENGTH(inp st) - k) (inp st)) \/
                  (read X0 s = word 0xffffffff /\
                   read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                   word S2N_ERR_RECV_STUFFER_FROM_CONN /\
                   ~(read (memory :> bytes32 eloc) s = word 4) /\
                   read (memory :> bytes32(word_add stuffer (word 28))) s =
                   wc /\
                   read (memory :> bytes32(word_add stuffer (word 32))) s =
                   hwm /\
                   inp(read (memory :> bytes(io,iol)) s) = inp st)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 320),320);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if recvf = word 0 \/ stuffer = word 0 \/
               val size < val wc + val len
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val len);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)]))`;;

let S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
