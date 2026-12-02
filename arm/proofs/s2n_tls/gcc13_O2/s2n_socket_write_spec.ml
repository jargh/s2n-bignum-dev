(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_socket_write(ctx, buf, len) in the image: the default send callback   *)
(* of a connection (of the form of                                           *)
(* s2n_connection_send_stuffer_send_contract_gcc13_O2, see                   *)
(* s2n_connection_send_stuffer_spec.ml), for the struct                      *)
(* s2n_socket_write_io_context at ctx, whose 32-bit word fd at offset 0 is   *)
(* the file descriptor of the socket; data are the len bytes at buf:         *)
(*                                                                           *)
(*  - for a NULL ctx or a NULL buf, the error S2N_ERR_NULL is reported and   *)
(*    the result is -1;                                                      *)
(*  - for a negative fd, errno is set to EBADF (9), the error S2N_ERR_BAD_FD *)
(*    is reported and the result is -1;                                      *)
(*  - otherwise write(fd, buf, len) of the C library is called through the   *)
(*    PLT (with len zero-extended to 64 bits), and its result is the result  *)
(*    of the function (if it were not a 32-bit int, the error S2N_ERR_SAFETY *)
(*    would be reported, but the contract of write below excludes that).     *)
(*                                                                           *)
(* The reports of errors set s2n_errno and the debug information and call    *)
(* s2n_calculate_stacktrace; they change neither errno (except for EBADF)    *)
(* nor the state of the files, so the frame of the statement is              *)
(* conditional. The context is only read. The result is an int in w0 (after  *)
(* write, the upper half of x0 is that of write's ssize_t result). The       *)
(* function uses 16 bytes of stack.                                          *)
(*                                                                           *)
(* The contract of write is below; that of __errno_location is the one of    *)
(* s2n_connection_recv_stuffer_spec.ml. The fields of the context are not in *)
(* offsets.ml and are installed here (from the probe of gen_offsets.py).     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;

install_layout
 ["s2n_socket_write_io_context_size",12;
  "s2n_socket_write_io_context__fd",0];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_socket_write"; "got_write"; "plt_write"; "got_errno_location";
   "S2N_ERR_NULL"; "S2N_ERR_BAD_FD"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The contract of write(fd, buf, cnt) of the C library at f, in the style   *)
(* of ../contracts.ml. As for read (s2n_socket_read_spec.ml), the state of   *)
(* the files of the process is represented by the bytes kst of a region      *)
(* (ks,ksl): outp fd kst is the output written so far to the file descriptor *)
(* fd (the 32-bit int in w0), and intr fd kst a measure of the interruptions *)
(* to come. A call with the cnt bytes data at buf either returns (in x0) a   *)
(* number k of bytes, at most cnt and below 2^31 (Linux transfers at most    *)
(* 0x7ffff000 bytes in one call), and at least 1 if cnt is not 0, having     *)
(* appended the first k bytes of data to the output, or returns -1 with      *)
(* errno (the 32-bit word at eloc) set and the output unchanged; it is       *)
(* interrupted only finitely often: when errno is EINTR (4), the measure has *)
(* decreased. It may change only the region and errno, which must not        *)
(* overlap each other or the region (ea,el) of its code and data.            *)
(* ------------------------------------------------------------------------- *)

let s2n_socket_write_write_contract = new_definition
 `s2n_socket_write_write_contract (f:int64) (eloc:int64) (ea:int64) (el:num)
    (ev:num) (ks:int64) (ksl:num) (outp:int32->num->byte list)
    (intr:int32->num->num) <=>
    !fd buf cnt data kst returnaddress.
        LENGTH data = val cnt /\
        ALL (nonoverlapping (ks,ksl)) [ea,el; eloc,4] /\
        nonoverlapping (eloc,4) (ea,el)
        ==> ensures arm
             (\s. read PC s = f /\
                  read X30 s = returnaddress /\
                  read W0 s = fd /\ read X1 s = buf /\ read X2 s = cnt /\
                  read (memory :> bytelist(buf,val cnt)) s = data /\
                  read (memory :> bytes(ks,ksl)) s = kst /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  ((?k. k <= val cnt /\ k < 2 EXP 31 /\
                        (~(val cnt = 0) ==> ~(k = 0)) /\
                        read X0 s = word k /\
                        outp fd (read (memory :> bytes(ks,ksl)) s) =
                        APPEND (outp fd kst) (SUB_LIST(0,k) data)) \/
                   (read X0 s = word 0xffffffffffffffff /\
                    outp fd (read (memory :> bytes(ks,ksl)) s) = outp fd kst /\
                    (read (memory :> bytes32 eloc) s = word 4
                     ==> intr fd (read (memory :> bytes(ks,ksl)) s) <
                         intr fd kst))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(ks,ksl);
                         memory :> bytes(eloc,4)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement. errno is e0 on entry.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ctx buf len fd data e0 kst pc returnaddress stackpointer tga errf wrf eloc
   tlsb ea el ev ks ksl outp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     s2n_socket_write_write_contract wrf eloc ea el ev ks ksl outp intr /\
     LENGTH data = val len /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_write),8; word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; ks,ksl; buf,val len] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          ks,ksl] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ks,ksl] /\
     ALL (nonoverlapping (ks,ksl)) [word pc,libs2n_size; ea,el] /\
     (~(ctx = word 0)
      ==> ALL (nonoverlapping (ctx,s2n_socket_write_io_context_size))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16;
            tlsb,libs2n_tls_size; eloc,4; ks,ksl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_socket_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ctx /\ read X1 s = buf /\ read W2 s = len /\
               (~(ctx = word 0) ==> read (memory :> bytes32 ctx) s = fd) /\
               read (memory :> bytelist(buf,val len)) s = data /\
               read (memory :> bytes32 eloc) s = e0 /\
               read (memory :> bytes(ks,ksl)) s = kst /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_write))) s = wrf /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (~(ctx = word 0) ==> read (memory :> bytes32 ctx) s = fd) /\
               (if ctx = word 0 \/ buf = word 0 then
                  read W0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes32 eloc) s = e0 /\
                  read (memory :> bytes(ks,ksl)) s = kst
                else if bit 31 fd then
                  read W0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_FD /\
                  read (memory :> bytes32 eloc) s = word 9 /\
                  read (memory :> bytes(ks,ksl)) s = kst
                else
                  (?k. k <= val len /\ k < 2 EXP 31 /\
                       (~(len = word 0) ==> ~(k = 0)) /\
                       read W0 s = word k /\
                       outp fd (read (memory :> bytes(ks,ksl)) s) =
                       APPEND (outp fd kst) (SUB_LIST(0,k) data)) \/
                  (read W0 s = word 0xffffffff /\
                   outp fd (read (memory :> bytes(ks,ksl)) s) = outp fd kst /\
                   (read (memory :> bytes32 eloc) s = word 4
                    ==> intr fd (read (memory :> bytes(ks,ksl)) s) <
                        intr fd kst))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if ctx = word 0 \/ buf = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 31 fd
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(eloc,4)]
            else MAYCHANGE [memory :> bytes(ks,ksl);
                            memory :> bytes(eloc,4)]))`;;

let S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
