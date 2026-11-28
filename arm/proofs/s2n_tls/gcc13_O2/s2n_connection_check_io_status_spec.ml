(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_check_io_status(conn, status) in the image: whether the    *)
(* struct s2n_connection at conn is open as the 32-bit s2n_io_status status  *)
(* asks: S2N_IO_WRITABLE (0) for writing, S2N_IO_READABLE (1) for reading,   *)
(* S2N_IO_FULL_DUPLEX (2) for both, and S2N_IO_CLOSED (3) for neither, by    *)
(* its flags read_closed and write_closed (the 32-bit words rc and wc at     *)
(* s2n_connection__read_closed and s2n_connection__write_closed, which the   *)
(* function tests with s2n_atomic_flag_test, see its spec). If the protocol  *)
(* version of the connection (the value of                                   *)
(* s2n_connection_get_protocol_version,                                      *)
(* s2n_connection_protocol_version_gcc13_O2 of its spec, from the actual     *)
(* protocol version, the mode and the client and server protocol versions)   *)
(* is above TLS 1.2 (33), the two directions close separately (RFC 8446,     *)
(* 6.1): writable is write_closed clear, readable is read_closed clear, full *)
(* duplex is both clear and closed is both set. Otherwise closing one        *)
(* direction closes the connection: writable, readable and full duplex are   *)
(* both flags clear, and closed is either flag set. The result is 1 if the   *)
(* condition holds and 0 if not (s2n_io_status_gcc13_O2 below), and 0 for    *)
(* other values of status and for a NULL conn (whose fields are not read).   *)
(* The function uses 48 bytes of stack for its frame and writes no other     *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_check_io_status"; "s2n_connection_size";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"];;

(* ------------------------------------------------------------------------- *)
(* Whether the status holds for the flags read closed and write closed, for  *)
(* the protocol version.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_io_status_gcc13_O2 = new_definition
 `s2n_io_status_gcc13_O2 (status:int32) rclosed wclosed (version:byte) <=>
    if val version <= 33 then
      (if val status <= 2 then ~rclosed /\ ~wclosed
       else val status = 3 /\ (rclosed \/ wclosed))
    else if val status = 0 then ~wclosed
    else if val status = 1 then ~rclosed
    else if val status = 2 then ~rclosed /\ ~wclosed
    else val status = 3 /\ rclosed /\ wclosed`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn status rc wc actual mode cv sv pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 48),48)
                    (word pc,libs2n_size) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_check_io_status) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = status /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__read_closed))) s = rc /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__write_closed))) s = wc /\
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
                    sv))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   s2n_io_status_gcc13_O2 status (~(rc = word 0))
                    (~(wc = word 0))
                    (s2n_connection_protocol_version_gcc13_O2
                      actual mode cv sv)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
