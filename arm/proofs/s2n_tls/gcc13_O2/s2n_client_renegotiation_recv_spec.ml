(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_renegotiation_recv(conn, extension) in the image: the recv     *)
(* callback of the extension type for the renegotiation_info extension (RFC  *)
(* 5746) of a ClientHello received by a server, for the struct               *)
(* s2n_connection at conn and the data of the extension, the bytes between   *)
(* the read cursor rc and the write cursor wc of the struct s2n_stuffer at   *)
(* extension (as in s2n_stuffer_read_uint8_spec.ml): a vector of bytes with  *)
(* a length of 1 byte (the renegotiated_connection). The result is 0 or -1.  *)
(*                                                                           *)
(* If the handshake is not a renegotiation (s2n_handshake_is_renegotiation:  *)
(* the bit 3 of the byte rnb at s2n_connection__handshake__renegotiation is  *)
(* clear), the vector must be empty (RFC 5746, 3.4): the length byte is read *)
(* with s2n_stuffer_read_uint8 (S2N_ERR_STUFFER_OUT_OF_DATA if no byte is    *)
(* left), and if the data have more than that byte, or it is not 0, the     *)
(* error S2N_ERR_NON_EMPTY_RENEGOTIATION_INFO is reported and the result is  *)
(* -1; otherwise the flag secure_renegotiation (bit 3 of the 32-bit word w   *)
(* at the start of the connection) is set and the result is 0.              *)
(*                                                                           *)
(* For a renegotiation (RFC 5746, 3.7), the function is for s2n-tls's unit   *)
(* tests only: if the byte ut at data_s2n_in_unit_test_value (s2n_in_unit_   *)
(* test, 0 in a library loaded by a program) has bit 0 clear the error       *)
(* S2N_ERR_NOT_IN_UNIT_TEST is reported. In them, if the flag                *)
(* secure_renegotiation is not set (bit 3 of w) the error                    *)
(* S2N_ERR_NO_RENEGOTIATION is reported; if the length flen (the byte at     *)
(* s2n_connection__handshake__finished_len) of the Finished message that the *)
(* client sent (the bytes at s2n_connection__handshake__client_finished) is  *)
(* 0 the error S2N_ERR_SAFETY; otherwise the length byte u8 is read          *)
(* (S2N_ERR_STUFFER_OUT_OF_DATA if no byte is left), which must be flen (the *)
(* error S2N_ERR_BAD_MESSAGE otherwise); the u8 bytes after it are taken     *)
(* with s2n_stuffer_raw_read (if fewer are left the call gives NULL, and the *)
(* function reports the error S2N_ERR_NULL for that)                         *)
(* and must be the same as the u8 bytes at client_finished, compared by      *)
(* s2n_constant_time_equals (the lists la and lb), and there must be no      *)
(* data after them: for each failure the error S2N_ERR_BAD_MESSAGE. On      *)
(* success the connection is not changed. The result is -1 for each error.   *)
(*                                                                           *)
(* The function writes only the word w (on success of the first case), the   *)
(* cursor and flags of the stuffer, and, for the errors, s2n-tls's thread-   *)
(* local variables. The statement assumes that conn, the stuffer and its     *)
(* data are not NULL, that the address of the Finished message in the        *)
(* connection (conn + 1977) is not NULL, the invariants of a valid stuffer,  *)
(* that the stack does not contain the address 0 (the range word 0,1 among   *)
(* those disjoint from it), that the connection does not overlap the         *)
(* stuffer, its data, the stack and s2n-tls's thread-local variables, and    *)
(* that its first word does not overlap the image, the GOT slots, the flag   *)
(* of the stack traces and the environment (ea,el). It uses 64 bytes of      *)
(* stack for its frame and 80 more for its callees.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_renegotiation_recv"; "s2n_connection_size";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__finished_len";
   "s2n_connection__handshake__client_finished";
   "data_s2n_in_unit_test_value"; "S2N_ERR_STUFFER_OUT_OF_DATA";
   "S2N_ERR_NON_EMPTY_RENEGOTIATION_INFO"; "S2N_ERR_NOT_IN_UNIT_TEST";
   "S2N_ERR_NO_RENEGOTIATION"; "S2N_ERR_SAFETY"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_NULL"];;

let () = assert (layout "s2n_connection__handshake__finished_len" = 2025 &&
                 layout "s2n_connection__handshake__client_finished" = 1977 &&
                 layout "s2n_connection__secure_renegotiation" = 0 &&
                 layout "s2n_connection__secure_renegotiation_bit" = 3 &&
                 layout "s2n_connection__handshake__renegotiation_bit" = 3);;

(* The case of the first test of the body: the data of the extension (as the *)
(* length byte, its value u8, and the bytes after it, for a renegotiation)   *)
(* determine the results below.                                              *)

let S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stuffer bdata bsize rc wc fl w rnb flen ut u8 la lb pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ ~(word_add conn (word 1977):int64 = word 0) /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_in_unit_test_value),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_renegotiation_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes32 conn) s = w /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__handshake__renegotiation))) s = rnb /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__handshake__finished_len))) s = flen /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = ut /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes8(word_add bdata (word(val rc)))) s =
               u8 /\
               (bit s2n_connection__handshake__renegotiation_bit rnb /\
                bit 0 ut /\ bit 3 w /\ ~(flen = word 0) /\
                ~(val wc < val rc + 1) /\ u8 = flen /\
                ~(val wc < val rc + 1 + val u8)
                ==> read (memory :> bytelist(word_add bdata
                      (word(val rc + 1)),val u8)) s = la /\
                    read (memory :> bytelist(word_add conn
                      (word s2n_connection__handshake__client_finished),
                      val u8)) s = lb) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~bit s2n_connection__handshake__renegotiation_bit rnb then
                  (if val wc < val rc + 1 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                       (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_STUFFER_OUT_OF_DATA /\
                     read (memory :> bytes32 conn) s = w
                   else if ~(val wc = val rc + 1) \/ ~(u8 = word 0) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                       (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NON_EMPTY_RENEGOTIATION_INFO /\
                     read (memory :> bytes32 conn) s = w
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes32 conn) s = word_or w (word 8))
                else if ~bit 0 ut then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NOT_IN_UNIT_TEST /\
                  read (memory :> bytes32 conn) s = w
                else if ~bit 3 w then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NO_RENEGOTIATION /\
                  read (memory :> bytes32 conn) s = w
                else if flen = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes32 conn) s = w
                else if val wc < val rc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA /\
                  read (memory :> bytes32 conn) s = w
                else if ~(u8 = flen) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  read (memory :> bytes32 conn) s = w
                else if val wc < val rc + 1 + val u8 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes32 conn) s = w
                else if ~(la = lb) \/ ~(val wc = val rc + 1 + val u8) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE /\
                  read (memory :> bytes32 conn) s = w
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 conn) s = w))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(conn,4);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(word_add stuffer (word 36),1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 144),
                                      144)])`;;

let S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* What the function computes, as the parameters of the recv contract of     *)
(* s2n_extension_recv_spec.ml (s2n_contracts_discharged_kexrecv.ml): from    *)
(* the byte rnb of the renegotiation flag, the length byte flen and the      *)
(* first n bytes of the finished message of the client (the bytes of the     *)
(* connection from 1977) lb, the word w, the byte ut of the unit tests and   *)
(* the data d of the extension, the success and the error code (the first    *)
(* result), and the word that the function leaves in the first 4 bytes of    *)
(* the connection.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_client_renegotiation_recv_finished_gcc13_O2 = new_definition
 `s2n_client_renegotiation_recv_finished_gcc13_O2 (cc:num) (n:num) =
  bytelist_of_num n
   ((cc DIV 2 EXP (8 * s2n_connection__handshake__client_finished))
    MOD 2 EXP (8 * n))`;;

let s2n_client_renegotiation_recv_result_gcc13_O2 = new_definition
 `s2n_client_renegotiation_recv_result_gcc13_O2
    (rnb:byte) (flen:byte) (w:int32) (ut:byte) (lb:byte list)
    (d:byte list) =
  if ~bit s2n_connection__handshake__renegotiation_bit rnb then
    (if LENGTH d < 1 then (F,S2N_ERR_STUFFER_OUT_OF_DATA)
     else if ~(LENGTH d = 1) \/ ~(HD d = word 0)
          then (F,S2N_ERR_NON_EMPTY_RENEGOTIATION_INFO)
     else (T,0))
  else if ~bit 0 ut then (F,S2N_ERR_NOT_IN_UNIT_TEST)
  else if ~bit 3 w then (F,S2N_ERR_NO_RENEGOTIATION)
  else if flen = word 0 then (F,S2N_ERR_SAFETY)
  else if LENGTH d < 1 then (F,S2N_ERR_STUFFER_OUT_OF_DATA)
  else if ~(HD d = flen) then (F,S2N_ERR_BAD_MESSAGE)
  else if LENGTH d < 1 + val flen then (F,S2N_ERR_NULL)
  else if ~(SUB_LIST(1,val flen) d = lb) \/ ~(LENGTH d = 1 + val flen)
       then (F,S2N_ERR_BAD_MESSAGE)
  else (T,0)`;;

let s2n_client_renegotiation_recv_word_gcc13_O2 = new_definition
 `s2n_client_renegotiation_recv_word_gcc13_O2
    (rnb:byte) (w:int32) (d:byte list) =
  if ~bit s2n_connection__handshake__renegotiation_bit rnb /\
     LENGTH d = 1 /\ HD d = word 0
  then word_or w (word 8) else w`;;
