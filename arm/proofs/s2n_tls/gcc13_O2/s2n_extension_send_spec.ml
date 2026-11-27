(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_send(ext, conn, out) in the image writes one extension      *)
(* (RFC 8446, 4.2) of the extension type at ext, the struct                  *)
(* s2n_extension_type (40 bytes: the 16-bit IANA value at 0, the is_response *)
(* flag in bit 0 of the byte at 2, the 16-bit minimum version at 4 and the   *)
(* pointers to the callbacks send, recv, should_send and if_missing at 8,    *)
(* 16, 24 and 32), for the struct s2n_connection at conn, to the struct      *)
(* s2n_stuffer at out (its fields as in s2n_stuffer_write_bytes_spec.ml).    *)
(*                                                                           *)
(* If ext, its should_send or send pointer, or conn is NULL, the error       *)
(* S2N_ERR_NULL is reported and the result is -1. The internal id of the     *)
(* extension is computed as s2n_extension_supported_iana_value_to_id does it *)
(* (inlined), s2n_extension_id_gcc13_O2 of s2n_extension_list_parse_spec.ml: *)
(* from the table data_s2n_extension_ianas_to_ids for an IANA value below 60 *)
(* and by a search of the list of the 21 supported extensions otherwise; for *)
(* an unsupported type the error S2N_ERR_UNRECOGNIZED_EXTENSION is reported  *)
(* and the result is -1. Nothing is written and the result is 0 if the type  *)
(* is a response and the bit of its id in the 21-bit bitmap of the requests  *)
(* received (the 3 bytes at s2n_connection__extension_requests_received) is *)
(* clear, if the actual protocol version of the connection is below the      *)
(* minimum version of the type, or if should_send(conn) returns false.       *)
(* Otherwise the 2 bytes of the type are written with                        *)
(* s2n_stuffer_write_uint16, 2 bytes for the length are reserved with        *)
(* s2n_stuffer_reserve_uint16, send(conn, out) writes the data d of the      *)
(* extension, the tainted flag of the stuffer (bit 2 of the byte at 36) is   *)
(* cleared, s2n_stuffer_write_vector_size writes the length of d, and for a  *)
(* request (not a response) the bit of the id is set in the bitmap of the    *)
(* requests sent; the result is 0, or -1 as soon as one of the callees       *)
(* fails. The bytes written are tls_extension (iana, d) of common/tls13.ml.  *)
(*                                                                           *)
(* The callbacks are called through the pointers of the extension type, so   *)
(* the statement is generic in them: their behaviour is given by the         *)
(* contracts below (in the style of those of contracts.ml), which are about  *)
(* the bytes cc of the connection (a callback may read any of them): the     *)
(* should_send callback returns a boolean b, and the send callback writes    *)
(* the bytes d if they fit (or fails with an error err if they do not).      *)
(*                                                                           *)
(* The statement covers only the cases where the 4 + LENGTH d bytes fit or   *)
(* the stuffer is not growable (bit 1 of fl clear), as for the writers it    *)
(* calls, and it assumes the invariants of a valid stuffer (read cursor <=   *)
(* write cursor <= high water mark <= size of the blob), the table of the    *)
(* ids as s2n_extension_type_init makes it, and that the stack does not wrap *)
(* around the end of the address space (the reservation in the frame is     *)
(* then not NULL). It uses 80 bytes of stack for its frame and 256 more for  *)
(* its callees (the callbacks may use 256 bytes).                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_extension_type, which offsets.ml does not    *)
(* have (from gen_offsets.py with the structure added).                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_extension_type_size",40;
  "s2n_extension_type__iana_value",0;
  "s2n_extension_type__iana_value_size",2;
  "s2n_extension_type__is_response",2;
  "s2n_extension_type__is_response_bit",0;
  "s2n_extension_type__is_response_bits",1;
  "s2n_extension_type__minimum_version",4;
  "s2n_extension_type__minimum_version_size",2;
  "s2n_extension_type__send",8;
  "s2n_extension_type__send_size",8;
  "s2n_extension_type__recv",16;
  "s2n_extension_type__recv_size",8;
  "s2n_extension_type__should_send",24;
  "s2n_extension_type__should_send_size",8;
  "s2n_extension_type__if_missing",32;
  "s2n_extension_type__if_missing_size",8];;

(* ------------------------------------------------------------------------- *)
(* The contract of a should_send callback at f, for the struct              *)
(* s2n_connection at conn whose bytes are cc: called with conn in x0, it     *)
(* returns the C bool b (bit 0 of w0), using at most n bytes of stack and    *)
(* changing no other memory. It may rely on the environment of the error     *)
(* reports and of memmove and memset, as the callees of s2n_extension_send   *)
(* do.                                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_should_send_contract_gcc13_O2 = new_definition
 `s2n_extension_send_should_send_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cc:num)
    (b:bool) <=>
  !returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ (bit 0 (read W0 s) <=> b))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of a send callback at g that writes the bytes d: called with *)
(* conn in x0 and a stuffer out in x1 (with the fields of a valid stuffer    *)
(* that has room for d and a data pointer that is not NULL), it writes d at  *)
(* the write cursor wc, which becomes wc + LENGTH d, raises the high water   *)
(* mark to at least the new write cursor, changes no bit of the flags byte   *)
(* except the tainted one, and returns 0 (in w0); it may change only the     *)
(* bytes d of the blob, the cursors and the flags of the stuffer, s2n-tls's  *)
(* thread-local variables and n bytes of stack.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_send_contract_gcc13_O2 = new_definition
 `s2n_extension_send_send_contract_gcc13_O2
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cc:num)
    (d:byte list) <=>
  !out bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + LENGTH d <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read W0 s = word 0 /\
               read (memory :> bytes32(word_add out (word 28))) s =
               word_add wc (word(LENGTH d)) /\
               read (memory :> bytes32(word_add out (word 32))) s =
               word(MAX (val hwm) (val wc + LENGTH d)) /\
               word_and (read (memory :> bytes8(word_add out (word 36))) s)
                        (word 251) =
               word_and fl (word 251) /\
               read (memory :> bytelist(word_add bdata (word(val wc)),
                                        LENGTH d)) s = d)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),LENGTH d);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of the same callback when the bytes d do not fit: for a     *)
(* stuffer as above but without room for d and not growable, it returns a    *)
(* negative value (bit 31 of w0) with s2n_errno set to err, and may change   *)
(* the bytes of the blob from the write cursor to its end, besides the       *)
(* cursors, the flags, s2n-tls's thread-local variables and n bytes of       *)
(* stack.                                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_send_error_contract_gcc13_O2 = new_definition
 `s2n_extension_send_send_error_contract_gcc13_O2
    (g:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cc:num)
    (d:byte list) (err:num) <=>
  !out bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bsize < val wc + LENGTH d /\ ~bit 1 fl /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (out,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = g /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ bit 31 (read W0 s) /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               word err)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The bitmap bits with the bit i set (bit i of the number bits being       *)
(* ODD(bits DIV 2 EXP i)).                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_send_mark_gcc13_O2 = new_definition
 `s2n_extension_send_mark_gcc13_O2 (bits:num) (i:num) =
    if ODD(bits DIV 2 EXP i) then bits else bits + 2 EXP i`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn out iana resp minv sendf shouldf cc av rcv snt b d err
   bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 336 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_should_send_contract_gcc13_O2 shouldf 256 pc
      tga mmf msf tlsb ea el ev conn cc b /\
     s2n_extension_send_send_contract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev conn cc d /\
     s2n_extension_send_send_error_contract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev conn cc d err /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(ext = word 0)
      ==> ALL (nonoverlapping (ext,40))
           [word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size]) /\
     (~(ext = word 0) /\ ~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; ext,40]) /\
     (~(ext = word 0) /\ ~(conn = word 0) /\ ~(out = word 0)
      ==> val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          (val bsize < val wc + 4 + LENGTH d ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (out,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; conn,s2n_connection_size; ext,40] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; ext,40])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = out /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__send))) s = sendf /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__should_send))) s = shouldf /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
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
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ext = word 0 \/ shouldf = word 0 \/ sendf = word 0 \/
                   conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 resp /\
                        ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                        val av < val minv \/ ~b then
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
                else if val bsize < val wc + 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if val bsize < val wc + 4 + LENGTH d then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else if 2 EXP 16 <= LENGTH d then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + LENGTH d)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + LENGTH d)) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  word_and fl (word 251) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           4 + LENGTH d)) s =
                  tls_extension(iana,d) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  (if bit 0 resp then snt
                   else s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),336)] ,,
           (if ext = word 0 \/ shouldf = word 0 \/ sendf = word 0 \/
               conn = word 0 \/ ~MEM iana s2n_supported_extensions_gcc13_O2
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bit 0 resp /\
                    ~ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 iana) \/
                    val av < val minv \/ ~b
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

let S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
