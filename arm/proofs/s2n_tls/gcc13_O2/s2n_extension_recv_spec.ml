(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_recv(ext, conn, in) in the image: the receipt of the data   *)
(* of one extension (RFC 8446, 4.2) of the extension type at ext (the struct *)
(* s2n_extension_type of s2n_extension_send_spec.ml) for the struct          *)
(* s2n_connection at conn, the data being the bytes d between the read and   *)
(* write cursors of the struct s2n_stuffer at in.                            *)
(*                                                                           *)
(* If ext, its recv pointer or conn is NULL, the error S2N_ERR_NULL is       *)
(* reported and the result is -1. The internal id of the extension is        *)
(* computed as s2n_extension_supported_iana_value_to_id does it (inlined, as *)
(* in s2n_extension_send); for an unsupported type the error                 *)
(* S2N_ERR_UNRECOGNIZED_EXTENSION is reported and the result is -1. For a    *)
(* response (bit 0 of the byte at s2n_extension_type__is_response) whose     *)
(* request was not sent (the bit of its id is clear in the 21-bit bitmap of  *)
(* the requests sent, the 3 bytes at s2n_connection__extension_requests_sent *)
(* of the connection) the error S2N_ERR_UNSUPPORTED_EXTENSION is reported    *)
(* and the result is -1. If the actual protocol version of the connection is *)
(* below the minimum version of the type, the extension is ignored: nothing  *)
(* is changed and the result is 0. Otherwise the recv callback is called     *)
(* with conn and in; if it fails (a negative result) the result is -1 (with  *)
(* s2n_errno as the callback set it), and if it succeeds the bit of the id   *)
(* is set in the bitmap of the responses received (the 3 bytes at            *)
(* s2n_connection__extension_responses_received) for a response, or in that  *)
(* of the requests received (s2n_connection__extension_requests_received)    *)
(* otherwise, and the result is 0. The function does not test in for NULL.   *)
(*                                                                           *)
(* The callback is called through the pointer of the extension type, so the  *)
(* statement is generic in it: its behaviour is given by the contract below  *)
(* (in the style of those of contracts.ml and of s2n_extension_send_spec.ml).*)
(* The contract is about the bytes cc of the connection (which the callback  *)
(* may read), the bytes d of the stuffer, and a region (wa,wl) of memory,    *)
(* with contents cw, that the callback may write (e.g. a field of the        *)
(* connection): the callback succeeds or not as the boolean b says, leaves   *)
(* the contents cw' in the region, and on failure sets s2n_errno to err. It  *)
(* may change only that region, the cursors and flags of the stuffer, the    *)
(* thread-local variables of s2n-tls and its stack. The region must not      *)
(* overlap the bitmaps, the extension type or the stuffer.                   *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer (read cursor <=   *)
(* write cursor <= high water mark <= size of the blob, whose data are not   *)
(* NULL and do not reach the end of the address space) and the table of the  *)
(* ids as s2n_extension_type_init makes it (as s2n_extension_send_spec.ml).  *)
(* It uses 48 bytes of stack for its frame and 512 more for the callback,    *)
(* and assumes that the stack does not contain the address 0 (the range      *)
(* word 0,1 among those disjoint from it), as the contract does.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = ignore(layout "s2n_extension_type__recv");;
let () = ignore(layout "s2n_connection__extension_responses_received");;

(* ------------------------------------------------------------------------- *)
(* The contract of a recv callback at f, for the struct s2n_connection at    *)
(* conn whose bytes are cc, the data d and the region (wa,wl) whose contents *)
(* are cw: called with conn in x0 and a stuffer in x1 (with the fields of a  *)
(* valid stuffer and the bytes d between its cursors), it returns a negative *)
(* value (bit 31 of w0) exactly if b is false, with s2n_errno set to err in  *)
(* that case, and leaves the contents cw' in the region; it may change only  *)
(* the region, the cursors and the flags of the stuffer (the 13 bytes from   *)
(* 24), s2n-tls's thread-local variables and n bytes of stack, which does    *)
(* not contain the address 0 (the callbacks put structures on their stack    *)
(* and test them for NULL). It may rely on the environment of the error      *)
(* reports and of memmove and memset.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_extension_recv_recv_contract_gcc13_O2 = new_definition
 `s2n_extension_recv_recv_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (cc:num)
    (wa:int64) (wl:num) (cw:num) (d:byte list) (b:bool) (cw':num)
    (err:num) <=>
  !stuffer bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          wa,wl; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size; wa,wl; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (wa,wl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (stuffer,40))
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
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = stuffer /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (bit 31 (read W0 s) <=> ~b) /\
               (~b
                ==> read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word err) /\
               read (memory :> bytes(wa,wl)) s = cw')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(wa,wl);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ext conn stuffer iana resp minv recvf cc av snt rcv rsp wa wl cw d b cw'
   err bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_extension_recv_recv_contract_gcc13_O2 recvf 512 pc
           tga mmf msf tlsb ea el ev conn cc wa wl cw d b cw' err) /\
     ALL (nonoverlapping (word_sub stackpointer (word 560),560))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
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
           [word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size]) /\
     (~(ext = word 0) /\ ~(recvf = word 0) /\ ~(conn = word 0)
      ==> ~(stuffer = word 0) /\ ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
            ea,el; ext,40; stuffer,40; bdata,val bsize] /\
          ALL (nonoverlapping (wa,wl))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
            ea,el; ext,40; stuffer,40; bdata,val bsize;
            word_add conn (word s2n_connection__extension_requests_sent),9] /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
            ea,el; ext,40; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ext /\ read X1 s = conn /\ read X2 s = stuffer /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext
                      (word s2n_extension_type__is_response))) s = resp /\
               read (memory :> bytes16(word_add ext
                      (word s2n_extension_type__minimum_version))) s = minv /\
               read (memory :> bytes64(word_add ext
                      (word s2n_extension_type__recv))) s = recvf /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_responses_received),3))
                    s = rsp /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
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
               (if ext = word 0 \/ recvf = word 0 \/ conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~MEM iana s2n_supported_extensions_gcc13_O2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if bit 0 resp /\
                        ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION
                else if val av < val minv then
                  read X0 s = word 0
                else if ~b then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err /\
                  read (memory :> bytes(wa,wl)) s = cw'
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(wa,wl)) s = cw' /\
                  (if bit 0 resp then
                     read (memory :> bytes(word_add conn
                       (word s2n_connection__extension_responses_received),3))
                          s =
                     s2n_extension_send_mark_gcc13_O2 rsp
                      (s2n_extension_id_gcc13_O2 iana)
                   else
                     read (memory :> bytes(word_add conn
                       (word s2n_connection__extension_requests_received),3))
                          s =
                     s2n_extension_send_mark_gcc13_O2 rcv
                      (s2n_extension_id_gcc13_O2 iana))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 560),560)] ,,
           (if ext = word 0 \/ recvf = word 0 \/ conn = word 0 \/
               ~MEM iana s2n_supported_extensions_gcc13_O2 \/
               bit 0 resp /\
               ~ODD(snt DIV 2 EXP s2n_extension_id_gcc13_O2 iana)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val av < val minv
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 560),
                                            560)]
            else if bit 0 resp
            then MAYCHANGE
                  [memory :> bytes(wa,wl);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_responses_received),3);
                   memory :> bytes(word_add stuffer (word 24),13);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(wa,wl);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_received),3);
                   memory :> bytes(word_add stuffer (word 24),13);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
