(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_write(conn, ct, in) in the image writes the bytes data of the  *)
(* struct s2n_blob at in (data pointer bd, 32-bit size LENGTH data) as one   *)
(* record (RFC 8446, 5) of the content type ct into the output stuffer out   *)
(* of the struct s2n_connection at conn. It puts a one-entry struct iovec    *)
(* (base bd, 64-bit length LENGTH data) in its frame and calls               *)
(* s2n_record_writev(conn, ct, iov, 1, 0, LENGTH data). If that fails, the   *)
(* result is -1. If it returns a number of bytes other than LENGTH data (the *)
(* data do not fit in one record), the error                                 *)
(* S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE is reported and the result is -1; the   *)
(* record of the first bytes then stays in out. Otherwise the result is 0.   *)
(*                                                                           *)
(* s2n_record_writev, which protects and frames records, is out of scope: it *)
(* is given by the contract s2n_record_write_writev_contract_gcc13_O2 below, *)
(* a hypothesis of the statement. For the connection conn whose record view  *)
(* (the bytes of the connection other than its 32-bit word of flags and its  *)
(* I/O state: those from 4 to out, at 1752, those from the end of            *)
(* handshake.io, at 1912, to wire_bytes_out, at 2104, and those after it,    *)
(* from 2112 to the end, 4280; s2n_record_writev reads the word of flags     *)
(* only to decide whether it fails) has the contents cv1, cv2 and cv3, the   *)
(* largest payload of a record is mx (0 < mx < 2^16), and the record layer   *)
(* outside the connection (the crypto parameters, sequence numbers, keys and *)
(* random generator) is a region (sa,sl) of other memory with contents sv.   *)
(* Called with an iovec of the bytes x, an offset offs and a length len, it  *)
(* either fails (-1), or takes the k = MIN len mx bytes c = SUB_LIST(offs,k) *)
(* x, appends the record rcd sv ct c at the write cursor of out (which must  *)
(* have room for it) and returns k, the record view being restored and the   *)
(* record layer being in the state nxt sv ct c. rcd and nxt are              *)
(* uninterpreted functions. Besides the free bytes of the buffer of out and  *)
(* its write cursor and high water mark, it may change only the pointers     *)
(* client and server of the connection (which it swaps for a TLS 1.3         *)
(* ChangeCipherSpec and restores), (sa,sl), the TLS block and n bytes of     *)
(* stack.                                                                    *)
(*                                                                           *)
(* The statement assumes that conn is not NULL, that the buffer of out is    *)
(* allocated (s2n_record_writev allocates it otherwise, which the contract   *)
(* does not cover) and holds a valid stuffer, and that the regions are       *)
(* separate. It uses 48 bytes of stack for its frame and 4096 more for       *)
(* s2n_record_writev.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_write"; "s2n_record_writev"; "s2n_connection_size";
   "s2n_connection__client"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "libs2n_data"; "libs2n_data_size";
   "got_memmove"; "got_memset"; "S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_record_writev at f for the struct s2n_connection at   *)
(* conn with the record view (cv1,cv2,cv3), the largest payload mx, the      *)
(* record layer (sa,sl) and the functions rcd (the bytes of a record) and    *)
(* nxt (the next state of the record layer): called with conn in x0, the     *)
(* content type ct in the low byte of w1, an array iov of one struct iovec   *)
(* (base idata, length LENGTH x, the bytes x at idata) in x2, the count 1 in *)
(* w3, the offset offs in x4 and the number len of bytes to write in x5, it  *)
(* returns -1, or MIN len mx with the record written as described above. It  *)
(* uses at most n bytes of stack.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_record_write_writev_contract_gcc13_O2 = new_definition
 `s2n_record_write_writev_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64)
    (cv1:num) (cv2:num) (cv3:num) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) <=>
  0 < mx /\ mx < 2 EXP 16 /\
  !ct iov idata x offs len odata osize orc owc sv returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(odata = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          odata,val osize; sa,sl; iov,16; idata,LENGTH x] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     PAIRWISE nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl] /\
     ALLPAIRS nonoverlapping [iov,16; idata,LENGTH x]
         [tlsb,libs2n_tls_size;
          word_add conn (word s2n_connection__client),16;
          word_add conn (word s2n_connection__out__write_cursor),8;
          odata,val osize; sa,sl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = iov /\ read W3 s = word 1 /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes64 iov) s = idata /\
               read (memory :> bytes64(word_add iov (word 8))) s =
               word(LENGTH x) /\
               read (memory :> bytelist(idata,LENGTH x)) s = x /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word(MIN len mx) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc +
                LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) s =
                rcd sv ct (SUB_LIST(offs,MIN len mx) x) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(offs,MIN len mx) x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ct b bd data odata osize orc owc sv cv1 cv2 cv3 mx rcd nxt sa sl
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_record_write_writev_contract_gcc13_O2
      (word(pc + s2n_record_writev)) 4096 pc tga mmf msf tlsb ea el ev
      conn cv1 cv2 cv3 mx rcd nxt sa sl /\
     ~(conn = word 0) /\ ~(odata = word 0) /\ LENGTH data < 2 EXP 32 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4144),4144))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          odata,val osize; sa,sl; b,24; bd,LENGTH data] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     PAIRWISE nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl] /\
     ALLPAIRS nonoverlapping [b,24; bd,LENGTH data]
         [tlsb,libs2n_tls_size;
          word_add conn (word s2n_connection__client),16;
          word_add conn (word s2n_connection__out__write_cursor),8;
          odata,val osize; sa,sl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = b /\
               read (memory :> bytes64 b) s = bd /\
               read (memory :> bytes32(word_add b (word 8))) s =
               word(LENGTH data) /\
               read (memory :> bytelist(bd,LENGTH data)) s = data /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc +
                LENGTH(rcd sv ct
                        (SUB_LIST(0,MIN (LENGTH data) mx) data)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct
                             (SUB_LIST(0,MIN (LENGTH data) mx) data))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct
                               (SUB_LIST(0,MIN (LENGTH data) mx) data)))) s =
                rcd sv ct (SUB_LIST(0,MIN (LENGTH data) mx) data) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(0,MIN (LENGTH data) mx) data) /\
                (if LENGTH data <= mx then read X0 s = word 0
                 else
                   read X0 s = word 0xffffffff /\
                   read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                        s = word S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4144),4144);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl)])`;;

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
