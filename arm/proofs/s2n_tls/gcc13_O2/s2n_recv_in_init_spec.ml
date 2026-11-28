(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_in_init(conn, written, total) in the image makes the stuffer in  *)
(* of the struct s2n_connection at conn a view of the record being read in   *)
(* its stuffer buffer_in (bdata, bsize, brc, bwc and bfl are the data        *)
(* pointer and the size of the blob of buffer_in, its read and write cursors *)
(* and the byte of its flags; ifl is the byte of the flags of in), for the   *)
(* 32-bit unsigned total (the length of the record's fragment) and written   *)
(* (how many of its bytes have been received):                               *)
(*                                                                           *)
(*  - a NULL conn: the error S2N_ERR_NULL is reported and the result is -1;  *)
(*  - written > total, or fewer than total - written bytes of room after the *)
(*    write cursor of buffer_in: the error S2N_ERR_SAFETY is reported and    *)
(*    the result is -1;                                                      *)
(*  - s2n_stuffer_raw_read(buffer_in, written) takes the written bytes at    *)
(*    the read cursor brc (which advances, and buffer_in becomes tainted);   *)
(*    if fewer are left, or the data pointer is NULL, it gives NULL and the  *)
(*    error S2N_ERR_NULL is reported (the result is -1);                     *)
(*  - otherwise s2n_stuffer_free(in) clears in (which must not be alloced),  *)
(*    s2n_blob_init makes its blob the total bytes at bdata + brc, and       *)
(*    s2n_stuffer_skip_write(in, written) marks the written bytes as         *)
(*    written: in has read cursor 0 and write cursor and high water mark     *)
(*    written, its flags are clear, and the result is 0.                     *)
(*                                                                           *)
(* The statement assumes the invariants of a valid buffer_in (whose blob     *)
(* does not reach the end of the address space) and that in is not alloced  *)
(* (it is the view of the record set up here, not memory of its own), so    *)
(* that s2n_stuffer_free does not release memory. It uses 48 bytes of stack  *)
(* for its frame and 128 more for its callees.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_recv_in_init"; "s2n_stuffer_free"; "s2n_connection_size";
   "s2n_connection__buffer_in"; "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__blob__allocated";
   "s2n_connection__in__blob__growable"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor";
   "s2n_connection__in__high_water_mark"; "s2n_connection__in__alloced";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn written total bdata bsize brc bwc bfl ifl pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val brc <= val bwc /\ val bwc <= val bsize /\ ~bit 0 ifl /\
          val bdata + val bsize < 2 EXP 64 /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__buffer_in),80))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_in_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = written /\ read W2 s = total /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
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
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val total < val written \/
                        val bsize - val bwc < val total - val written then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if val bwc < val brc + val written \/ bdata = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s =
                  word_add brc written /\
                  read (memory :> bytes8(word_add conn
                    (word s2n_connection__buffer_in__alloced))) s =
                  word_or bfl (word 4) /\
                  read (memory :> bytes64(word_add conn
                    (word s2n_connection__in))) s =
                  word_add bdata (word(val brc)) /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__blob__size))) s = total /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__blob__allocated))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add conn
                    (word s2n_connection__in__blob__growable))) s) /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__read_cursor))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__write_cursor))) s = written /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__in__high_water_mark))) s =
                  written /\
                  read (memory :> bytes8(word_add conn
                    (word s2n_connection__in__alloced))) s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if conn = word 0 \/ val total < val written \/
               val bsize - val bwc < val total - val written
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in__read_cursor),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__buffer_in__alloced),1);
                            memory :> bytes(word_add conn
                              (word s2n_connection__in),40)]))`;;

let S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
