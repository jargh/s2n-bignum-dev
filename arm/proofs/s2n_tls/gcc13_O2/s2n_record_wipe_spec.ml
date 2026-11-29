(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_wipe(conn) in the image discards the record that has been read *)
(* into the struct s2n_connection at conn: its header in the stuffer         *)
(* header_in (hdata, hhwm and hfl are the data pointer of its blob, its high *)
(* water mark and the byte of its flags), its fragment in the stuffer in     *)
(* (idata, ihwm and ifl likewise), and the bytes of buffer_in that hold it   *)
(* (brc, bwc and bfl are the read and write cursors of buffer_in and the     *)
(* byte of its flags). If conn is NULL, the error S2N_ERR_NULL is reported   *)
(* and the result is -1. Otherwise:                                          *)
(*                                                                           *)
(*  - s2n_stuffer_wipe(header_in) overwrites the hhwm bytes at hdata with    *)
(*    the wipe pattern 0x77, sets the cursors and the high water mark of     *)
(*    header_in to 0 and clears its tainted flag (bit 2 of hfl); it fails    *)
(*    (S2N_ERR_NULL, the result -1) if hhwm is not 0 and hdata is NULL;      *)
(*  - s2n_stuffer_wipe(in) does the same for in (the error S2N_ERR_NULL if   *)
(*    ihwm is not 0 and idata is NULL, the result -1);                       *)
(*  - the 32-bit in_status of the connection becomes 0;                      *)
(*  - s2n_stuffer_free(in) clears in: its 40 bytes become 0 (the statement  *)
(*    gives its fields: data pointer, size, allocated size, growable flag,   *)
(*    cursors, high water mark and flags); in is not alloced (a view into    *)
(*    buffer_in, as s2n_recv_in_init makes it);                              *)
(*  - the tainted flag of buffer_in (bit 2 of bfl) is cleared, and if        *)
(*    s2n_stuffer_is_consumed(buffer_in) holds (brc = bwc, as buffer_in is   *)
(*    no longer tainted), s2n_stuffer_rewrite(buffer_in) sets both of its    *)
(*    cursors to 0;                                                          *)
(*  - the result is 0.                                                       *)
(*                                                                           *)
(* The statement assumes that in is not alloced, that the connection does    *)
(* not wrap around the end of the address space, and that the connection,    *)
(* the wiped bytes, the stack and the thread-local block are separate. It    *)
(* uses 32 bytes of stack for its frame and 48 more for its callees.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_is_consumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewrite_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_wipe"; "s2n_stuffer_free"; "s2n_connection_size";
   "s2n_connection__header_in"; "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__header_in__high_water_mark";
   "s2n_connection__header_in__alloced"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__blob__allocated";
   "s2n_connection__in__blob__growable"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__high_water_mark";
   "s2n_connection__in__alloced"; "s2n_connection__in_status";
   "libs2n_data"; "libs2n_data_size"; "got_memset"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn hdata hhwm hfl idata ihwm ifl brc bwc bfl pc returnaddress
   stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ~bit 0 ifl /\ val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word 80),80] /\
          (~(hdata = word 0)
           ==> ALL (nonoverlapping (hdata,val hhwm))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 ea,el; tlsb,libs2n_tls_size;
                 word_sub stackpointer (word 80),80;
                 word_add conn (word s2n_connection__header_in),120;
                 word_add conn (word s2n_connection__in_status),4]) /\
          (~(idata = word 0)
           ==> ALL (nonoverlapping (idata,val ihwm))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 ea,el; tlsb,libs2n_tls_size;
                 word_sub stackpointer (word 80),80;
                 word_add conn (word s2n_connection__header_in),120;
                 word_add conn (word s2n_connection__in_status),4;
                 hdata,val hhwm]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__header_in))) s = hdata /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__header_in__high_water_mark))) s =
                    hhwm /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__header_in__alloced))) s =
                    hfl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__in))) s = idata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__high_water_mark))) s =
                    ihwm /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__in__alloced))) s = ifl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__read_cursor))) s =
                    brc /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__write_cursor))) s =
                    bwc /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__buffer_in__alloced))) s =
                    bfl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ ~(hhwm = word 0) /\ hdata = word 0 \/
                   ~(ihwm = word 0) /\ idata = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__header_in__high_water_mark))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__header_in__alloced))) s =
                  word_and hfl (word 0xfb) /\
                  read (memory :> bytelist(hdata,val hhwm)) s =
                  REPLICATE (val hhwm) (word 0x77) /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__in))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__blob__size))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__blob__allocated))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__blob__growable))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__read_cursor))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__high_water_mark))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s = word 0 /\
                  read (memory :> bytelist(idata,val ihwm)) s =
                  REPLICATE (val ihwm) (word 0x77) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in_status))) s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__buffer_in__alloced))) s =
                  word_and bfl (word 0xfb) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__read_cursor))) s =
                  (if brc = bwc then word 0 else brc) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__write_cursor))) s =
                  (if brc = bwc then word 0 else bwc)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),
                                            80);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),
                                            80);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                             (word s2n_connection__header_in__read_cursor),
                                            13);
                            memory :> bytes(word_add conn
                             (word s2n_connection__buffer_in__read_cursor),
                                            8);
                            memory :> bytes(word_add conn
                             (word s2n_connection__buffer_in__alloced),1);
                            memory :> bytes(word_add conn
                                           (word s2n_connection__in),40);
                            memory :> bytes(word_add conn
                                    (word s2n_connection__in_status),4);
                            memory :> bytes(hdata,val hhwm);
                            memory :> bytes(idata,val ihwm)]))`;;

let S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
