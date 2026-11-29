(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_erase_and_read(stuffer, blob) in the image: for the struct    *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; bdata and bsize   *)
(* are the data pointer and the size of its blob and rc and wc its read and  *)
(* write cursors) and the struct s2n_blob at blob (as in                     *)
(* s2n_blob_init_spec.ml; data and n are its data pointer and its 32-bit     *)
(* size), if stuffer is not NULL and the n bytes from the read cursor are    *)
(* before the write cursor, the read cursor advances by n, and then, if n is *)
(* zero, or bdata and data are both not NULL, the n bytes x of the stuffer's *)
(* data at the old read cursor are copied to data (by                        *)
(* s2n_ensure_memmove_trace) and then overwritten with zeros in the stuffer  *)
(* (by memset through the PLT; neither is called for an n of zero), and the  *)
(* result is 0. Otherwise the error is reported (s2n_errno becomes           *)
(* S2N_ERR_NULL for a NULL stuffer, S2N_ERR_STUFFER_OUT_OF_DATA if fewer     *)
(* than n bytes are left, and S2N_ERR_NULL for a NULL bdata or a NULL data   *)
(* with a nonzero n, after the read cursor has advanced) and the result is   *)
(* -1. It checks the stuffer with s2n_blob_validate first. The size of the   *)
(* blob is read before the test of stuffer, and read again (after            *)
(* s2n_blob_validate and after the copy) before each use. It uses 48 bytes   *)
(* of stack for its frame and 16 more for its callees.                       *)
(*                                                                           *)
(* The code does not test blob, which the statement assumes is not NULL. It  *)
(* also assumes the invariants of a valid stuffer that the code needs: the   *)
(* read cursor is at most the write cursor, which is at most the size of the *)
(* blob, whose data do not wrap around the end of the address space. Since   *)
(* the statement of s2n_ensure_memmove_trace allows it to change the n bytes *)
(* at data even when data is NULL, the assumptions about the n bytes at data *)
(* are made for a NULL data as well.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_erase_and_read"; "S2N_ERR_NULL";
   "S2N_ERR_STUFFER_OUT_OF_DATA"];;

let S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer blob data n bdata bsize rc wc x pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     ~(blob = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; blob,24] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; blob,24] /\
     (~(stuffer = word 0)
      ==> val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size; ea,el;
            data,val n; bdata,val bsize; blob,24] /\
          ALL (nonoverlapping (data,val n))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; ea,el; bdata,val bsize;
            blob,24] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word_sub stackpointer (word 64),64;
            tlsb,libs2n_tls_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_erase_and_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = n /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes(word_add bdata (word(val rc)),val n))
                    s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rc + val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc n /\
                  (if ~(val n = 0) /\ (bdata = word 0 \/ data = word 0) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(data,val n)) s = x /\
                     read (memory :> bytes(word_add bdata (word(val rc)),
                                           val n)) s = 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(data,val n);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(word_add bdata (word(val rc)),
                                            val n);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
