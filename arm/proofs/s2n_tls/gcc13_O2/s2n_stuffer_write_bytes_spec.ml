(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_write_bytes(stuffer, data, size) in the image: for the struct *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; bdata and bsize   *)
(* are the data pointer and the size of its blob, wc its write cursor, hwm   *)
(* its high water mark and fl the byte of its flags) and a 32-bit unsigned   *)
(* size, if size is zero it returns 0 at once. Otherwise, if data and        *)
(* stuffer are not NULL and the size bytes after the write cursor fit in the *)
(* blob, the write cursor advances by size, the high water mark becomes the  *)
(* larger of itself and the new write cursor, and then, unless the address   *)
(* bdata + wc of the bytes to write is NULL (bdata and wc both zero), the    *)
(* size bytes at data are copied there (by s2n_ensure_memmove_trace, not     *)
(* called if the addresses are equal) and the result is 0. Otherwise the     *)
(* error is reported (s2n_errno becomes S2N_ERR_SAFETY for NULL data,        *)
(* S2N_ERR_NULL for a NULL stuffer, through s2n_stuffer_reserve_space        *)
(* S2N_ERR_STUFFER_IS_FULL if the bytes do not fit, and S2N_ERR_NULL for a   *)
(* NULL address of the bytes, after the cursors have changed) and the result *)
(* is -1. It checks the stuffer twice with s2n_blob_validate and then calls  *)
(* s2n_stuffer_reserve_space. It uses 48 bytes of stack for its frame and 80 *)
(* more for its callees; if the cursors do not change, it writes no other    *)
(* memory than the stack and s2n-tls's thread-local variables.               *)
(*                                                                           *)
(* As for s2n_stuffer_reserve_space, the statement covers only the cases     *)
(* where the bytes fit or the stuffer is not growable (bit 1 of fl is        *)
(* clear), in which s2n_stuffer_resize (which uses the heap) is not called.  *)
(* It assumes the invariants of a valid stuffer that the code needs: the     *)
(* write cursor is at most the size of the blob, whose data do not wrap      *)
(* around the end of the address space.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer data size bdata bsize wc hwm fl x pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(size = word 0) /\ ~(data = word 0) /\ ~(stuffer = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + val size ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; data,val size] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word_sub stackpointer (word 128),128;
            ea,el] /\
          ALL (nonoverlapping (data,val size))
           [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(data,val size)) s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if size = word 0 then read X0 s = word 0
                else if data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word_add wc size /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MAX (val hwm) (val wc + val size)) /\
                  (if bdata = word 0 /\ wc = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(word_add bdata (word(val wc)),
                                           val size)) s = x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           (if size = word 0 \/ data = word 0 \/ stuffer = word 0 \/
               val bsize < val wc + val size
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val size);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
