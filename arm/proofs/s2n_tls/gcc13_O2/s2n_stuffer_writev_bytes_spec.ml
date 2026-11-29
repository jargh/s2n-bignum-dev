(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_writev_bytes(stuffer, iov, count, offs, size) in the image:   *)
(* for the struct s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml;    *)
(* bdata and bsize are the data pointer and the size of its blob, wc its     *)
(* write cursor, hwm its high water mark and fl the byte of its flags), an   *)
(* array iov of count structs iovec (16 bytes: the pointer base j at 0 and   *)
(* the 64-bit length len j at 8; cont j is the value of the len j bytes at   *)
(* base j) and 32-bit unsigned offs and size, it writes size bytes into the  *)
(* stuffer, taken from the concatenation of the buffers of the iovecs from   *)
(* the position offs on:                                                     *)
(*                                                                           *)
(*  - a NULL stuffer or a NULL iov (tested after s2n_blob_validate): the     *)
(*    error S2N_ERR_NULL is reported and the result is -1;                   *)
(*  - otherwise s2n_stuffer_reserve_space(stuffer, size) is called; if the   *)
(*    size bytes do not fit after the write cursor, it reports               *)
(*    S2N_ERR_STUFFER_IS_FULL, and then the function reports S2N_ERR_NULL    *)
(*    (the error of the NULL pointer that its inlined                        *)
(*    s2n_stuffer_raw_write gives for a nonzero size), and the result is -1; *)
(*  - otherwise the write cursor becomes wc + size, the high water mark the  *)
(*    larger of hwm and wc + size and the stuffer is marked tainted (bit 2   *)
(*    of fl); then for a NULL bdata and a nonzero size S2N_ERR_NULL is       *)
(*    reported and the result is -1;                                         *)
(*  - otherwise the iovecs are taken in order: those that end at or before   *)
(*    the position offs are skipped, and from each of the following ones,    *)
(*    the bytes from offs on (from its start, after the first) are copied to *)
(*    the stuffer's data at wc and after (by s2n_ensure_memmove_trace, not   *)
(*    called for no bytes), until size bytes have been copied (the first     *)
(*    iovec that is not skipped is still examined for a size of 0) or the    *)
(*    iovecs run out (the rest of the size bytes are then left as they       *)
(*    were). An iovec whose remaining length (after the bytes of offs that   *)
(*    it contains) is 2^32 or more makes the function report S2N_ERR_SAFETY, *)
(*    and one with a NULL base S2N_ERR_NULL, with the result -1, after the   *)
(*    copies from the iovecs before it. Otherwise the result is 0.           *)
(*                                                                           *)
(* s2n_stuffer_writev_result_gcc13_O2 base len cont k i skip left is the     *)
(* outcome of the loop for the k iovecs from the index i, skip bytes still   *)
(* to skip and left bytes still to copy: an error code (0 for none), and the *)
(* number and the value (as bytes) of the bytes copied. It uses 80 bytes of  *)
(* stack for its frame and 80 more for those of its callees.                 *)
(*                                                                           *)
(* The statement covers only the cases that s2n_stuffer_reserve_space has    *)
(* been proved for: the size bytes fit after the write cursor, or the        *)
(* stuffer is not growable. It also assumes the invariants of a valid        *)
(* stuffer that the code needs: the write cursor is at most the size of the  *)
(* blob, whose data do not wrap around the end of the address space, nor do  *)
(* the buffers of the iovecs.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_writev_bytes"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

let s2n_stuffer_writev_result_gcc13_O2 = new_recursive_definition
 num_RECURSION
 `(s2n_stuffer_writev_result_gcc13_O2 (base:num->int64) (len:num->int64)
     (cont:num->num) 0 i skip left = (0,0,0)) /\
  (s2n_stuffer_writev_result_gcc13_O2 base len cont (SUC k) i skip left =
     if val(len i) <= skip
     then s2n_stuffer_writev_result_gcc13_O2 base len cont k (i + 1)
           (skip - val(len i)) left
     else if 2 EXP 32 <= val(len i) - skip then (S2N_ERR_SAFETY,0,0)
     else if base i = word 0 then (S2N_ERR_NULL,0,0)
     else if left <= val(len i) - skip
     then (0,left,(cont i DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * left))
     else (FST(s2n_stuffer_writev_result_gcc13_O2 base len cont k (i + 1) 0
                (left - (val(len i) - skip))),
           (val(len i) - skip) +
           FST(SND(s2n_stuffer_writev_result_gcc13_O2 base len cont k (i + 1)
                    0 (left - (val(len i) - skip)))),
           (cont i DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * (val(len i) - skip)) +
           2 EXP (8 * (val(len i) - skip)) *
           SND(SND(s2n_stuffer_writev_result_gcc13_O2 base len cont k (i + 1)
                    0 (left - (val(len i) - skip))))))`;;

let S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer iov count offs size bdata bsize wc hwm fl base len cont
   pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(iov = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + val size ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; ea,el;
            bdata,val bsize; iov,16 * val count] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; ea,el;
            iov,16 * val count] /\
          ALL (nonoverlapping (iov,16 * val count))
           [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size] /\
          (!j. j < val count
               ==> val(base j) + val(len j) <= 2 EXP 64 /\
                   ALL (nonoverlapping (base j,val(len j)))
                    [word_sub stackpointer (word 160),160;
                     tlsb,libs2n_tls_size; stuffer,40; bdata,val bsize]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_writev_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = iov /\ read X2 s = count /\
               read W3 s = offs /\ read W4 s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               (!j. j < val count
                    ==> read (memory :> bytes64(word_add iov (word(16 * j))))
                             s = base j /\
                        read (memory :> bytes64
                               (word_add iov (word(16 * j + 8)))) s =
                        len j /\
                        read (memory :> bytes(base j,val(len j))) s =
                        cont j) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ iov = word 0 \/
                   val bsize < val wc + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word_add wc size /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MAX (val hwm) (val wc + val size)) /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4) /\
                  (if bdata = word 0 /\ ~(val size = 0) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else if FST(s2n_stuffer_writev_result_gcc13_O2 base len cont
                                (val count) 0 (val offs) (val size)) = 0 then
                     read X0 s = word 0 /\
                     read (memory :> bytes(word_add bdata (word(val wc)),
                            FST(SND(s2n_stuffer_writev_result_gcc13_O2 base
                                     len cont (val count) 0 (val offs)
                                     (val size))))) s =
                     SND(SND(s2n_stuffer_writev_result_gcc13_O2 base len cont
                              (val count) 0 (val offs) (val size)))
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word(FST(s2n_stuffer_writev_result_gcc13_O2 base len cont
                               (val count) 0 (val offs) (val size))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           (if stuffer = word 0 \/ iov = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 28),9);
                            memory :> bytes(word_add bdata (word(val wc)),
                                            val size);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
