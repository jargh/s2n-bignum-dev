(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_reserve(stuffer, reservation, length) in the image reserves   *)
(* length bytes (an 8-bit unsigned length, the low byte of w2) at the write  *)
(* cursor of the stuffer, to be written later (by                            *)
(* s2n_stuffer_write_reservation), and records them in the struct            *)
(* s2n_stuffer_reservation at reservation: the stuffer pointer at 0, the     *)
(* 32-bit write cursor at 8 and the 8-bit length at 12. With the fields of   *)
(* the stuffer as in s2n_stuffer_write_bytes_spec.ml: if stuffer is NULL     *)
(* (found by s2n_stuffer_validate) or reservation is NULL, the error         *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise the reservation  *)
(* becomes (stuffer, wc, length) and the function calls                      *)
(* s2n_stuffer_skip_write(stuffer, length), which advances the write cursor  *)
(* by length and raises the high water mark to at least the new write        *)
(* cursor if the bytes fit in the blob, and otherwise reports                *)
(* S2N_ERR_STUFFER_IS_FULL (the result is then -1). If they fit, then,       *)
(* unless length is zero, the reserved bytes, at the old write cursor of the *)
(* blob data, are filled with the byte 0x77 by memset (called through the    *)
(* PLT), or, if their address bdata + wc is NULL (bdata and wc both zero),   *)
(* the error S2N_ERR_NULL is reported and the result is -1; otherwise the    *)
(* result is 0. It uses 48 bytes of stack for its frame and 128 more for its *)
(* callees.                                                                  *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;

let S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer reservation len bdata bsize wc hwm fl pc returnaddress
   stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(reservation = word 0)
      ==> val wc <= val bsize /\
          (val bsize < val wc + val len ==> ~bit 1 fl) /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize] /\
          ALL (nonoverlapping (reservation,13))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
            ea,el; stuffer,40; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word pc,libs2n_size; word_sub stackpointer (word 176),176;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_reserve) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = reservation /\
               read (W2 :> bottom_16 :> bottom_8) s = len /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ reservation = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes64 reservation) s = stuffer /\
                  read (memory :> bytes32(word_add reservation (word 8))) s =
                  wc /\
                  read (memory :> bytes8(word_add reservation (word 12))) s =
                  len /\
                  (if val bsize < val wc + val len then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_STUFFER_IS_FULL
                   else
                     read (memory :> bytes32(word_add stuffer (word 28))) s =
                     word_add wc (word_zx len) /\
                     read (memory :> bytes32(word_add stuffer (word 32))) s =
                     word(MAX (val hwm) (val wc + val len)) /\
                     (if ~(len = word 0) /\ bdata = word 0 /\ wc = word 0
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_NULL
                      else
                        read X0 s = word 0 /\
                        read (memory :> bytelist
                               (word_add bdata (word(val wc)),val len)) s =
                        REPLICATE (val len) (word 0x77)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)] ,,
           (if stuffer = word 0 \/ reservation = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val bsize < val wc + val len
            then MAYCHANGE [memory :> bytes(reservation,13);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val len);
                            memory :> bytes(reservation,13);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
