(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_write_reservation(reservation, u) in the image writes the     *)
(* 32-bit unsigned u in the bytes reserved by s2n_stuffer_reserve, recorded  *)
(* in the struct s2n_stuffer_reservation at reservation (the stuffer pointer *)
(* st at 0, the 32-bit write cursor rwc at 8 and the 8-bit length len at     *)
(* 12): the len bytes at rwc in the blob of the stuffer become tls_uint len  *)
(* (val u) of common/tls13.ml, u in network byte order (RFC 8446, 3.3).      *)
(* With the fields of the stuffer as in s2n_stuffer_write_bytes_spec.ml and  *)
(* rc its read cursor (at 24): it first calls                                *)
(* s2n_stuffer_reservation_validate(reservation), which reports              *)
(* S2N_ERR_NULL if reservation or st is NULL and S2N_ERR_SAFETY if the       *)
(* reserved bytes are not between the read and write cursors, and returns   *)
(* -1 if that fails. Otherwise it sets the write cursor to rwc, calls        *)
(* s2n_stuffer_validate (which succeeds) and, if len is more than 4 or u     *)
(* does not fit in len bytes, reports S2N_ERR_SIZE_MISMATCH (the result is   *)
(* then -1); otherwise it calls s2n_stuffer_write_network_order(st, u, len), *)
(* which stores the bytes (the write cursor then advances to rwc + len, and  *)
(* the high water mark becomes at least that), and the result is 0, or, if   *)
(* len is not zero and the data pointer of the blob is NULL, reports         *)
(* S2N_ERR_NULL (the result is then -1). Finally, in all these cases, it     *)
(* sets the write cursor back to wc. The high water mark ends unchanged,     *)
(* since the reserved bytes are before the write cursor. It uses 48 bytes of *)
(* stack for its frame and 176 more for its callees.                         *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer that the code     *)
(* needs (in release builds of s2n-tls, s2n_stuffer_validate does not check  *)
(* them): the write cursor is at most the high water mark, which is at most  *)
(* the size of the blob, whose data do not wrap around the end of the        *)
(* address space. All the bytes that the callees reserve then fit in the     *)
(* blob, so s2n_stuffer_resize is not called.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reservation_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_network_order_spec.ml";;

let S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!reservation u st rwc len bdata bsize rc wc hwm pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 224),224))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(reservation = word 0)
      ==> ALL (nonoverlapping (reservation,13))
           [word_sub stackpointer (word 224),224; tlsb,libs2n_tls_size] /\
          (~(st = word 0)
           ==> val wc <= val hwm /\ val hwm <= val bsize /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (st,40))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1;
                 word_sub stackpointer (word 224),224;
                 tlsb,libs2n_tls_size; ea,el; bdata,val bsize;
                 reservation,13] /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word_sub stackpointer (word 224),224;
                 reservation,13]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_reservation) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = reservation /\ read W1 s = u /\
               read (memory :> bytes64 reservation) s = st /\
               read (memory :> bytes32(word_add reservation (word 8))) s =
               rwc /\
               read (memory :> bytes8(word_add reservation (word 12))) s =
               len /\
               read (memory :> bytes64 st) s = bdata /\
               read (memory :> bytes32(word_add st (word 8))) s = bsize /\
               read (memory :> bytes32(word_add st (word 24))) s = rc /\
               read (memory :> bytes32(word_add st (word 28))) s = wc /\
               read (memory :> bytes32(word_add st (word 32))) s = hwm /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if reservation = word 0 \/ st = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rwc + val len \/ val rwc < val rc then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read (memory :> bytes32(word_add st (word 28))) s = wc /\
                  read (memory :> bytes32(word_add st (word 32))) s = hwm /\
                  (if 4 < val len \/ 2 EXP (8 * val len) <= val u then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SIZE_MISMATCH
                   else if ~(len = word 0) /\ bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytelist
                            (word_add bdata (word(val rwc)),val len)) s =
                     tls_uint (val len) (val u))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 224),224)] ,,
           (if reservation = word 0 \/ st = word 0 \/
               val wc < val rwc + val len \/ val rwc < val rc
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if 4 < val len \/ 2 EXP (8 * val len) <= val u
            then MAYCHANGE [memory :> bytes(word_add st (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val rwc)),
                                            val len);
                            memory :> bytes(word_add st (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
