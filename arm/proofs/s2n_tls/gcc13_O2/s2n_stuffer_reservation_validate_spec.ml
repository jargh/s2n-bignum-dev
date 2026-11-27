(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_reservation_validate(reservation) in the image checks the     *)
(* struct s2n_stuffer_reservation at reservation, as s2n_stuffer_reserve     *)
(* records it (the stuffer pointer st at 0, the 32-bit write cursor rwc at 8 *)
(* and the 8-bit length len at 12): with rc and wc the read and write        *)
(* cursors of the stuffer (at 24 and 28), if reservation or st is NULL the   *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise it calls   *)
(* s2n_blob_validate on the blob of the stuffer (which succeeds), and if the *)
(* len bytes at rwc are not between the cursors (rwc + len overflows 32 bits *)
(* or is more than wc, or rwc is less than rc), the error S2N_ERR_SAFETY is  *)
(* reported and the result is -1; otherwise the result is 0. It writes no    *)
(* memory other than the stack and s2n-tls's thread-local variables, and it  *)
(* uses 48 bytes of stack for its frame and 16 more for s2n_blob_validate.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!reservation st rwc len rc wc pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(reservation = word 0)
      ==> nonoverlapping (reservation,13)
                         (word_sub stackpointer (word 64),64) /\
          (~(st = word 0)
           ==> ALL (nonoverlapping (st,40))
                [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_reservation_validate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = reservation /\
               read (memory :> bytes64 reservation) s = st /\
               read (memory :> bytes32(word_add reservation (word 8))) s =
               rwc /\
               read (memory :> bytes8(word_add reservation (word 12))) s =
               len /\
               read (memory :> bytes32(word_add st (word 24))) s = rc /\
               read (memory :> bytes32(word_add st (word 28))) s = wc /\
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
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
