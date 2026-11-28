(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_wipe_n(stuffer, n) in the image removes the last n bytes      *)
(* written to the struct s2n_stuffer at stuffer (as in                       *)
(* s2n_stuffer_init_spec.ml; bdata is the data pointer and size the size of  *)
(* its blob, rc its read cursor and wc its write cursor) and overwrites them *)
(* with the wipe pattern 0x77. If stuffer is NULL the error S2N_ERR_NULL is  *)
(* reported and the result is -1. Otherwise, after s2n_blob_validate (which  *)
(* cannot fail here), for m the smaller of the 32-bit unsigned n and wc, the *)
(* write cursor becomes wc - m and the read cursor the smaller of rc and     *)
(* wc - m; then, if m is 0 the result is 0; if the address bdata + (wc - m)  *)
(* is NULL (which, for a blob that does not wrap around the end of the       *)
(* address space, means that bdata is NULL and m = wc) the error            *)
(* S2N_ERR_NULL is reported and the result is -1; otherwise memset writes    *)
(* the byte 0x77 to the m bytes from there and the result is 0. It uses 48   *)
(* bytes of stack for its frame and 16 more for that of s2n_blob_validate.   *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer that the code     *)
(* needs: the write cursor is at most the size of the blob, whose data do    *)
(* not wrap around the end of the address space.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n bdata size rc wc pc returnaddress stackpointer
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> val wc <= val size /\ val bdata + val size <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
            ea,el; bdata,val size] /\
          ALL (nonoverlapping (bdata,val size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_wipe_n) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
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
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(MIN (val rc) (val wc - MIN (val n) (val wc))) /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word(val wc - MIN (val n) (val wc)) /\
                  (if MIN (val n) (val wc) = 0 then read X0 s = word 0
                   else if bdata = word 0 /\ val wc <= val n then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytelist
                            (word_add bdata
                              (word(val wc - MIN (val n) (val wc))),
                             MIN (val n) (val wc))) s =
                     REPLICATE (MIN (val n) (val wc)) (word 0x77))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 24),8);
                            memory :> bytes(word_add bdata
                              (word(val wc - MIN (val n) (val wc))),
                              MIN (val n) (val wc));
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
