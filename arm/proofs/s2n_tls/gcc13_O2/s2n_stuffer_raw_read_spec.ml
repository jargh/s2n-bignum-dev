(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_raw_read(stuffer, n) in the image: for the struct s2n_stuffer *)
(* at stuffer (as in s2n_stuffer_init_spec.ml; data is the data pointer of   *)
(* its blob, rc and wc are its read and write cursors and fl is the byte of  *)
(* its flags) and a 32-bit unsigned n, if stuffer is not NULL and n bytes    *)
(* are left before the write cursor, the read cursor advances by n, the      *)
(* tainted flag (bit 2 of fl) is set, the other flags being unchanged, and   *)
(* the result is a pointer to the n bytes read, at the old read cursor in    *)
(* the data: data + rc, or NULL if data is NULL. Otherwise the error is      *)
(* reported (s2n_errno becomes S2N_ERR_NULL for a NULL stuffer and           *)
(* S2N_ERR_STUFFER_OUT_OF_DATA if fewer than n bytes are left) and the       *)
(* result is NULL. It checks the stuffer with s2n_blob_validate first. It    *)
(* uses 32 bytes of stack for its frame and 16 more for that of              *)
(* s2n_blob_validate. The statement assumes the invariant of a valid stuffer *)
(* that the code needs: the read cursor is at most the write cursor.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n data rc wc fl pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> val rc <= val wc /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_raw_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rc + val n then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read X0 s =
                  (if data = word 0 then word 0
                   else word_add data (word(val rc))) /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc n /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_or fl (word 4)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(word_add stuffer (word 36),1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
