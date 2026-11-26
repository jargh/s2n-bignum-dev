(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_read_uint16(stuffer, u) in the image: if u is NULL, the error *)
(* S2N_ERR_NULL is reported and the result is -1; otherwise it calls         *)
(* s2n_stuffer_read_bytes(stuffer, buf, 2) for a 2-byte buffer buf in its    *)
(* frame and, if that returns 0, stores at u the 16-bit value of the two     *)
(* bytes read with the first byte as the high byte (the big-endian value, by *)
(* REV16), and returns 0, or otherwise returns -1. So, with the fields of    *)
(* the stuffer as in s2n_stuffer_read_bytes_spec.ml and w the 16-bit word at *)
(* the read cursor of the blob data (read little-endian, as bytes16 does):   *)
(* if u and stuffer are not NULL and at least 2 bytes are left before the    *)
(* write cursor, the read cursor advances by 2 and then, if the data pointer *)
(* of the blob is not NULL, word_bytereverse w is stored at u and the result *)
(* is 0. Otherwise the error is reported (s2n_errno becomes S2N_ERR_NULL for *)
(* NULL u or stuffer, S2N_ERR_STUFFER_OUT_OF_DATA if fewer than 2 bytes are  *)
(* left, and S2N_ERR_NULL for a NULL data pointer of the blob, after the     *)
(* read cursor has advanced) and the result is -1. It uses 48 bytes of stack *)
(* for its frame and 64 more for its callees; if u or stuffer is NULL, it    *)
(* writes no other memory than the stack and s2n-tls's thread-local          *)
(* variables. The statement assumes the invariants of a valid stuffer that   *)
(* s2n_stuffer_read_bytes needs.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;

let S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer u bdata bsize rc wc w pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(u = word 0) /\ ~(stuffer = word 0)
      ==> val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
            ea,el; bdata,val bsize; u,2] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (u,2))
           [word pc,libs2n_size; word_sub stackpointer (word 112),112])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_read_uint16) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = u /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes16(word_add bdata (word(val rc)))) s = w /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if u = word 0 \/ stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc (word 2) /\
                  (if bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes16 u) s = word_bytereverse w)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112)] ,,
           (if u = word 0 \/ stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(u,2);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
