(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_read_uint8(stuffer, u) in the image calls                     *)
(* s2n_stuffer_read_bytes(stuffer, u, 1) and returns 0 if that returns 0 and *)
(* -1 otherwise (the sign of its result). So, with the fields of the stuffer *)
(* as in s2n_stuffer_read_bytes_spec.ml: if u and stuffer are not NULL and   *)
(* the read cursor is before the write cursor, the read cursor advances by 1 *)
(* and then, if the data pointer of the blob is not NULL, the byte of the    *)
(* blob data at the old read cursor is stored at u and the result is 0.      *)
(* Otherwise the error is reported (s2n_errno becomes S2N_ERR_NULL for NULL  *)
(* u or stuffer, S2N_ERR_STUFFER_OUT_OF_DATA if no byte is left, and         *)
(* S2N_ERR_NULL for a NULL data pointer of the blob, after the read cursor   *)
(* has advanced) and the result is -1. It uses 16 bytes of stack for its     *)
(* frame and 64 more for its callees; if u or stuffer is NULL, it writes no  *)
(* other memory than the stack and s2n-tls's thread-local variables. The     *)
(* statement assumes the invariants of a valid stuffer that                  *)
(* s2n_stuffer_read_bytes needs.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;

let S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer u bdata bsize rc wc b pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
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
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size; ea,el;
            bdata,val bsize; u,1] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (u,1))
           [word pc,libs2n_size; word_sub stackpointer (word 80),80; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_read_uint8) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = u /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add bdata (word(val rc)))) s = b /\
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
                else if val wc < val rc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc (word 1) /\
                  (if bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes8 u) s = b)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if u = word 0 \/ stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(u,1);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
