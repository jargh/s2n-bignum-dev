(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_write(stuffer, blob) in the image writes the bytes of the     *)
(* struct s2n_blob at blob (its data pointer data at 0 and its 32-bit size   *)
(* at 8) to the struct s2n_stuffer at stuffer (its fields as in              *)
(* s2n_stuffer_write_bytes_spec.ml). If stuffer is NULL the error            *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise it checks the    *)
(* blob of the stuffer and the blob with s2n_blob_validate (see its spec,    *)
(* which in this build only refuses a NULL pointer): for a NULL blob the     *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise it is      *)
(* s2n_stuffer_write_bytes(stuffer, data, size), a tail call (see its spec:  *)
(* the size bytes x at data are written at the write cursor, which advances  *)
(* by size, or the errors of that spec are reported). It uses 32 bytes of    *)
(* stack for its frame and 16 more for its callee s2n_blob_validate, and     *)
(* s2n_stuffer_write_bytes uses 128 bytes below the stack pointer of the     *)
(* call.                                                                     *)
(*                                                                           *)
(* As for s2n_stuffer_write_bytes, the statement covers only the cases where *)
(* the bytes fit or the stuffer is not growable (bit 1 of fl clear), and it  *)
(* assumes the invariants of a valid stuffer that the code needs. The fields *)
(* of the blob are read after the checks, so they must not be in the memory  *)
(* that those write.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_write"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_STUFFER_IS_FULL"];;

let S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer blob data size bdata bsize wc hwm fl x pc returnaddress stackpointer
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
     (~(stuffer = word 0) /\ ~(blob = word 0)
      ==> ALL (nonoverlapping (blob,12))
           [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size]) /\
     (~(size = word 0) /\ ~(data = word 0) /\ ~(stuffer = word 0) /\
      ~(blob = word 0)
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
               read PC s = word(pc + s2n_stuffer_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = size /\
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
               (if stuffer = word 0 \/ blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if size = word 0 then read X0 s = word 0
                else if data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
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
           (if stuffer = word 0 \/ blob = word 0 \/ size = word 0 \/
               data = word 0 \/ val bsize < val wc + val size
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val size);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
