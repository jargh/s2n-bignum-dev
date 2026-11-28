(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_wipe(stuffer) in the image: for the struct s2n_stuffer at     *)
(* stuffer (as in s2n_stuffer_init_spec.ml; bdata is the data pointer of its *)
(* blob, hwm its high water mark and fl the byte of its flags):              *)
(*                                                                           *)
(*  - a NULL stuffer: the error S2N_ERR_NULL is reported and the result is   *)
(*    -1;                                                                    *)
(*  - otherwise, after s2n_blob_validate (which cannot fail here), a high    *)
(*    water mark that is not 0 with a NULL data pointer: the error           *)
(*    S2N_ERR_NULL is reported and the result is -1;                         *)
(*  - otherwise the hwm bytes at bdata are overwritten with the wipe pattern *)
(*    0x77 (by memset through the PLT, which is not called for hwm 0), the   *)
(*    read and write cursors and the high water mark become 0, the tainted   *)
(*    flag (bit 2 of fl) is cleared, and the result is 0.                    *)
(*                                                                           *)
(* The memory written is the thread-local block on the error paths and, on  *)
(* the others, the 13 bytes of the stuffer from the read cursor to the flags *)
(* and the wiped bytes (and the thread-local block, which the statement of   *)
(* s2n_blob_validate has in its frame). It uses 32 bytes of stack for its    *)
(* frame and 16 more for that of s2n_blob_validate.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_wipe"; "got_memset"; "S2N_ERR_NULL"];;

let S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer bdata hwm fl pc returnaddress stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            tlsb,libs2n_tls_size]) /\
     (~(stuffer = word 0) /\ ~(bdata = word 0)
      ==> ALL (nonoverlapping (bdata,val hwm))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            ea,el; stuffer,40])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ ~(hwm = word 0) /\ bdata = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add stuffer (word 36))) s =
                  word_and fl (word 0xfb) /\
                  read (memory :> bytelist(bdata,val hwm)) s =
                  REPLICATE (val hwm) (word 0x77)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if stuffer = word 0 \/ ~(hwm = word 0) /\ bdata = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 24),13);
                            memory :> bytes(bdata,val hwm);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
