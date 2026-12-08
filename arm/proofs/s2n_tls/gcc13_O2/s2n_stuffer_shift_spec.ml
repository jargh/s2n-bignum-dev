(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_shift(stuffer) in the image moves the unread bytes of a       *)
(* stuffer to the start of its blob: for the struct s2n_stuffer at stuffer   *)
(* (as in s2n_stuffer_init_spec.ml; data, size, allocated and g are the      *)
(* data pointer, the size, the allocated size and the byte of the growable   *)
(* flag of its blob, rc, wc and hwm its read cursor, write cursor and high   *)
(* water mark, and fl the byte of its flags), if stuffer is NULL the error   *)
(* S2N_ERR_NULL is reported and the result is -1 (not covered by the         *)
(* statement). Otherwise it copies the 40 bytes of the stuffer to a struct   *)
(* of its own stack frame, checks the blob of the copy with                  *)
(* s2n_blob_validate, sets the read and write cursors of the copy to 0, and  *)
(* writes the wc - rc bytes at data + rc into the copy with                  *)
(* s2n_stuffer_write_bytes (see s2n_stuffer_write_bytes_spec.ml: they are    *)
(* moved to the start of the blob by memmove, which allows the overlap, and  *)
(* the write cursor of the copy becomes wc - rc, its high water mark the     *)
(* larger of hwm and wc - rc, that is hwm). Then the copy is written back to *)
(* the stuffer: its read cursor becomes 0, its write cursor wc - rc, and its *)
(* blob, its high water mark and its flags are as they were. The result is   *)
(* 0. Nothing is wiped: the bytes of the blob from wc - rc on keep their     *)
(* values.                                                                   *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer that the code     *)
(* needs (rc <= wc <= hwm <= size, the data pointer not NULL, and the blob   *)
(* not reaching the end of the address space: the bytes then fit and every   *)
(* callee succeeds). The source bytes x (the wc - rc bytes at data + rc) are *)
(* those of the entry; the frame has the bytes written at data. It uses 96   *)
(* bytes of stack for its frame and 128 more for s2n_stuffer_write_bytes     *)
(* (s2n_blob_validate needs less).                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_shift"; "got_memmove"; "tls_s2n_errno"];;

let S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer data size allocated g rc wc hwm fl x pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(stuffer = word 0) /\ ~(data = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val size /\
     val data + val size < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 224),224))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; stuffer,40; data,val size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          stuffer,40; data,val size] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          data,val size] /\
     ALL (nonoverlapping (data,val size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_shift) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(word_add data (word(val rc)),
                                     val wc - val rc)) s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(val wc - val rc) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(data,val wc - val rc)) s = x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 224),224);
                      memory :> bytes(stuffer,40);
                      memory :> bytes(data,val wc - val rc);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let () =
  if frees S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_STUFFER_SHIFT_..._STMT";;

let S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
