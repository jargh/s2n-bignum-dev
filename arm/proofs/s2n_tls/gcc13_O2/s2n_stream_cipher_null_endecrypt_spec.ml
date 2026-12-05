(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stream_cipher_null_endecrypt(key, in, out) in the image, the encrypt  *)
(* and decrypt function of s2n_null_cipher (the stream cipher of the records *)
(* written and read before keys are established), for the structs s2n_blob  *)
(* at in and out (data pointers idata and odata at offset 0, 32-bit sizes    *)
(* isize and osize at offset 8); key is not used:                            *)
(*                                                                           *)
(*  - if osize is below isize, the error S2N_ERR_SIZE_MISMATCH is reported   *)
(*    and the result is -1;                                                  *)
(*  - otherwise, if osize is 0 or the data pointers are equal (the record    *)
(*    layer protects records in place, with in and out the same blob), the   *)
(*    result is 0 and nothing else changes;                                  *)
(*  - otherwise s2n_ensure_memmove_trace(odata, idata, osize) copies the     *)
(*    osize bytes at idata (osize, not isize, bytes are read from in) to     *)
(*    odata and the result is 0; if odata or idata is NULL it reports        *)
(*    S2N_ERR_NULL and returns NULL, and the function then reports           *)
(*    S2N_ERR_NULL again and its result is -1.                               *)
(*                                                                           *)
(* The function uses 16 bytes of stack for its frame and 16 more for         *)
(* s2n_ensure_memmove_trace. The statement assumes that the blobs are        *)
(* outside the stack and, for the copy, that the destination is outside the  *)
(* image, the GOT slots, the flag of the stack traces, the TLS block, the    *)
(* region (ea,el) and the stack, and the source outside the stack.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stream_cipher_null_endecrypt"; "s2n_ensure_memmove_trace";
   "got_memmove"; "S2N_ERR_SIZE_MISMATCH"; "S2N_ERR_NULL"];;

let S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!key inb outb idata isize odata osize x pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; inb,24; outb,24] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (val isize <= val osize /\ ~(osize = word 0) /\ ~(idata = odata)
      ==> ALL (nonoverlapping (odata,val osize))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            tlsb,libs2n_tls_size; ea,el;
            word_sub stackpointer (word 32),32] /\
          nonoverlapping (idata,val osize)
                         (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stream_cipher_null_endecrypt) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [key; inb; outb] s /\
               read (memory :> bytes64 inb) s = idata /\
               read (memory :> bytes32(word_add inb (word 8))) s = isize /\
               read (memory :> bytes64 outb) s = odata /\
               read (memory :> bytes32(word_add outb (word 8))) s = osize /\
               read (memory :> bytes(idata,val osize)) s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val osize < val isize then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else if osize = word 0 \/ idata = odata then
                  read X0 s = word 0
                else if odata = word 0 \/ idata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(odata,val osize)) s = x))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if val osize < val isize
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if osize = word 0 \/ idata = odata
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(odata,val osize);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
