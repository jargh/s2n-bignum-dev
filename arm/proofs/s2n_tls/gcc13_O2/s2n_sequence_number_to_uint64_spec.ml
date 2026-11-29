(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_sequence_number_to_uint64(blob, out) in the image: for the struct     *)
(* s2n_blob at blob (as in s2n_blob_init_spec.ml; data and n are its data    *)
(* pointer and its 32-bit size) whose n bytes l are a number in network      *)
(* byte order (most significant first, its value tls_num l as in            *)
(* common/tls13.ml), if blob is not NULL the 64-bit word at out becomes      *)
(* tls_num l (0 for n = 0) and the result is 0; otherwise the error          *)
(* S2N_ERR_NULL is reported and the result is -1, with 16 bytes of stack for *)
(* the frame of the report. The word at out is set to 0 before the size is   *)
(* tested, and then to the value of the bytes read so far after each byte,   *)
(* from the last one; out is not tested.                                     *)
(*                                                                           *)
(* The statement covers sizes up to 8, as for TLS sequence numbers (8        *)
(* bytes): the code adds each byte shifted by a multiple of 8 bits that it   *)
(* keeps in a byte and that the shift instruction takes modulo 64, so for    *)
(* longer blobs the result is not the value of the bytes.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_sequence_number_to_uint64"; "S2N_ERR_NULL"];;

let S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!blob out data n l pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(blob = word 0)
      ==> val n <= 8 /\
          ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; blob,12; data,val n])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_sequence_number_to_uint64) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = blob /\ read X1 s = out /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = n /\
               read (memory :> bytelist(data,val n)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if blob = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s = word(tls_num l)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if blob = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(out,8)]))`;;

let S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
