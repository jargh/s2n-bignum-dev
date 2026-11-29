(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_increment_sequence_number(blob) in the image: for the struct s2n_blob *)
(* at blob (as in s2n_blob_init_spec.ml; data and n are its data pointer and *)
(* its 32-bit size) whose n bytes l are a number in network byte order (its  *)
(* value tls_num l, as in common/tls13.ml), the bytes become those of        *)
(* tls_num l + 1 modulo 256^n, by adding 1 to the last byte and carrying     *)
(* into the bytes before it while a byte wraps around to 0. If the number    *)
(* does not wrap around the result is 0; if it does (all the bytes were      *)
(* 0xff, and are now 0) the error S2N_ERR_RECORD_LIMIT is reported and the   *)
(* result is -1. For n = 0 nothing changes and the result is 0. It uses 32   *)
(* bytes of stack for its frame.                                             *)
(*                                                                           *)
(* The code does not test blob, which the statement assumes is not NULL. The *)
(* statement covers sizes up to 8, as for TLS sequence numbers (8 bytes).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_increment_sequence_number"; "S2N_ERR_RECORD_LIMIT"];;

let S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!blob data n l pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(blob = word 0) /\ val n <= 8 /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; blob,12] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (data,val n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 32),32; tlsb,libs2n_tls_size; ea,el;
          blob,12]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_increment_sequence_number) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = blob /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = n /\
               read (memory :> bytelist(data,val n)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val n = 0 then read X0 s = word 0
                else
                  read (memory :> bytelist(data,val n)) s =
                  tls_uint (val n) (tls_num l + 1) /\
                  (if tls_num l + 1 < 256 EXP val n then read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_RECORD_LIMIT)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32);
                      memory :> bytes(data,val n)] ,,
           (if ~(val n = 0) /\ 256 EXP val n <= tls_num l + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(data,val n)]))`;;

let S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
