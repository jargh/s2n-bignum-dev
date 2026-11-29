(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_set_blocked_error_from_errno(conn, blocked) in the image sets the     *)
(* 32-bit s2n_blocked_status at blocked from the error code err in s2n_errno *)
(* (read through __tls_get_addr), for the struct s2n_connection at conn: if  *)
(* conn or blocked is NULL, the error S2N_ERR_NULL is reported and the       *)
(* result is -1. Otherwise the result is 0 and: for err =                    *)
(* S2N_ERR_ASYNC_BLOCKED (an asynchronous callback is pending), *blocked     *)
(* becomes 3 (S2N_BLOCKED_ON_APPLICATION_INPUT) and the flag paused of the   *)
(* handshake (bit 1 of the byte hp at s2n_connection__handshake__paused) is  *)
(* set; for err = S2N_ERR_EARLY_DATA_BLOCKED, *blocked becomes 4             *)
(* (S2N_BLOCKED_ON_EARLY_DATA); for any other error nothing changes. It uses *)
(* 32 bytes of stack for its frame.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_set_blocked_error_from_errno"; "s2n_connection__handshake__paused";
   "S2N_ERR_NULL"; "S2N_ERR_ASYNC_BLOCKED"; "S2N_ERR_EARLY_DATA_BLOCKED"];;

let S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked err hp pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ALL (nonoverlapping (blocked,4))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32;
            tlsb,libs2n_tls_size;
            word_add conn (word s2n_connection__handshake__paused),1] /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__handshake__paused),1))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32;
            tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_set_blocked_error_from_errno) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               err /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__paused))) s = hp /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  (err = word S2N_ERR_ASYNC_BLOCKED
                   ==> read (memory :> bytes32 blocked) s = word 3 /\
                       read (memory :> bytes8(word_add conn
                              (word s2n_connection__handshake__paused))) s =
                       word_or hp (word 2)) /\
                  (err = word S2N_ERR_EARLY_DATA_BLOCKED
                   ==> read (memory :> bytes32 blocked) s = word 4)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else if err = word S2N_ERR_ASYNC_BLOCKED
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32);
                            memory :> bytes(blocked,4);
                            memory :> bytes(word_add conn
                                 (word s2n_connection__handshake__paused),1)]
            else if err = word S2N_ERR_EARLY_DATA_BLOCKED
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32);
                            memory :> bytes(blocked,4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
