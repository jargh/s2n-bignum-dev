(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_reset(conn) in the image resets the key schedule   *)
(* of the struct s2n_connection at conn to its start, where the records of   *)
(* both directions are protected with the initial crypto parameters: if conn *)
(* is NULL, or its pointer init to the initial crypto parameters (at         *)
(* s2n_connection__initial) is NULL, the error S2N_ERR_NULL is reported and  *)
(* the result is -1; otherwise the 32-bit type of the last extracted secret  *)
(* (at s2n_connection__secrets__extract_secret_type) becomes 0 (no secret),  *)
(* the pointers to the crypto parameters of the client and of the server (at *)
(* s2n_connection__client and s2n_connection__server) both become init, and  *)
(* the result is 0.                                                          *)
(*                                                                           *)
(* The frame is conditional: on the errors only the stack and the            *)
(* thread-local block are written, on success only the 20 bytes of the three *)
(* fields (which follow each other). The function uses 16 bytes of stack.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_key_schedule_reset"; "s2n_connection__initial";
   "s2n_connection__secrets__extract_secret_type"; "s2n_connection__client";
   "s2n_connection__server"; "S2N_ERR_NULL"];;

let S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn init pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping
                (word_add conn (word s2n_connection__initial),8))
            [word_sub stackpointer (word 16),16] /\
          ALL (nonoverlapping
                (word_add conn
                   (word s2n_connection__secrets__extract_secret_type),20))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
             ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_key_schedule_reset) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64
                          (word_add conn (word s2n_connection__initial))) s =
                    init) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ init = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__secrets__extract_secret_type)))
                       s = word 0 /\
                  read (memory :> bytes64
                         (word_add conn (word s2n_connection__client))) s =
                  init /\
                  read (memory :> bytes64
                         (word_add conn (word s2n_connection__server))) s =
                  init))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ init = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__secrets__extract_secret_type),
                     20)]))`;;

let S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
