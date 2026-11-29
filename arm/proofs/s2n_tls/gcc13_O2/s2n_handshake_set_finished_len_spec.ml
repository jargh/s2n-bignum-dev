(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_set_finished_len(conn, len) in the image records the length *)
(* len (an 8-bit unsigned) of the verify_data of the Finished messages of    *)
(* the struct s2n_connection at conn, in the byte fl at                      *)
(* s2n_connection__handshake__finished_len (0 while no length is recorded).  *)
(* If conn is NULL the error S2N_ERR_NULL is reported. If len is 0 or more   *)
(* than 48, or if a length different from len is already recorded (fl is    *)
(* neither 0 nor len), the error S2N_ERR_SAFETY is reported. The result is   *)
(* then -1. Otherwise len is stored in that byte (if fl is 0; if fl is len   *)
(* it is left as it is) and the result is 0. It uses 16 bytes of stack for   *)
(* its frame, and writes the thread-local variables only on its error paths. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_set_finished_len";
   "s2n_connection__handshake__finished_len"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;

let S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn len fl pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(conn = word 0)
      ==> ALL (nonoverlapping
                (word_add conn (word s2n_connection__handshake__finished_len),
                 1))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_set_finished_len) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = len /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__handshake__finished_len))) s =
                    fl) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if len = word 0 \/ 48 < val len \/
                        ~(fl = word 0) /\ ~(fl = len) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__finished_len))) s =
                  len))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ len = word 0 \/ 48 < val len \/
               ~(fl = word 0) /\ ~(fl = len)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                             (word s2n_connection__handshake__finished_len),
                             1)]))`;;

let S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
