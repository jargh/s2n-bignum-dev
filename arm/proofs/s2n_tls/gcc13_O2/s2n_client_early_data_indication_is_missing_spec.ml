(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_early_data_indication_is_missing(conn) in the image: the       *)
(* if_missing callback of the extension type                                 *)
(* s2n_client_early_data_indication_extension, called when a ClientHello has *)
(* no early_data extension (RFC 8446, 4.2.10), for the struct s2n_connection *)
(* at conn, whose 32-bit state of early data at                              *)
(* s2n_connection__early_data_state is cur. If cur is                        *)
(* S2N_EARLY_DATA_REJECTED (4), nothing is done and the result is 0.         *)
(* Otherwise the state is set to S2N_EARLY_DATA_NOT_REQUESTED (2) by         *)
(* s2n_connection_set_early_data_state (see its spec), which allows the      *)
(* change from the states 0 and 2 only: then the state becomes 2 and the     *)
(* result is 0; from any other state the error                               *)
(* S2N_ERR_INVALID_EARLY_DATA_STATE is reported and the result is -1.        *)
(*                                                                           *)
(* The function reads the state without testing conn for NULL, so the        *)
(* statement assumes that conn is not NULL, and that the state is not in the *)
(* code of the image or in the stack. It uses 16 bytes of stack for its      *)
(* frame and 16 more for s2n_connection_set_early_data_state, which it calls *)
(* only when cur is not 4; the frame then has the state and the thread-local *)
(* variables on both outcomes, as the statement of the callee does.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_early_data_indication_is_missing";
   "s2n_connection__early_data_state"; "S2N_ERR_INVALID_EARLY_DATA_STATE"];;

let S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cur pc returnaddress stackpointer tga tlsb ea el ev.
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
     ~(conn = word 0) /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__early_data_state),4))
         [word pc,libs2n_size; word_sub stackpointer (word 32),32]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_client_early_data_indication_is_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = cur /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if cur = word 4 then
                  read X0 s = word 0
                else if cur = word 0 \/ cur = word 2 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__early_data_state))) s = word 2
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_EARLY_DATA_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if cur = word 4
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__early_data_state),4);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
