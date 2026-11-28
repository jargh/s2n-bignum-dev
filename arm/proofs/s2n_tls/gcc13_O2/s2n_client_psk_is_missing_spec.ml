(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_psk_is_missing(conn) in the image: the if_missing callback of  *)
(* the extension type s2n_client_psk_extension, called when a ClientHello    *)
(* has no pre_shared_key extension (RFC 8446, 4.2.11), for the struct        *)
(* s2n_connection at conn. If conn is NULL, the error S2N_ERR_NULL is        *)
(* reported and the result is -1. Otherwise, if the 32-bit state of early    *)
(* data at s2n_connection__early_data_state is S2N_EARLY_DATA_REQUESTED (1:  *)
(* the client asked for early data), the missing extension is an error:      *)
(* S2N_ERR_UNSUPPORTED_EXTENSION is reported and the result is -1. In any    *)
(* other state the result is 0 (success).                                    *)
(*                                                                           *)
(* The relation with RFC 8446 (4.2.10): a client that sends early data must  *)
(* supply both the pre_shared_key and the early_data extensions; the state 1 *)
(* records a request for early data, so the function refuses such a request  *)
(* without a pre_shared_key extension.                                       *)
(*                                                                           *)
(* The function uses 16 bytes of stack for its frame, which the state must   *)
(* not overlap (it is read after the frame is stored), and writes the        *)
(* thread-local variables only on its errors.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_psk_is_missing"; "s2n_connection__early_data_state";
   "S2N_ERR_NULL"; "S2N_ERR_UNSUPPORTED_EXTENSION"];;

let S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn eds pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> nonoverlapping
           (word_add conn (word s2n_connection__early_data_state),4)
           (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_psk_is_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds) /\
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
                else if eds = word 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION
                else
                  read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ eds = word 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
