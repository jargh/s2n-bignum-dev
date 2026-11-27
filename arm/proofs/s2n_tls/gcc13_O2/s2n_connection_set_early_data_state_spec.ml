(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_set_early_data_state(conn, next) in the image: the change  *)
(* of the state of early data (0-RTT) of the struct s2n_connection at conn,  *)
(* the 32-bit field at s2n_connection__early_data_state, to the 32-bit       *)
(* value next. If conn is NULL, the error S2N_ERR_NULL is reported. If the   *)
(* state is next already, nothing is done. Otherwise next must be one of the *)
(* states 1 to 5 and the current state must be the one that the table        *)
(* rodata_valid_previous_states of the image gives for next: the entries 0,  *)
(* 0, 0, 1, 1 and 3 for the states 0 to 5 (so the states 1 and 2 follow 0,   *)
(* 3 and 4 follow 1, and 5 follows 3); the state then becomes next. Any      *)
(* other change is refused with the error S2N_ERR_INVALID_EARLY_DATA_STATE   *)
(* (reported from three places, for next 0, next above 5 and the wrong       *)
(* current state). The result is 0, or -1 on errors.                         *)
(* s2n_early_data_transition_gcc13_O2 below gives the changes allowed. The   *)
(* function uses 16 bytes of stack for its frame.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_connection__early_data_state");;
let () = ignore(layout "rodata_valid_previous_states");;

(* ------------------------------------------------------------------------- *)
(* The changes of state that the function allows: none, or to a state from 1 *)
(* to 5 from the entry of the table of valid previous states for it.         *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_previous_gcc13_O2 = new_definition
 `s2n_early_data_previous_gcc13_O2 = [0; 0; 0; 1; 1; 3]`;;

let s2n_early_data_transition_gcc13_O2 = new_definition
 `s2n_early_data_transition_gcc13_O2 (cur:int32) (next:int32) <=>
    cur = next \/
    1 <= val next /\ val next <= 5 /\
    val cur = EL (val next) s2n_early_data_previous_gcc13_O2`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn next cur pc returnaddress stackpointer tga tlsb ea el ev.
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
                (word_add conn (word s2n_connection__early_data_state),4))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_early_data_state) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = next /\
               (~(conn = word 0)
                ==> read (memory :> bytes32
                           (word_add conn
                             (word s2n_connection__early_data_state))) s =
                    cur) /\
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
                else if s2n_early_data_transition_gcc13_O2 cur next then
                  read X0 s = word 0 /\
                  read (memory :> bytes32
                         (word_add conn
                           (word s2n_connection__early_data_state))) s =
                  next
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_EARLY_DATA_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__early_data_state),4);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
