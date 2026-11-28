(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_set_psk_mode(conn, mode) in the image: the choice of the   *)
(* kind of pre-shared keys that the struct s2n_connection at conn uses, the  *)
(* 32-bit mode being S2N_PSK_MODE_RESUMPTION (0) or S2N_PSK_MODE_EXTERNAL    *)
(* (1). If conn is NULL, the error S2N_ERR_NULL is reported; for any other   *)
(* mode, S2N_ERR_INVALID_ARGUMENT. If the connection already has keys (the   *)
(* 32-bit length len of the list of its pre-shared keys, at                  *)
(* s2n_connection__psk_params__psk_list__len, is not 0) of another type than *)
(* mode (the 32-bit type ty at s2n_connection__psk_params__type), the mode   *)
(* cannot change: the error S2N_ERR_PSK_MODE is reported. The result is -1   *)
(* on these errors. Otherwise the type becomes mode, the flag                *)
(* psk_mode_overridden is set (bit 3 of the byte at                          *)
(* s2n_connection__psk_mode_overridden, which is 1, by a load and a store of *)
(* the 32-bit word w at conn, whose bit 11 it is), and the result is 0.      *)
(*                                                                           *)
(* The function uses 16 bytes of stack for its frame, which the connection   *)
(* must not overlap (it is read and written after the frame is stored), and  *)
(* writes the thread-local variables only on its errors and the connection   *)
(* only on success.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_set_psk_mode"; "s2n_connection_size";
   "s2n_connection__psk_params__type";
   "s2n_connection__psk_params__psk_list__len"; "S2N_ERR_NULL";
   "S2N_ERR_INVALID_ARGUMENT"; "S2N_ERR_PSK_MODE"];;

let S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn mode w ty len pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_psk_mode) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = mode /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = w /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__psk_params__type))) s = ty /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__psk_params__psk_list__len)))
                         s = len) /\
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
                else if ~(mode = word 0) /\ ~(mode = word 1) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ARGUMENT
                else if ~(len = word 0) /\ ~(ty = mode) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_PSK_MODE
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__psk_params__type))) s = mode /\
                  read (memory :> bytes32 conn) s = word_or w (word 2048)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ ~(mode = word 0) /\ ~(mode = word 1) \/
               ~(len = word 0) /\ ~(ty = mode)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(conn,4);
                   memory :> bytes(word_add conn
                     (word s2n_connection__psk_params__type),4)]))`;;

let S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
