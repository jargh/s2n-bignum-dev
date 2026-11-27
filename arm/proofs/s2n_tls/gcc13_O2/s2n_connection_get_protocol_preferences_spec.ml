(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_protocol_preferences(conn, out) in the image: the list *)
(* of application protocols (ALPN) that the struct s2n_connection at conn    *)
(* uses: a pointer to a struct s2n_blob (as in s2n_blob_init_spec.ml) stored *)
(* in the 8 bytes at out. If conn or out is NULL, the error S2N_ERR_NULL is  *)
(* reported. Otherwise the pointer at out is set to NULL; then, if the list  *)
(* of the connection, the blob at s2n_connection__application_protocols_     *)
(* overridden, is not empty (its 32-bit size osize is not 0), the pointer    *)
(* becomes the address of that blob; otherwise it becomes the address of     *)
(* the list of the configuration (the blob at                                *)
(* s2n_config__application_protocols of the struct s2n_config whose address  *)
(* config is at s2n_connection__config), or, for a NULL config, it stays     *)
(* NULL and the error S2N_ERR_NULL is reported. The result is 0, or -1 on    *)
(* errors. The function uses 16 bytes of stack for its frame.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_connection__application_protocols_overridden");;
let () =
  ignore(layout "s2n_connection__application_protocols_overridden__size");;
let () = ignore(layout "s2n_connection__config");;
let () = ignore(layout "s2n_config__application_protocols");;

let S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out osize config pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(conn = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size; ea,el;
            word_add conn
             (word s2n_connection__application_protocols_overridden__size),
            4;
            word_add conn (word s2n_connection__config),8] /\
          ALL (nonoverlapping (word_add conn
                (word s2n_connection__application_protocols_overridden__size),
                4))
           [word_sub stackpointer (word 16),16] /\
          ALL (nonoverlapping (word_add conn (word s2n_connection__config),8))
           [word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_connection_get_protocol_preferences) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                     (word
                      s2n_connection__application_protocols_overridden__size)))
                    s = osize /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(osize = word 0) then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word_add conn
                   (word s2n_connection__application_protocols_overridden)
                else if config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes64 out) s = word 0
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word_add config (word s2n_config__application_protocols)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
