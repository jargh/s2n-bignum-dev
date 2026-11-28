(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_client_auth_type(conn, client_auth_type) in the image  *)
(* stores at client_auth_type the 32-bit type of client authentication of    *)
(* the struct s2n_connection at conn: the type set on the connection if its  *)
(* flag client_cert_auth_type_overridden (the byte cov) is not 0, otherwise  *)
(* the type set on its configuration cfg (the pointer at                     *)
(* s2n_connection__config) if the configuration's flag of the same name (the *)
(* byte fov) is not 0, otherwise 2 (S2N_CERT_AUTH_OPTIONAL) for a client     *)
(* (mode 1, S2N_CLIENT) and 0 (S2N_CERT_AUTH_NONE) for a server:             *)
(* s2n_client_auth_type_gcc13_O2 below; the result is then 0. If conn, cfg   *)
(* or client_auth_type is NULL, the error S2N_ERR_NULL is reported and the   *)
(* result is -1. It uses 16 bytes of stack for its frame, and writes no      *)
(* other memory than the type (on the paths without error) and s2n-tls's     *)
(* thread-local variables (on the error paths). The statement assumes that   *)
(* the connection and the configuration are separate from the frame.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_get_client_auth_type"; "s2n_connection__config";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__mode";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_connection_size";
   "s2n_config_size"; "S2N_ERR_NULL"];;

(* The type of client authentication from the overriding flags and types of *)
(* the connection (cov, ctype) and of its configuration (fov, ftype) and    *)
(* the mode of the connection.                                              *)

let s2n_client_auth_type_gcc13_O2 = new_definition
 `s2n_client_auth_type_gcc13_O2 (cov:byte) (ctype:int32) (fov:byte)
                                (ftype:int32) (mode:int32) =
    if ~(cov = word 0) then ctype
    else if ~(fov = word 0) then ftype
    else if mode = word 1 then word 2 else word 0`;;

let S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out cfg cov ctype mode fov ftype pc returnaddress stackpointer
   tga tlsb ea el ev.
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
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,4))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16]) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16) /\
          (~(cfg = word 0)
           ==> nonoverlapping (cfg,s2n_config_size)
                              (word_sub stackpointer (word 16),16)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_client_auth_type) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes8(word_add conn
                     (word s2n_connection__client_cert_auth_type_overridden)))
                         s = cov /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__client_cert_auth_type))) s =
                    ctype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    (~(cfg = word 0)
                     ==> read (memory :> bytes8(word_add cfg
                          (word s2n_config__client_cert_auth_type_overridden)))
                              s = fov /\
                         read (memory :> bytes32(word_add cfg
                          (word s2n_config__client_cert_auth_type))) s =
                         ftype)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ cfg = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ cfg = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,4)]))`;;

let S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
