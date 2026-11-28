(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_is_client_auth_enabled(conn) in the image: whether client  *)
(* authentication is enabled for the struct s2n_connection at conn. It calls *)
(* s2n_connection_get_client_auth_type(conn, &type) for a 32-bit type in its *)
(* frame (initially 0); if that fails (conn or its configuration cfg is      *)
(* NULL: the error S2N_ERR_NULL is reported) the result is -1, and otherwise *)
(* it is 1 if the type (s2n_client_auth_type_gcc13_O2 of                     *)
(* s2n_connection_get_client_auth_type_spec.ml) is not 0                     *)
(* (S2N_CERT_AUTH_NONE) and 0 if it is. It uses 32 bytes of stack for its    *)
(* frame and 16 more for its callee, and writes no other memory than the     *)
(* stack and, on the error path, s2n-tls's thread-local variables. The       *)
(* statement assumes that the connection and the configuration are separate *)
(* from the stack.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_client_auth_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_is_client_auth_enabled"; "s2n_connection__config";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__mode";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_connection_size";
   "s2n_config_size"; "S2N_ERR_NULL"];;

let S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cfg cov ctype mode fov ftype pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48) /\
          (~(cfg = word 0)
           ==> nonoverlapping (cfg,s2n_config_size)
                              (word_sub stackpointer (word 48),48)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_is_client_auth_enabled) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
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
               (if conn = word 0 \/ cfg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s =
                  (if s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode =
                      word 0
                   then word 0 else word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ cfg = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 48),
                                            48)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),
                                            48)]))`;;

let S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
