(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_share_send_check_ecdhe(conn) in the image: the check, by   *)
(* the server before it sends the elliptic-curve key_share entry of its      *)
(* ServerHello (RFC 8446, 4.2.8), that the connection at conn has what that  *)
(* entry needs: the curve negotiated for the server's parameters             *)
(* (kex_params.server_ecc_evp_params.negotiated_curve, scurve) and the       *)
(* client's share for the same curve (the curve ccurve and the key cpkey of  *)
(* kex_params.client_ecc_evp_params). For a NULL conn the error S2N_ERR_NULL *)
(* is reported; otherwise the curve preferences of the connection's security *)
(* policy are obtained with s2n_connection_get_ecc_preferences (as in        *)
(* s2n_connection_get_ecc_preferences_spec.ml, with config, override,        *)
(* cpolicy and prefs; its errors are those of the result -1 below), and then *)
(* the error S2N_ERR_NULL is reported if prefs or scurve is NULL, and        *)
(* S2N_ERR_BAD_KEY_SHARE if ccurve is not scurve or cpkey is NULL. The       *)
(* result is 0 if all the checks pass and -1 after an error. The function    *)
(* writes no memory but the stack and s2n-tls's thread-local variables: it   *)
(* uses 48 bytes of stack for its frame and 16 more for its callee, which    *)
(* the connection, the configuration and the policy must not overlap, and    *)
(* which must not contain the address 0 (the address of the callee's output  *)
(* in the frame is then not NULL); the connection must not overlap the       *)
(* thread-local variables either.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the two struct s2n_ecc_evp_params of the    *)
(* connection's kex_params.                                                  *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_ecdhe_server_curve",
  layout "s2n_connection__kex_params__server_ecc_evp_params__negotiated_curve";
  "s2n_ecdhe_server_pkey",
  layout "s2n_connection__kex_params__server_ecc_evp_params__evp_pkey";
  "s2n_ecdhe_client_curve",
  layout "s2n_connection__kex_params__client_ecc_evp_params__negotiated_curve";
  "s2n_ecdhe_client_pkey",
  layout "s2n_connection__kex_params__client_ecc_evp_params__evp_pkey"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_share_send_check_ecdhe";
   "s2n_connection_get_ecc_preferences"; "s2n_connection__config";
   "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_security_policy__ecc_preferences";
   "S2N_ERR_NULL"; "S2N_ERR_INVALID_ECC_PREFERENCES";
   "S2N_ERR_BAD_KEY_SHARE"];;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn config override cpolicy prefs scurve ccurve cpkey pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
              [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 64),64) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word 64),64))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_key_share_send_check_ecdhe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__ecc_preferences)))
                                    s = prefs)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = scurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_curve))) s = ccurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_pkey))) s = cpkey) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ECC_PREFERENCES
                else if prefs = word 0 \/ scurve = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(ccurve = scurve) \/ cpkey = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_KEY_SHARE
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
