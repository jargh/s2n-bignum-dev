(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_signature_preferences(conn, sig_preferences) in the    *)
(* image: the signature preferences (the struct s2n_signature_preferences of *)
(* the signature schemes that the policy allows, in the order of preference) *)
(* of the security policy of the struct s2n_connection at conn, which is the *)
(* connection's own policy (the pointer override at                          *)
(* s2n_connection__security_policy_override) if that is not NULL, and        *)
(* otherwise that of its configuration (the pointer cpolicy at               *)
(* s2n_config__security_policy in the struct s2n_config at config, the       *)
(* pointer at s2n_connection__config), as for                                *)
(* s2n_connection_get_security_policy, which the code does not call. If      *)
(* conn, config and sig_preferences are not NULL and one of the two          *)
(* policies is, the pointer at s2n_security_policy__signature_preferences in *)
(* the policy is stored at sig_preferences; the result is then 0 if that     *)
(* pointer is not NULL. Otherwise the error is reported (s2n_errno becomes   *)
(* S2N_ERR_NULL for a NULL conn, config or sig_preferences,                  *)
(* S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES if neither policy is set *)
(* and S2N_ERR_NULL for a NULL pointer in the policy, after the store; the   *)
(* debug information is set and s2n_calculate_stacktrace is called) and the  *)
(* result is -1. The fields of NULL pointers are not read. The code is that  *)
(* of s2n_connection_get_ecc_preferences with another field of the policy    *)
(* and another error code. It uses 16 bytes of stack for its frame, which    *)
(* the connection, the configuration and the policy must not overlap.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_security_policy__signature_preferences");;
let () = ignore(layout "S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES");;

let S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sig_preferences config override cpolicy prefs pc returnaddress
   stackpointer tga tlsb ea el ev.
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
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 16),16) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word 16),16)))) /\
     (~(sig_preferences = word 0)
      ==> ALL (nonoverlapping (sig_preferences,8))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_connection_get_signature_preferences) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = sig_preferences /\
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
                                  s2n_security_policy__signature_preferences)))
                                    s = prefs))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ config = word 0 \/
                   sig_preferences = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES
                else
                  read (memory :> bytes64 sig_preferences) s = prefs /\
                  (if prefs = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else read X0 s = word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(sig_preferences,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
