(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_minimum_supported_version(conn, min_version) in the    *)
(* image: the lowest protocol version (numbered as in                        *)
(* s2n_connection_get_protocol_version_spec.ml) that the struct              *)
(* s2n_connection at conn supports, which is the minimum_protocol_version    *)
(* (the byte at s2n_security_policy__minimum_protocol_version, which is 0)   *)
(* of its security policy, raised to TLS 1.3 (34) if QUIC is enabled. If     *)
(* min_version is NULL, the error S2N_ERR_NULL is reported and the result is *)
(* -1. Otherwise it calls s2n_connection_get_security_policy (see its        *)
(* statement for the fields: the policy is override if that is not NULL and  *)
(* cpolicy otherwise) and returns -1 if that fails, with the error           *)
(* S2N_ERR_NULL for a NULL conn or config and                                *)
(* S2N_ERR_INVALID_SECURITY_POLICY if neither policy is set. Otherwise it    *)
(* stores the minimum version pmin of the policy at min_version, calls       *)
(* s2n_connection_is_quic_enabled (see its statement for the flags cflags    *)
(* and fflags) and, if QUIC is enabled, replaces it by the maximum of pmin   *)
(* and 34; the result is 0. The fields of NULL pointers are not read. It     *)
(* uses 48 bytes of stack for its frame and 16 more for its callee, which    *)
(* the connection, the configuration, the policy and min_version must not    *)
(* overlap; the first three must also not overlap s2n-tls's thread-local     *)
(* variables or min_version.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn min_version config override cpolicy pmin cflags fflags pc
   returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 64),64;
                 tlsb,libs2n_tls_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy else override),
                           s2n_security_policy_size))
                     [word_sub stackpointer (word 64),64;
                      tlsb,libs2n_tls_size]))) /\
     (~(min_version = word 0)
      ==> ALL (nonoverlapping (min_version,1))
           [word pc,libs2n_size; word_sub stackpointer (word 64),64] /\
          (~(conn = word 0)
           ==> nonoverlapping (min_version,1) (conn,s2n_connection_size) /\
               (~(config = word 0)
                ==> nonoverlapping (min_version,1)
                                   (config,s2n_config_size))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_connection_get_minimum_supported_version) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = min_version /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes8 conn) s = cflags /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         read (memory :> bytes8 config) s = fflags /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes8
                                     (if override = word 0 then cpolicy
                                      else override)) s = pmin))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if min_version = word 0 \/ conn = word 0 \/
                   config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_SECURITY_POLICY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 min_version) s =
                  (if bit 2 cflags \/ bit 1 fflags
                   then word(MAX (val pmin) 34) else pmin)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(min_version,1);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
