(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_event_handshake_populate(conn, event) in the image: fills in the      *)
(* handshake event at event (a struct s2n_event_handshake, its layout in     *)
(* s2n_event_handshake_send_spec.ml) for the struct s2n_connection at conn.  *)
(* For a NULL event the error S2N_ERR_NULL is reported (s2n_errno and the    *)
(* debug information are set and s2n_calculate_stacktrace is called) and the *)
(* result is -1. Otherwise the result is 0 (the results of the callees are   *)
(* ignored, and conn is not tested), and: the 32-bit protocol version of the *)
(* event becomes the low half of                                             *)
(* s2n_connection_get_actual_protocol_version(conn) (the byte v of the       *)
(* actual protocol version, zero-extended, or -1 for a NULL conn); its       *)
(* cipher becomes s2n_connection_get_cipher(conn) (the name csname of the    *)
(* cipher suite, or NULL if conn, its crypto parameters sec or their cipher  *)
(* suite cs is NULL); its group is set by                                    *)
(* s2n_connection_get_key_exchange_group(conn, &group) (to the name          *)
(* s2n_keg_name_gcc13_O2 of s2n_connection_get_key_exchange_group_spec.ml;   *)
(* it is not written for a NULL conn and keeps its value grp0); and if       *)
(* s2n_connection_get_security_policy(conn, &policy) succeeds (conn and its  *)
(* configuration config are not NULL and one of the two policies override    *)
(* and cpolicy is not NULL), its security policy label becomes               *)
(* s2n_find_version_from_security_policy(policy) (s2n_fvsp_version_gcc13_O2  *)
(* of s2n_find_version_from_security_policy_spec.ml), and otherwise it keeps *)
(* its value lab0. The callees may set s2n_errno and the debug information   *)
(* on their error paths.                                                     *)
(*                                                                           *)
(* See the statements of the callees for the fields that they read. This     *)
(* statement gives the fields that are reached through pointers (e.g. the    *)
(* cipher suite cs of the crypto parameters sec) as ghosts for any value of  *)
(* the pointers, the caller taking the values in memory, and it assumes that *)
(* the structures do not overlap the stack, the event or s2n-tls's           *)
(* thread-local variables; the strings of the names of the KEM group and of  *)
(* the curve are given as for s2n_connection_get_key_exchange_group, and the *)
(* table of the named security policies as for                               *)
(* s2n_find_version_from_security_policy (with at most 216 named entries, as *)
(* in the loaded library). The function uses 48 bytes of stack for its frame *)
(* and 64 more for its callees.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_actual_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_cipher_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_key_exchange_group_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_version_from_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_event_handshake_populate"; "s2n_event_handshake__protocol_version";
   "s2n_event_handshake__cipher"; "s2n_event_handshake__group";
   "s2n_event_handshake__security_policy_label";
   "s2n_event_handshake_size"; "s2n_connection__config";
   "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "data_security_policy_selection";
   "data_security_policy_selection_size"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_event_handshake__protocol_version" = 0 &&
                 layout "data_security_policy_selection_size" = 24 * 217);;

let S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn event v sec cs csname kex h0 h1 curve cname cns kg kgname kgs htype
   config override cpolicy n ver pol grp0 lab0 pc returnaddress stackpointer
   tga stf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_get_key_exchange_group_strcmp_contract stf ea el ev /\
     n < 217 /\ ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strcmp),8; word(pc + got_s2n_ecdhe),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_security_policy_selection),
          data_security_policy_selection_size; ea,el] /\
     (~(event = word 0)
      ==> val event + s2n_event_handshake_size <= 2 EXP 64 /\
          ALL (nonoverlapping (event,s2n_event_handshake_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(conn = word 0)
           ==> ALL (nonoverlapping (conn,s2n_connection_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (kex,s2n_kex_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (word_add curve
                                     (word s2n_ecc_named_curve__name),8))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 112),112;
                 event,s2n_event_handshake_size; tlsb,libs2n_tls_size] /\
               (~(kgname = word 0)
                ==> ~MEM (word 0) kgs /\
                    ALL (nonoverlapping (kgname,LENGTH kgs + 1))
                     [word_sub stackpointer (word 112),112;
                      event,s2n_event_handshake_size; tlsb,libs2n_tls_size]) /\
               (~(cname = word 0)
                ==> ~MEM (word 0) cns /\
                    ALL (nonoverlapping (cname,LENGTH cns + 1))
                     [word_sub stackpointer (word 112),112;
                      event,s2n_event_handshake_size; tlsb,libs2n_tls_size])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_event_handshake_populate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = event /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strcmp))) s = stf /\
               read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
               word(pc + data_s2n_ecdhe) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               (!i. i <= n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i))) s = ver i) /\
               (!i. i < n
                    ==> read (memory :> bytes64
                          (word(pc + data_security_policy_selection +
                                24 * i + 8))) s = pol i) /\
               (~(event = word 0)
                ==> read (memory :> bytes64(word_add event
                           (word s2n_event_handshake__group))) s = grp0 /\
                    read (memory :> bytes64(word_add event
                       (word s2n_event_handshake__security_policy_label))) s =
                    lab0) /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes64 sec) s = cs /\
                    read (memory :> bytes64(word_add cs
                           (word s2n_cipher_suite__name))) s = csname /\
                    read (memory :> bytes64(word_add cs
                           (word s2n_cipher_suite__key_exchange_alg))) s =
                    kex /\
                    read (memory :> bytes64(word_add kex
                           (word s2n_kex__hybrid))) s = h0 /\
                    read (memory :> bytes64(word_add kex
                           (word(s2n_kex__hybrid + 8)))) s = h1 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_gc_curve))) s = curve /\
                    read (memory :> bytes64(word_add curve
                           (word s2n_ecc_named_curve__name))) s = cname /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kgn_kem_group))) s = kg /\
                    read (memory :> bytes64 kg) s = kgname /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__security_policy))) s = cpolicy /\
                    (~(kgname = word 0)
                     ==> read (memory :> bytelist(kgname,LENGTH kgs + 1)) s =
                         APPEND kgs [word 0]) /\
                    (~(cname = word 0)
                     ==> read (memory :> bytelist(cname,LENGTH cns + 1)) s =
                         APPEND cns [word 0])))
          (\s. read PC s = returnaddress /\
               (if event = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 event) s =
                  (if conn = word 0 then word 0xffffffff else word_zx v) /\
                  read (memory :> bytes64(word_add event
                         (word s2n_event_handshake__cipher))) s =
                  (if conn = word 0 \/ sec = word 0 \/ cs = word 0
                   then word 0 else csname) /\
                  read (memory :> bytes64(word_add event
                         (word s2n_event_handshake__group))) s =
                  (if conn = word 0 then grp0
                   else s2n_keg_name_gcc13_O2 pc kg kgname v sec cs
                         (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v)
                         cname) /\
                  read (memory :> bytes64(word_add event
                         (word s2n_event_handshake__security_policy_label)))
                       s =
                  (if ~(conn = word 0) /\ ~(config = word 0) /\
                      ~(override = word 0 /\ cpolicy = word 0)
                   then s2n_fvsp_version_gcc13_O2 pc n ver pol
                         (if override = word 0 then cpolicy else override)
                   else lab0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if event = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 112),
                                            112)]
            else MAYCHANGE [memory :> bytes(event,32);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 112),
                                            112)]))`;;

let S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
