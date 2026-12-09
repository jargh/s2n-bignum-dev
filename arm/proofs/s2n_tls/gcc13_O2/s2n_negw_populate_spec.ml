(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_event_handshake_populate(conn, event) in the image, for the event     *)
(* that s2n_negotiate uses: the one embedded in the connection, event =      *)
(* conn + s2n_connection__handshake_event (4216; the struct s2n_event_       *)
(* handshake is the last 64 bytes of the 4280 bytes of the connection), for  *)
(* a connection that has completed a TLS 1.3 handshake: the crypto           *)
(* parameters sec, their cipher suite cs, its key exchange kex, the          *)
(* negotiated curve and the name of the curve are not NULL, the KEM group is *)
(* NULL, and the connection has a configuration with a security policy.     *)
(* The function does what s2n_event_handshake_populate_spec.ml says (the     *)
(* result is 0; the 32-bit protocol version, the cipher, the group and the   *)
(* security policy label of the event are those of the callees:              *)
(* s2n_connection_get_actual_protocol_version, _get_cipher,                  *)
(* _get_key_exchange_group and _get_security_policy with                     *)
(* s2n_find_version_from_security_policy; the results of the callees are     *)
(* ignored), and it writes the 32 bytes of the event from its start, the     *)
(* thread-local block and its stack frame (112 bytes with those of its       *)
(* callees).                                                                 *)
(*                                                                           *)
(* What differs from S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_ *)
(* CORRECT_STMT, which cannot be used for this event: (1) that statement     *)
(* requires the connection (conn,s2n_connection_size) apart from the event,  *)
(* which is false here, so the event is not a parameter and the structures   *)
(* that the function reads (the connection itself, the crypto parameters,    *)
(* the suite, the key exchange, the curve and its name, the configuration)   *)
(* are required apart from the stack and the thread-local block, and the     *)
(* pointers that are followed from the connection are not NULL, so that the  *)
(* facts about their targets (which that statement states for NULL pointers  *)
(* too, where they cannot be met: the memory at address 0 has unknown        *)
(* contents) are not guarded; (2) the connection is not NULL and the KEM    *)
(* group is NULL (the configurations of the statements have no KEM groups);  *)
(* (3) only the paths of a connection that has completed the handshake are   *)
(* described: the paths for NULL pointers are not needed by s2n_negotiate,   *)
(* which calls the function on such a connection. The other conditions are   *)
(* those of the committed statement: the table of named policies and the     *)
(* strings.                                                                  *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_populate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_event_handshake_populate"; "s2n_connection__handshake_event";
   "s2n_connection__handshake_event__protocol_version";
   "s2n_connection__handshake_event__cipher";
   "s2n_connection__handshake_event__group";
   "s2n_connection__handshake_event__security_policy_label";
   "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "data_security_policy_selection";
   "data_security_policy_selection_size"; "s2n_gc_curve"; "s2n_kgn_kem_group";
   "libs2n_data"; "libs2n_data_size"];;

let () = assert (layout "s2n_connection__handshake_event" = 4216 &&
                 layout "s2n_connection__handshake_event__group" = 4232);;

let S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn v sec cs csname kex h0 h1 curve cname cns htype config override
   cpolicy n ver pol grp0 lab0 pc returnaddress stackpointer tga stf tlsb ea
   el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_get_key_exchange_group_strcmp_contract stf ea el ev /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(sec = word 0) /\ ~(cs = word 0) /\ ~(kex = word 0) /\
     ~(curve = word 0) /\ ~(cname = word 0) /\ ~(config = word 0) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     n < 217 /\ ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0)) /\
     ~MEM (word 0) cns /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strcmp),8; word(pc + got_s2n_ecdhe),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_security_policy_selection),
          data_security_policy_selection_size; ea,el] /\
     ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (cs,s2n_cipher_suite_size))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (kex,s2n_kex_size))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word_add curve (word s2n_ecc_named_curve__name),8))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (cname,LENGTH cns + 1))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (config,s2n_config_size))
         [word_sub stackpointer (word 112),112; conn,s2n_connection_size;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_event_handshake_populate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X1 s = word_add conn
                             (word s2n_connection__handshake_event) /\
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
               read (memory :> bytes64(word_add conn
                 (word s2n_connection__handshake_event__group))) s = grp0 /\
               read (memory :> bytes64(word_add conn
                 (word
                   s2n_connection__handshake_event__security_policy_label)))
                    s = lab0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               v /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64 sec) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__name))) s = csname /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__key_exchange_alg))) s = kex /\
               read (memory :> bytes64(word_add kex
                      (word s2n_kex__hybrid))) s = h0 /\
               read (memory :> bytes64(word_add kex
                      (word(s2n_kex__hybrid + 8)))) s = h1 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_gc_curve))) s = curve /\
               read (memory :> bytes64(word_add curve
                      (word s2n_ecc_named_curve__name))) s = cname /\
               read (memory :> bytelist(cname,LENGTH cns + 1)) s =
               APPEND cns [word 0] /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kgn_kem_group))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__security_policy_override))) s =
               override /\
               read (memory :> bytes64(word_add config
                      (word s2n_config__security_policy))) s = cpolicy)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake_event__protocol_version)))
                    s = word_zx v /\
               read (memory :> bytes64(word_add conn
                 (word s2n_connection__handshake_event__cipher))) s = csname /\
               read (memory :> bytes64(word_add conn
                 (word s2n_connection__handshake_event__group))) s =
               s2n_keg_name_gcc13_O2 pc (word 0) (word 0) v sec cs
                 (s2n_gc_named_gcc13_O2 pc curve kex h0 h1 htype v) cname /\
               read (memory :> bytes64(word_add conn
                 (word
                   s2n_connection__handshake_event__security_policy_label)))
                    s =
               s2n_fvsp_version_gcc13_O2 pc n ver pol
                 (if override = word 0 then cpolicy else override))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__handshake_event),32);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 112),
                                      112)])`;;

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then
        failwith ("s2n_negw_populate: " ^ n ^ " has frees"))
   ["S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT];;

let S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_NEGW_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
