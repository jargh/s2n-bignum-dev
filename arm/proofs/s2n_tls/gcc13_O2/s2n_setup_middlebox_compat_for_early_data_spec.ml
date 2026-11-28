(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_setup_middlebox_compat_for_early_data(conn) in the image, which the   *)
(* handlers of the early_data extension of the ClientHello call (the         *)
(* server's s2n_client_early_data_indiction_recv and the client's            *)
(* s2n_client_early_data_indication_send): in the middlebox compatibility    *)
(* mode (RFC 8446, Appendix D.4), a client that sends early data sends its   *)
(* change_cipher_spec record right after the ClientHello, which the flag     *)
(* EARLY_CLIENT_CCS of the handshake type records. For a NULL conn the       *)
(* error S2N_ERR_NULL is reported. Otherwise, if                             *)
(* s2n_is_middlebox_compat_enabled(conn) is false (the protocol version is   *)
(* at most TLS 1.2, or QUIC is enabled; see its statement), nothing is done. *)
(* Otherwise the flag MIDDLEBOX_COMPAT (32) and then the flag                *)
(* EARLY_CLIENT_CCS (128) are added with s2n_handshake_type_set_tls13_flag,  *)
(* whose version test passes (the version is the same): the 32-bit           *)
(* handshake type htype becomes htype OR 32, and if the state machine sm is  *)
(* the TLS 1.2 one (1) the error S2N_ERR_SAFETY is reported; otherwise sm    *)
(* becomes the TLS 1.3 machine (2) and the type becomes htype OR 32 OR 128.  *)
(* So EARLY_CLIENT_CCS is only ever added together with, and after,          *)
(* MIDDLEBOX_COMPAT. The result is 0, or -1 on errors. The function uses 32  *)
(* bytes of stack for its frame and 48 more for its callees; it writes       *)
(* s2n-tls's thread-local variables only on errors.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_middlebox_compat_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_tls13_flag_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_setup_middlebox_compat_for_early_data"; "s2n_connection__config";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine"; "s2n_connection_size";
   "s2n_config_size"; "MIDDLEBOX_COMPAT"; "EARLY_CLIENT_CCS";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* Whether the middlebox compatibility mode is enabled, as                   *)
(* s2n_is_middlebox_compat_enabled decides it for a connection that is not   *)
(* NULL: a protocol version above TLS 1.2 and QUIC not enabled.              *)
(* ------------------------------------------------------------------------- *)

let s2n_setup_middlebox_compat_enabled_gcc13_O2 = new_definition
 `s2n_setup_middlebox_compat_enabled_gcc13_O2 (actual:byte) (mode:int32)
     (cv:byte) (sv:byte) (cflags:byte) (config:int64) (fflags:byte) <=>
    33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
    ~(bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)`;;

let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv cflags config fflags htype sm pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 80),80)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_setup_middlebox_compat_for_early_data) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags) /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm) /\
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
                else if ~s2n_setup_middlebox_compat_enabled_gcc13_O2
                          actual mode cv sv cflags config fflags then
                  read X0 s = word 0
                else if sm = word 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__handshake_type))) s =
                  word_or htype (word MIDDLEBOX_COMPAT)
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__handshake_type))) s =
                  word_or (word_or htype (word MIDDLEBOX_COMPAT))
                          (word EARLY_CLIENT_CCS) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__state_machine))) s =
                  word 2))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if ~s2n_setup_middlebox_compat_enabled_gcc13_O2
                      actual mode cv sv cflags config fflags
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),
                                            80)]
            else if sm = word 1
            then MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4)]))`;;

let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
