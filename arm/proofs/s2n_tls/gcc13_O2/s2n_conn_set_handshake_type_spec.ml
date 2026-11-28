(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_set_handshake_type(conn) in the image, for TLS 1.3: the choice   *)
(* of the handshake type of the struct s2n_connection at conn (the 32-bit    *)
(* set of flags at s2n_connection__handshake__handshake_type, which selects  *)
(* the row of tls13_handshakes, i.e. the messages of the handshake) once the *)
(* protocol version is known. The statement covers the connections whose     *)
(* actual protocol version (the byte at                                      *)
(* s2n_connection__actual_protocol_version) is TLS 1.3 (34, S2N_TLS13). The  *)
(* TLS 1.2 paths of the function, which the other versions take (session     *)
(* resumption from the cache or with a ticket, a new session id, and the TLS *)
(* 1.2 flags such as TLS12_PERFECT_FORWARD_SECRECY, OCSP_STATUS and          *)
(* WITH_SESSION_TICKET), are not covered.                                    *)
(*                                                                           *)
(* For a NULL conn, or a NULL pointer secure at s2n_connection__secure, the  *)
(* error S2N_ERR_NULL is reported. Otherwise                                 *)
(* s2n_conn_choose_state_machine(conn, 34) reports S2N_ERR_SAFETY if the     *)
(* 32-bit state machine sm at s2n_connection__handshake__state_machine is    *)
(* the TLS 1.2 one (1), and otherwise makes it the TLS 1.3 one (2). Of the   *)
(* 32-bit handshake type htype, only the flags HELLO_RETRY_REQUEST,          *)
(* MIDDLEBOX_COMPAT and EARLY_CLIENT_CCS are kept (an AND with 176, stored   *)
(* directly), and then these flags are added (with                           *)
(* s2n_handshake_type_set_flag unless said otherwise):                       *)
(*                                                                           *)
(*  - NEGOTIATED;                                                            *)
(*  - FULL_HANDSHAKE if no PSK has been chosen (the pointer psk at           *)
(*    s2n_connection__psk_params__chosen_psk is NULL);                       *)
(*  - WITH_EARLY_DATA (an OR stored directly) if the 32-bit state of early   *)
(*    data eds at s2n_connection__early_data_state is 3, the state in which  *)
(*    the server has accepted the early data (see                            *)
(*    s2n_connection_set_early_data_state_spec.ml);                          *)
(*  - after s2n_connection_get_client_auth_type(conn, a) for a slot a in the *)
(*    frame (which reports S2N_ERR_NULL if the configuration cfg at          *)
(*    s2n_connection__config is NULL, and otherwise gives auth,              *)
(*    s2n_client_auth_type_gcc13_O2 of its statement, from the bytes cov,    *)
(*    fov and the 32-bit types ctype, ftype of the connection and of cfg),   *)
(*    CLIENT_AUTH if the handshake type has FULL_HANDSHAKE (by               *)
(*    s2n_handshake_type_check_flag) and auth is 1 (S2N_CERT_AUTH_REQUIRED)  *)
(*    for a client (the 32-bit mode at s2n_connection__mode is S2N_CLIENT)   *)
(*    or not 0 (S2N_CERT_AUTH_NONE) for a server (mode S2N_SERVER); other    *)
(*    modes do not get it;                                                   *)
(*  - MIDDLEBOX_COMPAT, with s2n_handshake_type_set_tls13_flag, if           *)
(*    s2n_is_middlebox_compat_enabled(conn) is true, which for this version  *)
(*    is the case exactly if QUIC is not enabled (neither bit 2 of the byte  *)
(*    cflags at conn nor bit 1 of the byte fflags at cfg is set).            *)
(*                                                                           *)
(* The new type is s2n_conn_tls13_handshake_type_gcc13_O2 below              *)
(* (NO_CLIENT_CERT is never set here, and HELLO_RETRY_REQUEST and            *)
(* EARLY_CLIENT_CCS are only kept), the state machine is 2 and the result is *)
(* 0. On errors the result is -1 (s2n_errno and the debug information are    *)
(* set and s2n_calculate_stacktrace is called); only the errors write        *)
(* s2n-tls's thread-local variables, so the frame is conditional. The        *)
(* function uses 112 bytes of stack for its frame and 48 more for its        *)
(* callees. The statement assumes that the stack does not contain the        *)
(* address 0 (so that the slot a is not NULL) and that the configuration is  *)
(* separate from the connection and from the stack. The proof file relates   *)
(* these types to the TLS 1.3 tables (tls13_tables_rfc.ml).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_choose_state_machine_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_tls13_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_client_auth_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_middlebox_compat_enabled_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_conn_set_handshake_type"; "s2n_connection__actual_protocol_version";
   "s2n_connection__secure"; "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__config";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_connection_size";
   "s2n_config_size"; "S2N_TLS13"; "S2N_CLIENT"; "S2N_SERVER";
   "NEGOTIATED"; "FULL_HANDSHAKE"; "CLIENT_AUTH"; "HELLO_RETRY_REQUEST";
   "MIDDLEBOX_COMPAT"; "WITH_EARLY_DATA"; "EARLY_CLIENT_CCS";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The handshake type for TLS 1.3 from the old type htype, the chosen PSK,   *)
(* the state of early data (3: accepted), the mode, the type of client       *)
(* authentication auth (1: required, 0: none) and whether QUIC is enabled.   *)
(* ------------------------------------------------------------------------- *)

let s2n_conn_tls13_handshake_type_gcc13_O2 = new_definition
 `s2n_conn_tls13_handshake_type_gcc13_O2 (htype:int32) (psk:int64)
     (eds:int32) (mode:int32) (auth:int32) (quic:bool) =
    word_or (word_and htype
              (word(HELLO_RETRY_REQUEST + MIDDLEBOX_COMPAT +
                    EARLY_CLIENT_CCS)))
     (word(NEGOTIATED +
           (if psk = word 0 then FULL_HANDSHAKE else 0) +
           (if eds = word 3 then WITH_EARLY_DATA else 0) +
           (if psk = word 0 /\
               (mode = word S2N_CLIENT /\ auth = word 1 \/
                mode = word S2N_SERVER /\ ~(auth = word 0))
            then CLIENT_AUTH else 0) +
           (if quic then 0 else MIDDLEBOX_COMPAT)))`;;

let S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure sm htype psk eds mode cfg cov ctype fov ftype cflags fflags
   pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                [conn,s2n_connection_size;
                 word_sub stackpointer (word 160),160]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_set_handshake_type) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    word S2N_TLS13 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk))) s =
                    psk /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes8(word_add conn
                     (word s2n_connection__client_cert_auth_type_overridden)))
                         s = cov /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__client_cert_auth_type))) s =
                    ctype /\
                    read (memory :> bytes8 conn) s = cflags /\
                    (~(cfg = word 0)
                     ==> read (memory :> bytes8(word_add cfg
                          (word s2n_config__client_cert_auth_type_overridden)))
                              s = fov /\
                         read (memory :> bytes32(word_add cfg
                          (word s2n_config__client_cert_auth_type))) s =
                         ftype /\
                         read (memory :> bytes8 cfg) s = fflags)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if sm = word 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if cfg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__state_machine))) s =
                  word 2 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__handshake_type))) s =
                  s2n_conn_tls13_handshake_type_gcc13_O2 htype psk eds mode
                   (s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode)
                   (bit 2 cflags \/ bit 1 fflags)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           (if conn = word 0 \/ secure = word 0 \/ sm = word 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if cfg = word 0
            then MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4)]))`;;

let S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
