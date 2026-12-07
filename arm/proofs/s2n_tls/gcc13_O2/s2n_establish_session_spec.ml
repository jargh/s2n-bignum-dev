(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_establish_session(conn) in the image: what a TLS server does once a   *)
(* ClientHello has been received (RFC 8446, 4.1.2), for the struct           *)
(* s2n_connection at conn, whose configuration (s2n_connection__config) and  *)
(* crypto parameters (s2n_connection__secure) are not NULL. The statement is *)
(* for a connection whose actual protocol version is TLS 1.3 (34) when       *)
(* s2n_conn_set_handshake_type is called (the callees' statements cover that *)
(* version only). The function, in order:                                    *)
(*                                                                           *)
(* 1. If the flag client_hello_received (bit 0 of the byte at                *)
(*    s2n_connection__handshake__client_hello_received, conn + 2056) is      *)
(*    clear, it calls s2n_client_hello_recv(conn): if the result is          *)
(*    negative, the result of the function is -1; otherwise it sets the flag *)
(*    (the other bits of the byte are kept). If the flag is set it makes no  *)
(*    call.                                                                  *)
(*                                                                           *)
(* 2. It calls s2n_early_data_accept_or_reject(conn), the decision of the    *)
(*    server on the early data (0-RTT) that the client requested (RFC 8446,  *)
(*    4.2.10). Nothing happens unless the state of early data is 1           *)
(*    (requested). If a decision of the application is pending it reports    *)
(*    S2N_ERR_ASYNC_BLOCKED; if the early data are acceptable (the PSK       *)
(*    chosen allows them with the version, cipher suite and application      *)
(*    protocol of the connection), the mode is server, the connection        *)
(*    expects early data (bit 9 of its flags) and the configuration has a    *)
(*    callback, the callback is called: a negative result gives              *)
(*    S2N_ERR_CANCELLED, and the state 1 left (no decision yet) gives        *)
(*    S2N_ERR_ASYNC_BLOCKED (s2n_es_ed_error_gcc13_O2 gives the error, if    *)
(*    any). Its result -1 is the result of the function; otherwise the state *)
(*    of early data is that of s2n_early_data_aor_state_gcc13_O2.            *)
(*                                                                           *)
(* 3. It calls s2n_conn_set_handshake_type(conn), for TLS 1.3: if the state  *)
(*    machine field of the connection is 1 (the TLS 1.2 one) it reports      *)
(*    S2N_ERR_SAFETY and the result of the function is -1. Otherwise the     *)
(*    state machine becomes 2 and the handshake type becomes                 *)
(*    s2n_conn_tls13_handshake_type_gcc13_O2: the flags kept from the old    *)
(*    type, NEGOTIATED, FULL_HANDSHAKE without a chosen PSK, WITH_EARLY_DATA *)
(*    if the state of early data is 3, CLIENT_AUTH as the client             *)
(*    authentication type of the connection or of the configuration asks,    *)
(*    and MIDDLEBOX_COMPAT unless QUIC is enabled.                           *)
(*                                                                           *)
(* 4. If bit 5 of the byte at s2n_connection__client_hello__sslv2 (conn +    *)
(*    3586) is set (the hello was in the SSLv2 format) the result is 0.      *)
(*    Otherwise it calls s2n_conn_update_required_handshake_hashes(conn):    *)
(*    for TLS 1.3 the 9 bytes of required_hash_algs become 0 except that of  *)
(*    the hash algorithm of the PRF of the cipher suite at the crypto        *)
(*    parameters, which becomes 1, and the result is 0; if that PRF is not   *)
(*    one of the 9 known ones (above 8) the bytes are 0, the error is        *)
(*    S2N_ERR_HMAC_INVALID_ALGORITHM and the result is -1.                   *)
(*                                                                           *)
(* The result is 0 or -1. The postcondition has two cases: the exit of step  *)
(* 1 (the result of s2n_client_hello_recv is negative, Q below holds), and   *)
(* the others, in which the flag client_hello_received is set and the cases  *)
(* of the callees follow in the order of the calls, with what their          *)
(* statements say about the connection and s2n_errno: the state of early     *)
(* data (by s2n_early_data_aor_state_gcc13_O2, which depends on the          *)
(* callback's result r and state e: a witness), the state machine and the    *)
(* handshake type, and the 9 required hash bytes. The values chosen by the   *)
(* callee (the handshake type) are given as a function of the facts about    *)
(* the connection, and the callback results r and e as witnesses.            *)
(*                                                                           *)
(* s2n_client_hello_recv has its own statement                               *)
(* (s2n_client_hello_recv_spec.ml), whose postcondition gives the contents   *)
(* of the connection after the call (the fields that the callees of steps 2  *)
(* to 4 read) in terms of the ghosts of that statement. The call is taken as *)
(* a contract of a fixed form, s2n_es_chr_contract_gcc13_O2, so that this    *)
(* statement does not depend on them: for any 16-byte aligned stack pointer  *)
(* that satisfies the condition W (the facts that the theorem of the callee  *)
(* needs about its window of stack), it returns with a state satisfying Q r  *)
(* (r the result in w0) from one satisfying P, changing only what the ABI    *)
(* allows, x18, x30, 4976 bytes of stack below the stack pointer, the        *)
(* connection, the 8 bytes at secure and the thread-local block. W, P and Q  *)
(* are parameters: P is kept by the changes that the function itself makes   *)
(* around the call (its registers and its 32-byte frame) and Q r is kept by  *)
(* those of the exit with -1 (s2n_es_kept_gcc13_O2), and for a result that   *)
(* is not negative Q r gives the facts about the connection that steps 2 to  *)
(* 4 read (s2n_es_atoms_gcc13_O2). The contract is a hypothesis of the       *)
(* theorem, which s2n_contracts_discharged_es.ml discharges for the theorem  *)
(* of s2n_client_hello_recv. If the flag is set at the entry the contract is *)
(* not used and the precondition gives the facts (s2n_es_atoms_gcc13_O2).    *)
(*                                                                           *)
(* The function uses 32 bytes of stack for its frame, 288, 160 and 80 below  *)
(* it for the callees of steps 2 to 4 and 4976 for s2n_client_hello_recv; it *)
(* writes only these, the connection (4280 bytes), the 8 bytes at secure and *)
(* the thread-local block (and x18, the callee-saved registers it restores,  *)
(* the stack pointer).                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_accept_or_reject_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_set_handshake_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_required_handshake_hashes_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_CLIENT"; "S2N_ERR_ASYNC_BLOCKED"; "S2N_ERR_CANCELLED";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"; "S2N_ERR_SAFETY"; "S2N_TLS13";
   "data_handshakes"; "data_s_s2n_stack_traces_enabled";
   "data_tls13_handshakes"; "got_strlen"; "got_tls_get_addr"; "libs2n_data";
   "libs2n_data_size"; "libs2n_size"; "libs2n_tls_size";
   "s2n_cipher_suite__prf_alg"; "s2n_client_hello_recv";
   "s2n_config__client_cert_auth_type";
   "s2n_config__client_cert_auth_type_overridden"; "s2n_config__early_data_cb";
   "s2n_config_size"; "s2n_conn_set_handshake_type";
   "s2n_conn_update_required_handshake_hashes";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocol_size";
   "s2n_connection__client_cert_auth_type";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_hello__sslv2";
   "s2n_connection__client_protocol_version"; "s2n_connection__config";
   "s2n_connection__early_data_state";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__handshake__early_data_async_state__conn";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__state_machine"; "s2n_connection__mode";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__psk_params__chosen_psk_wire_index";
   "s2n_connection__secure"; "s2n_connection__server_protocol_version";
   "s2n_connection_size"; "s2n_early_data_accept_or_reject";
   "s2n_establish_session";
   "s2n_psk__early_data_config__application_protocol__data";
   "s2n_psk__early_data_config__application_protocol__size";
   "s2n_psk__early_data_config__cipher_suite";
   "s2n_psk__early_data_config__max_early_data_size";
   "s2n_psk__early_data_config__protocol_version"; "s2n_psk_size";
   "tls_s2n_errno"];;

let () = List.iter (fun (n,v) -> assert (layout n = v))
  [("s2n_connection__handshake__client_hello_received",2056);
   ("s2n_connection__client_hello__sslv2",3586);
   ("s2n_connection__early_data_state",4120);
   ("s2n_connection__handshake__state_machine",2060);
   ("s2n_connection__handshake__handshake_type",2028);
   ("s2n_connection__handshake__required_hash_algs",1920);
   ("s2n_connection_size",4280); ("S2N_TLS13",34);
   ("s2n_establish_session",0x651f0); ("s2n_client_hello_recv",0x528a0)];;

(* ------------------------------------------------------------------------- *)
(* The facts about the connection that the three calls after the call of     *)
(* s2n_client_hello_recv read: those of the preconditions of                 *)
(* s2n_early_data_accept_or_reject (the state eds of early data, the pending *)
(* decision async, the pointer secure to the crypto parameters, with the     *)
(* cipher suite scs in them, the chosen PSK psk with its fields, the         *)
(* versions, the application protocol ap, the flags fl and the               *)
(* configuration cfg with its callback cb), of s2n_conn_set_handshake_type   *)
(* (the state machine sm, the handshake type htype, the types of client      *)
(* authentication cov, ctype, fov, ftype and the flags fflags of cfg) and of *)
(* s2n_conn_update_required_handshake_hashes (the hash algorithm prf of the  *)
(* cipher suite, and the table hs12 of the TLS 1.2 handshakes), and the      *)
(* flags byte fle at s2n_connection__client_hello__sslv2. The actual         *)
(* protocol version is TLS 1.3 (34); secure and cfg are not NULL.            *)
(* ------------------------------------------------------------------------- *)

let s2n_es_atoms_gcc13_O2 = new_definition
 `s2n_es_atoms_gcc13_O2 (pc:num) (conn:int64) (eds:int32) (async:int64)
    (secure:int64) (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte)
    (ap:num) (scs:int64) (maxed:int32) (pv:byte) (cs:int64) (pdata:int64)
    (psz:int32) (pal:(byte)list) (fl:int32) (cfg:int64) (cb:int64)
    (sm:int32) (htype:int32) (cov:byte) (ctype:int32) (fov:byte)
    (ftype:int32) (fflags:byte) (prf:int32) (hs12:num) (fle:byte)
    (s:armstate) <=>
    read (memory :> bytes32(word_add conn
           (word s2n_connection__early_data_state))) s = eds /\
    read (memory :> bytes64(word_add conn
           (word s2n_connection__handshake__early_data_async_state__conn)))
         s = async /\
    read (memory :> bytes64(word_add conn (word s2n_connection__secure))) s =
    secure /\
    read (memory :> bytes64(word_add conn
           (word s2n_connection__psk_params__chosen_psk))) s = psk /\
    read (memory :> bytes16(word_add conn
           (word s2n_connection__psk_params__chosen_psk_wire_index))) s =
    widx /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__actual_protocol_version))) s =
    word S2N_TLS13 /\
    read (memory :> bytes32(word_add conn (word s2n_connection__mode))) s =
    mode /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__client_protocol_version))) s = cv /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__server_protocol_version))) s = sv /\
    read (memory :> bytes(word_add conn
           (word s2n_connection__application_protocol),
           s2n_connection__application_protocol_size)) s = ap /\
    read (memory :> bytes32 conn) s = fl /\
    read (memory :> bytes64(word_add conn (word s2n_connection__config))) s =
    cfg /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__handshake__state_machine))) s = sm /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__handshake__handshake_type))) s = htype /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__client_cert_auth_type_overridden))) s =
    cov /\
    read (memory :> bytes32(word_add conn
           (word s2n_connection__client_cert_auth_type))) s = ctype /\
    read (memory :> bytes8(word_add conn
           (word s2n_connection__client_hello__sslv2))) s = fle /\
    read (memory :> bytes64 secure) s = scs /\
    read (memory :> bytes32(word_add scs (word s2n_cipher_suite__prf_alg))) s =
    prf /\
    (~(psk = word 0)
     ==> read (memory :> bytes32(word_add psk
                (word s2n_psk__early_data_config__max_early_data_size))) s =
         maxed /\
         read (memory :> bytes8(word_add psk
                (word s2n_psk__early_data_config__protocol_version))) s =
         pv /\
         read (memory :> bytes64(word_add psk
                (word s2n_psk__early_data_config__cipher_suite))) s = cs /\
         read (memory :> bytes64(word_add psk
                (word s2n_psk__early_data_config__application_protocol__data)))
              s = pdata /\
         read (memory :> bytes32(word_add psk
                (word s2n_psk__early_data_config__application_protocol__size)))
              s = psz /\
         read (memory :> bytelist
                (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)) s = pal) /\
    read (memory :> bytes64(word_add cfg (word s2n_config__early_data_cb))) s =
    cb /\
    read (memory :> bytes8(word_add cfg
           (word s2n_config__client_cert_auth_type_overridden))) s = fov /\
    read (memory :> bytes32(word_add cfg
           (word s2n_config__client_cert_auth_type))) s = ftype /\
    read (memory :> bytes8 cfg) s = fflags /\
    read (memory :> bytes(word(pc + data_tls13_handshakes),32768)) s =
    num_of_wordlist tls13_handshakes_gcc13_O2 /\
    read (memory :> bytes(word(pc + data_handshakes),32768)) s = hs12`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_client_hello_recv for the connection conn, with       *)
(* pointer sec to the crypto parameters, and the thread-local block tlsb:    *)
(* for any 16-byte aligned stack pointer that satisfies W (the condition on  *)
(* the stack pointer of the callee: its window of 4976 bytes below it is     *)
(* apart from the regions that its theorem names), called with conn in x0 in *)
(* a state with P, it returns with Q r for its result r in w0, having        *)
(* changed only the registers that the ABI allows, x18, x30, the window, the *)
(* connection, the 8 bytes at sec and the thread-local block.                *)
(* ------------------------------------------------------------------------- *)

let s2n_es_chr_contract_gcc13_O2 = new_definition
 `s2n_es_chr_contract_gcc13_O2 (pc:num) (conn:int64) (sec:int64)
    (tlsb:int64) (W:int64->bool) (P:armstate->bool)
    (Q:int32->armstate->bool) <=>
  !returnaddress stackpointer.
     aligned 16 stackpointer /\ W stackpointer
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               P s)
          (\s. read PC s = returnaddress /\ Q (read W0 s) s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4976),4976);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(sec,8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* A predicate J on states is kept by the changes that the function makes    *)
(* around the call: of the registers (the ones that the ABI lets a callee    *)
(* change, the stack pointer, x19, x20, x29 and x30) and of the 32 bytes of  *)
(* its frame below the stack pointer sp of its entry.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_es_kept_gcc13_O2 = new_definition
 `s2n_es_kept_gcc13_O2 (sp:int64) (J:armstate->bool) <=>
  !s s'. J s /\
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [SP; X19; X20; X29; X30] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word 32),32)]) s s'
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* The error of s2n_early_data_accept_or_reject, as the statement of its     *)
(* spec gives it, from the state eds of early data, the pending decision     *)
(* async, whether the early data are acceptable (ok), the mode, the flags    *)
(* fl, the callback cb of the configuration, and the result r and the        *)
(* state e that the callback leaves: the code of the error, NONE if there is *)
(* none. The configuration is not NULL.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_es_ed_error_gcc13_O2 = new_definition
 `s2n_es_ed_error_gcc13_O2 (eds:int32) (async:int64) (ok:bool) (mode:int32)
    (fl:int32) (cb:int64) (r:int32) (e:int32) =
    (if ~(eds = word 1) then NONE
     else if ~(async = word 0) then SOME S2N_ERR_ASYNC_BLOCKED
     else if ~ok \/ mode = word S2N_CLIENT \/ ~bit 9 fl then NONE
     else if cb = word 0 then NONE
     else if bit 31 r then SOME S2N_ERR_CANCELLED
     else if e = word 1 then SOME S2N_ERR_ASYNC_BLOCKED
     else NONE):num option`;;

(* ------------------------------------------------------------------------- *)
(* The region x is apart from the frame of the function (32 bytes below the  *)
(* stack pointer sp at its entry) and from the windows of its callees below  *)
(* it: s2n_early_data_accept_or_reject (288 bytes), s2n_conn_set_handshake_  *)
(* type (160 bytes), s2n_conn_update_required_handshake_hashes (80 bytes)    *)
(* and s2n_client_hello_recv (4976 bytes).                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_es_apart_gcc13_O2 = new_definition
 `s2n_es_apart_gcc13_O2 (sp:int64) (x:int64#num) <=>
    nonoverlapping x (word_sub sp (word 32),32) /\
    nonoverlapping x (word_sub sp (word 320),288) /\
    nonoverlapping x (word_sub sp (word 192),160) /\
    nonoverlapping x (word_sub sp (word 112),80) /\
    nonoverlapping x (word_sub sp (word 5008),4976)`;;

(* the code of the error of an outcome with an error *)
let s2n_es_code_gcc13_O2 = define
 `s2n_es_code_gcc13_O2 (SOME (e:num)) = e`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The variables: conn (the connection), fl56 (the byte at    *)
(* conn + 2056) and the other fields of the connection that the callees read *)
(* (see s2n_es_atoms_gcc13_O2), W, P and Q (the contract of                  *)
(* s2n_client_hello_recv, see above), the addresses pc, tga, slf and the     *)
(* environment (tlsb, ea, el, ev) of the library functions that the callees  *)
(* use, and the stack pointer and the callee-saved registers x19, x20, x29   *)
(* at the entry.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (fl56:byte) (fle:byte) (eds:int32) (async:int64)
   (secure:int64) (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte)
   (ap:num) (scs:int64) (maxed:int32) (pv:byte) (cs:int64) (pdata:int64)
   (psz:int32) (pal:(byte)list) (fl:int32) (cfg:int64) (cb:int64)
   (sm:int32) (htype:int32) (cov:byte) (ctype:int32) (fov:byte)
   (ftype:int32) (fflags:byte) (prf:int32) (hs12:num)
   (W:int64->bool) (P:armstate->bool) (Q:int32->armstate->bool)
   (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64)
   (slf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (x19_init:int64)
   (x20_init:int64) (x29_init:int64).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\ ~(secure = word 0) /\
     ~(cfg = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (~(cfg = word 0) /\ ~(cb = word 0)
      ==> s2n_early_data_cb_contract_gcc13_O2 cb 256 pc tga tlsb ea el ev
           conn) /\
     (~bit 0 fl56
      ==> s2n_es_chr_contract_gcc13_O2 pc conn secure tlsb W P Q /\
          s2n_es_kept_gcc13_O2 stackpointer P /\
          (!r. s2n_es_kept_gcc13_O2 stackpointer (Q r)) /\
          (!r s. Q r s /\ ~bit 31 r
                 ==> s2n_es_atoms_gcc13_O2 pc conn eds async secure psk widx
                      mode cv sv ap scs maxed pv cs pdata psz pal fl cfg cb sm
                      htype cov ctype fov ftype fflags prf hs12 fle s) /\
          W (word_sub stackpointer (word 32))) /\
     ALL (s2n_es_apart_gcc13_O2 stackpointer)
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (ap DIV 2 EXP (8 * i)) MOD 256 = 0) /\
     ALL (s2n_es_apart_gcc13_O2 stackpointer)
         [secure,8; word_add scs (word s2n_cipher_suite__prf_alg),4;
          cfg,s2n_config_size] /\
     ALL (\x. ALL (nonoverlapping x)
                 [word pc,libs2n_size; tlsb,libs2n_tls_size;
                  conn,s2n_connection_size])
         [secure,8; word_add scs (word s2n_cipher_suite__prf_alg),4;
          cfg,s2n_config_size] /\
     ALL (nonoverlapping (secure,8))
         [word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     (~(psk = word 0)
      ==> ALL (s2n_es_apart_gcc13_O2 stackpointer)
           [psk,s2n_psk_size; pdata,s2n_early_data_alpn_length_gcc13_O2 ap] /\
          ALL (\x. ALL (nonoverlapping x)
                      [word pc,libs2n_size; tlsb,libs2n_tls_size;
                       conn,s2n_connection_size])
           [psk,s2n_psk_size; pdata,s2n_early_data_alpn_length_gcc13_O2 ap])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_establish_session) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__client_hello_received)))
                    s = fl56 /\
               (bit 0 fl56
                ==> s2n_es_atoms_gcc13_O2 pc conn eds async secure psk widx
                     mode cv sv ap scs maxed pv cs pdata psz pal fl cfg cb sm
                     htype cov ctype fov ftype fflags prf hs12 fle s) /\
               (~bit 0 fl56 ==> P s) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read SP s = stackpointer /\ read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               ((~bit 0 fl56 /\
                 ?r. bit 31 r /\ Q r s /\ read X0 s = word 0xffffffff) \/
                (?r e.
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__early_data_state))) s =
                  s2n_early_data_aor_state_gcc13_O2 eds async
                   (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                     (s2n_connection_protocol_version_gcc13_O2
                       (word S2N_TLS13) mode cv sv)
                     cs scs ap psz pdata pal)
                   mode fl cfg cb e /\
                  bit 0 (read (memory :> bytes8(word_add conn
                    (word s2n_connection__handshake__client_hello_received)))
                    s) /\
                  (if ~(s2n_es_ed_error_gcc13_O2 eds async
                         (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                           (s2n_connection_protocol_version_gcc13_O2
                             (word S2N_TLS13) mode cv sv)
                           cs scs ap psz pdata pal)
                         mode fl cb r e = NONE)
                   then read X0 s = word 0xffffffff /\
                        read (memory :> bytes32(word_add tlsb
                               (word tls_s2n_errno))) s =
                        word (s2n_es_code_gcc13_O2
                               (s2n_es_ed_error_gcc13_O2 eds async
                                 (s2n_early_data_ok_gcc13_O2 secure psk widx
                                   maxed pv
                                   (s2n_connection_protocol_version_gcc13_O2
                                     (word S2N_TLS13) mode cv sv)
                                   cs scs ap psz pdata pal)
                                 mode fl cb r e))
                   else if sm = word 1 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_SAFETY
                   else
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__state_machine)))
                          s = word 2 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__handshake_type)))
                          s =
                     s2n_conn_tls13_handshake_type_gcc13_O2 htype psk
                      (s2n_early_data_aor_state_gcc13_O2 eds async
                        (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                          (s2n_connection_protocol_version_gcc13_O2
                            (word S2N_TLS13) mode cv sv)
                          cs scs ap psz pdata pal)
                        mode fl cfg cb e)
                      mode
                      (s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode)
                      (bit 2 (word_zx fl:byte) \/ bit 1 fflags) /\
                     (if bit 5 fle then read X0 s = word 0
                      else if 8 < val prf then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32(word_add tlsb
                               (word tls_s2n_errno))) s =
                        word S2N_ERR_HMAC_INVALID_ALGORITHM /\
                        ALL (\a. read (memory :> bytes8(word_add conn
                            (word(s2n_connection__handshake__required_hash_algs
                                  + a)))) s = word 0)
                            [0; 1; 2; 3; 4; 5; 6; 7; 8]
                      else
                        read X0 s = word 0 /\
                        ALL (\a. read (memory :> bytes8(word_add conn
                            (word(s2n_connection__handshake__required_hash_algs
                                  + a)))) s =
                            (if a = EL (val prf) s2n_hmac_hash_algs_gcc13_O2
                             then word 1 else word 0))
                            [0; 1; 2; 3; 4; 5; 6; 7; 8])))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 5008),4976);
                      memory :> bytes(word_sub stackpointer (word 32),32);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(secure,8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
