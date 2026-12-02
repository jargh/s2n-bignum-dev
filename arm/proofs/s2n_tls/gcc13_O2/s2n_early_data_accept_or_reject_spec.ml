(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_accept_or_reject(conn) in the image, which                 *)
(* s2n_establish_session calls after the ClientHello and before              *)
(* s2n_conn_set_handshake_type: the decision of a server on the early data   *)
(* (0-RTT) that the client requested (RFC 8446, 4.2.10). For a NULL conn the *)
(* error S2N_ERR_NULL is reported. If the 32-bit state of early data eds at  *)
(* s2n_connection__early_data_state is not S2N_EARLY_DATA_REQUESTED (1),     *)
(* nothing is done and the result is 0. If a decision by the application is  *)
(* pending (the pointer async at                                             *)
(* s2n_connection__handshake__early_data_async_state__conn, the connection   *)
(* field of the struct s2n_offered_early_data given to its callback, is not  *)
(* NULL), S2N_ERR_ASYNC_BLOCKED is reported. Otherwise                       *)
(* s2n_early_data_validate(conn) checks the chosen PSK (see its statement,   *)
(* which this one assumes); if it fails, the state becomes                   *)
(* S2N_EARLY_DATA_REJECTED (4) with s2n_connection_set_early_data_state (the *)
(* error of the validation is left in s2n_errno, but the result is 0). Then  *)
(* a client (the 32-bit mode at s2n_connection__mode is S2N_CLIENT, 1) keeps *)
(* the state; for a server, the early data are rejected (4) unless the       *)
(* connection expects them (the flag early_data_expected, bit 9 of the       *)
(* 32-bit word fl at conn). If the configuration cfg at                      *)
(* s2n_connection__config is NULL, S2N_ERR_NULL is reported. If it has no    *)
(* early data callback (the pointer cb at s2n_config__early_data_cb is       *)
(* NULL), the early data are accepted: the state becomes                     *)
(* S2N_EARLY_DATA_ACCEPTED (3). Otherwise conn is stored as the connection   *)
(* of the struct s2n_offered_early_data in the connection and the callback   *)
(* is called with conn and the address of that struct; it returns some       *)
(* 32-bit r and leaves the state some e (as a callback does that decides     *)
(* with s2n_offered_early_data_accept or _reject, which set the state to 3   *)
(* or 4, or decides later), which the contract below does not specify: they  *)
(* may differ from call to call, and the postcondition says that there are   *)
(* such r and e. If r is negative the error S2N_ERR_CANCELLED is reported;   *)
(* if the state is still 1 (no decision yet), S2N_ERR_ASYNC_BLOCKED;         *)
(* otherwise the result is 0.                                                *)
(*                                                                           *)
(* s2n_early_data_aor_state_gcc13_O2 below is the final state. So the        *)
(* function itself moves the state to 3 only after a successful validation   *)
(* (a chosen PSK, the first one the client offered, that allows early data   *)
(* and has the version, cipher suite and ALPN protocol of the connection),   *)
(* on a server that expects early data, and the callback, if there is one,   *)
(* sees the same conditions; it does not look at the handshake type, which   *)
(* it does not change (nor the chosen PSK: see the frame). The result is 0,  *)
(* or -1 on errors. The function uses 32 bytes of stack for its frame and    *)
(* 256 more for its callees (the callback may use 256 bytes).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_accept_or_reject"; "s2n_connection__early_data_state";
   "s2n_connection__handshake__early_data_async_state";
   "s2n_connection__handshake__early_data_async_state__conn";
   "s2n_connection__config"; "s2n_config__early_data_cb";
   "s2n_connection__mode"; "s2n_connection_size"; "s2n_config_size";
   "S2N_CLIENT"; "S2N_ERR_NULL"; "S2N_ERR_ASYNC_BLOCKED";
   "S2N_ERR_CANCELLED"];;

let () =
  if 8 * layout "s2n_connection__early_data_expected" +
     layout "s2n_connection__early_data_expected_bit" <> 9
  then failwith "s2n_early_data_accept_or_reject: the bit of the flag";;

(* ------------------------------------------------------------------------- *)
(* The contract of an early data callback at f, for the struct               *)
(* s2n_connection at conn: called with conn in x0 and the address of its     *)
(* struct s2n_offered_early_data (whose connection field is conn) in x1, in  *)
(* the state 1, it returns, having used at most n bytes of stack and changed *)
(* no other memory than the state of early data and s2n-tls's thread-local   *)
(* variables (as the API functions s2n_offered_early_data_accept and _reject *)
(* do); it may rely on the environment of the error reports. Its int result  *)
(* in w0 and the state of early data it leaves are not specified (they may   *)
(* depend on anything, e.g. on the application's own state, and differ from  *)
(* call to call).                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_cb_contract_gcc13_O2 = new_definition
 `s2n_early_data_cb_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num)
    (ev:num) (conn:int64) <=>
  !returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X1 s =
               word_add conn
                (word s2n_connection__handshake__early_data_async_state) /\
               read (memory :> bytes64(word_add conn
               (word s2n_connection__handshake__early_data_async_state__conn)))
                    s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = word 1 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__early_data_state),4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The final state of early data, for a connection that is not NULL, from    *)
(* the initial state eds, the pending decision async, the success ok of the  *)
(* validation, the mode, the flags fl, the configuration cfg, its callback   *)
(* cb and the state e that the callback leaves.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_aor_state_gcc13_O2 = new_definition
 `s2n_early_data_aor_state_gcc13_O2 (eds:int32) (async:int64) (ok:bool)
     (mode:int32) (fl:int32) (cfg:int64) (cb:int64) (e:int32) =
    if ~(eds = word 1) \/ ~(async = word 0) then eds
    else if ~ok then word 4
    else if mode = word S2N_CLIENT then eds
    else if ~bit 9 fl then word 4
    else if cfg = word 0 then eds
    else if cb = word 0 then word 3
    else e`;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the state of early data eds, the chosen PSK psk and the  *)
(* handshake type htype that makes the choice of the type safe (the          *)
(* condition (a) of s2n_conn_set_handshake_type_proof.ml): requested or      *)
(* accepted early data only without HELLO_RETRY_REQUEST (bit 4), and         *)
(* accepted ones only with a chosen PSK. The proof file shows that the       *)
(* function keeps it, and so leaves the state 3 only with a PSK and without  *)
(* HELLO_RETRY_REQUEST if it holds on entry.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_invariant_gcc13_O2 = new_definition
 `s2n_early_data_invariant_gcc13_O2 (eds:int32) (psk:int64) (htype:int32) <=>
    (eds = word 1 \/ eds = word 3 ==> ~bit 4 htype) /\
    (eds = word 3 ==> ~(psk = word 0))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn eds async secure psk widx actual mode cv sv ap scs maxed pv cs pdata
   psz pal fl cfg cb pc returnaddress stackpointer tga slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (~(conn = word 0) /\ ~(cfg = word 0) /\ ~(cb = word 0)
      ==> s2n_early_data_cb_contract_gcc13_O2 cb 256 pc tga tlsb ea el ev
           conn) /\
     ALL (nonoverlapping (word_sub stackpointer (word 288),288))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_strlen),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_strlen),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 288),288; tlsb,libs2n_tls_size;
            ea,el] /\
          (?i. i < s2n_connection__application_protocol_size /\
               (ap DIV 2 EXP (8 * i)) MOD 256 = 0) /\
          (~(secure = word 0)
           ==> nonoverlapping (secure,8)
                              (word_sub stackpointer (word 288),288)) /\
          (~(psk = word 0)
           ==> nonoverlapping (psk,s2n_psk_size)
                              (word_sub stackpointer (word 288),288) /\
               nonoverlapping (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)
                              (word_sub stackpointer (word 288),288)) /\
          (~(cfg = word 0)
           ==> nonoverlapping (cfg,s2n_config_size)
                              (word_sub stackpointer (word 288),288)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_accept_or_reject) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds /\
                    read (memory :> bytes64(word_add conn
               (word s2n_connection__handshake__early_data_async_state__conn)))
                         s = async /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk))) s =
                    psk /\
                    read (memory :> bytes16(word_add conn
                     (word s2n_connection__psk_params__chosen_psk_wire_index)))
                         s = widx /\
                    read (memory :> bytes8(word_add conn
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
                    read (memory :> bytes(word_add conn
                           (word s2n_connection__application_protocol),
                           s2n_connection__application_protocol_size)) s =
                    ap /\
                    read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg) /\
               (~(conn = word 0) /\ ~(secure = word 0)
                ==> read (memory :> bytes64 secure) s = scs) /\
               (~(conn = word 0) /\ ~(psk = word 0)
                ==> read (memory :> bytes32(word_add psk
                      (word s2n_psk__early_data_config__max_early_data_size)))
                         s = maxed /\
                    read (memory :> bytes8(word_add psk
                      (word s2n_psk__early_data_config__protocol_version))) s =
                    pv /\
                    read (memory :> bytes64(word_add psk
                      (word s2n_psk__early_data_config__cipher_suite))) s =
                    cs /\
                    read (memory :> bytes64(word_add psk
                (word s2n_psk__early_data_config__application_protocol__data)))
                         s = pdata /\
                    read (memory :> bytes32(word_add psk
                (word s2n_psk__early_data_config__application_protocol__size)))
                         s = psz /\
                    read (memory :> bytelist
                           (pdata,s2n_early_data_alpn_length_gcc13_O2 ap)) s =
                    pal) /\
               (~(conn = word 0) /\ ~(cfg = word 0)
                ==> read (memory :> bytes64(word_add cfg
                           (word s2n_config__early_data_cb))) s = cb) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  ?(r:int32) e.
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__early_data_state))) s =
                  s2n_early_data_aor_state_gcc13_O2 eds async
                   (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
                     (s2n_connection_protocol_version_gcc13_O2
                       actual mode cv sv)
                     cs scs ap psz pdata pal)
                   mode fl cfg cb e /\
                  (if ~(eds = word 1) then read X0 s = word 0
                   else if ~(async = word 0) then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_ASYNC_BLOCKED
                   else if ~s2n_early_data_ok_gcc13_O2 secure psk widx maxed
                             pv (s2n_connection_protocol_version_gcc13_O2
                                  actual mode cv sv)
                             cs scs ap psz pdata pal \/
                           mode = word S2N_CLIENT \/ ~bit 9 fl
                   then read X0 s = word 0
                   else if cfg = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                   else if cb = word 0 then read X0 s = word 0
                   else if bit 31 r then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_CANCELLED
                   else if e = word 1 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_ASYNC_BLOCKED
                   else read X0 s = word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 288),
                                            288)]
            else if ~(eds = word 1)
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 288),
                                            288)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__early_data_state),4);
                   memory :> bytes(word_add conn
                (word s2n_connection__handshake__early_data_async_state__conn),
                     8);
                   memory :> bytes(tlsb,libs2n_tls_size);
                   memory :> bytes(word_sub stackpointer (word 288),288)]))`;;

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
