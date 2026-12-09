(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_establish_session(conn) in the image: the handler of the ClientHello  *)
(* message of the TLS 1.3 server (message type 1 of the state machine),      *)
(* generalized (TO BE PROVED: the statement is assumed, as the others of     *)
(* this directory; the plan of its proof is in the report of its author). In *)
(* words, from the disassembly: if bit 0 of the byte at offset 2056 of the   *)
(* connection (client_hello_received) is clear, it calls                     *)
(* s2n_client_hello_recv, which parses the ClientHello, processes its        *)
(* extensions and chooses the cipher suite, the group, the signature scheme  *)
(* and the certificate, and a negative result is returned as -1; otherwise   *)
(* it sets the bit. It then calls s2n_early_data_accept_or_reject (a nonzero *)
(* result is returned as -1) and s2n_conn_set_handshake_type (a negative     *)
(* result is returned as -1; for TLS 1.3 it sets the handshake type from the *)
(* PSK, the early data state, the client authentication and QUIC, and the    *)
(* state machine to 2) and, unless the SSLv2 flag (bit 5 of the byte at      *)
(* 3586) is set, s2n_conn_update_required_handshake_hashes (the required     *)
(* hash algorithm is the PRF of the chosen suite). The result is 0 or -1. It *)
(* uses 32 bytes of stack for its frame.                                     *)
(*                                                                           *)
(* WHAT THE STATEMENT SAYS (changes from s2n_establish_session_spec.ml).     *)
(* (B8) The callee s2n_client_hello_recv is a CONTRACT of the form           *)
(* S2N_CHV2_ES_CHR_CONTRACT (the window N, the predicate W of the stack      *)
(* pointer, the precondition P and the postcondition Q of the call, the      *)
(* frame with the regions of the allocator): the lift obtains it from the    *)
(* statement of s2n_client_hello_recv_gen_spec.ml. What is passed on is      *)
(* stated by the decoders of Q: QC r cc m1, the contents cc of the           *)
(* connection after the call as a number (the fields that the calls after    *)
(* it read are those of cc: S2N_CHV2_ES_ATOMS) and the contents m1 of        *)
(* AWS-LC's region (ka,kl) after the call (the postcondition says that       *)
(* read (ka,kl) s = m1: the key-value state of AWS-LC that QC names, with    *)
(* the connection cc, is the state of the final memory, and QK names the     *)
(* same), and QK r s, the state that the three later calls keep (the heap,   *)
(* the blocks, AWS-LC's region: S2N_CHV2_ES_KEPT). The postcondition says    *)
(* that the connection after the function is that after the call of the      *)
(* contract but for the 9 bytes of required_hash_algs, the handshake type,   *)
(* the 8 bytes of the async state of early data                              *)
(* (s2n_early_data_accept_or_reject stores the connection there when early   *)
(* data was requested; kept otherwise), the byte 2056 (bit 0 added: the      *)
(* other bits are kept), the state machine and the early data state          *)
(* (S2N_CHV2_ES_PIECES), and gives the new values (the handshake type        *)
(* s2n_conn_tls13_handshake_type_gcc13_O2 of the atoms, the state machine    *)
(* 2, the early data state s2n_early_data_aor_state_gcc13_O2, the one-hot    *)
(* required hash algorithms of the PRF of the suite or the error             *)
(* S2N_ERR_HMAC_INVALID_ALGORITHM). (B5) The TLS 1.2 branch is not           *)
(* covered: the ClientHello of the call is in scope (~tls_exit_msg is an     *)
(* antecedent of the handler contract), so the version after the call is     *)
(* TLS 1.3. The frame has the window of NES bytes, the connection, the       *)
(* crypto parameters, the TLS block and the regions.                         *)
(*                                                                           *)
(* WHERE THE INVARIANT GIVES EACH GROUP OF THE ANTECEDENT                    *)
(* (s2n_srv_inv_pend_in, s2n_srv_env_hyp and the contract                    *)
(* s2n_hs_recv_contract_rep of s2n_hsl_defs.ml with the definitions of       *)
(* toplevel_*.ml after the patches D1 and D2; GAP-x is a fact that the       *)
(* invariant must still get, ENV the environment, LIFT a derivation in the   *)
(* lift):                                                                    *)
(*   A-01 image, alignment, window numbers: ENV (s2n_srv_env_lib, _stack)    *)
(*       and the numeric antecedent of the lift (NES = sk + n, N = 65856).   *)
(*   A-02 conn, secure, cfg not NULL: s2n_srv_env_lib, s2n_int_aead,         *)
(*       s2n_cfg_rel.                                                        *)
(*   A-03 the registers: the precondition of the contract; LIFT.             *)
(*   A-04 library contracts, GOT slots, trace flag, (ea,el): ENV             *)
(*       (s2n_srv_env_lib, s2n_lib_libc, the relocated slots).               *)
(*   A-05 the early data callback of the configuration is NULL: s2n_cfg_ok.  *)
(*   A-06 client_hello_received clear at the call: GAP-FLAGS (s2n_int_misc,  *)
(*       by the messages of the trace).                                      *)
(*   A-07 the contract of s2n_client_hello_recv and W, P, Q: the lemma from  *)
(*       s2n_client_hello_recv_gen_spec.ml (LIFT).                           *)
(*   A-08 QK and QC: LIFT.                                                   *)
(*   A-09 the atoms of the connection after the call: PARTIAL (GAP-PSK, GAP- *)
(*       VERS, GAP-ALPN: the application protocol buffer has a NUL byte).    *)
(*   A-10 the chosen PSK: GAP-PSK (NULL, and the list of PSKs empty).        *)
(*   A-11 the chosen suite and the TLS 1.3 tables of the image: PARTIAL      *)
(*       (GAP-STATIC, GAP-OCS: s2n_lib_static).                              *)
(*   A-12 the regions that the function reads are apart from the window:     *)
(*       PARTIAL (GAP-EXT).                                                  *)
(*   A-13 apartness of the connection, the TLS block and the image: ENV,     *)
(*       LIFT.                                                               *)
(*   A-14 the table of the TLS 1.2 handshakes in the image: s2n_lib_static.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_HMAC_INVALID_ALGORITHM"; "S2N_ERR_SAFETY"; "S2N_TLS13";
   "data_handshakes"; "data_s_s2n_stack_traces_enabled";
   "data_tls13_handshakes"; "got_strlen"; "got_tls_get_addr";
   "libs2n_data"; "libs2n_data_size"; "libs2n_size"; "libs2n_tls_size";
   "s2n_cipher_suite__prf_alg"; "s2n_client_hello_recv";
   "s2n_config__client_cert_auth_type";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__early_data_cb"; "s2n_config_size";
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
   "s2n_connection_size"; "s2n_establish_session";
   "s2n_psk__early_data_config__application_protocol__data";
   "s2n_psk__early_data_config__application_protocol__size";
   "s2n_psk__early_data_config__cipher_suite";
   "s2n_psk__early_data_config__max_early_data_size";
   "s2n_psk__early_data_config__protocol_version"; "s2n_psk_size";
   "tls_s2n_errno"];;

(* ------------------------------------------------------------------------- *)
(* The facts about the connection that the three calls after the call of     *)
(* s2n_client_hello_recv read (as s2n_es_atoms_gcc13_O2 of s2n_              *)
(* establish_session_spec.ml, with the actual protocol version TLS 1.3 and   *)
(* the fields of the connection read from its contents cc, a                 *)
(* number, instead of the memory: cc is what the connection holds when the   *)
(* call returns; the other memory, which the three calls do not change, is   *)
(* read at the state s).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_ES_ATOMS = new_definition
 `S2N_CHV2_ES_ATOMS (pc:num) (cc:num) (eds:int32) (async:int64)
    (secure:int64) (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte)
    (ap:num) (scs:int64) (maxed:int32) (pv:byte) (cs:int64)
    (pdata:int64) (psz:int32) (pal:(byte)list) (fl:int32) (cfg:int64)
    (cb:int64) (sm:int32) (htype:int32) (cov:byte) (ctype:int32) (fov:byte)
    (ftype:int32) (fflags:byte) (prf:int32) (hs12:num) (fle:byte)
    (s:armstate) <=>
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__early_data_state 4) =
    eds /\
    word(s2n_elp_bytes_gcc13_O2 cc
          s2n_connection__handshake__early_data_async_state__conn 8) = async /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__secure 8) = secure /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__psk_params__chosen_psk 8) =
    psk /\
    word(s2n_elp_bytes_gcc13_O2 cc
          s2n_connection__psk_params__chosen_psk_wire_index 2) = widx /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__actual_protocol_version 1):
     byte = word S2N_TLS13 /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__mode 4) = mode /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__client_protocol_version 1)
    = cv /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__server_protocol_version 1)
    = sv /\
    s2n_elp_bytes_gcc13_O2 cc s2n_connection__application_protocol
     s2n_connection__application_protocol_size = ap /\
    word(s2n_elp_bytes_gcc13_O2 cc 0 4) = fl /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__config 8) = cfg /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__handshake__state_machine
          4) = sm /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__handshake__handshake_type
          4) = htype /\
    word(s2n_elp_bytes_gcc13_O2 cc
          s2n_connection__client_cert_auth_type_overridden 1) = cov /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__client_cert_auth_type 4) =
    ctype /\
    word(s2n_elp_bytes_gcc13_O2 cc s2n_connection__client_hello__sslv2 1) =
    fle /\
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
(* pointer sec to the crypto parameters and the thread-local block tlsb: as  *)
(* s2n_es_chr_contract_gcc13_O2 of s2n_establish_session_spec.ml, for the    *)
(* generalized chain: the frame has the stack window of N bytes (below the   *)
(* stack pointer at its entry: the frames of the function, of its callees,   *)
(* of s2n_parse_client_hello and of s2n_process_client_hello with the        *)
(* extensions, 65856 bytes at least), AWS-LC's region (ka,kl) and the        *)
(* regions that the allocator owns.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_ES_CHR_CONTRACT = new_definition
 `S2N_CHV2_ES_CHR_CONTRACT (pc:num) (conn:int64) (sec:int64) (tlsb:int64)
    (ka:int64) (kl:num) (regions:(int64#num)list) (N:num) (W:int64->bool)
    (P:armstate->bool) (Q:int32->armstate->bool) <=>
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
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word N),N);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(sec,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* A predicate J on states is kept by the writes of the three calls after    *)
(* the call of s2n_client_hello_recv and of the function itself: the         *)
(* connection, the thread-local block and the 320 bytes below the stack      *)
(* pointer sp of the entry (the frame of the function and the windows of the *)
(* callees), and by the registers.                                           *)

let S2N_CHV2_ES_KEPT = new_definition
 `S2N_CHV2_ES_KEPT (sp:int64) (conn:int64) (tlsb:int64)
    (J:armstate->bool) <=>
  !s s'. J s /\
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [SP; X18; X19; X20; X29; X30] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word 320),320);
                     memory :> bytes(conn,s2n_connection_size);
                     memory :> bytes(tlsb,libs2n_tls_size)]) s s'
         ==> J s'`;;

(* The region x is apart from the window of the function: the NES bytes     *)
(* below its stack pointer sp at the entry.                                  *)

let S2N_CHV2_ES_APART = new_definition
 `S2N_CHV2_ES_APART (sp:int64) (NES:num) (x:int64#num) <=>
    nonoverlapping x (word_sub sp (word NES),NES)`;;

(* The bytes of the connection that the function leaves as they were when    *)
(* s2n_client_hello_recv returned: all but the nine bytes of                 *)
(* required_hash_algs (1920), the handshake type (2028), the 8 bytes of the  *)
(* async state of early data (2048: s2n_early_data_accept_or_reject stores   *)
(* the connection there when early data was requested; the post says that it *)
(* is kept otherwise), the byte of the flags with client_hello_received      *)
(* (2056), the state machine (2060) and the state of early data (4120).      *)

let S2N_CHV2_ES_KEEP = new_definition
 `S2N_CHV2_ES_KEEP =
    [(0,1920); (1929,99); (2032,16); (2057,3); (2064,2056); (4124,156)]`;;

let S2N_CHV2_ES_PIECES = new_definition
 `S2N_CHV2_ES_PIECES (conn:int64) (cc:num) (s:armstate) <=>
    ALL (\(k,l). read (memory :> bytes(word_add conn (word k),l)) s =
                 s2n_elp_bytes_gcc13_O2 cc k l) S2N_CHV2_ES_KEEP`;;

let S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (fl56:byte) (secure:int64) (cfg:int64) (cb:int64) (hs12:num)
    (W:int64->bool) (P:armstate->bool) (Q:int32->armstate->bool)
    (QC:int32->num->num->bool) (QK:int32->armstate->bool) (N:num) (NES:num)
    (pc:num) (returnaddress:int64) (stackpointer:int64) (tga:int64)
    (slf:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64)
    (kl:num) (regions:(int64#num)list) (x19_init:int64) (x20_init:int64)
    (x29_init:int64).
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ~(conn = word 0) /\
     ~(secure = word 0) /\
     ~(cfg = word 0) /\
     N + 32 <= NES /\ 320 <= NES /\ NES <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     (~(cfg = word 0) /\ ~(cb = word 0) ==> s2n_early_data_cb_contract_gcc13_O2
     cb 256 pc tga tlsb ea el ev conn) /\
     (~bit 0 fl56 ==> S2N_CHV2_ES_CHR_CONTRACT pc conn secure tlsb ka kl
     regions N W P Q /\ s2n_es_kept_gcc13_O2 stackpointer P /\ (!r.
     s2n_es_kept_gcc13_O2 stackpointer (Q r)) /\ W (word_sub stackpointer (word
     32))) /\
     (!r. S2N_CHV2_ES_KEPT stackpointer conn tlsb (QK r)) /\
     (!r s. Q r s /\ ~bit 31 r ==> QC r (read (memory :> bytes(conn,
     s2n_connection_size)) s) (read (memory :> bytes(ka, kl)) s) /\ QK r s /\
     (exists (eds:int32) (async:int64)
     (psk:int64) (widx:int16) (mode:int32) (cv:byte) (sv:byte) (ap:num)
     (scs:int64) (maxed:int32) (pv:byte) (cs:int64) (pdata:int64) (psz:int32)
     (pal:(byte)list) (fl:int32) (sm:int32) (htype:int32) (cov:byte)
     (ctype:int32) (fov:byte) (ftype:int32) (fflags:byte) (prf:int32)
     (fle:byte). S2N_CHV2_ES_ATOMS pc (read (memory :> bytes(conn,
     s2n_connection_size)) s) eds async secure psk widx mode cv sv ap scs maxed
     pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags prf hs12
     fle s /\ (exists i. i < s2n_connection__application_protocol_size /\ (ap
     DIV 2 EXP (8 * i)) MOD 256 = 0) /\ ALL (S2N_CHV2_ES_APART stackpointer
     NES) [secure, 8; word_add scs (word s2n_cipher_suite__prf_alg), 4; cfg,
     s2n_config_size] /\ ALL (\x. ALL (nonoverlapping x) [word pc, libs2n_size;
     tlsb, libs2n_tls_size; conn, s2n_connection_size]) [secure, 8; word_add
     scs (word s2n_cipher_suite__prf_alg), 4; cfg, s2n_config_size] /\ ALL
     (nonoverlapping (secure, 8)) [word(pc + libs2n_data), libs2n_data_size;
     ea, el] /\ (~(psk = word 0) ==> ALL (S2N_CHV2_ES_APART stackpointer NES)
     [psk, s2n_psk_size; pdata, s2n_early_data_alpn_length_gcc13_O2 ap] /\ ALL
     (\x. ALL (nonoverlapping x) [word pc, libs2n_size; tlsb, libs2n_tls_size;
     conn, s2n_connection_size]) [psk, s2n_psk_size; pdata,
     s2n_early_data_alpn_length_gcc13_O2 ap]) /\ (~(cfg = word 0) /\ ~(cb =
     word 0) ==> s2n_early_data_cb_contract_gcc13_O2 cb 256 pc tga tlsb ea el
     ev conn))) /\
     ALL (S2N_CHV2_ES_APART stackpointer NES) [word 0, 1; word pc, libs2n_size;
     word(pc + libs2n_data), libs2n_data_size; tlsb, libs2n_tls_size; ea, el;
     conn, s2n_connection_size] /\
     ALL (nonoverlapping (tlsb, libs2n_tls_size)) [word pc, libs2n_size;
     word(pc + libs2n_data), libs2n_data_size; ea, el; conn,
     s2n_connection_size] /\
     ALL (nonoverlapping (conn, s2n_connection_size)) [word pc, libs2n_size;
     word(pc + libs2n_data), libs2n_data_size; ea, el] /\
     ALL (nonoverlapping (ka, kl)) [word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; ea, el; tlsb, libs2n_tls_size; conn,
     s2n_connection_size; word_sub stackpointer (word NES), NES] /\
     ALL (nonoverlapping (secure, 8)) [word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; ea, el; tlsb, libs2n_tls_size; conn,
     s2n_connection_size; word_sub stackpointer (word NES), NES] /\
     ALLPAIRS nonoverlapping [word pc, libs2n_size; word(pc + libs2n_data),
     libs2n_data_size; ea, el; tlsb, libs2n_tls_size; conn,
     s2n_connection_size; word_sub stackpointer (word NES), NES] regions /\
     val conn + s2n_connection_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_establish_session) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes8(word_add conn (word
               s2n_connection__handshake__client_hello_received))) s = fl56 /\
               (bit 0 fl56 ==> Q (word 0) s) /\
               (~bit 0 fl56 ==> P s) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
               read (memory :> bytes8(word(pc +
               data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes(ea, el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = stackpointer /\ read
          X30 s = returnaddress /\ read X19 s = x19_init /\ read X20 s =
          x20_init /\ read X29 s = x29_init /\ ((~bit 0 fl56 /\ (exists r. bit
          31 r /\ Q r s /\ read X0 s = word 0xffffffff)) \/ (exists r cc m1.
          ~bit 31 r /\ read (memory :> bytes(ka, kl)) s = m1 /\ QC r cc m1 /\
          QK r s /\ (bit 0 fl56 ==> r = word 0) /\
          S2N_CHV2_ES_PIECES conn cc s /\ read (memory :> bytes8(word_add conn
          (word s2n_connection__handshake__client_hello_received))) s = word_or
          (word(s2n_elp_bytes_gcc13_O2 cc
          s2n_connection__handshake__client_hello_received 1):byte) (word 1) /\
          (exists (eds:int32) (async:int64) (psk:int64) (widx:int16)
          (mode:int32) (cv:byte) (sv:byte) (ap:num) (scs:int64) (maxed:int32)
          (pv:byte) (cs:int64) (pdata:int64) (psz:int32) (pal:(byte)list)
          (fl:int32) (sm:int32) (htype:int32) (cov:byte) (ctype:int32)
          (fov:byte) (ftype:int32) (fflags:byte) (prf:int32) (fle:byte).
          S2N_CHV2_ES_ATOMS pc cc eds async secure psk widx mode cv sv ap scs
          maxed pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype
          fflags prf hs12 fle s /\ (~(eds = word 1) ==> read (memory :>
          bytes64(word_add conn (word
          s2n_connection__handshake__early_data_async_state__conn))) s = async)
          /\ (?r2 e2. read (memory :> bytes32(word_add conn (word
          s2n_connection__early_data_state))) s =
          s2n_early_data_aor_state_gcc13_O2 eds async
          (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
          (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv
          sv) cs scs ap psz pdata pal) mode fl cfg cb e2 /\ bit 0 (read (memory
          :> bytes8(word_add conn (word
          s2n_connection__handshake__client_hello_received))) s) /\ (if
          ~(s2n_es_ed_error_gcc13_O2 eds async (s2n_early_data_ok_gcc13_O2
          secure psk widx maxed pv (s2n_connection_protocol_version_gcc13_O2
          (word S2N_TLS13) mode cv sv) cs scs ap psz pdata pal) mode fl cb r2
          e2 = NONE) then read X0 s = word 0xffffffff /\ read (memory :>
          bytes32(word_add tlsb (word tls_s2n_errno))) s = word
          (s2n_es_code_gcc13_O2 (s2n_es_ed_error_gcc13_O2 eds async
          (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
          (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv
          sv) cs scs ap psz pdata pal) mode fl cb r2 e2)) else if sm = word 1
          then read X0 s = word 0xffffffff /\ read (memory :> bytes32(word_add
          tlsb (word tls_s2n_errno))) s = word S2N_ERR_SAFETY else read (memory
          :> bytes32(word_add conn (word
          s2n_connection__handshake__state_machine))) s = word 2 /\ read
          (memory :> bytes32(word_add conn (word
          s2n_connection__handshake__handshake_type))) s =
          s2n_conn_tls13_handshake_type_gcc13_O2 htype psk
          (s2n_early_data_aor_state_gcc13_O2 eds async
          (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
          (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv
          sv) cs scs ap psz pdata pal) mode fl cfg cb e2) mode
          (s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode) (bit 2
          (word_zx fl:byte) \/ bit 1 fflags) /\ (if bit 5 fle then read X0 s =
          word 0 else if 8 < val prf then read X0 s = word 0xffffffff /\ read
          (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s = word
          S2N_ERR_HMAC_INVALID_ALGORITHM /\ ALL (\a. read (memory :>
          bytes8(word_add conn
          (word(s2n_connection__handshake__required_hash_algs + a)))) s = word
          0) [0; 1; 2; 3; 4; 5; 6; 7; 8] else read X0 s = word 0 /\ ALL (\a.
          read (memory :> bytes8(word_add conn
          (word(s2n_connection__handshake__required_hash_algs + a)))) s = (if a
          = EL (val prf) s2n_hmac_hash_algs_gcc13_O2 then word 1 else word 0))
          [0; 1; 2; 3; 4; 5; 6; 7; 8])))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
          X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes(word_sub
          stackpointer (word NES), NES); memory :> bytes(conn,
          s2n_connection_size); memory :> bytes(secure, 8); memory :>
          bytes(tlsb, libs2n_tls_size); memory :> bytes(ka, kl)] ,, MAYCHANGE
          (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
