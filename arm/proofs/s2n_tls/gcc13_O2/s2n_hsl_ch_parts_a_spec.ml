(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE POST CONVERSION of the handler of the ClientHello,                    *)
(* s2n_establish_session (message type 1), layer A (package D3a): from the   *)
(* facts of the success post of the chain to the value-level facts that the  *)
(* lemmas of s2n_hsl_ch_parts_spec.ml (layer B) take, and so to the parts of *)
(* the invariant that the handler changes. A lemma S2N_HCPA_X has as         *)
(* hypotheses the hypotheses of the lemma S2N_HCP_X of layer B that are      *)
(* about the entry state, the heap and the other callees (unchanged), and,   *)
(* in place of the value-level ones, the literal facts of the chain that     *)
(* give them; its conclusion is that of S2N_HCP_X. The facts of the chain    *)
(* are: the post of s2n_establish_session_gen_spec.ml (the contents cn of    *)
(* the connection that it names, the pieces S2N_CHV2_ES_PIECES that it keeps *)
(* and the atoms S2N_CHV2_ES_ATOMS), the post and the antecedent of          *)
(* s2n_client_hello_recv_gen_spec.ml (the parse c0 of the entry contents     *)
(* c0e, the stores cci and ccx, the flags byte fl8, the splices of the       *)
(* processing), and the closure facts of s2n_chv2_kt_spec.ml about the loop  *)
(* over the extensions (the early data state, the handshake type, the        *)
(* curves, the key of the client). The contents of the connection are        *)
(* numbers (little endian) and s2n_elp_bytes_gcc13_O2 x k l is the number of *)
(* the l bytes of x from the byte k. S2N_HCPA_CHAIN ties the numbers: the    *)
(* parse c0 keeps the pieces S2N_CHV2_PARSE_KEEP of c0e; cci is c0, or c0    *)
(* with the protocol version of the server written (v) when the policy does  *)
(* not support TLS 1.3; ccx is cci with the curve chosen written (u); the    *)
(* callbacks keep the pieces S2N_CHV2_KEEPS_LIST (ccp from ccx); c1 and c2   *)
(* are the bytes 4 to 903 and 912 to 4279 of ccp; and cn, the contents at    *)
(* the exit, is c1 with the three writes of the key exchange (a1, b1, d1) in *)
(* its bytes 4 to 903 and c2 with the three writes of the handshake type,    *)
(* the state machine and the early data state (e1, f1, g1) in its bytes 1858 *)
(* to 4279. A lemma that needs one of the three bytes ranges outside these   *)
(* pieces takes the number of the post for it as a hypothesis. THE LEMMAS    *)
(* (each derives, in the lemma, the hypotheses of the layer B lemma named    *)
(* from the facts of the chain and applies it): MISC (S2N_HCP_INT_MISC: the  *)
(* early data state 2, and the protocol version not established before a     *)
(* ServerHello); FIELDS_IN (S2N_HCP_FIELDS_IN: state machine, handshake type *)
(* of the table, version); FL_POS (S2N_HCP_FL_POS: the position of the       *)
(* handshake with the hello in flight); CFG_OK_T (S2N_HCP_CFG_OK_T: bits of  *)
(* the first word, flags, fragment code, NUL of the protocol, KEM slots, the *)
(* flags that only a client or the early data set); BUFS (S2N_HCP_INT_BUFS:  *)
(* the read cursor); SID (S2N_HCP_INT_SID: the session id from the decode of *)
(* the hello); OUT (S2N_HCP_INT_OUT: the output buffer); HEAP                *)
(* (S2N_HCP_INT_HEAP: the new block is the raw message of the parse); HASHES *)
(* (S2N_HCP_INT_HASHES: the one-hot required hash algorithms from the PRF of *)
(* the suite, and the keyed HMAC of the initial parameters kept with their   *)
(* block); KEX (S2N_HCP_INT_KEX: client curve NULL if the key is NULL,       *)
(* hybrid slot NULL); FRESH (S2N_HCP_INT_FRESH: flags byte, versions, server *)
(* name, async state of early data), RAW, the raw message of the stored      *)
(* hello at the exit, used by HEAP and CH; CH (S2N_HCP_INT_CH: the stored    *)
(* hello at the exit, from the table of extensions of the parse and the      *)
(* closure of the callbacks about the bitmap of the requests received); and  *)
(* SNI, the three facts about the server name that FRESH takes (the pointers *)
(* of the matches of the name are NULL or default certificates, the flags of *)
(* the matches are 0 for an empty name, a name that is not empty is the      *)
(* first host name of the extension of the hello), from the window that the  *)
(* lookup of the name leaves, the closure facts of the callback of the       *)
(* extension and the entry invariant. The facts about the policy, the suite, *)
(* the group and the scheme (S2N_HCP_INT_SUITE, S2N_HCP_INT_SCHEME and the   *)
(* curve slots of FRESH) come from the lemmas of the choices, not from here. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_TLS13"; "data_s2n_evp_mds"; "libs2n_data"; "libs2n_data_size";
   "libs2n_size"; "s2n_config__default_certs_by_type"; "s2n_config_size";
   "s2n_connection__application_protocol";
   "s2n_connection__application_protocol_size";
   "s2n_connection__client_hello__raw_message__allocated";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__growable";
   "s2n_connection__client_hello__raw_message__size";
   "s2n_connection__config"; "s2n_connection__early_data_state";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__handshake__early_data_async_state__conn";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake_params__exact_sni_match_exists";
   "s2n_connection__handshake_params__wc_sni_match_exists";
   "s2n_connection__initial";
   "s2n_connection__kex_params__client_ecc_evp_params";
   "s2n_connection__kex_params__mutually_supported_curves";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_connection__kex_params__server_kem_group_params__ecc_params";
   "s2n_connection__server_name"; "s2n_connection_size";
   "s2n_crypto_parameters_size"; "s2n_ecc_evp_params__evp_pkey";
   "s2n_ecc_evp_params__negotiated_curve"; "s2n_kem_srv_pkey"];;

(* ------------------------------------------------------------------------- *)
(* The numbers of the chain. S2N_HCPA_CHAIN says how the contents of the     *)
(* connection at the entry (c0e), after the parse (c0), after the two stores *)
(* of the processing (cci, ccx), after the callbacks (ccp) and at the exit   *)
(* (cn) are related, as the statements of the chain give them.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_CHAIN = new_definition
 `S2N_HCPA_CHAIN (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num)
    (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num)
    (f1:num) (g1:num) <=>
    ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                 s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP /\
    (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v]) /\
    ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,u] /\
    s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp /\
    c1 = s2n_elp_bytes_gcc13_O2 ccp 4 900 /\
    c2 = s2n_elp_bytes_gcc13_O2 ccp 912 3368 /\
    s2n_elp_bytes_gcc13_O2 cn 4 900 =
    s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,a1; 660,16,b1; 748,8,d1] /\
    s2n_elp_bytes_gcc13_O2 cn 1858 2422 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 946 2422`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_MISC. The early data state is 2 (no early data extension in the  *)
(* hello, closure of the callbacks, and the exit of                          *)
(* s2n_early_data_accept_or_reject): the part s2n_int_misc with the hello in *)
(* the trace (the byte of the protocol version established is the entry's,   *)
(* and the entry has no ServerHello in the trace, so it is 0).               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_MISC_STMT =
 `!(conn:int64) (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
   (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
   (inp:byte list) (m:byte list) (s0:armstate) (s1:armstate)
   (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
   (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
   (g1:num) (kd:num) (eds2:int32) (eds:int32) (async:int64) (ok:bool)
   (mode:int32) (fl:int32) (cfg:int64) (cb:int64) (e2:int32).
    s2n_int_misc conn (TlsGhost ss tr [] ri ro R rest S inp) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    g1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then (if eds2 = word 1 then word 4 else eds2) else eds2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds2 /\
    s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
    word(s2n_elp_bytes_gcc13_O2 cn 4120 4) = eds /\
    read (memory :> bytes32 (word_add conn (word 4120))) s1 =
    s2n_early_data_aor_state_gcc13_O2 eds async ok mode fl cfg cb e2
    ==> s2n_int_misc conn (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_FIELDS_IN. The state machine is 2, the handshake type is the one *)
(* that s2n_conn_set_handshake_type computes from the type after the         *)
(* callbacks (the closure fact: the entry's or with the HelloRetryRequest    *)
(* bit), and the actual protocol version is TLS 1.3: the part                *)
(* s2n_srv_fields_in at the exit.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_FIELDS_IN_STMT =
 `!(pc:num) (hs12:num) (conn:int64) (tr:tls_ev list) (s0:armstate)
   (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num)
   (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num)
   (f1:num) (g1:num) (kd:num) (htype2:int32) (eds2:int32) (e2:int32)
   (secure:int64) (eds:int32) (async:int64) (psk:int64) (widx:int16)
   (mode:int32) (cv:byte) (sv:byte) (ap:num) (scs:int64) (maxed:int32)
   (pv:byte) (cs:int64) (pdata:int64) (psz:int32) (pal:byte list)
   (fl:int32) (cfg:int64) (cb:int64) (sm:int32) (htype:int32) (cov:byte)
   (ctype:int32) (fov:byte) (ftype:int32) (fflags:byte) (prf:int32)
   (fle:byte) (flg:int32) (flg1:int32) (flg6:int32) (sn:byte list)
   (mfound:byte list->bool) (lst:bool).
    s2n_srv_fields_in conn tr s0 /\
    s2n_cfg_ok pc conn s0 /\
    s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_TR_SHAPE tr /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    e1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then word_or htype2 (word 16) else htype2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
    (s2n_elp_bytes_gcc13_O2 ccp 2028 4 = s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
     s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
     val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
                 (word 16))) /\
    g1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then (if eds2 = word 1 then word 4 else eds2) else eds2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds2 /\
    s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
    word(s2n_elp_bytes_gcc13_O2 ccp 0 4) = flg /\
    word(s2n_elp_bytes_gcc13_O2 cn 0 4) = flg1 /\
    flg6 = S2N_CHV2_FNMC_W0 sn mfound flg (s2n_elp_bytes_gcc13_O2 ccp 1440 66)
    /\
    flg1 = (if lst then word_or flg6 (word 8) else flg6) /\
    word_and flg (word S2N_CHV2_WORD_KEEP) =
    word_and (word(s2n_elp_bytes_gcc13_O2 ccx 0 4):int32)
             (word S2N_CHV2_WORD_KEEP) /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    S2N_CHV2_ES_ATOMS pc cn eds async secure psk widx mode cv sv ap scs maxed
      pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags prf
      hs12 fle s1 /\
    read (memory :> bytes(cfg,s2n_config_size)) s1 =
    read (memory :> bytes(cfg,s2n_config_size)) s0 /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__state_machine))) s1 =
    word 2 /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__handshake_type))) s1 =
    s2n_conn_tls13_handshake_type_gcc13_O2 htype psk
      (s2n_early_data_aor_state_gcc13_O2 eds async
        (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
          (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv
            sv) cs scs ap psz pdata pal) mode fl cfg cb e2) mode
      (s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode)
      (bit 2 (word_zx fl:byte) \/ bit 1 fflags)
    ==> s2n_srv_fields_in conn tr s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_FL_POS. The position of the handshake with the ClientHello in    *)
(* flight (s2n_srv_fl_pos, the post of the receive handler): the row of the  *)
(* new type up to the message number plus one has the events of the trace    *)
(* and of the hello, from the facts of S2N_HCPA_FIELDS_IN, the entry of the  *)
(* row at the message number (the dispatch: the ClientHello) and the decode  *)
(* of the message.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_FL_POS_STMT =
 `!(pc:num) (hs12:num) (conn:int64) (tr:tls_ev list) (s0:armstate)
   (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num)
   (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num)
   (f1:num) (g1:num) (kd:num) (htype2:int32) (eds2:int32) (e2:int32)
   (secure:int64) (eds:int32) (async:int64) (psk:int64) (widx:int16)
   (mode:int32) (cv:byte) (sv:byte) (ap:num) (scs:int64) (maxed:int32)
   (pv:byte) (cs:int64) (pdata:int64) (psz:int32) (pal:byte list)
   (fl:int32) (cfg:int64) (cb:int64) (sm:int32) (htype:int32) (cov:byte)
   (ctype:int32) (fov:byte) (ftype:int32) (fflags:byte) (prf:int32)
   (fle:byte) (flg:int32) (flg1:int32) (flg6:int32) (sn:byte list)
   (mfound:byte list->bool) (lst:bool) (body:byte list)
   (ch:tls_client_hello).
    s2n_srv_fields_in conn tr s0 /\
    s2n_cfg_ok pc conn s0 /\
    s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_TR_SHAPE tr /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    e1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then word_or htype2 (word 16) else htype2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
    (s2n_elp_bytes_gcc13_O2 ccp 2028 4 = s2n_elp_bytes_gcc13_O2 ccx 2028 4 \/
     s2n_elp_bytes_gcc13_O2 ccp 2028 4 =
     val(word_or (word(s2n_elp_bytes_gcc13_O2 ccx 2028 4):int32)
                 (word 16))) /\
    g1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then (if eds2 = word 1 then word 4 else eds2) else eds2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds2 /\
    s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
    word(s2n_elp_bytes_gcc13_O2 ccp 0 4) = flg /\
    word(s2n_elp_bytes_gcc13_O2 cn 0 4) = flg1 /\
    flg6 = S2N_CHV2_FNMC_W0 sn mfound flg (s2n_elp_bytes_gcc13_O2 ccp 1440 66)
    /\
    flg1 = (if lst then word_or flg6 (word 8) else flg6) /\
    word_and flg (word S2N_CHV2_WORD_KEEP) =
    word_and (word(s2n_elp_bytes_gcc13_O2 ccx 0 4):int32)
             (word S2N_CHV2_WORD_KEEP) /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    S2N_CHV2_ES_ATOMS pc cn eds async secure psk widx mode cv sv ap scs maxed
      pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags prf
      hs12 fle s1 /\
    read (memory :> bytes(cfg,s2n_config_size)) s1 =
    read (memory :> bytes(cfg,s2n_config_size)) s0 /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__state_machine))) s1 =
    word 2 /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__handshake_type))) s1 =
    s2n_conn_tls13_handshake_type_gcc13_O2 htype psk
      (s2n_early_data_aor_state_gcc13_O2 eds async
        (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
          (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv
            sv) cs scs ap psz pdata pal) mode fl cfg cb e2) mode
      (s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode)
      (bit 2 (word_zx fl:byte) \/ bit 1 fflags) /\
    (val(read (memory :> bytes32
            (word_add conn (word s2n_connection__handshake__state_machine)))
          s0) = 2
     ==> tls13_sm_message_type_gcc13_O2
           (EL (val(read (memory :> bytes32
                   (word_add conn
                     (word s2n_connection__handshake__message_number))) s0))
               (tls13_handshake_row_gcc13_O2
                 (val(read (memory :> bytes32
                   (word_add conn
                     (word s2n_connection__handshake__handshake_type))) s0))))
         = 1) /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch
    ==> s2n_srv_fl_pos conn tr [EvMsg T (tls_handshake (word 1:byte,body))]
          s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_CFG_OK_T. The bits of the first word of the connection that the  *)
(* invariant reads (the callbacks keep them, the matching of the server name *)
(* and the final flags write the others), the flag byte of the handshake,    *)
(* the code of the maximum fragment length, the NUL of the application       *)
(* protocol, the slots of the KEM groups and the three flags that only a     *)
(* client or the early data set: the conjuncts S2N_HCP_CFG_T of s2n_cfg_ok   *)
(* that read bytes that the chain writes. The slot at 760 (s2n_kem_srv_pkey) *)
(* is not one of them since D1b-xv: it is a conclusion of s2n_int_fresh at   *)
(* the entries of the two hellos (the callbacks keep it).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_CFG_OK_T_STMT =
 `!(pc:num) (conn:int64) (s0:armstate) (s1:armstate) (c0e:num) (c0:num)
   (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num)
   (a1:num) (b1:num) (d1:num) (e1:num) (f1:num) (g1:num) (kd:num)
   (flg:int32) (flg1:int32) (flg6:int32) (sn:byte list)
   (mfound:byte list->bool) (lst:bool) (ap:num) (skg:int64) (skm:int64)
   (scv:int64) (ckg:int64) (ckm:int64) (ckc:int64).
    s2n_cfg_ok pc conn s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    b1 = val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0
              else skg) +
         2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
                         else skm) /\
    d1 = val (if kd = 1 then ckc else if kd = 3 then word 0 else scv) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\
    word(s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\
    word(s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\
    word(s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\
    word(s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\
    word(s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\
    skg = word 0 /\ skm = word 0 /\ scv = word 0 /\ ckg = word 0 /\
    ckm = word 0 /\ ckc = word 0 /\
    s2n_elp_bytes_gcc13_O2 ccp 2088 1 = s2n_elp_bytes_gcc13_O2 ccx 2088 1 /\
    word(s2n_elp_bytes_gcc13_O2 ccp 0 4) = flg /\
    word(s2n_elp_bytes_gcc13_O2 cn 0 4) = flg1 /\
    flg6 = S2N_CHV2_FNMC_W0 sn mfound flg (s2n_elp_bytes_gcc13_O2 ccp 1440 66)
    /\
    flg1 = (if lst then word_or flg6 (word 8) else flg6) /\
    word_and flg (word S2N_CHV2_WORD_KEEP) =
    word_and (word(s2n_elp_bytes_gcc13_O2 ccx 0 4):int32)
             (word S2N_CHV2_WORD_KEEP) /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__handshake__client_hello_received)))
      s1 =
    word_or (word(s2n_elp_bytes_gcc13_O2 cn
      s2n_connection__handshake__client_hello_received 1):byte) (word 1) /\
    s2n_elp_bytes_gcc13_O2 cn s2n_connection__application_protocol
      s2n_connection__application_protocol_size = ap /\
    (?i. i < s2n_connection__application_protocol_size /\
         (ap DIV 2 EXP (8 * i)) MOD 256 = 0)
    ==> S2N_HCP_CFG_T conn s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_BUFS. The read cursor of handshake.io is the write cursor (the   *)
(* parse of the hello): the part s2n_int_bufs.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_BUFS_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h:H) (h1:H) (cdata:int64)
   (s0:armstate) (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num)
   (d1:num) (e1:num) (f1:num) (g1:num) (p:int64) (n:num) (wc:int32)
   (fl8:byte) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
   (hcm:byte list) (hes:tls_exts option).
    s2n_int_bufs conn live h s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    read (memory :> bytes32
      (word_add conn (word s2n_connection__handshake__io__write_cursor))) s0 =
    wc /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1
    ==> s2n_int_bufs conn live h1 s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_SID. The session id of the connection is that of the decoded     *)
(* hello: the part s2n_int_sid.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_SID_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (l:byte list)
   (hrest:byte list) (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num)
   (d1:num) (e1:num) (f1:num) (g1:num) (p:int64) (n:num) (wc:int32)
   (fl8:byte) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
   (hcm:byte list) (hes:tls_exts option).
    tls_handshake_wf (word 1:byte,body) /\
    l = body /\
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1
    ==> s2n_int_sid conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_OUT. The output buffer and the first send are those of the       *)
(* entry: the part s2n_int_out.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_OUT_STMT =
 `!(pc:num) (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H)
   (ss:byte list) (tr:tls_ev list) (m:byte list) (ri:tls_rec list)
   (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
   (inp:byte list) (cdata:int64) (ini:int64) (s0:armstate) (s1:armstate)
   (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
   (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
   (g1:num) (blocks:(int64#num)list) (cont:int64#num->num) (sec:int64)
   (config:int64).
    s2n_int_out pc conn live h (TlsGhost ss tr [] ri ro R rest S inp) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    ini = read (memory :> bytes64
      (word_add conn (word s2n_connection__initial))) s0 /\
    config = read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    blocks = FILTER (\b. ~(FST b = cdata) /\ ~(FST b = conn) /\
                         ~(FST b = config)) (live h) /\
    MEM (ini,s2n_crypto_parameters_size) (live h) /\
    ~(ini = cdata) /\ ~(ini = conn) /\ ~(ini = config) /\ ~(ini = sec) /\
    ALL (\blk. read (memory :> bytes blk) s0 = cont blk) blocks /\
    S2N_CHV2_KEPT blocks cont sec s1 /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    s2n_elp_bytes_gcc13_O2 ccp 2064 2 = s2n_elp_bytes_gcc13_O2 ccx 2064 2 /\
    S2N_CHV2_ES_PIECES conn cn s1
    ==> s2n_int_out pc conn live h1
          (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_RAW. The raw message of the stored hello at the exit is that of  *)
(* the parse: pointer, size, allocated size and the growable bit.            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_RAW_STMT =
 `!(conn:int64) (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num)
   (d1:num) (e1:num) (f1:num) (g1:num) (p:int64) (n:num) (wc:int32)
   (fl8:byte) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
   (hcm:byte list) (hes:tls_exts option).
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1
    ==> read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s1 = p /\
        read (memory :> bytes32
          (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s1 =
        word n /\
        read (memory :> bytes32
          (word_add conn
            (word s2n_connection__client_hello__raw_message__allocated))) s1 =
        word n /\
        bit 0 (read (memory :> bytes8
          (word_add conn
            (word s2n_connection__client_hello__raw_message__growable))) s1)`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_HEAP. The heap part: the block of the stored hello is the new    *)
(* block of the parse.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_HEAP_STMT =
 `!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
   (h1:H) (tr:tls_ev list) (body:byte list) (cdata:int64) (p:int64)
   (s0:armstate) (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num)
   (d1:num) (e1:num) (f1:num) (g1:num) (n:num) (wc:int32) (fl8:byte)
   (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
   (hcm:byte list) (hes:tls_exts option).
    ~(conn = word 0) /\
    s2n_int_heap pc cfg conn live h (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    cdata = read (memory :> bytes64
      (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s0 /\
    S2N_HCP_BLOBS_APART conn cdata s0 /\
    S2N_HCP_OLD_ONLY live h cdata
      (val(read (memory :> bytes32
        (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s0)) /\
    ALL (\b. EX (contained b) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size]
             ==> SND b = 0) (live h) /\
    (!b. MEM b (live h) /\ ~(FST b = cdata) ==> MEM b (live h1)) /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    n = LENGTH body /\ n < 2 EXP 32 /\
    MEM (p,LENGTH body) (live h1) /\
    (!b. MEM b (live h) /\ ~(FST b = cdata)
         ==> nonoverlapping b (p,LENGTH body)) /\
    S2N_HCP_FOREIGN_SAME cfg conn s0 s1 /\
    LENGTH (s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0) s0) =
    LENGTH (tls_cfg_certs cfg) /\
    ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size])
        (APPEND (s2n_fp_suite conn s1)
          (APPEND (s2n_fp_kex conn s1)
            (s2n_fp_choice
              (tls_ev_msgs (APPEND tr
                [EvMsg T (tls_handshake (word 1:byte,body))])) conn s1)))
    ==> s2n_int_heap pc cfg conn live h1
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_HASHES. The required hash algorithms are those of the PRF of the *)
(* suite stored: the part s2n_int_hashes (the block of the initial crypto    *)
(* parameters, with the keyed HMAC of the record MAC, is kept).              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_HASHES_STMT =
 `!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
   (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (tr:tls_ev list)
   (m:byte list) (hs:int64) (ini:int64) (s0:armstate) (s1:armstate)
   (prf:int32).
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs tr) [] s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    hs = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s0 /\
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s1 =
    read (memory :> bytes(hs,s2n_handshake_hashes_size)) s0 /\
    ini = read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s0 /\
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s1 =
    read (memory :> bytes(ini,s2n_crypto_parameters_size)) s0 /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s1 =
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s0 /\
    (!q a bs. ~(q = word 0) /\
              mdr (read (memory :> bytes(ka,kl)) s0) q a bs
              ==> mdr (read (memory :> bytes(ka,kl)) s1) q a bs) /\
    (~(tls_ev_msgs tr = [])
     ==> s2n_conn_suite conn s1 = s2n_conn_suite conn s0) /\
    prf = word(tls_suite_prf (s2n_conn_suite conn s1)) /\
    ALL (\a. read (memory :> bytes8
                (word_add conn
                  (word(s2n_connection__handshake__required_hash_algs + a))))
              s1 =
             (if a = EL (val prf) s2n_hmac_hash_algs_gcc13_O2
              then word 1 else word 0))
        [0; 1; 2; 3; 4; 5; 6; 7; 8]
    ==> s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs tr)
          [EvMsg T m] s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_KEX. The key exchange part: the curve of the client is NULL if   *)
(* its key is (closure of the key share callback) and the hybrid slot is     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_KEX_STMT =
 `!(P:tls_prims) (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
   (conn:int64) (tr:tls_ev list) (body:byte list) (ss:byte list)
   (ch:tls_client_hello) (s0:armstate) (s1:armstate) (c0e:num) (c0:num)
   (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num)
   (a1:num) (b1:num) (d1:num) (e1:num) (f1:num) (g1:num) (m':num)
   (d:num->byte list) (pt:num) (ecnt:byte) (ecv:num->int64)
   (eids:num->int16) (csz:num->byte) (cnid:num->int32)
   (ptf:num->byte list->byte list).
    s2n_int_kex P ka kl kv conn (tls_ev_msgs tr) [] ss s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    ~tls_sent_sh (tls_ev_msgs tr) /\
    read (memory :> bytes64
      (word_add conn
        (word(s2n_connection__kex_params__server_kem_group_params__ecc_params +
              s2n_ecc_evp_params__evp_pkey)))) s0 = word 0 /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    (S2N_KT_PRES pt 2
     ==> ?ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[]) /\
                 LENGTH vc = LENGTH ks /\
                 word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 =
                 s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids csz
                  (S2N_KT_SLOTS ccp) (word 0)
                  (s2n_key_share_zip_gcc13_O2 ks vc)) /\
    (~S2N_KT_PRES pt 2
     ==> word(s2n_elp_bytes_gcc13_O2 ccp 648 8):int64 = word 0) /\
    (!ks r. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,r)
            ==> S2N_KT_KEYS (val ecnt) ecv eids cnid kv ptf ks ccp m') /\
    (let peer = read (memory :> bytes64
                  (word_add conn (word
                    (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)))) s1
     and grp = read (memory :> bytes16
                (read (memory :> bytes64
                  (word_add conn (word
                    (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)))) s1)) s1 in
     let kp = kv (read (memory :> bytes(ka,kl)) s1) peer in
     let pp = s2n_kex_pub kp in
     (peer = word 0 <=> ~tls_has_share ch grp) /\
     (~(peer = word 0)
      ==> tls_opt_all
           (\ks. EX (\(h,cx).
                       h = grp /\
                       kp = SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                                                          pp)) /\
                       pp = tls_p_pt P (tls_group_nid h) cx) ks)
           (tls_ch_shares ch)))
    ==> s2n_int_kex P ka kl kv conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          [EvMsg T (tls_handshake (word 1:byte,body))] ss s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_FRESH. What a ClientHello handler finds in the connection after  *)
(* the hello: the flags byte, the versions, the server name, the async state *)
(* of early data, the curve slots and the matches of the server name (the    *)
(* last two groups are hypotheses here, from the choice of the group and     *)
(* from S2N_HCPA_SNI).                                                       *)
(*                                                                           *)
(* D1b-xv, item 4: the last conjunct of s2n_int_fresh needs the client's     *)
(* KEM blobs (784, 72 bytes) and the key slot of its group (864) of the      *)
(* state after the callbacks (ccp) to be zero: hypotheses here, from the     *)
(* entry and S2N_HSL_CH_KEMB (the callbacks keep them).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_FRESH_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (ch:tls_client_hello)
   (s0:armstate) (s1:armstate) (c0e:num) (c0:num) (cci:num) (ccx:num)
   (ccp:num) (cn:num) (c1:num) (c2:num) (v:num) (u:num) (a1:num) (b1:num)
   (d1:num) (e1:num) (f1:num) (g1:num) (p:int64) (n:num) (wc:int32)
   (fl8:byte) (hv:int16) (hr:byte list) (hsid:byte list) (hcs:int16 list)
   (hcm:byte list) (hes:tls_exts option) (actual0:byte) (mode:int32)
   (cv0:byte) (sv0:byte) (htype0:int32) (fle:byte) (av0:byte) (sn:byte list)
   (eds:int32) (eds2:int32) (async:int64) (kd:num) (ass:int16 list).
    s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
    S2N_HCP_AGREE conn s0 s1 /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    fl8 = word_or
            (word_or (if s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0
                      then word 0 else fle) (word 16))
            (if s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0 \/ bit 1 fle
             then word 0 else word 2) /\
    ~bit 2 fle /\ ~bit 5 fle /\
    cci = c0 /\
    word(s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\ val av0 = 34 /\
    (LENGTH sn = 256 /\
     num_of_bytelist sn = s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\
    (?i. i < 256 /\ EL i sn = word 0) /\
    g1 = val (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
              then (if eds2 = word 1 then word 4 else eds2) else eds2) /\
    word(s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds2 /\
    s2n_elp_bytes_gcc13_O2 ccp 4120 4 = 2 /\
    word(s2n_elp_bytes_gcc13_O2 cn s2n_connection__early_data_state 4) =
    eds /\
    word(s2n_elp_bytes_gcc13_O2 cn
          s2n_connection__handshake__early_data_async_state__conn 8) = async /\
    (~(eds = word 1)
     ==> read (memory :> bytes64
           (word_add conn
             (word s2n_connection__handshake__early_data_async_state__conn)))
           s1 = async) /\
    (let msc = s2n_connection__kex_params__mutually_supported_curves in
     ALL (\j. let p = read (memory :> bytes64
                         (word_add conn (word(msc + 8 * j)))) s1 in
              p = word 0 \/
              (j < LENGTH (s2n_pol_curve_list conn s1) /\
               p = EL j (s2n_pol_curve_list conn s1) /\
               tls_opt_all
                (\ch. tls_opt_all
                      (\gs. MEM (read (memory :> bytes16 p) s1) gs)
                      (tls_ch_groups ch))
                (tls_msg_ch (tls_handshake (word 1:byte,body)))))
         [0;1;2;3]) /\
    ALL (\k. s2n_sni_ptr conn k s1 = word 0 \/
             s2n_sni_ptr conn k s1 =
             read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word s2n_connection__config))) s1)
                 (word(s2n_config__default_certs_by_type + 8 * (k MOD 4)))))
               s1)
        [0;1;2;3;4;5;6;7] /\
    (read (memory :> bytes8
       (word_add conn (word s2n_connection__server_name))) s1 = word 0
     ==> read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s1 = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s1 = word 0) /\
    (~(read (memory :> bytes8
         (word_add conn (word s2n_connection__server_name))) s1 = word 0)
     ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                  s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                  ~(h = []) /\ LENGTH h < 256 /\
                  read (memory :> bytes8
                    (word_add conn (word s2n_connection__server_name))) s1 =
                  HD h) /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    s2n_elp_bytes_gcc13_O2 cn 912 504 =
    s2n_elp_bytes_gcc13_O2
      (s2n_prch_splice_gcc13_O2 c2 0 3368
        [1116,4,e1; 1148,4,f1; 3208,4,g1]) 0 504 /\
    LENGTH ass <= 128 /\
    s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH ass /\
    s2n_elp_bytes_gcc13_O2 ccp 2383 1 = 0 /\
    s2n_elp_bytes_gcc13_O2 ccp 784 72 = 0 /\
    s2n_elp_bytes_gcc13_O2 ccp 864 8 = 0
    ==> s2n_int_fresh conn
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_CH. The stored hello at the exit: the part s2n_int_ch (the raw   *)
(* message, the decoded fields, the extension table and the random bytes of  *)
(* the hello that the parse stored).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_CH_STMT =
 `!(conn:int64) (live:H->(int64#num)list) (h1:H) (tr:tls_ev list)
   (body:byte list) (l:byte list) (hrest:byte list) (s1:armstate)
   (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
   (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
   (g1:num) (p:int64) (n:num) (wc:int32) (fl8:byte) (hv:int16)
   (hr:byte list) (hsid:byte list) (hcs:int16 list) (hcm:byte list)
   (hes:tls_exts option) (nx:num) (iana:num->int16) (resp:num->byte)
   (minv:num->int16) (d:num->byte list) (pt:num).
    tls_handshake_wf (word 1:byte,body) /\
    l = body /\
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    ~(hes = NONE) /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    read (memory :> bytelist(p,n)) s1 = S2N_CHV2_ERASED l /\
    MEM (p,n) (live h1) /\
    S2N_KT_STATIC nx iana resp minv /\
    pt = s2n_elp_bytes_gcc13_O2 ccx 2808 704 /\
    S2N_KT_TABLE d pt /\
    S2N_KT_PRES pt 2 /\
    (!j. j < 20 /\ ~(j = 14)
         ==> (ODD(s2n_elp_bytes_gcc13_O2 ccp 83 3 DIV
                  2 EXP s2n_extension_id_gcc13_O2 (iana j)) <=>
              S2N_KT_PRES pt j))
    ==> s2n_int_ch conn live h1
          (tls_ev_msgs
            (APPEND tr [EvMsg T (tls_handshake (word 1:byte,body))]))
          s1`;;

(* ------------------------------------------------------------------------- *)
(* S2N_HCPA_SNI. The matches of the server name at the exit (the hypotheses  *)
(* of S2N_HCPA_FRESH about the server name): the pointers of the matches are *)
(* NULL or default certificates of the configuration (from the window that   *)
(* s2n_conn_find_name_matching_certs leaves, S2N_CHV2_FNMC_WIN, whose        *)
(* pointers come from the map or from the entry), the flags of the matches   *)
(* are 0 when the name is empty, and a name that is not empty is the first   *)
(* host name of the server_name extension of the hello (the callback of the  *)
(* extension copies its first byte; for a second hello the data of the       *)
(* extension are those of the first, by the hypothesis on the earlier hello  *)
(* that the retry comparison gives, and the entry invariant ties the name to *)
(* the first hello).                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_SNI_STMT =
 `!(conn:int64) (tr:tls_ev list) (body:byte list) (l:byte list)
   (hrest:byte list) (ch:tls_client_hello) (s0:armstate) (s1:armstate)
   (c0e:num) (c0:num) (cci:num) (ccx:num) (ccp:num) (cn:num) (c1:num)
   (c2:num) (v:num) (u:num) (a1:num) (b1:num) (d1:num) (e1:num) (f1:num)
   (g1:num) (p:int64) (n:num) (wc:int32) (fl8:byte) (hv:int16)
   (hr:byte list) (hsid:byte list) (hcs:int16 list) (hcm:byte list)
   (hes:tls_exts option) (nx:num) (iana:num->int16) (resp:num->byte)
   (minv:num->int16) (d:num->byte list) (pt:num) (sn:byte list)
   (win2:num) (mfound:byte list->bool) (mval:byte list->byte list)
   (dc:num->int64).
    s2n_int_fresh conn (tls_ev_msgs tr) s0 /\
    read (memory :> bytes(conn,s2n_connection_size)) s0 = c0e /\
    tls_handshake_wf (word 1:byte,body) /\
    l = body /\
    s2n_get_client_hello_gcc13_O2 l =
      SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
    ~(hes = NONE) /\
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    S2N_CHV2_PARSED c0e c0 p n wc fl8 (ClientHello hv hr hsid hcs hcm hes) /\
    S2N_HCPA_CHAIN c0e c0 cci ccx ccp cn c1 c2 v u a1 b1 d1 e1 f1 g1 /\
    S2N_CHV2_ES_PIECES conn cn s1 /\
    S2N_KT_STATIC nx iana resp minv /\
    pt = s2n_elp_bytes_gcc13_O2 ccx 2808 704 /\
    (!j. j < nx ==> d j = S2N_CHV2_EXTD hes (iana j)) /\
    (!h r. S2N_KT_PRES pt 4 /\
           s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\
           ~(h = []) /\ LENGTH h < 256
           ==> word(s2n_elp_bytes_gcc13_O2 ccp 2128 1):byte = HD h) /\
    (~(S2N_KT_PRES pt 4 /\
       ?h r. s2n_get_server_name_gcc13_O2 (d 4) = SOME(h,r) /\ ~(h = []) /\
             LENGTH h < 256)
     ==> s2n_elp_bytes_gcc13_O2 ccp 2128 1 =
         s2n_elp_bytes_gcc13_O2 ccx 2128 1) /\
    (LENGTH sn = 256 /\
     num_of_bytelist sn = s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\
    s2n_elp_bytes_gcc13_O2 cn 1440 66 = win2 /\
    win2 = S2N_CHV2_FNMC_WIN sn mfound mval
             (s2n_elp_bytes_gcc13_O2 ccp 1440 66) /\
    (!k. mfound k ==> LENGTH (mval k) = 32) /\
    (!k t. mfound k /\ t < 4
           ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
               S2N_CHV2_MAPPTR (mval k) t = dc t) /\
    (!t. t < 4
         ==> read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word s2n_connection__config))) s0)
                 (word(s2n_config__default_certs_by_type + 8 * t)))) s0 =
             dc t) /\
    (!t. t < 4
         ==> read (memory :> bytes64
               (word_add (read (memory :> bytes64
                           (word_add conn (word s2n_connection__config))) s0)
                 (word(s2n_config__default_certs_by_type + 8 * t)))) s1 =
             dc t) /\
    (!ch1 d2. tls_ms_ch (tls_ev_msgs tr) = SOME ch1 /\
              tls_ch_ext ch1 (word 0) = SOME d2 /\ ~(d2 = [])
              ==> tls_ch_ext ch (word 0) = SOME d2)
    ==> ALL (\k. s2n_sni_ptr conn k s1 = word 0 \/
                 s2n_sni_ptr conn k s1 =
                 read (memory :> bytes64
                   (word_add (read (memory :> bytes64
                               (word_add conn
                                 (word s2n_connection__config))) s1)
                     (word(s2n_config__default_certs_by_type +
                           8 * (k MOD 4))))) s1)
            [0;1;2;3;4;5;6;7] /\
        (read (memory :> bytes8
           (word_add conn (word s2n_connection__server_name))) s1 = word 0
         ==> read (memory :> bytes8
               (word_add conn
                 (word
                  s2n_connection__handshake_params__exact_sni_match_exists)))
               s1 = word 0 /\
             read (memory :> bytes8
               (word_add conn
                 (word s2n_connection__handshake_params__wc_sni_match_exists)))
               s1 = word 0) /\
        (~(read (memory :> bytes8
             (word_add conn (word s2n_connection__server_name))) s1 = word 0)
         ==> ?dx h r. tls_ch_ext ch (word 0) = SOME dx /\
                      s2n_get_server_name_gcc13_O2 dx = SOME(h,r) /\
                      ~(h = []) /\ LENGTH h < 256 /\
                      read (memory :> bytes8
                        (word_add conn (word s2n_connection__server_name)))
                        s1 = HD h)`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_parts_a_proof.ml are linked).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HCPA_MISC = assume_spec S2N_HCPA_MISC_STMT;;

let S2N_HCPA_FIELDS_IN = assume_spec S2N_HCPA_FIELDS_IN_STMT;;

let S2N_HCPA_FL_POS = assume_spec S2N_HCPA_FL_POS_STMT;;

let S2N_HCPA_CFG_OK_T = assume_spec S2N_HCPA_CFG_OK_T_STMT;;

let S2N_HCPA_BUFS = assume_spec S2N_HCPA_BUFS_STMT;;

let S2N_HCPA_SID = assume_spec S2N_HCPA_SID_STMT;;

let S2N_HCPA_OUT = assume_spec S2N_HCPA_OUT_STMT;;

let S2N_HCPA_RAW = assume_spec S2N_HCPA_RAW_STMT;;

let S2N_HCPA_HEAP = assume_spec S2N_HCPA_HEAP_STMT;;

let S2N_HCPA_HASHES = assume_spec S2N_HCPA_HASHES_STMT;;

let S2N_HCPA_KEX = assume_spec S2N_HCPA_KEX_STMT;;

let S2N_HCPA_FRESH = assume_spec S2N_HCPA_FRESH_STMT;;

let S2N_HCPA_CH = assume_spec S2N_HCPA_CH_STMT;;

let S2N_HCPA_SNI = assume_spec S2N_HCPA_SNI_STMT;;
