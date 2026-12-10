(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ SETS OF THE INVARIANT and the lemmas that a state which agrees   *)
(* with another on them has the same parts of the invariant (batch 1: the    *)
(* parts of the memory part, the buffers, the record layer, the secrets,     *)
(* the AEAD contexts, the domain-name map and the state of handshake.io).    *)
(*                                                                           *)
(* The framework is s2n_inv_agree.ml: s2n_agree R s s' says that the states  *)
(* s and s' have the same contents on every region of the list R. For each   *)
(* part P of the invariant that reads memory (a definition of                *)
(* toplevel_mem.ml, toplevel_internal.ml, toplevel_env.ml, toplevel_stmt.ml, *)
(* toplevel_handlers.ml and the heap part of toplevel_foot.ml) there is a    *)
(* list of the regions that it reads, with the pointers followed (s2n_fpl_P, *)
(* evaluated at the state s), and a lemma                                    *)
(*     s2n_agree (s2n_fpl_P args s) s s' ==> (P args s' <=> P args s).       *)
(* A part that reads AWS-LC's region (ka,kl) has it as the LAST element of   *)
(* its read set, and its other regions have a name of their own              *)
(* (s2n_fpl_aead_c, s2n_fpl_cfg_rel_c): the lemmas about the decoders of the *)
(* region are stated on that part and on the equality of the decoders at the *)
(* two contents of the region.                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

(* ----------------------------------------------------------------------- *)
(* THE READ SETS (footprints) of the parts of the invariant.               *)
(* ----------------------------------------------------------------------- *)
(* the fields of the abstract state (s2n_srv_fields, s2n_srv_fields_in) *)
let s2n_fpl_fields = new_definition
 `s2n_fpl_fields (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__mode),4;
     word_add conn (word s2n_connection__negotiate_in_use),1;
     word_add conn (word s2n_connection__handshake__state_machine),4;
     word_add conn (word s2n_connection__handshake__handshake_type),4;
     word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__actual_protocol_version),1]`;;

(* the callbacks and their contexts (s2n_srv_cb) *)
let s2n_fpl_cb = new_definition
 `s2n_fpl_cb (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__recv),8;
     word_add conn (word s2n_connection__send),8;
     word_add conn (word s2n_connection__recv_io_context),8;
     word_add conn (word s2n_connection__send_io_context),8]`;;

(* the pointers to the blocks that s2n_srv_heap names *)
let s2n_fpl_heap = new_definition
 `s2n_fpl_heap (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__prf_space),8;
     word_add conn (word s2n_connection__handshake__hashes),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__secure),8]`;;

(* the counters and the pointers of s2n_int_misc *)
let s2n_fpl_misc = new_definition
 `s2n_fpl_misc (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__secure),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__early_data_state),4;
     word_add conn (word s2n_connection__wire_bytes_in),8;
     word_add conn (word s2n_connection__wire_bytes_out),8;
     word_add conn (word s2n_connection__server),8;
     word_add conn (word s2n_connection__client),8;
     word_add conn (word s2n_connection__actual_protocol_version_established),
       1]`;;

(* the blob and the flags of handshake.io (s2n_int_hio) *)
let s2n_fpl_hio = new_definition
 `s2n_fpl_hio (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__handshake__io__blob__data),8;
     word_add conn (word s2n_connection__handshake__io__blob__size),4;
     word_add conn (word s2n_connection__handshake__io__blob__allocated),4;
     word_add conn (word s2n_connection__handshake__io__blob__growable),1;
     word_add conn (word s2n_connection__handshake__io__alloced),1]`;;

(* the cursors of s2n_srv_record_consumed *)
let s2n_fpl_consumed = new_definition
 `s2n_fpl_consumed (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__header_in__write_cursor),4;
     word_add conn (word s2n_connection__in__read_cursor),4;
     word_add conn (word s2n_connection__in__write_cursor),4]`;;

(* a stuffer: its blob (pointer and size), cursors, high water mark, flags *)
let s2n_fp_stuffer = new_definition
 `s2n_fp_stuffer (st:int64) : (int64#num)list =
    [st,8; word_add st (word 8),4; word_add st (word 24),4;
     word_add st (word 28),4; word_add st (word 32),4;
     word_add st (word 36),1]`;;

(* the five stuffers of s2n_int_bufs without handshake.io, and the views *)
let s2n_fpl_bufs = new_definition
 `s2n_fpl_bufs (conn:int64) : (int64#num)list =
    APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__header_in)))
     (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__buffer_in)))
      (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__in)))
       (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__out)))
        (APPEND (s2n_fp_stuffer
                   (word_add conn (word s2n_connection__alert_in)))
                [word_add conn (word s2n_connection__in),8;
                 word_add conn (word (s2n_connection__in + 8)),4;
                 word_add conn (word s2n_connection__buffer_in),8;
                 word_add conn (word (s2n_connection__buffer_in + 8)),4]))))`;;


(* the pending input: the record header, and the bytes of in or buffer_in *)
let s2n_fpl_pending_in = new_definition
 `s2n_fpl_pending_in (conn:int64) (s:armstate) : (int64#num)list =
    let hwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__header_in__write_cursor))) s)
    and bdata = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__buffer_in__blob__data))) s
    and brc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s)
    and bwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__write_cursor))) s)
    and idata = read (memory :> bytes64
                  (word_add conn (word s2n_connection__in__blob__data))) s
    and irc = val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__in__read_cursor))) s)
    and iwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__in__write_cursor))) s) in
    APPEND
     [word_add conn (word s2n_connection__header_in__write_cursor),4;
      word_add conn (word s2n_connection__buffer_in__blob__data),8;
      word_add conn (word s2n_connection__buffer_in__read_cursor),4;
      word_add conn (word s2n_connection__buffer_in__write_cursor),4;
      word_add conn (word s2n_connection__in__blob__data),8;
      word_add conn (word s2n_connection__in__read_cursor),4;
      word_add conn (word s2n_connection__in__write_cursor),4;
      word_add conn (word s2n_connection__header_in_data),hwc]
     (if hwc = 5 then [word_add idata (word irc),iwc - irc]
      else [word_add bdata (word brc),bwc - brc])`;;


(* handshake.io: the partial message read, and the message in flight *)
let s2n_fpl_hs_in = new_definition
 `s2n_fpl_hs_in (conn:int64) (s:armstate) : (int64#num)list =
    let data = read (memory :> bytes64
                (word_add conn
                  (word s2n_connection__handshake__io__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__write_cursor))) s) in
    [word_add conn (word s2n_connection__handshake__io__blob__data),8;
     word_add conn (word s2n_connection__handshake__io__read_cursor),4;
     word_add conn (word s2n_connection__handshake__io__write_cursor),4;
     word_add conn (word s2n_connection__handshake__io__high_water_mark),4;
     word_add data (word rc),wc - rc]`;;

let s2n_fpl_io_sending = new_definition
 `s2n_fpl_io_sending (conn:int64) (m:byte list) (s:armstate) :
    (int64#num)list =
    let data = read (memory :> bytes64
                (word_add conn
                  (word s2n_connection__handshake__io__blob__data))) s in
    [word_add conn (word s2n_connection__handshake__io__blob__data),8;
     word_add conn (word s2n_connection__handshake__io__read_cursor),4;
     word_add conn (word s2n_connection__handshake__io__write_cursor),4;
     data,LENGTH m]`;;

let s2n_fpl_io_msg = new_definition
 `s2n_fpl_io_msg (conn:int64) (m:byte list) (s:armstate) : (int64#num)list =
    let data = read (memory :> bytes64
                (word_add conn
                  (word s2n_connection__handshake__io__blob__data))) s in
    [word_add conn (word s2n_connection__handshake__io__read_cursor),4;
     word_add conn (word s2n_connection__handshake__io__write_cursor),4;
     word_add conn (word s2n_connection__handshake__io__blob__data),8;
     data,LENGTH m]`;;

(* the data of the image: the environment of the invariant *)
let s2n_fpl_env = new_definition
 `s2n_fpl_env (pc:num) : (int64#num)list =
    [word(pc + libs2n_data),libs2n_data_size]`;;

(* the callbacks' region *)
let s2n_fpl_io = new_definition
 `s2n_fpl_io (io:int64) (iol:num) : (int64#num)list = [io,iol]`;;

(* the buffer of the output not yet sent *)
let s2n_fpl_out = new_definition
 `s2n_fpl_out (conn:int64) (s:armstate) : (int64#num)list =
    let data = read (memory :> bytes64
                (word_add conn (word s2n_connection__out__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__write_cursor))) s) in
    [word_add conn (word s2n_connection__out__blob__data),8;
     word_add conn (word s2n_connection__out__read_cursor),4;
     word_add conn (word s2n_connection__out__write_cursor),4;
     word_add data (word rc),wc - rc]`;;

(* the record layer state in the secure crypto parameters *)
let s2n_fpl_rel_rec = new_definition
 `s2n_fpl_rel_rec (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add sec (word s2n_crypto_parameters__server_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__server_sequence_number),8;
     word_add sec (word s2n_crypto_parameters__client_sequence_number),8]`;;

(* the read set of an optional value *)
let s2n_opt_fp = define
 `(s2n_opt_fp (f:A->(int64#num)list) (NONE:A option) = []) /\
  (s2n_opt_fp f (SOME x) = f x)`;;

(* the session id of the last ClientHello *)
let s2n_fpl_sid = new_definition
 `s2n_fpl_sid (conn:int64) (ms:(byte list)list) : (int64#num)list =
    CONS (word_add conn (word s2n_connection__session_id_len),1)
         (s2n_opt_fp (\ch. [word_add conn (word s2n_connection__session_id),
                            LENGTH (tls_ch_sid ch)])
                     (tls_ms_ch ms))`;;

(* the secrets in their slots *)
let s2n_fpl_secrets = new_definition
 `s2n_fpl_secrets (conn:int64) (ms:(byte list)list) : (int64#num)list =
    let hl = tls_suite_hl (tls_ms_suite ms) in
    [word_add conn (word s2n_connection__secrets__extract_secret_type),4;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 2 0)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 2 1)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 3 0)),hl;
     word_add conn (word (s2n_tls13_secret_slot_gcc13_O2 3 1)),hl;
     word_add conn (word s2n_tls13_secret_extract),hl;
     word_add conn (word s2n_tls13_secret_exporter),hl;
     word_add conn (word s2n_tls13_secret_resumption),hl;
     word_add conn (word s2n_connection__handshake__server_finished),hl;
     word_add conn (word s2n_connection__handshake__client_finished),hl]`;;

(* the AEAD and cipher contexts of the crypto parameters *)

let s2n_fpl_aead_c = new_definition
 `s2n_fpl_aead_c (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add conn (word s2n_connection__initial),8;
     word_add sec (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add ini (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add ini (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__server_key__evp_cipher_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_cipher_ctx),8;
     word_add ini (word s2n_crypto_parameters__server_key__evp_cipher_ctx),8;
     word_add ini
       (word s2n_crypto_parameters__client_key__evp_cipher_ctx),8]`;;

let s2n_fpl_aead = new_definition
 `s2n_fpl_aead (ka:int64) (kl:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND (s2n_fpl_aead_c conn s) [ka,kl]`;;

(* the configuration related to cfg (s2n_cfg_rel): the pointers of the      *)
(* connection, the policy and the certificates of the configuration, then   *)
(* AWS-LC's region (the keys of the certificates are read through pkv)      *)

let s2n_fpl_cfg_rel_c = new_definition
 `s2n_fpl_cfg_rel_c (cfg:tls_cfg) (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND [word_add conn (word s2n_connection__config),8;
            word_add conn (word s2n_connection__security_policy_override),8]
           (s2n_fp_cfg_rel cfg conn s)`;;

let s2n_fpl_cfg_rel = new_definition
 `s2n_fpl_cfg_rel (ka:int64) (kl:num) (cfg:tls_cfg) (conn:int64)
    (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_cfg_rel_c cfg conn s) [ka,kl]`;;

(* the domain-name map of the configuration (s2n_int_map): the pointers     *)
(* from the connection to the map; behind them (s2n_fpl_map_f, a sublist of *)
(* s2n_fp_cfg_ok, so of the foreign regions) the pointer to the map in the  *)
(* configuration, the struct, the table and, for each entry in use, the key *)
(* and its bytes and the value block                                        *)

let s2n_fpl_map_c = new_definition
 `s2n_fpl_map_c (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__config),8]`;;

let s2n_fpl_map_f = new_definition
 `s2n_fpl_map_f (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
    let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
    and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
    CONS (word_add config (word s2n_config__domain_name_to_cert_map),8)
     (if map = word 0 then []
      else APPEND [word_add map (word s2n_map__table),8;
                   word_add map (word s2n_map__capacity),4;
                   map,24; tbl,48 * cap]
             (s2n_fp_map_only tbl cap s))`;;

let s2n_fpl_map = new_definition
 `s2n_fpl_map (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_map_c conn) (s2n_fpl_map_f conn s)`;;

(* the state of handshake.io at a boundary (s2n_srv_io_state): the bytes    *)
(* read and not yet a message, or the message in flight; with the byte of   *)
(* the change_cipher_spec record in flight (s2n_srv_io_ccs)                 *)

let s2n_fpl_io_state = new_definition
 `s2n_fpl_io_state (conn:int64) (fl:tls_ev list) (s:armstate) :
    (int64#num)list =
    if fl = [] then s2n_fpl_hs_in conn s
    else s2n_fpl_io_sending conn (s2n_fl_msg fl) s`;;

let s2n_fpl_io_fl = new_definition
 `s2n_fpl_io_fl (conn:int64) (fl:tls_ev list) (s:armstate) :
    (int64#num)list =
    APPEND (s2n_fpl_io_state conn fl s)
           (if fl = [EvCcs F] then s2n_fpl_io_sending conn [word 1] s
            else [])`;;


(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the parts that read fields of the connection.             *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_CB = prove
 (`!(conn:int64) recvf sendf rctx sctx (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cb conn) s s'
     ==> (s2n_srv_cb conn recvf sendf rctx sctx s' <=>
          s2n_srv_cb conn recvf sendf rctx sctx s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_cb] [s2n_srv_cb] []);;

let S2N_AGREE_FIELDS = prove
 (`!(conn:int64) tr (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_fields conn) s s'
     ==> (s2n_srv_fields conn tr s' <=> s2n_srv_fields conn tr s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_fields] [s2n_srv_fields] []);;

let S2N_AGREE_FIELDS_IN = prove
 (`!(conn:int64) tr (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_fields conn) s s'
     ==> (s2n_srv_fields_in conn tr s' <=> s2n_srv_fields_in conn tr s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_fields] [s2n_srv_fields_in] []);;

let S2N_AGREE_MISC = prove
 (`!(conn:int64) g (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_misc conn) s s'
     ==> (s2n_int_misc conn g s' <=> s2n_int_misc conn g s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_misc] [s2n_int_misc] []);;

(* a159 scratch: second batch of leaf agreement lemmas *)

let S2N_AGREE_HEAP = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_heap conn) s s'
     ==> (s2n_srv_heap conn live h s' <=> s2n_srv_heap conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_heap] [s2n_srv_heap] []);;

let S2N_AGREE_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hio conn) s s'
     ==> (s2n_int_hio conn live h ms s' <=> s2n_int_hio conn live h ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_hio] [s2n_int_hio] []);;

let S2N_AGREE_STUFFER = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_fp_stuffer st) s s'
     ==> (s2n_int_stuffer st live h s' <=> s2n_int_stuffer st live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_fp_stuffer] [s2n_int_stuffer] []);;

let S2N_AGREE_OUT = prove
 (`!(conn:int64) outb (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_out conn s) s s'
     ==> (s2n_srv_out conn outb s' <=> s2n_srv_out conn outb s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_out] [s2n_srv_out] []);;

let S2N_AGREE_REL_REC = prove
 (`!P (conn:int64) tr ri ro ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_rel_rec conn s) s s'
     ==> (s2n_rel_rec P conn tr ri ro ss s' <=>
          s2n_rel_rec P conn tr ri ro ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_rel_rec] [s2n_rel_rec] []);;

let S2N_AGREE_SID = prove
 (`!(conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_sid conn ms) s s'
     ==> (s2n_int_sid conn ms s' <=> s2n_int_sid conn ms s)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello` ASSUME_TAC)
    (ISPEC `tls_ms_ch ms` (cases "option")) THEN
  ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_AGREE_CONS; S2N_AGREE_NIL;
                  s2n_int_sid; S2N_RD8; S2N_RDLIST; tls_opt_all] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_AGREE_PENDING_IN = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pending_in conn s) s s'
     ==> s2n_srv_pending_in conn s' = s2n_srv_pending_in conn s`,
  S2N_AGREE_CASE_TAC
   `val(read (memory :> bytes32
      (word_add conn (word s2n_connection__header_in__write_cursor)))
      (s:armstate)) = 5`
   [s2n_fpl_pending_in] [s2n_srv_pending_in] []);;

let S2N_AGREE_PENDING_IN_H = prove
 (`!(conn:int64) ri rest (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pending_in conn s) s s'
     ==> (s2n_srv_pending_in_h conn ri rest s' <=>
          s2n_srv_pending_in_h conn ri rest s)`,
  S2N_AGREE_CASE_TAC
   `val(read (memory :> bytes32
      (word_add conn (word s2n_connection__header_in__write_cursor)))
      (s:armstate)) = 5`
   [s2n_fpl_pending_in]
   [s2n_srv_pending_in_h; s2n_srv_record_consumed; s2n_srv_pending_in] []);;

let S2N_AGREE_HS_IN = prove
 (`!(conn:int64) hb (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hs_in conn s) s s'
     ==> (s2n_srv_hs_in conn hb s' <=> s2n_srv_hs_in conn hb s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_hs_in] [s2n_srv_hs_in] []);;

let S2N_AGREE_IO_SENDING = prove
 (`!(conn:int64) m (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_sending conn m s) s s'
     ==> (s2n_srv_io_sending conn m s' <=> s2n_srv_io_sending conn m s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_io_sending] [s2n_srv_io_sending] []);;

let S2N_AGREE_IO_MSG = prove
 (`!(conn:int64) m (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_msg conn m s) s s'
     ==> (s2n_srv_io_msg conn m s' <=> s2n_srv_io_msg conn m s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_io_msg] [s2n_srv_io_msg] []);;

let S2N_AGREE_IO_CCS = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_sending conn [word 1] s) s s'
     ==> (s2n_srv_io_ccs conn s' <=> s2n_srv_io_ccs conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_io_ccs] THEN
  MATCH_ACCEPT_TAC(SPEC_ALL S2N_AGREE_IO_SENDING));;

let S2N_AGREE_IN_REL = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pending_in conn s) s s'
     ==> (s2n_srv_in_rel conn s' <=> s2n_srv_in_rel conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_pending_in] [s2n_srv_in_rel] []);;

(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the record layer, the secrets and the heap names.         *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_SECRETS = prove
 (`!P (conn:int64) ss ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_secrets conn ms) s s'
     ==> (s2n_int_secrets P conn ss ms s' <=> s2n_int_secrets P conn ss ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_secrets] [s2n_int_secrets; s2n_rel_secrets] []);;

let S2N_AGREE_DRV_SECRETS = prove
 (`!P (conn:int64) ss ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_secrets conn ms) s s'
     ==> (s2n_drv_secrets P conn ss ms s' <=> s2n_drv_secrets P conn ss ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_secrets]
   [s2n_drv_secrets; s2n_int_secrets; s2n_rel_secrets] []);;

let S2N_AGREE_AEAD = prove
 (`!P ka kl aeadv blkv cipv (conn:int64) ms ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_aead ka kl conn s) s s'
     ==> (s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s' <=>
          s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_aead; s2n_fpl_aead_c] [s2n_int_aead] []);;

let S2N_AGREE_CFG_REL = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cfg_rel ka kl cfg conn s) s s'
     ==> (s2n_cfg_rel pkv ka kl conn cfg s' <=>
          s2n_cfg_rel pkv ka kl conn cfg s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c; s2n_fp_cfg_rel]
   [s2n_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_CERTS_AGREE;
    S2N_AGREE_DEFAULT_CERTS]);;


(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the environment (the data of the image).                  *)
(* ----------------------------------------------------------------------- *)

let S2N_ELF_RELOCATED_AGREE = prove
 (`!(s:armstate) (s':armstate) (b:int64) n l.
     elf_slots_within b n l /\
     read (memory :> bytes(b,n)) s' = read (memory :> bytes(b,n)) s
     ==> (elf_relocated memory s' l <=> elf_relocated memory s l)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `b:int64`;
                   `n:num`; `l:(int64#int64)list`; `s':armstate`]
                  ELF_RELOCATED_DATA_OF_STATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ELF_RELOCATED_OF_DATA THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`;
      `read (memory :> bytes(b,n)) (s':armstate)`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `b:int64`;
                   `n:num`; `l:(int64#int64)list`; `s:armstate`]
                  ELF_RELOCATED_DATA_OF_STATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ELF_RELOCATED_OF_DATA THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`;
      `read (memory :> bytes(b,n)) (s:armstate)`] THEN
    ASM_REWRITE_TAC[]]);;

(* the slots of the loader are all in the data of the image *)

let S2N_RELOCS_WITHIN = prove
 (`!pc imp.
     elf_slots_within (word(pc + libs2n_data):int64) libs2n_data_size
       (s2n_srv_env_relocated pc imp)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(ELF_SLOTS_WITHIN_CONV ~defs:[s2n_srv_env_relocated]));;

(* the equations for the reads of the data of the image: each read region    *)
(* (word e,m) with c <= e and e + m <= c + n is in the region (word c,n)     *)

let dest_read_bytes tm =
  let (rc,st) = dest_comb tm in
  let (_,c) = dest_comb rc in
  let (_,bt) = dest_comb c in
  let (_,pr) = dest_comb bt in
  let (a,n) = dest_pair pr in
  (a,n,st);;

let S2N_ENV_EQNS_TAC : tactic =
  fun (asl,w) ->
    let pat = `read (memory :> bytes (word (e:num):int64,(m:num)))
                    (s':armstate)` in
    let is_target t = can (term_match [] pat) t in
    let tms = setify (find_terms is_target w) in
    let eqBs = filter (fun th ->
      is_eq(concl th) && is_target (lhs(concl th)) &&
      (match dest_read_bytes (lhs(concl th)) with
         (a,_,_) -> (try fst(dest_const(rator a)) = "word" with _ -> false)))
      (map snd asl) in
    let eqB = hd eqBs in
    let (ca,cn,_) = dest_read_bytes (lhs(concl eqB)) in
    let c = rand ca in
    let sv = `s:armstate` and sv' = `s':armstate` in
    let mkeq tm =
      let (a,m,_) = dest_read_bytes tm in
      let e = rand a in
      let th = SPECL [sv; sv'; c; cn; e; m] S2N_AGREE_SUB_NUM in
      let ineq1 = ARITH_RULE (mk_binop `(<=):num->num->bool` c e) in
      let ineq2 = ARITH_RULE
        (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` e m)
                  (mk_binop `(+):num->num->num` c cn)) in
      MP th (CONJ eqB (CONJ ineq1 ineq2)) in
    let eqns = mapfilter mkeq tms in
    MAP_EVERY ASSUME_TAC eqns (asl,w);;

let S2N_AGREE_IDS_TABLE = prove
 (`!pc (s:armstate) (s':armstate).
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size))
          s' =
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size)) s
     ==> !i. i < 60
             ==> read (memory :> bytes(word(pc +
                   data_s2n_extension_ianas_to_ids + i):int64,1)) s' =
                 read (memory :> bytes(word(pc +
                   data_s2n_extension_ianas_to_ids + i):int64,1)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`;
                `pc + libs2n_data`; `libs2n_data_size:num`;
                `pc + data_s2n_extension_ianas_to_ids + i`; `1`]
               S2N_AGREE_SUB_NUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[]);;

let S2N_AGREE_POLSEL_TABLE = prove
 (`!pc (s:armstate) (s':armstate).
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size))
          s' =
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size)) s
     ==> !i. i < 216
             ==> read (memory :> bytes(word(pc +
                   data_security_policy_selection + 24 * i):int64,8)) s' =
                 read (memory :> bytes(word(pc +
                   data_security_policy_selection + 24 * i):int64,8)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`;
                `pc + libs2n_data`; `libs2n_data_size:num`;
                `pc + data_security_policy_selection + 24 * i`; `8`]
               S2N_AGREE_SUB_NUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[]);;

let S2N_AGREE_ENV = prove
 (`!pc imp hs12 sm12 (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_env pc) s s'
     ==> (s2n_srv_env pc imp hs12 sm12 s' <=> s2n_srv_env pc imp hs12 sm12 s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_env; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:armstate`; `s':armstate`;
                 `word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                 `s2n_srv_env_relocated pc imp`]
                S2N_ELF_RELOCATED_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[S2N_RELOCS_WITHIN]; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `s:armstate`; `s':armstate`]
              S2N_AGREE_IDS_TABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `s:armstate`; `s':armstate`]
              S2N_AGREE_POLSEL_TABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[s2n_srv_env; s2n_lib_static; s2n_lib_static_ch;
              s2n_lib_static_tab; s2n_lib_init; LET_DEF; LET_END_DEF; ALL;
              s2n_static_suites_gcc13_O2; s2n_static_kexs_gcc13_O2;
              s2n_static_schemes_gcc13_O2; s2n_static_curves_gcc13_O2;
              s2n_static_ras_gcc13_O2] THEN
  REWRITE_TAC S2N_RD_NORM THEN
  RULE_ASSUM_TAC(REWRITE_RULE S2N_RD_NORM) THEN
  CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN
  S2N_ENV_EQNS_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the state of handshake.io at a boundary (the message in   *)
(* flight, and the byte of the change_cipher_spec record).                 *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_IO_STATE = prove
 (`!(conn:int64) (fl:tls_ev list) hb (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_state conn fl s) s s'
     ==> (s2n_srv_io_state conn fl hb s' <=> s2n_srv_io_state conn fl hb s)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `fl:tls_ev list = []` THENL
   [SUBGOAL_THEN `!m:byte list. ~(([]:tls_ev list) = [EvMsg F m])`
      ASSUME_TAC THENL [GEN_TAC THEN MESON_TAC[NOT_CONS_NIL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_fpl_io_state; s2n_srv_io_state] THEN
    MESON_TAC[S2N_AGREE_HS_IN];
    ASM_REWRITE_TAC[s2n_fpl_io_state; s2n_srv_io_state] THEN
    ASM_CASES_TAC `?m:byte list. fl = [EvMsg F m]` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC) THEN
      REWRITE_TAC[s2n_fl_msg; injectivity "list"; injectivity "tls_ev";
                  distinctness "list"] THEN
      MESON_TAC[S2N_AGREE_IO_SENDING];
      SUBGOAL_THEN `!m:byte list. ~(fl = [EvMsg F m])` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]]]);;

let S2N_AGREE_IO_FL = prove
 (`!(conn:int64) (fl:tls_ev list) hb (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_fl conn fl s) s s'
     ==> ((s2n_srv_io_state conn fl hb s' /\
           (fl = [EvCcs F] ==> s2n_srv_io_ccs conn s')) <=>
          (s2n_srv_io_state conn fl hb s /\
           (fl = [EvCcs F] ==> s2n_srv_io_ccs conn s)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fpl_io_fl; S2N_AGREE_APPEND] THEN
  ASM_CASES_TAC `fl = [EvCcs F]` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[S2N_AGREE_IO_CCS] THEN
    MESON_TAC[S2N_AGREE_IO_STATE; S2N_AGREE_IO_CCS];
    REWRITE_TAC[S2N_AGREE_NIL] THEN MESON_TAC[S2N_AGREE_IO_STATE]]);;

(* ----------------------------------------------------------------------- *)
(* AGREEMENT for the domain-name map of the configuration (s2n_int_map).   *)
(* The read set s2n_fpl_map conn s is inside the foreign regions (the part *)
(* behind the connection's pointer is a sublist of s2n_fp_cfg_ok). The     *)
(* proof: a state s' that agrees with s on it has the pieces of the map of *)
(* any witness of s (the witness is tied to the memory by the table        *)
(* relation of the representation, and each piece is a region of the list), *)
(* so the same witness is one for s'; and the list is the same at s'.      *)
(* ----------------------------------------------------------------------- *)

let S2N_FPL_SUB3 = prove
 (`!(L:(int64#num)list) A B C.
     ALL (\r. MEM r (APPEND A (APPEND B (APPEND C L)))) L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN
  MESON_TAC[]);;

let S2N_FPL_MAP_F_IN_CFG_OK = prove
 (`!(conn:int64) (s:armstate).
     ALL (\r. MEM r (s2n_fp_cfg_ok conn s)) (s2n_fpl_map_f conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_map_f; s2n_fp_cfg_ok; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[ALL; ALL_APPEND; MEM_APPEND; MEM; PAIR_EQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND; MEM; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_FPL_MAP_F_IN_FOREIGN = prove
 (`!cfg (conn:int64) ms (s:armstate).
     ALL (\r. MEM r (s2n_fp_foreign cfg conn ms s)) (s2n_fpl_map_f conn s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_FPL_MAP_F_IN_CFG_OK) THEN
  REWRITE_TAC[GSYM ALL_MEM; s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]);;

let S2N_FPL_MAP_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_map conn s) s s'
     ==> s2n_fpl_map conn s' = s2n_fpl_map conn s`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f]
   [S2N_FP_MAP_ONLY_EQ]);;

(* the entries of the table in the read set *)

let S2N_MAP_ONLY_MEM = prove
 (`!n (tbl:int64) (s:armstate) i r.
     i < n /\ MEM r (s2n_fp_map_entry tbl i s)
     ==> MEM r (s2n_fp_map_only tbl n s)`,
  INDUCT_TAC THEN REWRITE_TAC[LT; s2n_fp_map_only; MEM_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`tbl:int64`; `s:armstate`; `i:num`;
                                  `r:int64#num`]) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ1_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    NO_TAC]);;

let S2N_ENTRY_ADDR = prove
 (`!(tbl:int64) i k. word_add (word_add tbl (word (48 * i))) (word k) =
                     word_add tbl (word (48 * i + k))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

(* an entry in use: its key region and its value block are in its list *)

let S2N_MAP_ENTRY_MEM = prove
 (`!(tbl:int64) i (s:armstate) kpi klen mdi.
     read (memory :> bytes32 (word_add tbl (word (48 * i + 8)))) s =
     word klen /\ 0 < klen /\ klen < 2 EXP 32 /\
     read (memory :> bytes64 (word_add tbl (word (48 * i + 0)))) s = kpi /\
     read (memory :> bytes64 (word_add tbl (word (48 * i + 24)))) s = mdi
     ==> MEM (kpi,klen) (s2n_fp_map_entry tbl i s) /\
         MEM (mdi,32) (s2n_fp_map_entry tbl i s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fp_map_entry; LET_DEF; LET_END_DEF; S2N_ENTRY_ADDR] THEN
  SUBGOAL_THEN
   `~(read (memory :> bytes32
        (word_add tbl (word (48 * i + (s2n_map_entry__key +
                                       s2n_blob__size))))) (s:armstate) =
      word 0)`
    ASSUME_TAC THENL
   [CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; VAL_WORD_0] THEN
    ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MEM; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

(* the pieces of the map of a witness are regions of the read set: the     *)
(* table relation gives the entries, hence the key regions and the values  *)

let s2n_head_is name th =
  try fst(dest_const(fst(strip_comb(concl th)))) = name with Failure _ ->
    false;;

let S2N_MAP_PIECES_AGREE = prove
 (`!H (conn:int64) (config:int64) (map:int64) (s:armstate) (s':armstate)
    cap tbl keys kp mfound mdata mval mvr.
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s = config /\
     read (memory :> bytes64
       (word_add config (word s2n_config__domain_name_to_cert_map))) s =
     map /\
     ~(map = word 0) /\
     s2n_agree (s2n_fpl_map conn s) s s' /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
     (!k. mfound k ==> LENGTH (mval k) = 32)
     ==> s2n_agree (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)
                   s s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if s2n_head_is "s2n_map_regs_gcc13_O2" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_map_regs_gcc13_O2] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if (try is_forall (concl th) && is_imp(snd(strip_forall(concl th))) &&
            s2n_head_is "s2n_map_in_gcc13_O2"
              (ASSUME(rand(rator(snd(strip_forall(concl th))))))
        with Failure _ -> false)
    then ASSUME_TAC(MP (SPEC `s:armstate` th)
      (ASSUME `s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr
                 (s:armstate)`))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_head_is "s2n_map_table_gcc13_O2" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_map_table_gcc13_O2] th)
    else NO_TAC) THEN
  (SUBGOAL_THEN `val(read (memory :> bytes32 (word_add map (word 0)))
                       (s:armstate)) = cap` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
     ASM_ARITH_TAC;
     ALL_TAC]) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_head_is "s2n_agree" th
    then MP_TAC(REWRITE_RULE[s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f;
                  LET_DEF; LET_END_DEF; S2N_AGREE_APPEND; S2N_AGREE_CONS;
                  S2N_AGREE_NIL] th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  (SUBGOAL_THEN `val(word cap:int32) = cap` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
     ASM_ARITH_TAC;
     ALL_TAC]) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_head_is "s2n_agree" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `val(word cap:int32) = cap`;
                  S2N_AGREE_APPEND; S2N_AGREE_CONS; S2N_AGREE_NIL] th)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_map_pieces_gcc13_O2; S2N_AGREE_APPEND; S2N_AGREE_CONS;
              S2N_AGREE_NIL; s2n_agree; S2N_ALL_LIST_OF_SEQ] THEN
  REWRITE_TAC[ALL_APPEND; ALL; S2N_ALL_LIST_OF_SEQ] THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(keys:num->byte list) i = []` THEN
  ASM_REWRITE_TAC[S2N_AGREE_BYTES_0] THEN
  (* an entry in use: the facts of the table relation at i *)
  FIRST_ASSUM(fun th ->
    try
      let body = snd(strip_forall(concl th)) in
      if is_forall (concl th) && is_imp body &&
         rand(rator body) = `(i:num) < cap` &&
         free_in `mval:byte list->byte list` (concl th)
      then STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `(i:num) < cap`))
      else NO_TAC
    with Failure _ -> NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    try if is_imp(concl th) &&
           lhand(concl th) = `~((keys:num->byte list) i = [])`
        then STRIP_ASSUME_TAC(MP th
               (ASSUME `~((keys:num->byte list) i = [])`))
        else NO_TAC
    with Failure _ -> NO_TAC) THEN
  (SUBGOAL_THEN `0 < LENGTH((keys:num->byte list) i)` ASSUME_TAC THENL
    [MP_TAC(ISPEC `(keys:num->byte list) i` LENGTH_EQ_NIL) THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC;
     ALL_TAC]) THEN
  (SUBGOAL_THEN `LENGTH((keys:num->byte list) i) < 2 EXP 32` ASSUME_TAC THENL
    [FIRST_X_ASSUM(fun th -> try
        let body = snd(strip_forall(concl th)) in
        if is_forall(concl th) && is_imp body &&
           rand(rator body) = `(i:num) < cap` &&
           not(free_in `mval:byte list->byte list` (concl th)) &&
           (rand body = `LENGTH((keys:num->byte list) i) < 2 EXP 32`)
        then MP_TAC(MP (SPEC `i:num` th) (ASSUME `(i:num) < cap`))
        else NO_TAC
      with Failure _ -> NO_TAC) THEN
     REWRITE_TAC[];
     ALL_TAC]) THEN
  (MP_TAC(SPECL [`tbl:int64`; `i:num`; `s:armstate`; `(kp:num->int64) i`;
                 `LENGTH((keys:num->byte list) i)`;
                 `(mdata:byte list->int64)((keys:num->byte list) (i:num))`]
                S2N_MAP_ENTRY_MEM) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  FIRST
   [(MP_TAC(SPECL [`cap:num`; `tbl:int64`; `s:armstate`; `i:num`;
      `(kp:num->int64) i,LENGTH((keys:num->byte list) i)`]
      S2N_MAP_ONLY_MEM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`s2n_fp_map_only tbl cap s`;
      `(kp:num->int64) i,LENGTH((keys:num->byte list) i)`; `s:armstate`;
      `s':armstate`] S2N_AGREE_MEM) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (SUBGOAL_THEN `LENGTH((mval:byte list->byte list)
                      ((keys:num->byte list) i)) = 32` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    (MP_TAC(SPECL [`cap:num`; `tbl:int64`; `s:armstate`; `i:num`;
      `(mdata:byte list->int64) ((keys:num->byte list) i),32`]
      S2N_MAP_ONLY_MEM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`s2n_fp_map_only tbl cap s`;
      `(mdata:byte list->int64) ((keys:num->byte list) i),32`;
      `s:armstate`; `s':armstate`] S2N_AGREE_MEM) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC)]);;

(* the map of a state that agrees on the read set *)

let S2N_MAP_DIR = prove
 (`!P (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_map conn s) s s' /\ s2n_int_map P conn s
     ==> s2n_int_map P conn s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if s2n_head_is "s2n_agree" th
                        then ASSUME_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_head_is "s2n_int_map" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_int_map; LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  (SUBGOAL_THEN
    `read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) (s':armstate) =
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) (s:armstate)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_AGREE_READ64 THEN
     EXISTS_TAC `s2n_fpl_map conn (s:armstate)` THEN
     ASM_REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; MEM_APPEND; MEM; PAIR_EQ];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
    `read (memory :> bytes64
       (word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__config)))
                  (s:armstate))
                 (word s2n_config__domain_name_to_cert_map))) (s':armstate) =
     read (memory :> bytes64
       (word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__config))) s)
                 (word s2n_config__domain_name_to_cert_map))) s`
    ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_AGREE_READ64 THEN
     EXISTS_TAC `s2n_fpl_map conn (s:armstate)` THEN
     ASM_REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f; LET_DEF;
                     LET_END_DEF; MEM_APPEND; MEM; PAIR_EQ];
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_int_map; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`cap:num`; `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mfound:byte list->bool`; `mdata:byte list->int64`;
    `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`tls_p_H P`; `conn:int64`;
    `read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) (s:armstate)`;
    `read (memory :> bytes64
       (word_add (read (memory :> bytes64
                   (word_add conn (word s2n_connection__config)))
                  (s:armstate))
                 (word s2n_config__domain_name_to_cert_map))) s`;
    `s:armstate`; `s':armstate`; `cap:num`; `tbl:int64`;
    `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
    `mdata:byte list->int64`; `mval:byte list->byte list`;
    `mvr:int64#num->num`] S2N_MAP_PIECES_AGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_map_in_gcc13_O2] THEN
  FIRST_ASSUM(fun th ->
    if s2n_head_is "s2n_map_in_gcc13_O2" th
    then ASSUME_TAC(REWRITE_RULE[s2n_map_in_gcc13_O2] th) else NO_TAC) THEN
  MP_TAC(SPECL
   [`s2n_map_pieces_gcc13_O2
      (read (memory :> bytes64
        (word_add (read (memory :> bytes64
                    (word_add conn (word s2n_connection__config)))
                   (s:armstate))
                  (word s2n_config__domain_name_to_cert_map))) s)
      cap tbl keys kp mdata mval`;
    `mvr:int64#num->num`; `s:armstate`; `s':armstate`]
   S2N_AGREE_TRANSFER) THEN
  ASM_REWRITE_TAC[]);;

let S2N_AGREE_MAP = prove
 (`!P (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_map conn s) s s'
     ==> (s2n_int_map P conn s' <=> s2n_int_map P conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `s':armstate`; `s:armstate`]
                 S2N_MAP_DIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                   S2N_FPL_MAP_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC S2N_AGREE_SYM THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    DISCH_TAC THEN
    MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_MAP_DIR) THEN
    ASM_REWRITE_TAC[]]);;
