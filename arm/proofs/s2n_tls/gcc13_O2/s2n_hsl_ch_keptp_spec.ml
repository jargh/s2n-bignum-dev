(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE INVARIANT THAT THE HANDLER OF THE CLIENTHELLO KEEPS      *)
(* (package D4 of the lift of s2n_establish_session, message type 1): for    *)
(* each of them, the lemma "the part holds at the exit state s1 of the       *)
(* handler if it holds at the entry state s0".                               *)
(*                                                                           *)
(* The hypotheses of every lemma are the same bundle: the facts of the entry *)
(* state (S2N_HCK_ENTRY: the model of the allocator, s2n_int_heap, the       *)
(* secure crypto parameters exist, the stored hello is NULL or has a size,   *)
(* the configuration block and the static regions are apart from the frame   *)
(* WL of the chain) and what the post of the chain gives about the bytes     *)
(* (S2N_HCK_EXIT: the bytes of the connection outside the 2033 that the      *)
(* chain may write, the live blocks that it keeps, the bytes outside WL;     *)
(* s2n_hsl_ch_kept_spec.ml). A part reads regions of the connection (at      *)
(* fixed offsets, outside the pieces that the chain writes), regions of the  *)
(* blocks that the connection owns (kept by the post of the chain), regions  *)
(* that it reaches through the configuration (s2n_fp_foreign: kept, as the   *)
(* configuration is not written), the image, and AWS-LC's region (ka,kl),    *)
(* which the chain writes: the parts that read it through decoders           *)
(* (s2n_cfg_rel by pkv, s2n_int_aead by aeadv, blkv and cipv) have the       *)
(* decoders at the two memories equal as hypotheses (the post of the chain   *)
(* keeps the tuple of S2N_HSL_CH_KO, s2n_hsl_ch_ghosts_spec.ml, of those     *)
(* decoders). The parts that read the heap model (s2n_srv_heap, s2n_int_hio) *)
(* get the heap h1 of the exit with S2N_HCK_HEAP1: the blocks of the entry   *)
(* but the stored hello are live at h1 (the block of the connection too).    *)
(*                                                                           *)
(* The parts: the environment s2n_srv_env, the callbacks s2n_srv_cb, the    *)
(* pending input s2n_srv_pending_in_h, the configuration (s2n_cfg_rel, and   *)
(* the rest of s2n_cfg_ok: the conjuncts that do not read the bytes that     *)
(* the chain writes, S2N_HCK_CFG_REST), the output buffer s2n_srv_out, the   *)
(* record layer s2n_rel_rec, the secrets s2n_int_secrets, the AEAD contexts  *)
(* s2n_int_aead, the map of the configuration s2n_int_map, the blocks of the *)
(* connection s2n_srv_heap, the stuffer handshake.io s2n_int_hio; and the    *)
(* cursors and the message of handshake.io that the driver reads after the   *)
(* handler (s2n_hsl_keepv), as the contract has them.                        *)
(*                                                                           *)
(* The two lemmas about the lists that start at the configuration            *)
(* (S2N_HCK_FOREIGN_SAME, S2N_HCK_CFG_OK) have one more hypothesis: the      *)
(* default certificates of the configuration are as many as those of the     *)
(* model of the invariant (the footprint of s2n_cfg_rel pairs them: the      *)
(* structs of all the default certificates are in the foreign regions only   *)
(* then); the lemma S2N_HCP_CERTS_REL_LENGTH of s2n_hsl_ch_parts_proof.ml    *)
(* gives it from s2n_cfg_rel at the entry.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_geom_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_size"; "s2n_config_size"; "s2n_crypto_parameters_size";
   "s2n_connection__config"; "s2n_connection__secure";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__size"];;

(* ------------------------------------------------------------------------- *)
(* The facts of the entry state (s0), the bytes at the exit (s1).            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_ENTRY = new_definition
 `S2N_HCK_ENTRY (regions:(int64#num)list) (align:num)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (pc:num) (cfg:tls_cfg)
    (conn:int64) (h:H) (ms:(byte list)list) (s0:armstate)
    (WL:(int64#num)list) <=>
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ heap_repr h s0 /\
    s2n_int_heap pc cfg conn live h ms s0 /\
    ~(read (memory :> bytes64
         (word_add conn (word s2n_connection__secure))) s0 = word 0) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__client_hello__raw_message__data)))
       s0 = word 0 \/
     ~(val(read (memory :> bytes32
        (word_add conn (word s2n_connection__client_hello__raw_message__size)))
        s0) = 0)) /\
    ALL (nonoverlapping (read (memory :> bytes64
         (word_add conn (word s2n_connection__config))) s0,
         s2n_config_size)) WL /\
    ALL (\x. ALL (nonoverlapping x) WL)
        [word 0,4096; word pc,libs2n_size;
         word(pc + libs2n_data),libs2n_data_size]`;;

let S2N_HCK_EXIT = new_definition
 `S2N_HCK_EXIT (conn:int64) (live:H->(int64#num)list) (h:H)
    (WL:(int64#num)list) (s0:armstate) (s1:armstate) <=>
    S2N_HCK_FACTS conn
      (S2N_HCH_BLOCKS_OF live conn
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__config))) s0)
         (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s0) h)
      (read (memory :> bytes64
         (word_add conn (word s2n_connection__secure))) s0)
      WL s0 s1`;;

(* the heap at the exit: the live blocks of the entry but the stored hello   *)
(* are live, and the connection is                                           *)

let S2N_HCK_HEAP1 = new_definition
 `S2N_HCK_HEAP1 (conn:int64) (live:H->(int64#num)list) (h:H) (h1:H)
    (s0:armstate) <=>
    (!b. MEM b (live h) /\
         ~(FST b = read (memory :> bytes64
             (word_add conn
               (word s2n_connection__client_hello__raw_message__data))) s0)
         ==> MEM b (live h1)) /\
    MEM (conn,s2n_connection_size) (live h1)`;;


(* The conjuncts of s2n_cfg_ok that do not read the bytes that the chain     *)
(* writes (the conjuncts that do are S2N_HCP_CFG_T of a196's file): the      *)
(* fields of the configuration, the policy, the map, the default             *)
(* certificates and the fields of the connection outside S2N_CHV2_TOUCHED_   *)
(* LIST. S2N_HCK_CFG_OK_SPLIT says that s2n_cfg_ok is the conjunction.       *)

let S2N_HCK_CFG_REST = new_definition
 `S2N_HCK_CFG_REST (pc:num) (conn:int64) (s:armstate) <=>
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    ~bit 0 (read (memory :> bytes8
              (word_add config (word s2n_config__use_tickets))) s) /\
    ~bit 1 (read (memory :> bytes8
              (word_add config (word s2n_config__quic_enabled))) s) /\
    ~bit 3 (read (memory :> bytes8
              (word_add config (word s2n_config__use_session_cache))) s) /\
    read (memory :> bytes64
           (word_add config (word s2n_config__client_hello_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__psk_selection_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__async_pkey_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__async_offload_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__key_log_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__session_ticket_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__on_handshake_event))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__on_timing_checkpoint_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__monotonic_clock))) s =
    word(pc + s2n_default_monotonic_clock) /\
    read (memory :> bytes32
           (word_add config (word s2n_config__client_cert_auth_type))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add config (word s2n_config__alert_behavior))) s = word 0 /\
    read (memory :> bytes32
           (word_add config (word s2n_config__server_max_early_data_size))) s =
    word 0 /\
    (read (memory :> bytes8
            (word_add conn
              (word s2n_connection__client_cert_auth_type_overridden))) s =
     word 0 \/
     read (memory :> bytes32
            (word_add conn (word s2n_connection__client_cert_auth_type))) s =
     word 0) /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__psk_params__psk_list__len))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__key_update_pending))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__end_of_messages))) s
    = word APPLICATION_DATA /\
    (let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map))) s
     in map = word 0 \/
        s2n_map_only
          (read (memory :> bytes64 (word_add map (word s2n_map__table))) s)
          (val(read (memory :> bytes32
                     (word_add map (word s2n_map__capacity))) s))
          config s) /\
    read (memory :> bytes64
           (word_add config (word s2n_config__early_data_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__cache_delete))) s = word 0 /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__secret_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add conn
             (word s2n_connection__async_offload_op__op_data_free))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__our_quic_transport_parameters__size))) s =
    word 0 /\
    s2n_pol_static pc conn s /\
 s2n_pol_closed pc conn s /\
    s2n_pol_no_rsa pc conn s /\
 s2n_pol_no_spg conn s /\
    read (memory :> bytes64
           (word_add config
             (word(s2n_config__default_certs_by_type + 24)))) s = word 0 /\
    ~bit s2n_config__verify_after_sign_bit
       (read (memory :> bytes8
         (word_add config (word s2n_config__verify_after_sign))) s) /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__async_state))) s =
    word 0 /\
    ~bit s2n_config__accept_mfl_bit
       (read (memory :> bytes8
         (word_add config (word s2n_config__accept_mfl))) s) /\
    read (memory :> bytes32
           (word_add config (word s2n_config__send_buffer_size_override))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add config
             (word s2n_config__application_protocols__size))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__application_protocols_overridden__size)))
         s = word 0 /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__reader_warning_out))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__cookie__data))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__cookie__size))) s = word 0 /\
    ALL (\p. read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__ocsp_status__size))) s =
             word 0 /\
             read (memory :> bytes32
               (word_add (SND p)
                 (word s2n_cert_chain_and_key__sct_list__size))) s =
             word 0 /\
             (let pkey = read (memory :> bytes64
                           (word_add (SND p)
                             (word s2n_cert_chain_and_key__private_key))) s in
              ~(read (memory :> bytes64
                   (word_add pkey (word s2n_pkey__pkey))) s = word 0) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__size))) s =
              word(pc + s2n_pkey_evp_size) /\
              read (memory :> bytes64
                (word_add pkey (word s2n_pkey__sign))) s =
              word(pc + s2n_pkey_evp_sign)))
        (s2n_default_certs config s) /\
    s2n_pol_ecdhe_only pc conn s /\ s2n_pol_tls13 pc conn s /\
    s2n_pol_ecc_le4 conn s`;;

(* s2n_cfg_ok is S2N_HCP_CFG_T and the rest *)

let S2N_HCK_CFG_OK_SPLIT_STMT =
 `!(pc:num) (conn:int64) (s:armstate).
    s2n_cfg_ok pc conn s <=>
    S2N_HCP_CFG_T conn s /\ S2N_HCK_CFG_REST pc conn s`;;

(* ------------------------------------------------------------------------- *)
(* THE LEMMAS: each part of the invariant that the chain keeps.              *)
(* ------------------------------------------------------------------------- *)

(* the environment: the data of the image *)

let S2N_HCK_ENV_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (imp:string->int64) (hs12:num) (sm12:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_srv_env pc imp hs12 sm12 s0
    ==> s2n_srv_env pc imp hs12 sm12 s1`;;

(* the callbacks of the connection and their contexts *)

let S2N_HCK_CB_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_srv_cb conn recvf sendf rctx sctx s0
    ==> s2n_srv_cb conn recvf sendf rctx sctx s1`;;

(* the pending input: the cursors of the stuffers and the bytes in them *)

let S2N_HCK_PENDING_IN_H_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (ri:tls_rec list) (rest:byte list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_int_bufs conn live h s0 /\
    s2n_srv_pending_in_h conn ri rest s0
    ==> s2n_srv_pending_in_h conn ri rest s1`;;

(* the configuration; the key objects of the certificates by pkv *)

let S2N_HCK_CFG_REL_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (pkv:num->int64->num option) (ka:int64) (kl:num).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    pkv (read (memory :> bytes(ka,kl)) s1) =
    pkv (read (memory :> bytes(ka,kl)) s0) /\
    s2n_cfg_rel pkv ka kl conn cfg s0
    ==> s2n_cfg_rel pkv ka kl conn cfg s1`;;

(* the scope flags: the conjuncts that read bytes that the chain writes are  *)
(* those of S2N_HCP_CFG_T (a196), at s1                                      *)

let S2N_HCK_CFG_OK_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    LENGTH (s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0) s0) =
    LENGTH (tls_cfg_certs cfg) /\
    S2N_HCP_CFG_T conn s1 /\
    s2n_cfg_ok pc conn s0
    ==> s2n_cfg_ok pc conn s1`;;

(* the output buffer *)

let S2N_HCK_OUT_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (outb:byte list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_int_bufs conn live h s0 /\
    s2n_srv_out conn outb s0
    ==> s2n_srv_out conn outb s1`;;

(* the record layer state *)

let S2N_HCK_REL_REC_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (P:tls_prims) (tr:tls_ev list) (ri:tls_rec list)
   (ro:tls_rec list) (ss:byte list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_rel_rec P conn tr ri ro ss s0
    ==> s2n_rel_rec P conn tr ri ro ss s1`;;

(* the secrets of the connection *)

let S2N_HCK_SECRETS_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (P:tls_prims) (ss:byte list) (ms2:(byte list)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_int_secrets P conn ss ms2 s0
    ==> s2n_int_secrets P conn ss ms2 s1`;;

(* the AEAD and cipher contexts of the crypto parameters *)

let S2N_HCK_AEAD_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (P:tls_prims) (ka:int64) (kl:num)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option)
   (ms2:(byte list)list) (ss:byte list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    aeadv (read (memory :> bytes(ka,kl)) s1) =
    aeadv (read (memory :> bytes(ka,kl)) s0) /\
    blkv (read (memory :> bytes(ka,kl)) s1) =
    blkv (read (memory :> bytes(ka,kl)) s0) /\
    cipv (read (memory :> bytes(ka,kl)) s1) =
    cipv (read (memory :> bytes(ka,kl)) s0) /\
    s2n_int_aead P ka kl aeadv blkv cipv conn ms2 ss s0
    ==> s2n_int_aead P ka kl aeadv blkv cipv conn ms2 ss s1`;;

(* the domain-name map of the configuration *)

let S2N_HCK_MAP_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (P:tls_prims).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_int_map P conn s0
    ==> s2n_int_map P conn s1`;;

(* the blocks of the connection are live at the exit *)

let S2N_HCK_HEAP_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (h1:H).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCK_HEAP1 conn live h h1 s0 /\
    s2n_srv_heap conn live h s0
    ==> s2n_srv_heap conn live h1 s1`;;

(* the stuffer handshake.io: its blob is live at the exit *)

let S2N_HCK_INT_HIO_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list)
   (h1:H) (ms2:(byte list)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    S2N_HCK_HEAP1 conn live h h1 s0 /\
    s2n_int_hio conn live h ms2 s0
    ==> s2n_int_hio conn live h1 ms2 s1`;;

(* the cursors and the message in handshake.io that the driver reads *)

let S2N_HCK_KEEPV_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    s2n_int_bufs conn live h s0
    ==> s2n_hsl_keepv conn s1 = s2n_hsl_keepv conn s0`;;

(* the lists of foreign regions are those of the entry (a196,                *)
(* S2N_HCP_INT_HEAP)                                                         *)

let S2N_HCK_FOREIGN_SAME_STMT =
 `!(regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
   (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
   (pc:num) (cfg:tls_cfg) (conn:int64) (h:H) (ms:(byte list)list)
   (s0:armstate) (s1:armstate) (WL:(int64#num)list).
    S2N_HCK_ENTRY regions align heap_repr live alloc free pc cfg conn h ms s0
      WL /\
    S2N_HCK_EXIT conn live h WL s0 s1 /\
    LENGTH (s2n_default_certs (read (memory :> bytes64
      (word_add conn (word s2n_connection__config))) s0) s0) =
    LENGTH (tls_cfg_certs cfg)
    ==> S2N_HCP_FOREIGN_SAME cfg conn s0 s1`;;

(* ------------------------------------------------------------------------- *)
(* The statements as assumed theorems (until the proofs of                   *)
(* s2n_hsl_ch_keptp_proof.ml are linked).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_CFG_OK_SPLIT = assume_spec S2N_HCK_CFG_OK_SPLIT_STMT;;

let S2N_HCK_ENV = assume_spec S2N_HCK_ENV_STMT;;

let S2N_HCK_CB = assume_spec S2N_HCK_CB_STMT;;

let S2N_HCK_PENDING_IN_H = assume_spec S2N_HCK_PENDING_IN_H_STMT;;

let S2N_HCK_CFG_REL = assume_spec S2N_HCK_CFG_REL_STMT;;

let S2N_HCK_CFG_OK = assume_spec S2N_HCK_CFG_OK_STMT;;

let S2N_HCK_OUT = assume_spec S2N_HCK_OUT_STMT;;

let S2N_HCK_REL_REC = assume_spec S2N_HCK_REL_REC_STMT;;

let S2N_HCK_SECRETS = assume_spec S2N_HCK_SECRETS_STMT;;

let S2N_HCK_AEAD = assume_spec S2N_HCK_AEAD_STMT;;

let S2N_HCK_MAP = assume_spec S2N_HCK_MAP_STMT;;

let S2N_HCK_HEAP = assume_spec S2N_HCK_HEAP_STMT;;

let S2N_HCK_INT_HIO = assume_spec S2N_HCK_INT_HIO_STMT;;

let S2N_HCK_KEEPV = assume_spec S2N_HCK_KEEPV_STMT;;

let S2N_HCK_FOREIGN_SAME = assume_spec S2N_HCK_FOREIGN_SAME_STMT;;

