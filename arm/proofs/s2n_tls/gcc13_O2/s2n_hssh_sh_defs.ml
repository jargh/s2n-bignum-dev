(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What the lift of s2n_server_hello_send (s2n_hssh_sh_lift.ml,              *)
(* s2n_contracts_discharged_hssh.ml) needs of the image and of the           *)
(* connection beyond the invariant of the top-level statement (see the       *)
(* header of s2n_hssh_defs.ml for the HelloRetryRequest). Each group is a    *)
(* definition of its own, taken by the lemma as a hypothesis in the form     *)
(* "the environment (or the invariant) implies it".                          *)
(*                                                                           *)
(*  - s2n_hssh_sh_data pc s: the writable data that the allocator callbacks  *)
(*    of the library read (the function pointers of the memory callbacks of  *)
(*    s2n, and the flag that s2n_init has run).                              *)
(*  - s2n_hssh_sh_pos conn hs12 g s: the position of the driver is the       *)
(*    ServerHello (the table entry) after the first ClientHello alone (no    *)
(*    HelloRetryRequest was sent: a ServerHello after one is another case).  *)
(*  - s2n_hssh_sh_inv pc conn g s: the state of the connection at that       *)
(*    position that the invariant does not state: the actual and the server  *)
(*    protocol versions are TLS 1.3 (34), the extensions supported_versions  *)
(*    and key_share were requested by the client (bits of the bitmap of the  *)
(*    requests received), no pre-shared key was chosen, the server's key     *)
(*    object and the hybrid and KEM slots of the kex_params are NULL (the    *)
(*    key pair is created by this handler), the stuffer handshake.io has at  *)
(*    least 1024 bytes, the session id has at most 32 bytes, the blob of     *)
(*    handshake.io is not the block of the secure crypto parameters, the     *)
(*    security policy is a static object of the image, and so is its list    *)
(*    of KEM groups, if it has one.                                          *)
(*  - s2n_hssh_sh_peer P ka kl kv conn g s: the client's key object (a       *)
(*    public key) is the one of the key share of the ClientHello for the     *)
(*    group of the negotiated curve: the invariant says only that it is the  *)
(*    public key of some share of the hello.                                 *)
(*  - s2n_hssh_cfg_apart: the application's configuration object is apart    *)
(*    from the regions of the allocator, the stack window, the TLS block and *)
(*    AWS-LC's region (it is in memory that the application owns).           *)
(*  - s2n_hssh_pkv_kv kv pkv: a signing key of the configuration (what the   *)
(*    decoder pkv sees) is a non-NULL object that the key agreement decoder  *)
(*    kv also sees (an EVP_PKEY): the new key pair that the handler creates  *)
(*    (a pointer that kv does not see before) is none of the signing keys.   *)
(*    To become a tie of s2n_lib_ties.                                       *)
(*  - The footprint of the handler: the blindness of the part of the         *)
(*    invariant that the handler does not describe (the memory part and the  *)
(*    internal part, without the key exchange, which the handler             *)
(*    establishes, and the stuffer handshake.io, which the contract states)  *)
(*    to the regions W that the handler writes (s2n_hssh_sh_blind): J holds  *)
(*    at every state that agrees with the entry state outside W and outside  *)
(*    the free space of the allocator (the bytes of its regions in no live   *)
(*    block), and whose region of AWS-LC (in W) keeps the values of the      *)
(*    decoders of the digest contexts and of the AEAD and cipher contexts,   *)
(*    and of the signing keys that exist.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["SERVER_HELLO"; "data_tls13_server_hello_extensions";
   "s2n_connection__handshake_params__server_random";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__kex_params"; "s2n_connection__kex_params_size";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__config"; "s2n_config_size"; "data_s2n_mem_malloc_cb";
   "s2n_kss_pq_skg"; "s2n_kss_hpe_pkey"; "s2n_kss_hpe_curve";
   "s2n_kss_pq_ckem"; "s2n_security_policy_size";
   "s2n_kem_preferences_size"; "s2n_config__security_policy";
   "s2n_security_policy__kem_preferences";
   "s2n_connection__security_policy_override";
   "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "s2n_ecdhe_server_pkey"; "s2n_ecdhe_client_pkey"; "s2n_ecdhe_server_curve";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor"];;

let s2n_hssh_sh_data = new_definition
 `s2n_hssh_sh_data (pc:num) (s:armstate) <=>
    read (memory :> bytes64 (word(pc + data_s2n_mem_malloc_cb))) s =
    word(pc + s2n_mem_malloc_no_mlock_impl) /\
    read (memory :> bytes64 (word(pc + data_s2n_mem_free_cb))) s =
    word(pc + s2n_mem_free_no_mlock_impl) /\
    read (memory :> bytes8 (word(pc + data_initialized))) s = word 1`;;

let s2n_hssh_sh_pos = new_definition
 `s2n_hssh_sh_pos (conn:int64) (hs12:num) (g:tls_ghost) (s:armstate) <=>
    s2n_conn_message_type_gcc13_O2
     (read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s)
     hs12
     (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s))
     (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__message_number))) s)) =
    SERVER_HELLO /\
    (?m1. tls_g_tr g = [EvMsg T m1])`;;

let s2n_hssh_sh_inv = new_definition
 `s2n_hssh_sh_inv (pc:num) (conn:int64) (g:tls_ghost) (s:armstate) <=>
    read (memory :> bytes8 (word_add conn
          (word s2n_connection__actual_protocol_version))) s = word 34 /\
    read (memory :> bytes8 (word_add conn
          (word s2n_connection__server_protocol_version))) s = word 34 /\
    (let rcv = read (memory :> bytes(word_add conn
          (word s2n_connection__extension_requests_received),3)) s in
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 51))) /\
    read (memory :> bytes64 (word_add conn
          (word s2n_connection__psk_params__chosen_psk))) s = word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_kss_pq_skg))) s =
    word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_kss_hpe_pkey))) s =
    word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_kss_hpe_curve))) s =
    word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_kss_pq_ckem))) s =
    word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_ecdhe_server_pkey))) s =
    word 0 /\
    1024 <= val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__io__blob__size))) s) /\
    val(read (memory :> bytes8 (word_add conn
          (word s2n_connection__session_id_len))) s) <= 32 /\
    ~(read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s =
      read (memory :> bytes64 (word_add conn
          (word s2n_connection__secure))) s) /\
    (let config = read (memory :> bytes64 (word_add conn
                   (word s2n_connection__config))) s
     and override = read (memory :> bytes64 (word_add conn
                   (word s2n_connection__security_policy_override))) s in
     let cpolicy = read (memory :> bytes64 (word_add config
                   (word s2n_config__security_policy))) s in
     let policy = if override = word 0 then cpolicy else override in
     contained (policy,s2n_security_policy_size)
       (word(pc + libs2n_data),libs2n_data_size) /\
     (let kprefs = read (memory :> bytes64 (word_add policy
                     (word s2n_security_policy__kem_preferences))) s in
      ~(kprefs = word 0)
      ==> contained (kprefs,s2n_kem_preferences_size)
            (word(pc + libs2n_data),libs2n_data_size)))`;;

let s2n_hssh_sh_peer = new_definition
 `s2n_hssh_sh_peer (P:tls_prims) (ka:int64) (kl:num)
    (kv:num->int64->kex_obj option) (conn:int64) (g:tls_ghost)
    (s:armstate) <=>
    (let curve = read (memory :> bytes64 (word_add conn
                   (word s2n_ecdhe_server_curve))) s
     and peer = read (memory :> bytes64 (word_add conn
                   (word s2n_ecdhe_client_pkey))) s in
     let ciana = read (memory :> bytes16 curve) s
     and m = read (memory :> bytes(ka,kl)) s in
     ~(peer = word 0) /\
     (?ch ks. tls_ms_ch (tls_ev_msgs (tls_g_tr g)) = SOME ch /\
              tls_ch_shares ch = SOME ks /\
              EX (\(h,cx).
                    h = ciana /\
                    kv m peer =
                    SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                           (tls_p_pt P (tls_group_nid h) cx)))) ks))`;;

let s2n_hssh_cfg_apart = new_definition
 `s2n_hssh_cfg_apart (pc:num) (conn:int64) (regions:(int64#num)list)
    (sp:int64) (sk:num) (n:num) (tlsb:int64)
    (ka:int64) (kl:num) (s:armstate) <=>
    (let config = read (memory :> bytes64 (word_add conn
                   (word s2n_connection__config))) s in
     ~(config = word 0) /\
     ALL (nonoverlapping (config,s2n_config_size)) regions /\
     ALL (nonoverlapping (config,s2n_config_size))
      [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl])`;;

let s2n_hssh_pkv_kv = new_definition
 `s2n_hssh_pkv_kv (kv:num->int64->kex_obj option)
    (pkv:num->int64->num option) <=>
    !m q. ~(pkv m q = NONE) ==> ~(q = word 0) /\ ~(kv m q = NONE)`;;

(* ------------------------------------------------------------------------- *)
(* s2n_int_misc without its implication conjunct (D1b-xii, a231; the new     *)
(* last conjunct s2n_int_noprot of D1b-xv stays in the copy): the byte       *)
(* actual_protocol_version_established is not 0 only once a ServerHello is   *)
(* in the trace or in flight. The handler sets the byte (it is in the        *)
(* regions that it writes), so the clause cannot be part of the blindness of *)
(* the rest of the invariant to those regions with the messages before the   *)
(* handler (the byte is not 0 after it and the trace has no ServerHello):    *)
(* the lift shows it from the handler's own postcondition.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_misc_nl = new_definition
 `s2n_hssh_misc_nl (conn:int64) (g:tls_ghost) (s:armstate) <=>
    let ms = tls_ev_msgs (tls_g_tr g)
    and mp = tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)) in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__early_data_state))) s) =
    (if mp = [] then 0 else 2) /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_in))) s) =
    LENGTH (tls_g_R g) MOD 2 EXP 64 /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_out))) s) =
    LENGTH (tls_g_S g) MOD 2 EXP 64 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__server))) s =
    (if tls_sent_sh ms then sec else ini) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__client))) s =
    (if 1 <= tls_nfin ms then sec else ini) /\
    s2n_int_noprot g`;;

let S2N_HSSH_MISC_SPLIT = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     s2n_int_misc conn g s <=>
     s2n_hssh_misc_nl conn g s /\
     (~(read (memory :> bytes8
           (word_add conn
             (word s2n_connection__actual_protocol_version_established)))
          s = word 0)
      ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))))`,
  REWRITE_TAC[s2n_int_misc; s2n_hssh_misc_nl; LET_DEF; LET_END_DEF] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The part of the invariant without the key exchange (the handler          *)
(* establishes the key pair), and the decoders and regions that the          *)
(* blindness to the footprint of the handler is about.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_core_nk = new_definition
 `s2n_hssh_core_nk (pc:num) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_hsl_int_bufs_nohio conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_hssh_misc_nl conn g s /\
    s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

let S2N_HSSH_CORE_NH_KEX = prove
 (`!(pc:num) (ka:int64) (kl:num) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate).
     s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h g s <=>
     s2n_hssh_core_nk pc ka kl blkv aeadv cipv P cfg conn live h g s /\
     s2n_int_kex P ka kl kv conn
       (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
       (tls_g_ss g) s /\
     (~(read (memory :> bytes8
           (word_add conn
             (word s2n_connection__actual_protocol_version_established)))
          s = word 0)
      ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))))`,
  REWRITE_TAC[s2n_hssh_core_nh; s2n_hssh_core_nk; S2N_HSSH_MISC_SPLIT] THEN
  CONV_TAC TAUT);;

let s2n_hssh_rest_nk = new_definition
 `s2n_hssh_rest_nk (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_hssh_core_nk pc ka kl blkv aeadv cipv P cfg conn live h g s /\
    s2n_srv_heap conn live h s`;;

let S2N_HSSH_REST_NH_KEX = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_hssh_rest_nh pc imp hs12 sm12 pkv ka kl blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     s2n_hssh_rest_nk pc imp hs12 sm12 pkv ka kl blkv aeadv cipv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_kex P ka kl kv conn
       (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
       (tls_g_ss g) s /\
     (~(read (memory :> bytes8
           (word_add conn
             (word s2n_connection__actual_protocol_version_established)))
          s = word 0)
      ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))))`,
  REWRITE_TAC[s2n_hssh_rest_nh; s2n_hssh_rest_nk; S2N_HSSH_CORE_NH_KEX] THEN
  CONV_TAC TAUT);;

(* The slots of the kex_params that the part of the invariant without the    *)
(* key exchange reads and the handler keeps (the 13 slots of s2n_hssh_jks    *)
(* of s2n_hssh_kx_spec.ml): the curve of the server (600), the four          *)
(* pointers of the mutually supported curves (616 to 640), the curve and     *)
(* the key of the client (648 and 656) and the six pointers of the KEM       *)
(* groups, which are NULL in every state (664, 672, 752, 768, 776, 856:      *)
(* s2n_cfg_ok). The state s' has the same pointers as s. The regions that    *)
(* the handler writes in the kex_params are the key of the server (608),     *)
(* that of the hybrid curve (760) and 24 bytes at 832. D1b-xv (item 4): the  *)
(* last conjunct of s2n_int_fresh reads the key slots of the two KEM groups  *)
(* (760 and 864) and the 72 bytes of the blobs of their KEM parameters (680  *)
(* and 784), which are zero while no ServerHello is in the trace without its *)
(* last message, and the handler leaves them as they were (the clause of     *)
(* s2n_hssh_kem_kept of s2n_hssh_sh_kem_keep_spec.ml): they are part of the  *)
(* condition K.                                                              *)

let () = assert (layout "s2n_ecdhe_server_curve" = 600 &&
                 layout "s2n_connection__kex_params__mutually_supported_curves"
                  = 616 &&
                 layout "s2n_ecdhe_client_curve" = 648 &&
                 layout "s2n_kss_pq_skg" = 664);;

let s2n_hssh_sh_slots = new_definition
 `s2n_hssh_sh_slots (conn:int64) (s:armstate) (s':armstate) <=>
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s' =
               read (memory :> bytes64 (word_add conn (word off))) s)
        [600; 616; 624; 632; 640; 648; 656; 664; 672; 752; 760; 768; 776; 856;
         864] /\
    ALL (\off. read (memory :> bytes (word_add conn (word off),72)) s' =
               read (memory :> bytes (word_add conn (word off),72)) s)
        [680; 784]`;;

(* J holds at every state that agrees with s outside the regions W of the    *)
(* footprint and outside the free space of the allocator (the bytes of its   *)
(* regions that are in no live block of h), whose region of AWS-LC keeps     *)
(* the decoders of the digest contexts, of the AEAD and cipher contexts and  *)
(* of the blocks, and the signing keys that exist, and that satisfies K (the *)
(* slots of the kex_params that the part J reads and the handler keeps:      *)
(* s2n_hssh_sh_slots; the kex_params are in W, as the handler writes the     *)
(* slot of the server's key).                                                *)

let s2n_hssh_sh_blind = new_definition
 `s2n_hssh_sh_blind (J:armstate->bool) (K:armstate->bool)
    (W:(int64#num)list)
    (live:H->(int64#num)list) (regions:(int64#num)list) (h:H)
    (mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (s:armstate) <=>
    !s'. (!a:int64. ALL (nonoverlapping (a,1)) W /\
                    (EX (contained (a,1)) (live h) \/
                     ALL (nonoverlapping (a,1)) regions)
                    ==> read (memory :> bytes8 a) s' =
                        read (memory :> bytes8 a) s) /\
         mdr (read (memory :> bytes(ka,kl)) s') =
         mdr (read (memory :> bytes(ka,kl)) s) /\
         aeadv (read (memory :> bytes(ka,kl)) s') =
         aeadv (read (memory :> bytes(ka,kl)) s) /\
         blkv (read (memory :> bytes(ka,kl)) s') =
         blkv (read (memory :> bytes(ka,kl)) s) /\
         cipv (read (memory :> bytes(ka,kl)) s') =
         cipv (read (memory :> bytes(ka,kl)) s) /\
         (!q. ~(pkv (read (memory :> bytes(ka,kl)) s) q = NONE)
              ==> pkv (read (memory :> bytes(ka,kl)) s') q =
                  pkv (read (memory :> bytes(ka,kl)) s) q) /\
         K s'
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* The footprint of the handler: the blindness of the rest of the invariant  *)
(* (with the hashes, without the key exchange) to the regions that the       *)
(* handler writes, the position, and the configuration apart from the        *)
(* regions.                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_sh_foot = new_definition
 `s2n_hssh_sh_foot (n:num) (pc:num) (imp:string->int64) (hs12:num)
    (sm12:num) (pkv:num->int64->num option) (ka:int64) (kl:num)
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (sk:num) (tlsb:int64)
    (regions:(int64#num)list)
    (sp:int64) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_hssh_sh_blind
     (\s'. s2n_hssh_rest_nk pc imp hs12 sm12 pkv ka kl blkv aeadv cipv P cfg
             conn recvf sendf rctx sctx io iol inpf outpf live h g s' /\
           s2n_int_hashes pc mds mdr ka kl P conn
             (tls_ev_msgs (tls_g_tr g)) (tls_g_fl g) s')
     (s2n_hssh_sh_slots conn s)
     [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl;
      read (memory :> bytes64 (word_add conn
        (word s2n_connection__handshake__io__blob__data))) s,
      val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s);
      word_add conn (word s2n_connection__handshake_params__server_random),32;
      word_add conn
        (word s2n_connection__actual_protocol_version_established),1;
      word_add conn (word s2n_connection__handshake__io__read_cursor),13;
      word_add conn (word s2n_connection__extension_requests_sent),3;
      word_add conn (word s2n_connection__kex_params),
        s2n_connection__kex_params_size]
     live regions h mdr aeadv blkv cipv pkv ka kl s /\
    s2n_hssh_sh_pos conn hs12 g s /\
    s2n_hssh_cfg_apart pc conn regions sp sk n tlsb ka kl s`;;
