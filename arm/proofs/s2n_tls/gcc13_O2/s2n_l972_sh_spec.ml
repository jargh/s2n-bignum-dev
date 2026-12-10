(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The glue of the tail L972 of the write pass of s2n_negotiate_impl for the *)
(* server's ServerHello (the label lemma S2N_IMW_L972, case A2 of            *)
(* s2n_l972_cases.ml; offsets 972 to 1036): the code of the six calls of the *)
(* tail, relative to the theorems of its callees, with the facts of the      *)
(* state as hypotheses. It is the glue of the handshake record of the        *)
(* secrets of the type 0 (S2N_L972_GLUE0 of s2n_l972_glue_spec.ml) and of    *)
(* the type 3 (S2N_L972_GLUE3 of s2n_l972_fin_spec.ml) with the type 2: the  *)
(* message type of the entry is SERVER_HELLO, and the secrets update         *)
(* extracts the Handshake Secret from the Early Secret and the shared secret *)
(* of the key exchange and derives the client's and the server's handshake   *)
(* traffic secrets and the keys of the two Finished messages from it.        *)
(*                                                                           *)
(* From the test of the type of the record in w20 (22: a handshake record)   *)
(* the code calls s2n_handshake_transcript_update, then s2n_stuffer_wipe on  *)
(* out and on handshake.io, s2n_tls13_secrets_update, the key schedule       *)
(* update (through the contract of the server's key schedule, whose key for  *)
(* this message is the server's handshake key) and s2n_advance_message; it   *)
(* goes on at the loop test (offset 308) if all succeed, ends at the error   *)
(* exit (offset 1040) when the transcript update fails (S2N_ERR_HASH_UPDATE_ *)
(* FAILED) or s2n_advance_message does (S2N_ERR_NULL), and at the test of    *)
(* the result of the secrets update or of the key schedule update (offsets   *)
(* 1012 and 1024, before the branch) when that fails.                        *)
(*                                                                           *)
(* THE CASE. The state of the connection is that of the TLS 1.3 server: the  *)
(* connection, the data of the stuffers out and handshake.io and the         *)
(* configuration are not NULL, the version is above TLS 1.2, the mode is the *)
(* server's, no byte of a receive IO context is written, the extract secret  *)
(* has the type 0 (nothing has been extracted: no early data) and no         *)
(* pre-shared key is chosen (the list of the pre-shared keys is empty). The  *)
(* type of the secrets of the message is 2, so that the secrets update       *)
(* extracts the Early Secret (HKDF-Extract of zeros), then the Handshake     *)
(* Secret sb2 from it and the shared secret ss of the key exchange           *)
(* (s2n_tes_next_gcc13_O2), and derives the secrets of the type 2 from it    *)
(* and the messages ms1 whose transcript the hashes have absorbed            *)
(* (s2n_tsu_secrets_gcc13_O2).                                               *)
(*                                                                           *)
(* THE KEY EXCHANGE. The server's ephemeral key pair (spkey, of the group    *)
(* g, with the private key k) and the client's key share (cpkey, with the    *)
(* public point pp) are the key objects of AWS-LC's region, as the decoder   *)
(* kv gives them; the shared secret of the function dh of the contracts is   *)
(* ss. The key exchange has no KEM group (the hybrid slots of the           *)
(* connection are NULL, so are its six KEM blobs and the list of its         *)
(* pre-shared keys is empty): the secrets update frees the two keys, which   *)
(* it wipes, and wipes and frees nothing else (the allocator keeps the live  *)
(* blocks of h). The facts of the statics that the extraction reads (the     *)
(* slots of the extract methods, the label derived, the digests of the empty *)
(* string of the two hashes, the 48 zero bytes) and of the library (the GOT  *)
(* slots of the key exchange functions and their contracts, with the         *)
(* decoder kko of the key exchange objects and the views of the other        *)
(* objects, whose ties to the decoders of the digest and key exchange        *)
(* contracts are s2n_l972sh_ties) are state hypotheses. The stack pointer is *)
(* that of the state plus 32 (as in s2n_l972_glue_spec.ml: the window below  *)
(* it is that of the glue of s2n_finish_read, the four saved registers of    *)
(* the pass are above it).                                                   *)
(*                                                                           *)
(* THE KEY SCHEDULE. Its contract (a parameter, as in the glue of            *)
(* s2n_finish_read) has as precondition the state facts Ik that the first    *)
(* three steps keep (their frame, the secrets and the key exchange state of  *)
(* the type 2 included, is the hypothesis on Ik), AWS-LC's region as the     *)
(* predicate PA says (kept by the digest frame of the transcript update and  *)
(* by the frame of the secrets update, s2n_l972sh_hframe), the secrets of    *)
(* the type 2 that step 3 leaves and the representation of the hashes after  *)
(* the derivation (the workspace has no bytes and holds the algorithm of the *)
(* HMAC of the suite); its postcondition Q (kept by the frame of step 5)     *)
(* comes with that representation (s2n_hfr_q) in the post of the glue.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_glue_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate_impl"; "s2n_connection__out"; "s2n_connection__out__alloced";
   "s2n_connection__out__high_water_mark"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor"; "S2N_ERR_HASH_UPDATE_FAILED";
   "S2N_ERR_NULL"; "tls_s2n_errno"; "SERVER_HELLO";
   "data_extract_methods"; "s2n_extract_early_secret_for_schedule";
   "s2n_extract_master_secret"; "s2n_extract_handshake_secret";
   "s2n_connection__psk_params__chosen_psk";
   "got_s2n_tls13_label_derived_secret"; "data_s2n_tls13_label_derived_secret";
   "data_s2n_tls13_label_derived_secret_data"; "data_zero_value_bytes";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_client_hs";
   "s2n_tls13_secret_server_hs";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__finished_len";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_connection__security_policy_override"; "s2n_config__security_policy";
   "s2n_security_policy__ecc_preferences"; "s2n_security_policy_size";
   "s2n_ecdhe_server_curve"; "s2n_ecdhe_server_pkey";
   "s2n_ecdhe_client_curve"; "s2n_ecdhe_client_pkey"; "s2n_pqss_ckss";
   "s2n_pqss_ckss_sz"; "s2n_kss_pq_skg"; "s2n_kss_hpe_ecc";
   "s2n_kss_hpe_pkey"; "s2n_pqss_cecc"; "s2n_pqss_cecc_pkey";
   "s2n_wak_sekey"; "s2n_wak_cekey"; "s2n_wak_skkey"; "s2n_wak_ckkey";
   "s2n_wak_spub"; "s2n_wak_spriv"; "s2n_wak_sss"; "s2n_wak_cpub";
   "s2n_wak_cpriv"; "s2n_wak_css"; "s2n_connection__psk_params";
   "s2n_psk_parameters__psk_list__mem__data";
   "s2n_psk_parameters__psk_list__mem__size";
   "s2n_psk_parameters__psk_list__mem__allocated";
   "s2n_psk_parameters__psk_list__mem__growable";
   "s2n_psk_parameters__psk_list__len";
   "s2n_psk_parameters__psk_list__element_size";
   "got_s2n_ecc_curve_none"; "data_s2n_ecc_curve_none";
   "got_EVP_PKEY_get1_EC_KEY"; "got_EC_KEY_check_fips";
   "got_EC_KEY_check_key"; "got_EC_KEY_free"; "got_EVP_PKEY_CTX_new";
   "got_EVP_PKEY_derive_init"; "got_EVP_PKEY_derive_set_peer";
   "got_EVP_PKEY_derive"; "got_EVP_PKEY_CTX_free"; "got_EVP_PKEY_free"];;

let S2N_L972_GLUE2_STMT =
 `!(conn:int64) (actual:byte) (cmode:int32) (cv:byte) (sv:byte) (stype:int32)
  (sec:int64) (cs:int64) (alg:int32) (est:int32) (hs:int64) (sb:(byte)list)
  (sb2:(byte)list) (ms1:((byte)list)list) (ctx:num->int64)
  (bss:num->(byte)list) (wa:num) (wr:bool) (sm:int32) (htype:int32) (mn:int32)
  (hs12:num) (sm12:num) (fl:byte) (fips:byte) (mds:num->int64)
  (H:num->(byte)list->(byte)list) (HL:num->num) (m:num) (pc:num)
  (stackpointer:int64) (tga:int64) (nwf:int64)
  (fcf:int64) (dif:int64) (mdf:int64) (duf:int64) (szf:int64) (fnf:int64)
  (xff:int64) (cpf:int64) (mmf:int64) (msf:int64) (sk:num) (n:num) (ka:int64)
  (kl:num) (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (tlsb:int64)
  (ea:int64) (el:num) (ev:num) (qflags:byte) (scb:int64) (sctx:int64)
  (config:int64) (fflags:byte) (u:byte) (kcb:int64) (kctx:int64)
  (cr:(byte)list) (h:H) (cont:int64#num->num) (regions:(int64#num)list)
  (align:num) (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
  (alloc:H->num->int64#H) (free:H->int64->H) (fm:int64) (ff:int64) (fr:int64)
  (frl:num) (eds:int32) (iodata:int64) (wc:int32) (hwm:int32) (flb:byte)
  (obdata:int64) (ohwm:int32) (ofl:byte)
  (d:(byte)list) (rq:num->byte) (nl:(int64#num)list) (ws:(int64#num)list)
  (Ik:armstate->bool) (PA:num->bool) (Q:int32->armstate->bool) (cfl:int32)
  (sendf:int64) (sioc:int64) (rctx:int64) (sof:int64) (eloc:int64)
  (override:int64) (cpolicy:int64) (policy:int64) (prefs:int64)
  (scurve:int64)
  (spkey:int64) (ccurve:int64) (cpkey:int64) (iana:int16) (g:num) (k:num)
  (pp:(byte)list) (ss:(byte)list) (ad:int64) (asz:int32) (aal:int32)
  (ag:byte) (es:int32) (gkf:int64) (kff:int64) (kcf:int64) (eff:int64)
  (cxf:int64) (kdf:int64) (spf:int64) (dvf:int64) (cff:int64) (pff:int64)
  (kv:num->int64->kex_obj option) (kko:num->M)
  (dh:num->num->(byte)list->(byte)list)
  (aeadv:num->int64->(num#(byte)list)option) (blkv:num->int64->num option)
  (cipv:num->int64->C option) (pkv:num->int64->num option).
    aligned 4096 (word pc:int64) /\
    pc + libs2n_size <= 2 EXP 64 /\
    aligned 16 stackpointer /\
    tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
    evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
    evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
    memset_contract msf ea el ev /\
    s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
    sk + 2080 <= 2 EXP 64 /\
    n <= sk + 2016 /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word 0,1; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; eloc,4] /\
    ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el] /\
    ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; ka,kl] /\
    ALL (nonoverlapping (eloc,4)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl] /\
    ALL (nonoverlapping (word (pc + libs2n_data):int64,libs2n_data_size))
      [word 0,1] /\
    ~(conn = word 0) /\
    33 < val (s2n_connection_protocol_version_gcc13_O2 actual cmode cv sv) /\
    ~(iodata = word 0) /\
    ~(obdata = word 0) /\
    val stype = 2 /\
    val est = 0 /\
    cmode = word 0 /\
    ~(bit 8 cfl /\ ~(rctx = word 0)) /\
    sm = word 2 /\
    ALL (nonoverlapping (conn,s2n_connection_size)) [word_sub stackpointer
      (word (sk + 2080)),sk + 2080; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; eloc,4; hs,s2n_handshake_hashes_size] /\
    ~(word_add conn (word s2n_connection__handshake__io) = word 0) /\
    ~(word_add conn (word s2n_connection__out) = word 0) /\
    val htype < 256 /\
    val mn < 30 /\
    word_zx cfl = qflags /\
    (bit 0 cfl /\ bit 7 cfl /\ ~(sendf = word 0) /\ ~(sioc = word 0)
      ==> nonoverlapping (word_add sioc (word 8),4) (word_sub stackpointer
      (word (sk + 2080)),sk + 2080)) /\
    (ALL (nonoverlapping (iodata,val hwm)) [word_sub stackpointer (word (sk +
      2080)),sk + 2080; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; conn,s2n_connection_size; hs,s2n_handshake_hashes_size; eloc,4] /\
     ~(hs = word 0) /\
     val wc <= val hwm /\
     val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) [word pc,libs2n_size;
       word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
       ka,kl; word_sub stackpointer (word (sk + 2080)),sk + 2080; eloc,4] /\
     ALL (\a. LENGTH (bss a) + val wc < 2 EXP 64) [1; 2; 3; 4; 5; 6; 7] /\
     (if s2n_conn_hash_updated_gcc13_O2 rq (val alg) then APPEND (bss (val
       alg)) d else bss (val alg)) = tls_transcript (H (val alg)) ms1) /\
    ALL (nonoverlapping (obdata,val ohwm)) [word_sub stackpointer (word (sk +
      2080)),sk + 2080; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; conn,s2n_connection_size; hs,s2n_handshake_hashes_size; eloc,4;
      iodata,val hwm] /\
    ~(config = word 0) /\
    evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
    evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
    evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
    evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
    evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
    evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
    evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
    memmove_contract mmf ea el ev /\
    allocator_model regions align heap_repr live alloc free /\
    s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align heap_repr
      live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl /\
    (~(scb = word 0)
      ==> (! t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl t
      b)) /\
    (~(kcb = word 0)
      ==> (! l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l))
      /\
    (val alg = 4 \/ val alg = 5) /\
    HL (val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
    ~bit 0 fips /\
    val mn < 32 /\
    ~(sec = word 0) /\
    ~(cs = word 0) /\
    ~(hs = word 0) /\
    val est <= 3 /\
    sk + 2048 <= 2 EXP 64 /\
    val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
    2 = s2n_tsu_stype_gcc13_O2 (s2n_conn_message_type_gcc13_O2 sm hs12 (val
      htype) (val mn)) (val eds) /\
    s2n_tes_next_gcc13_O2 H (val alg)
      (tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
        (s2n_hmac_block_gcc13_O2 (val alg))
        (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) (word 0))
        (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) (word 0)))
      ss = sb2 /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
      tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; conn,s2n_connection_size;
      sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      [word 0,1; tlsb,libs2n_tls_size; ea,el; ka,kl;
      word (pc + libs2n_data),libs2n_data_size; sec,8;
      word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
      ka,kl; word 0,1; sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
      fr,frl] /\
    ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
    ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
      [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
    ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
      ka,kl] /\
    ALLPAIRS nonoverlapping [word 0,1; word pc,libs2n_size;
      word (pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
      word_sub stackpointer (word (sk + 2080)),sk + 2080;
      word_sub stackpointer (word (sk + 2080)),sk + 2080; fr,frl; ka,kl;
      conn,s2n_connection_size; sec,8;
      word_add cs (word s2n_cipher_suite__prf_alg),4;
      hs,s2n_handshake_hashes_size] regions /\
    ALL (nonoverlapping (config,s2n_config_size)) [word_sub stackpointer (word
      (sk + 2080)),sk + 2080;
      word_sub stackpointer (word (sk + 2080)),sk + 2080;
      tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
      hs,s2n_handshake_hashes_size; fr,frl] /\
    ALL (nonoverlapping (config,s2n_config_size)) regions /\
    ALL (nonoverlapping (obdata,val ohwm)) [sec,8;
      word_add cs (word s2n_cipher_suite__prf_alg),4; fr,frl;
      config,s2n_config_size] /\
    ALL (nonoverlapping (obdata,val ohwm)) regions /\
    ALL (nonoverlapping (obdata,val ohwm)) ws /\
    malloc_contract fm ea el ev sk regions heap_repr live alloc /\
    free_contract ff ea el ev sk regions heap_repr live free /\
    evp_pkey_get1_ec_key_contract gkf ea el ev sk ka kl kv kko /\
    ec_key_check_contract kff ea el ev sk ka kl kv kko /\
    ec_key_check_contract kcf ea el ev sk ka kl kv kko /\
    ec_key_free_contract eff ea el ev sk ka kl kv kko /\
    evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv kko /\
    evp_pkey_ctx_init_contract kdf ea el ev sk ka kl kv kko /\
    evp_pkey_derive_set_peer_contract spf ea el ev sk ka kl kv kko /\
    evp_pkey_derive_contract dvf ea el ev sk ka kl kv kko dh /\
    evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv kko /\
    evp_pkey_free_contract pff ea el ev sk ka kl kv kko /\
    s2n_l972sh_ties mdr ko kko aeadv blkv cipv kv pkv /\
    ~(spkey = word 0) /\
    ~(cpkey = word 0) /\
    kv m spkey = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
    kv m cpkey = SOME(Kex_pkey(Evp_pkey_public g pp)) /\
    dh g k pp = ss /\
    ~(override = word 0 /\ cpolicy = word 0) /\
    (if override = word 0 then cpolicy else override) = policy /\
    ~(scurve = word 0) /\
    ALL (nonoverlapping (policy,s2n_security_policy_size))
      [word_sub stackpointer (word (sk + 2080)),sk + 2080;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
       hs,s2n_handshake_hashes_size; obdata,val ohwm; iodata,val hwm] /\
    ALL (nonoverlapping (scurve,2))
      [word_sub stackpointer (word (sk + 2080)),sk + 2080;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
       hs,s2n_handshake_hashes_size; obdata,val ohwm; iodata,val hwm] /\
    PA m /\
    s2n_key_schedule_contract_gcc13_O2 (word (pc + s2n_server_key_schedule)) n
      pc conn nl ws (\s. (Ik s /\ PA (read (memory :> bytes (ka,kl)) s))
      /\ s2n_tsu_secrets_gcc13_O2 H conn (val alg) 2 sb2 ms1 s
      /\ s2n_hfr_fin_hashes pc mds mdr hs ctx T (val alg) rq bss d wa wr
      ka kl s)
    (s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
      T (val alg) rq bss d wa wr ka kl)) /\
    s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer (word 32)) Ik
      /\
    (! r. s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer (word
      32)) (Q r)) /\
    (! s s'.
         Ik s /\
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) [word_sub stackpointer
             (word (sk + 2080)),sk + 2048; hs,392;
             word_add conn (word (s2n_connection__out + 24)),13;
             obdata,val ohwm;
             word_add conn (word (s2n_connection__handshake__io + 24)),13;
             iodata,val hwm; ka,kl; tlsb,libs2n_tls_size;
             word_add hs (word 392),48; word_add hs (word 440),24;
             word_add conn (word s2n_tls13_secret_extract),48;
             word_add conn (word
               s2n_connection__secrets__extract_secret_type),4;
             word_add conn (word s2n_tls13_secret_client_hs),48;
             word_add conn (word s2n_tls13_secret_server_hs),48;
             word_add conn (word s2n_connection__handshake__client_finished),
               48;
             word_add conn (word s2n_connection__handshake__server_finished),
               48;
             word_add conn (word s2n_connection__handshake__finished_len),1;
             fr,frl;
             word_add conn (word s2n_wak_sekey),8;
             word_add conn (word s2n_wak_cekey),8;
             word_add conn (word s2n_wak_skkey),8;
             word_add conn (word s2n_wak_ckkey),8;
             word_add conn (word s2n_wak_spub),24;
             word_add conn (word s2n_wak_spriv),24;
             word_add conn (word s2n_wak_sss),24;
             word_add conn (word s2n_wak_cpub),24;
             word_add conn (word s2n_wak_cpriv),24;
             word_add conn (word s2n_wak_css),24]) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions))
         s
         s'
         ==> Ik s') /\
    (! m1 m2. s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1
                (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m2
              ==> PA m1 ==> PA m2) /\
    (! m1 m2. s2n_l972sh_hframe mdr kv aeadv blkv cipv pkv m1 (ctx 0)
                [spkey; cpkey; word 0; word 0] m2
              ==> PA m1 ==> PA m2) /\
    (! r s s'. Q r s /\ (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) [word_sub stackpointer (word (sk
      + 2080)),sk + 2048;
      word_add conn (word s2n_connection__handshake__message_number),4;
      eloc,4; tlsb,libs2n_tls_size])) s s' ==> Q r s') /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      nl /\
    ALL (nonoverlapping (word_sub stackpointer (word (sk + 2080)),sk + 2080))
      ws /\
    ALL (nonoverlapping (word pc,libs2n_size)) ws /\
    ALL (nonoverlapping (word (pc + libs2n_data):int64,libs2n_data_size)) ws /\
    ALL (nonoverlapping (ea,el)) ws /\
    ALL (\r. ALL (nonoverlapping r) regions) ws /\
    ALL (nonoverlapping (eloc,4)) regions /\
    ALLPAIRS nonoverlapping
    [word_add conn (word s2n_connection__handshake__state_machine),4;
      word_add conn (word s2n_connection__handshake__handshake_type),4;
      word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__mode),4; conn,4;
       word_add conn (word s2n_connection__send),8;
       word_add conn (word s2n_connection__send_io_context),8;
     word_add conn (word s2n_connection__recv_io_context),8;
       word_add conn (word s2n_tls13_secret_extract),48;
       word_add conn (word s2n_connection__secrets__extract_secret_type),4;
     word_add conn (word s2n_tls13_secret_client_early),48;
       word_add conn (word s2n_tls13_secret_client_hs),48;
       word_add conn (word s2n_tls13_secret_server_hs),48;
     word_add conn (word s2n_tls13_secret_client_app),48;
       word_add conn (word s2n_tls13_secret_server_app),48;
       word_add conn (word s2n_tls13_secret_resumption),48;
     word_add conn (word s2n_tls13_secret_exporter),48;
       word_add conn (word s2n_connection__handshake__client_finished),48;
       word_add conn (word s2n_connection__handshake__server_finished),48;
     word_add conn (word s2n_connection__handshake__finished_len),1;
       word_add conn (word (s2n_connection__out + 24)),13;
       word_add conn (word (s2n_connection__handshake__io + 24)),13;
     word_add conn (word s2n_wak_sekey),8;
       word_add conn (word s2n_wak_cekey),8;
       word_add conn (word s2n_wak_skkey),8;
     word_add conn (word s2n_wak_ckkey),8;
       word_add conn (word s2n_wak_spub),24;
       word_add conn (word s2n_wak_spriv),24;
     word_add conn (word s2n_wak_sss),24;
       word_add conn (word s2n_wak_cpub),24;
       word_add conn (word s2n_wak_cpriv),24;
     word_add conn (word s2n_wak_css),24]
    ws /\
    ALL (nonoverlapping (iodata,val hwm)) ws /\
    ALL (nonoverlapping (iodata,val hwm)) regions /\
    nonoverlapping (iodata,val hwm) (fr,frl) /\
    nonoverlapping (iodata,val hwm) (sec,8) /\
    nonoverlapping (iodata,val hwm) (word_add cs (word
      s2n_cipher_suite__prf_alg),4) /\
    nonoverlapping (iodata,val hwm) (config,s2n_config_size)
    ==> ensures arm
        (\s.
             aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
             read PC s = word (pc + s2n_negotiate_impl + 972) /\
             read SP s = word_sub stackpointer (word 32) /\
             read X19 s = conn /\
             read X20 s = word 22 /\
             read (memory :> bytes64 (word (pc + got_tls_get_addr))) s = tga /\
             read (memory :> bytes8 (word (pc +
               data_s_s2n_stack_traces_enabled))) s = word 0 /\
             read (memory :> bytes (ea,el)) s = ev /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__handshake__io))) s = iodata /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__io__write_cursor))) s = wc /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__io__high_water_mark))) s = hwm /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__handshake__io__alloced))) s = flb /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__out))) s = obdata /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__out__high_water_mark))) s = ohwm /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__out__alloced))) s = ofl /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__handshake__hashes))) s = hs /\
             read (memory :> bytelist (iodata,val wc)) s = d /\
             ALL (\a. read (memory :> bytes8 (word_add conn (word
               (s2n_connection__handshake__required_hash_algs + a)))) s = rq
               a) [1; 2; 3; 4; 5; 6] /\
             s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 16))) s =
               word (pc + s2n_evp_hash_update) /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_md))) s = mdf
               /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestUpdate))) s =
               duf /\
             read (memory :> bytes64 (word (pc + got_memset))) s = msf /\
             read (memory :> bytes (ka,kl)) s = m /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__state_machine))) s = sm /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__handshake_type))) s = htype /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__handshake__message_number))) s = mn /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__mode))) s = cmode /\
             read (memory :> bytes32 conn) s = cfl /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__send))) s = sendf /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__send_io_context))) s = sioc /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__recv_io_context))) s = rctx /\
             read (memory :> bytes (word (pc + data_tls13_handshakes),32768))
               s = num_of_wordlist tls13_handshakes_gcc13_O2 /\
             read (memory :> bytes (word (pc + data_tls13_state_machine),504))
               s = num_of_wordlist (tls13_state_machine_gcc13_O2 pc) /\
             read (memory :> bytes (word (pc + data_handshakes),32768)) s =
               hs12 /\
             read (memory :> bytes (word (pc + data_state_machine),504)) s =
               sm12 /\
             read (memory :> bytes64 (word (pc + got_setsockopt))) s = sof /\
             read (memory :> bytes64 (word (pc + data_key_schedules))) s =
               word (pc + s2n_server_key_schedule) /\
             read (memory :> bytes64 (word (pc + data_key_schedules + 8))) s =
               word (pc + s2n_client_key_schedule) /\
             Ik s /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__actual_protocol_version))) s = actual /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__client_protocol_version))) s = cv /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__server_protocol_version))) s = sv /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__early_data_state))) s = eds /\
             read (memory :> bytes32 (word_add conn (word
               s2n_connection__secrets__extract_secret_type))) s = est /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secure))) s = sec /\
             read (memory :> bytes64 (word_add sec (word 0))) s = cs /\
             read (memory :> bytes32 (word_add cs (word
               s2n_cipher_suite__prf_alg))) s = alg /\
             read (memory :> bytelist (word_add conn (word
               s2n_tls13_secret_extract),EL (val alg)
               s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
             read (memory :> bytes8 (word_add conn (word
               s2n_connection__handshake__finished_len))) s = fl /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 16))) s
               = word (pc + s2n_derive_client_early_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 24))) s
               = word (pc + s2n_derive_client_early_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 32))) s
               = word (pc + s2n_derive_server_handshake_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 40))) s
               = word (pc + s2n_derive_client_handshake_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 48))) s
               = word (pc + s2n_derive_server_application_traffic_secret) /\
             read (memory :> bytes64 (word (pc + data_derive_methods + 56))) s
               = word (pc + s2n_derive_client_application_traffic_secret) /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_early_traffic_secret
               data_s2n_tls13_label_client_early_traffic_secret
               data_s2n_tls13_label_client_early_traffic_secret_data
               "c e traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_handshake_traffic_secret
               data_s2n_tls13_label_client_handshake_traffic_secret
               data_s2n_tls13_label_client_handshake_traffic_secret_data
               "c hs traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_server_handshake_traffic_secret
               data_s2n_tls13_label_server_handshake_traffic_secret
               data_s2n_tls13_label_server_handshake_traffic_secret_data
               "s hs traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_client_application_traffic_secret
               data_s2n_tls13_label_client_application_traffic_secret
               data_s2n_tls13_label_client_application_traffic_secret_data
               "c ap traffic" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_server_application_traffic_secret
               data_s2n_tls13_label_server_application_traffic_secret
               data_s2n_tls13_label_server_application_traffic_secret_data
               "s ap traffic" s /\
             s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_finished
               data_s2n_tls13_label_finished
               data_s2n_tls13_label_finished_data "finished" s /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_exporter_master_secret
               data_s2n_tls13_label_exporter_master_secret
               data_s2n_tls13_label_exporter_master_secret_data "exp master" s
               /\
             s2n_tls13_label_gcc13_O2 pc
               got_s2n_tls13_label_resumption_master_secret
               data_s2n_tls13_label_resumption_master_secret
               data_s2n_tls13_label_resumption_master_secret_data "res master"
               s /\
             read (memory :> bytes64 (word (pc + data_extract_methods + 8))) s
               = word (pc + s2n_extract_early_secret_for_schedule) /\
             read (memory :> bytes64 (word (pc + data_extract_methods + 24))) s
               = word (pc + s2n_extract_master_secret) /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__psk_params__chosen_psk))) s = word 0 /\
             s2n_tls13_empty_digests_gcc13_O2 H pc s /\
             s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
               data_s2n_tls13_label_derived_secret
               data_s2n_tls13_label_derived_secret_data "derived" s /\
             read (memory :> bytes (word (pc + data_zero_value_bytes),48)) s
               = 0 /\
             read (memory :> bytes64 (word (pc + data_extract_methods + 16)))
               s = word (pc + s2n_extract_handshake_secret) /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__security_policy_override))) s = override /\
             read (memory :> bytes64 (word_add config (word
               s2n_config__security_policy))) s = cpolicy /\
             read (memory :> bytes64 (word_add policy (word
               s2n_security_policy__ecc_preferences))) s = prefs /\
             read (memory :> bytes64 (word_add conn (word
               s2n_ecdhe_server_curve))) s = scurve /\
             read (memory :> bytes64 (word_add conn (word
               s2n_ecdhe_server_pkey))) s = spkey /\
             read (memory :> bytes64 (word_add conn (word
               s2n_ecdhe_client_curve))) s = ccurve /\
             read (memory :> bytes64 (word_add conn (word
               s2n_ecdhe_client_pkey))) s = cpkey /\
             read (memory :> bytes16 scurve) s = iana /\
             read (memory :> bytes64 (word_add conn (word
               s2n_pqss_ckss))) s = word 0 /\
             read (memory :> bytes32 (word_add conn (word
               s2n_pqss_ckss_sz))) s = word 0 /\
             read (memory :> bytes64 (word_add conn (word
               s2n_kss_pq_skg))) s = word 0 /\
             read (memory :> bytes64 (word_add conn (word
               s2n_kss_hpe_ecc))) s = word 0 /\
             read (memory :> bytes64 (word_add conn (word
               s2n_kss_hpe_pkey))) s = word 0 /\
             read (memory :> bytes64 (word_add conn (word
               s2n_pqss_cecc))) s = word 0 /\
             read (memory :> bytes64 (word_add conn (word
               s2n_pqss_cecc_pkey))) s = word 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_spub),24)) s
               = 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_spriv),24)) s
               = 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_sss),24)) s
               = 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_cpub),24)) s
               = 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_cpriv),24)) s
               = 0 /\
             read (memory :> bytes (word_add conn (word s2n_wak_css),24)) s
               = 0 /\
             read (memory :> bytes64 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__mem__data)))) s = ad /\
             read (memory :> bytes32 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__mem__size)))) s = asz /\
             read (memory :> bytes32 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__mem__allocated)))) s = aal /\
             read (memory :> bytes8 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__mem__growable)))) s = ag /\
             read (memory :> bytes32 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__len)))) s = word 0 /\
             read (memory :> bytes32 (word_add conn (word
               (s2n_connection__psk_params +
                s2n_psk_parameters__psk_list__element_size)))) s = es /\
             read (memory :> bytes64 (word (pc + got_s2n_ecc_curve_none))) s
               = word (pc + data_s2n_ecc_curve_none) /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_get1_EC_KEY)))
               s = gkf /\
             read (memory :> bytes64 (word (pc + got_EC_KEY_check_fips))) s
               = kff /\
             read (memory :> bytes64 (word (pc + got_EC_KEY_check_key))) s
               = kcf /\
             read (memory :> bytes64 (word (pc + got_EC_KEY_free))) s = eff /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_CTX_new))) s
               = cxf /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_derive_init)))
               s = kdf /\
             read (memory :> bytes64 (word (pc +
               got_EVP_PKEY_derive_set_peer))) s = spf /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_derive))) s
               = dvf /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_CTX_free))) s
               = cff /\
             read (memory :> bytes64 (word (pc + got_EVP_PKEY_free))) s
               = pff /\
             read (memory :> bytes8 (word (pc + data_s2n_fips_mode_enabled)))
               s = fips /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 8))) s =
               word (pc + s2n_evp_hash_init) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 24))) s =
               word (pc + s2n_evp_hash_digest) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 32))) s =
               word (pc + s2n_evp_hash_copy) /\
             read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 48))) s =
               word (pc + s2n_evp_hash_free) /\
             read (memory :> bytes (word (pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_new))) s = nwf
               /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_free))) s =
               fcf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestInit_ex))) s =
               dif /\
             read (memory :> bytes64 (word (pc + 1048032))) s = szf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
             read (memory :> bytes64 (word (pc + got_EVP_DigestFinalXOF))) s =
               xff /\
             read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
             read (memory :> bytes64 (word (pc + got_memmove))) s = mmf /\
             read (memory :> bytes8 conn) s = qflags /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secret_cb))) s = scb /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__secret_cb_context))) s = sctx /\
             read (memory :> bytes64 (word_add conn (word
               s2n_connection__config))) s = config /\
             read (memory :> bytelist (word_add conn (word
               s2n_connection__client_hello__random),32)) s = cr /\
             (~(config = word 0) ==> read (memory :> bytes8 config) s = fflags
               /\ read (memory :> bytes64 (word_add config (word 392))) s =
               kcb /\ read (memory :> bytes64 (word_add config (word 400))) s
               = kctx) /\
             read (memory :> bytes8 (word (pc + data_s2n_in_unit_test_value)))
               s = u /\
             read (memory :> bytes64 (word (pc + got_malloc))) s = fm /\
             read (memory :> bytes64 (word (pc + got_free))) s = ff /\
             read (memory :> bytes64 (word (pc + data_s2n_mem_malloc_cb))) s =
               word (pc + s2n_mem_malloc_no_mlock_impl) /\
             read (memory :> bytes64 (word (pc + data_s2n_mem_free_cb))) s =
               word (pc + s2n_mem_free_no_mlock_impl) /\
             read (memory :> bytes8 (word (pc + data_initialized))) s = word 1
               /\
             heap_repr h s /\
             ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
        (\s.
             (read PC s = word (pc + s2n_negotiate_impl + 308) /\
              read X0 s = word 0 /\
              (? m1.
                  s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                    (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m1 /\
                  (? r. s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
                     T (val alg) rq bss d wa wr ka kl) r s)) /\
              (? h'. heap_repr h' s /\ live h' = live h) /\
              ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__out__read_cursor))) s = word 0 /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__out__write_cursor))) s = word 0 /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__out__high_water_mark))) s = word 0 /\
              read (memory :> bytes8 (word_add conn (word
                s2n_connection__out__alloced))) s = word_and ofl (word 0xfb) /\
              read (memory :> bytelist (obdata,val ohwm)) s = REPLICATE
                (val ohwm) (word 0x77) /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__handshake__io__read_cursor))) s = word 0 /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__handshake__io__write_cursor))) s = word 0 /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__handshake__io__high_water_mark))) s = word 0 /\
              read (memory :> bytes8 (word_add conn (word
                s2n_connection__handshake__io__alloced))) s = word_and flb
                (word 0xfb) /\
              read (memory :> bytelist (iodata,val hwm)) s = REPLICATE
                (val hwm) (word 0x77) /\
              s2n_hfr_q Q (s2n_hfr_fin_hashes pc mds mdr hs ctx
                T (val alg) rq bss d wa wr ka kl) (word 0) s /\
              s2n_tsu_secrets_gcc13_O2 H conn (val alg) 2 sb2 ms1 s /\
              read (memory :> bytes64 (word_add conn (word
                s2n_wak_sekey))) s = word 0 /\
              read (memory :> bytes64 (word_add conn (word
                s2n_wak_cekey))) s = word 0 /\
              read (memory :> bytes64 (word_add conn (word
                s2n_wak_skkey))) s = word 0 /\
              read (memory :> bytes64 (word_add conn (word
                s2n_wak_ckkey))) s = word 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_spub),24)) s
                = 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_spriv),24)) s
                = 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_sss),24)) s
                = 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_cpub),24)) s
                = 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_cpriv),24)) s
                = 0 /\
              read (memory :> bytes (word_add conn (word s2n_wak_css),24)) s
                = 0 /\
              read (memory :> bytes32 (word_add conn (word
                s2n_connection__handshake__message_number))) s = word
                (s2n_advance_message_next_gcc13_O2 sm cmode (val htype)
                (val mn))) \/
             (read PC s = word (pc + s2n_negotiate_impl + 1040) /\
              (read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                 s = word S2N_ERR_HASH_UPDATE_FAILED \/
               read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                 s = word S2N_ERR_NULL) /\
              (? h'. heap_repr h' s /\ live h' = live h) /\
              ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)) \/
             ((read PC s = word (pc + s2n_negotiate_impl + 1012) \/
               read PC s = word (pc + s2n_negotiate_impl + 1024)) /\
              bit 31 (read X0 s) /\
              (? h'. heap_repr h' s /\ live h' = live h) /\
              ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)))
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X30] ,,
         MAYCHANGE
               [memory :> bytes (word_sub stackpointer (word (sk + 2080)),sk +
                 2048);
                memory :> bytes (hs,392);
                  memory :> bytes (word_add conn (word
                  (s2n_connection__out + 24)),13);
                memory :> bytes (obdata,val ohwm);
                  memory :> bytes (word_add conn (word
                  (s2n_connection__handshake__io + 24)),13);
                memory :> bytes (iodata,val hwm); memory :> bytes (ka,kl);
                memory :> bytes (tlsb,libs2n_tls_size);
                  memory :> bytes (word_add hs (word 392),48);
                memory :> bytes (word_add hs (word 440),24);
                  memory :> bytes (word_add conn (word
                  s2n_tls13_secret_extract),48);
                memory :> bytes (word_add conn (word
                  s2n_connection__secrets__extract_secret_type),4);
                  memory :> bytes (word_add conn (word
                  s2n_tls13_secret_client_hs),48);
                memory :> bytes (word_add conn (word
                  s2n_tls13_secret_server_hs),48);
                  memory :> bytes (word_add conn (word
                  s2n_connection__handshake__client_finished),48);
                memory :> bytes (word_add conn (word
                  s2n_connection__handshake__server_finished),48);
                  memory :> bytes (word_add conn (word
                  s2n_connection__handshake__finished_len),1);
                memory :> bytes (fr,frl);
                  memory :> bytes (word_add conn (word s2n_wak_sekey),8);
                memory :> bytes (word_add conn (word s2n_wak_cekey),8);
                  memory :> bytes (word_add conn (word s2n_wak_skkey),8);
                memory :> bytes (word_add conn (word s2n_wak_ckkey),8);
                  memory :> bytes (word_add conn (word s2n_wak_spub),24);
                memory :> bytes (word_add conn (word s2n_wak_spriv),24);
                  memory :> bytes (word_add conn (word s2n_wak_sss),24);
                memory :> bytes (word_add conn (word s2n_wak_cpub),24);
                  memory :> bytes (word_add conn (word s2n_wak_cpriv),24);
                memory :> bytes (word_add conn (word s2n_wak_css),24);
                  memory :> bytes (word_add conn (word
                  s2n_connection__handshake__message_number),4);
                memory :> bytes (eloc,4)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r)
                 (APPEND regions ws)))`;;

let () = if frees S2N_L972_GLUE2_STMT <> []
         then failwith "S2N_L972_GLUE2_STMT: free variables";;

let S2N_L972_GLUE2 = assume_spec S2N_L972_GLUE2_STMT;;
