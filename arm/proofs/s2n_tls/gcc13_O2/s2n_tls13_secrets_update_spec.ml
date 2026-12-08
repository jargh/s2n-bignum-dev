(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_secrets_update(conn) in the image computes the secrets of the   *)
(* TLS 1.3 key schedule (RFC 8446, 7.1) that the current handshake message   *)
(* of the struct s2n_connection at conn makes available. If the protocol     *)
(* version of the connection, as s2n_connection_get_protocol_version(conn)   *)
(* computes it (see its spec file), is at most TLS 1.2 (33) the result is 0  *)
(* and nothing else happens. Otherwise (the statement assumes conn, its      *)
(* crypto parameters sec and cipher suite cs and its configuration config    *)
(* not NULL, as it assumes the handshake hashes hs are not NULL) the message *)
(* type msg of the current message is                                        *)
(* s2n_conn_get_current_message_type(conn) (see its spec file) and, for each *)
(* type, s2n_calculate_transcript_digest(conn) first computes the            *)
(* Transcript-Hash of the messages so far into the handshake hashes, with    *)
(* the PRF alg of cs (alg 4 or 5, TLS 1.3's SHA-256 and SHA-384), then the   *)
(* secrets are derived into blobs that the function builds in its frame at   *)
(* the secrets of the connection, of the length hl of the digests of alg     *)
(* from s2n_hmac_digest_size (0 if that fails):                              *)
(*                                                                           *)
(*  - CLIENT_HELLO, when early data is requested or accepted (the 32-bit     *)
(*    state eds at s2n_connection__early_data_state is 1 or 3; the code      *)
(*    tests the value with bit 1 cleared against 1): the client early        *)
(*    traffic secret, s2n_tls13_derive_secret(conn, 1, S2N_CLIENT, blob);    *)
(*  - SERVER_HELLO: the client and server handshake traffic secrets,         *)
(*    s2n_tls13_derive_secret(conn, 2, mode, blob) for the modes             *)
(*    S2N_CLIENT and S2N_SERVER;                                             *)
(*  - SERVER_FINISHED: the client and server application traffic secrets,    *)
(*    s2n_tls13_derive_secret(conn, 3, mode, blob) for the two modes, and    *)
(*    the exporter master secret, s2n_derive_exporter_master_secret(conn,    *)
(*    blob);                                                                 *)
(*  - CLIENT_FINISHED: the resumption master secret,                         *)
(*    s2n_derive_resumption_master_secret(conn);                             *)
(*  - any other message: nothing, and the result is 0.                       *)
(*                                                                           *)
(* The result is -1 as soon as a call fails or returns non-zero in w0, and 0 *)
(* otherwise. In s2n_tls13_derive_secret the first call of SERVER_HELLO and  *)
(* SERVER_FINISHED (and the one of CLIENT_HELLO) also brings the extract     *)
(* secret (s2n_connection__secrets__extract_secret_type,                     *)
(* s2n_tls13_secret_extract) up to the type of the secret, with the          *)
(* Handshake Secret (the key exchange, which wipes the key shares and the    *)
(* secrets of the pre-shared keys) and the Master Secret: so the statement   *)
(* is the one of s2n_tls13_derive_secret_ext_spec.ml, which assumes the      *)
(* extraction steps of s2n_tls13_extract_secret_spec.ml. With stype the type *)
(* of the secrets of the message (s2n_tsu_stype_gcc13_O2: 1, 2, 3, or 0 when *)
(* none is derived), est the type of the extract secret at the start and sb  *)
(* its hl bytes, sb2 (s2n_tdx_secret_gcc13_O2, with the pre-shared key's     *)
(* early secret eb and the shared secret ss) is the extract secret           *)
(* afterwards: on success (0) it is the extract secret, of type stype, the   *)
(* secrets are Derive-Secret(sb2, label, ms), s2n_tsu_ds_gcc13_O2 below, for *)
(* the messages ms whose Transcript-Hash the hashes cache (tls_transcript (H *)
(* alg) ms is what the state of alg has absorbed), with the labels of RFC    *)
(* 8446, 7.1 ("c e traffic", "c hs traffic", "s hs traffic", "c ap traffic", *)
(* "s ap traffic" and "exp master"), the Finished fields of the handshake    *)
(* traffic secrets are the finished_key of RFC 8446, 4.4.4                   *)
(* (s2n_tsu_fk_gcc13_O2) and the resumption master secret of                 *)
(* CLIENT_FINISHED, from the extract secret sb (it must be of type 3), is    *)
(* Derive-Secret(sb, "res master", ms). An extract secret of a type above    *)
(* stype fails (the result is -1).                                           *)
(*                                                                           *)
(* When the Handshake Secret is extracted (est below 2 and stype 2 or 3),    *)
(* the allocator ends with the blocks that remain, the key shares and the    *)
(* secrets of the pre-shared keys are wiped, and AWS-LC's region changes as  *)
(* s2n_ehs_frame_gcc13_O2 of s2n_extract_handshake_secret_spec.ml says       *)
(* (s2n_tsu_hframe_gcc13_O2 below, which also lets the workspace of the      *)
(* handshake hashes change); otherwise the allocator keeps its live blocks   *)
(* with their contents, and AWS-LC's contexts other than the workspace and   *)
(* its other objects keep their relations and values                         *)
(* (s2n_handshake_hashes_frame_gcc13_O2). The statement assumes, besides the *)
(* contracts and the memory layout of the callees, that the handshake hashes *)
(* are as s2n_calculate_transcript_digest assumes (the digest of the         *)
(* transcript and the connection apart from the owned regions that the       *)
(* extraction may change), and for TLS 1.3 only: for a version up to TLS 1.2 *)
(* it assumes nothing but that conn is not NULL, and writes only the 80      *)
(* bytes of its frame. The function uses 80 bytes of stack for its frame,    *)
(* and its callees 1968 + sk below it. The frame depends on the type of the  *)
(* secrets and lists only what that type may write: its secrets and Finished *)
(* fields, the extract secret and its type, the digest cache and the         *)
(* workspace of the handshake hashes, AWS-LC's region, the thread-local      *)
(* block and, for the types 1 to 3, the regions of the callbacks and the     *)
(* allocator, so that a caller keeps the secrets of the earlier messages.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_transcript_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_secret_ext_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_exporter_master_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_resumption_master_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_secrets_update"; "s2n_connection_get_protocol_version";
   "s2n_conn_get_current_message_type"; "s2n_calculate_transcript_digest";
   "s2n_hmac_digest_size_fn"; "s2n_tls13_derive_secret";
   "s2n_derive_exporter_master_secret";
   "s2n_derive_resumption_master_secret";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "s2n_connection__mode";
   "s2n_connection__early_data_state";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_client_early";
   "s2n_tls13_secret_client_hs"; "s2n_tls13_secret_server_hs";
   "s2n_tls13_secret_client_app"; "s2n_tls13_secret_server_app";
   "s2n_tls13_secret_resumption"; "s2n_tls13_secret_exporter";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__finished_len";
   "s2n_handshake_hashes__transcript_hash_digest";
   "s2n_handshake_hashes__hash_workspace"; "s2n_handshake_hashes_size";
   "s2n_wak_sekey"; "s2n_wak_cekey"; "s2n_wak_skkey"; "s2n_wak_ckkey";
   "s2n_wak_spub"; "s2n_wak_spriv"; "s2n_wak_sss"; "s2n_wak_cpub";
   "s2n_wak_cpriv"; "s2n_wak_css"; "CLIENT_HELLO"; "SERVER_HELLO";
   "SERVER_FINISHED"; "CLIENT_FINISHED";
   "got_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_exporter_master_secret_data";
   "got_s2n_tls13_label_resumption_master_secret";
   "data_s2n_tls13_label_resumption_master_secret";
   "data_s2n_tls13_label_resumption_master_secret_data"];;

(* ------------------------------------------------------------------------- *)
(* The type of the secrets that a message derives (1 for CLIENT_HELLO with   *)
(* early data requested or accepted, 2 for SERVER_HELLO, 3 for               *)
(* SERVER_FINISHED, 0 for the other messages), Derive-Secret and the         *)
(* finished_key of RFC 8446, 4.4.4 of a secret with a label (as in           *)
(* s2n_tls13_derive_secret_spec.ml), and the change of AWS-LC's region by    *)
(* the Handshake Secret step (s2n_ehs_frame_gcc13_O2 with the digest         *)
(* context w, the workspace of the handshake hashes, exempt as well).        *)
(* ------------------------------------------------------------------------- *)

let s2n_tsu_stype_gcc13_O2 = new_definition
 `s2n_tsu_stype_gcc13_O2 (msg:num) (eds:num) =
    if msg = CLIENT_HELLO /\ (eds = 1 \/ eds = 3) then 1
    else if msg = SERVER_HELLO then 2
    else if msg = SERVER_FINISHED then 3
    else 0`;;

let s2n_tsu_ds_gcc13_O2 = new_definition
 `s2n_tsu_ds_gcc13_O2 (H:num->byte list->byte list) alg (sb:byte list)
                      (label:string) (ms:(byte list)list) =
    tls_derive_secret (s2n_hmac_hash_gcc13_O2 H alg)
      (s2n_hmac_block_gcc13_O2 alg) (EL alg s2n_hmac_digest_sizes_gcc13_O2)
      sb (tls_ascii label) ms`;;

let s2n_tsu_fk_gcc13_O2 = new_definition
 `s2n_tsu_fk_gcc13_O2 (H:num->byte list->byte list) alg (sb:byte list)
                      (label:string) (ms:(byte list)list) =
    tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H alg)
      (s2n_hmac_block_gcc13_O2 alg) (EL alg s2n_hmac_digest_sizes_gcc13_O2)
      (s2n_tsu_ds_gcc13_O2 H alg sb label ms) (tls_ascii "finished") []
      (EL alg s2n_hmac_digest_sizes_gcc13_O2)`;;

let s2n_tsu_secrets_gcc13_O2 = new_definition
 `s2n_tsu_secrets_gcc13_O2 (H:num->byte list->byte list) (conn:int64) alg
    (stype:num) (sb2:byte list) (ms:(byte list)list) (s:armstate) <=>
    read (memory :> bytes32(word_add conn
           (word s2n_connection__secrets__extract_secret_type))) s =
    (word stype:int32) /\
    read (memory :> bytelist(word_add conn (word s2n_tls13_secret_extract),
           EL alg s2n_hmac_digest_sizes_gcc13_O2)) s = sb2 /\
    (stype = 1
     ==> read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_client_early),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "c e traffic" ms) /\
    (stype = 2
     ==> read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_client_hs),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "c hs traffic" ms /\
         read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_server_hs),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "s hs traffic" ms /\
         read (memory :> bytes8(word_add conn
                (word s2n_connection__handshake__finished_len))) s =
         word(EL alg s2n_hmac_digest_sizes_gcc13_O2) /\
         read (memory :> bytelist(word_add conn
                (word s2n_connection__handshake__client_finished),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_fk_gcc13_O2 H alg sb2 "c hs traffic" ms /\
         read (memory :> bytelist(word_add conn
                (word s2n_connection__handshake__server_finished),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_fk_gcc13_O2 H alg sb2 "s hs traffic" ms) /\
    (stype = 3
     ==> read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_client_app),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "c ap traffic" ms /\
         read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_server_app),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "s ap traffic" ms /\
         read (memory :> bytelist(word_add conn
                (word s2n_tls13_secret_exporter),
                EL alg s2n_hmac_digest_sizes_gcc13_O2)) s =
         s2n_tsu_ds_gcc13_O2 H alg sb2 "exp master" ms)`;;

let s2n_tsu_hframe_gcc13_O2 = new_definition
 `s2n_tsu_hframe_gcc13_O2 (mdr:num->int64->num->byte list->bool)
      (kv:num->int64->kex_obj option) (rest:num->K) m (w:int64)
      (ks:int64 list) m' <=>
    (!q a bs. ~(q = w) /\ ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs) /\
    (!q. ~(q = word 0) /\ ~MEM q ks ==> kv m' q = kv m q) /\
    ALL (\q. ~(q = word 0) ==> kv m' q = NONE) ks /\
    rest m' = rest m`;;

(* --------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* --------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual cmode cv sv (stype:int32) sec cs alg est hs sb sb2 ms
   (ctx:num->int64) (bss:num->byte list) wa wr sm htype mn hs12 fl fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   qflags scb sctx config fflags u kcb kctx cr h cont regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff fr frl
   eds psk palg edata esize eb override cpolicy prefs scurve spkey
   ccurve cpkey own peer iana g k pp kssd kssz kss kg kem curve kfirst ksl
   spcurve spk cpcurve cpk spiana cpiana pcurve hown qcurve hpeer piana
   qiana hg hk hpp b1 b2 b3 b4 b5 b6 ad asz aal ag len es ss gkf kff kcf
   eff cxf kdf spf dvf cff pff
   (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K)
   (dh:num->num->byte list->byte list).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; conn,s2n_connection_size] /\
     (33 < val(s2n_connection_protocol_version_gcc13_O2 actual cmode cv sv)
      ==> ~(config = word 0) /\
          tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
          evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
          evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
          evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
          evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
          allocator_model regions align heap_repr live alloc free /\
          s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align
            heap_repr live alloc free fm ff sk tga msf mmf tlsb ea el ev fr
            frl /\
          (~(scb = word 0)
           ==> !t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr
                       frl t b) /\
          (~(kcb = word 0)
           ==> !l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl
                     l) /\
          (val alg = 4 \/ val alg = 5) /\
          HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
          ~bit 0 fips /\ val htype < 256 /\ val mn < 32 /\
          ~(sec = word 0) /\ ~(cs = word 0) /\ ~(hs = word 0) /\
          val est <= 3 /\
          sk + 2048 <= 2 EXP 64 /\
          val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
          bss (val alg) = tls_transcript (H (val alg)) ms /\
          val stype =
          s2n_tsu_stype_gcc13_O2
            (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))
            (val eds) /\
          s2n_tdx_secret_gcc13_O2 H (val alg) (val est) (val stype) sb
            (psk = word 0) eb ss = sb2 /\
          ALL (nonoverlapping (ka,kl))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el] /\
          ALL (nonoverlapping (tlsb,libs2n_tls_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; ka,kl] /\
          ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
              [word 0,1] /\
          ALL (nonoverlapping (word_sub (word_sub stackpointer (word 80))
                                 (word(sk + 1968)),sk + 1968))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
               conn,s2n_connection_size; sec,8;
               word_add cs (word s2n_cipher_suite__prf_alg),4;
               hs,s2n_handshake_hashes_size; fr,frl] /\
          ALL (nonoverlapping (word_sub stackpointer (word 80),80))
              [word 0,1; tlsb,libs2n_tls_size; ea,el; ka,kl;
               word(pc + libs2n_data),libs2n_data_size; sec,8;
               word_add cs (word s2n_cipher_suite__prf_alg),4;
               hs,s2n_handshake_hashes_size; fr,frl;
               word_sub (word_sub stackpointer (word 80))
                 (word(sk + 1968)),sk + 1968] /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
               word_add cs (word s2n_cipher_suite__prf_alg),4;
               hs,s2n_handshake_hashes_size; fr,frl] /\
          ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
               word_add cs (word s2n_cipher_suite__prf_alg),4; fr,frl] /\
          ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
          ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),
                               4))
              [tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
          ALL (nonoverlapping (fr,frl))
              [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
               ea,el; tlsb,libs2n_tls_size; ka,kl] /\
          ALLPAIRS nonoverlapping
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size;
            word_sub (word_sub stackpointer (word 80))
              (word(sk + 1968)),sk + 1968;
            word_sub stackpointer (word 80),80;
            fr,frl; ka,kl; conn,s2n_connection_size; sec,8;
            word_add cs (word s2n_cipher_suite__prf_alg),4;
            hs,s2n_handshake_hashes_size]
           regions /\
          ALL (nonoverlapping (config,s2n_config_size))
              [word_sub (word_sub stackpointer (word 80))
                 (word(sk + 1968)),sk + 1968;
               word_sub stackpointer (word 80),80;
               tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
               hs,s2n_handshake_hashes_size; fr,frl] /\
          ALL (nonoverlapping (config,s2n_config_size)) regions /\
     (val est < val stype
      ==> ~(cmode = word S2N_CLIENT /\ eds = word 1) /\
          (val est = 0 /\ ~(psk = word 0)
           ==> val esize = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) /\
     (val est < val stype /\ ~(psk = word 0)
      ==> val esize <= 48 /\ (~(esize = word 0) ==> ~(edata = word 0)) /\
          ALL (nonoverlapping (word_sub (word_sub stackpointer (word 80))
            (word(sk + 1968)),sk + 1968))
            [psk,s2n_psk_size; edata,val esize] /\
          ALL (nonoverlapping (edata,val esize))
            [tlsb,libs2n_tls_size; ka,kl]) /\
     (val est < val stype /\ ~(psk = word 0)
      ==> ALL (nonoverlapping (psk,s2n_psk_size))
            [word_sub stackpointer (word 80),80;
             hs,s2n_handshake_hashes_size; tlsb,libs2n_tls_size; ka,kl] /\
          ALL (nonoverlapping (edata,val esize))
            [word_sub stackpointer (word 80),80;
             hs,s2n_handshake_hashes_size]) /\
     (val est < 2 /\ 2 <= val stype
      ==> malloc_contract fm ea el ev sk regions heap_repr live alloc /\
          free_contract ff ea el ev sk regions heap_repr live free /\
          evp_pkey_get1_ec_key_contract gkf ea el ev sk ka kl kv ko2 /\
          ec_key_check_contract kff ea el ev sk ka kl kv ko2 /\
          ec_key_check_contract kcf ea el ev sk ka kl kv ko2 /\
          ec_key_free_contract eff ea el ev sk ka kl kv ko2 /\
          evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko2 /\
          evp_pkey_ctx_init_contract kdf ea el ev sk ka kl kv ko2 /\
          evp_pkey_derive_set_peer_contract spf ea el ev sk ka kl kv ko2 /\
          evp_pkey_derive_contract dvf ea el ev sk ka kl kv ko2 dh /\
          evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko2 /\
          evp_pkey_free_contract pff ea el ev sk ka kl kv ko2 /\
          s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
          own = (if cmode = word 1 then cpkey else spkey) /\
          peer = (if cmode = word 1 then spkey else cpkey) /\
          (~(own = word 0) /\ ~(peer = word 0)
           ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
               kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
          pcurve = (if cmode = word 1 then cpcurve else spcurve) /\
          hown = (if cmode = word 1 then cpk else spk) /\
          qcurve = (if cmode = word 1 then spcurve else cpcurve) /\
          hpeer = (if cmode = word 1 then spk else cpk) /\
          piana = (if cmode = word 1 then cpiana else spiana) /\
          qiana = (if cmode = word 1 then spiana else cpiana) /\
          (~(hown = word 0) /\ ~(hpeer = word 0)
           ==> kv m hown = SOME(Kex_pkey(Evp_pkey_pair hg hk)) /\
               kv m hpeer = SOME(Kex_pkey(Evp_pkey_public hg hpp))) /\
          (~(curve = word(pc + data_s2n_ecc_curve_none))
           ==> LENGTH(dh hg hk hpp) + val kssz < 2 EXP 32) /\
          s2n_tcss_secret_gcc13_O2 (kg = word 0) (dh g k pp)
            (s2n_pqss_secret_gcc13_O2
               (curve = word(pc + data_s2n_ecc_curve_none))
               (bit 0 kfirst) kss (dh hg hk hpp)) = ss /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub (word_sub stackpointer (word 80)) (word(sk +
                  1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy
                            else override),
                           s2n_security_policy_size))
                     [word_sub (word_sub stackpointer (word 80)) (word(sk +
                       1968)),sk + 1968;
                      tlsb,libs2n_tls_size; ka,kl;
                      conn,s2n_connection_size])) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub (word_sub stackpointer (word 80)) (word(sk +
                  1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub (word_sub stackpointer (word 80)) (word(sk +
                   1968)),sk + 1968;
                 conn,s2n_connection_size] /\
               (~(kem = word 0)
                ==> ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     regions /\
                    ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     [tlsb,libs2n_tls_size; ka,kl;
                      word_sub (word_sub stackpointer (word 80)) (word(sk +
                        1968)),sk + 1968; conn,s2n_connection_size])) /\
          (~(spcurve = word 0)
           ==> ALL (nonoverlapping (spcurve,2))
                [word_sub (word_sub stackpointer (word 80)) (word(sk +
                  1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(cpcurve = word 0)
           ==> ALL (nonoverlapping (cpcurve,2))
                [word_sub (word_sub stackpointer (word 80)) (word(sk +
                  1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> ALL (nonoverlapping
                     ((if override = word 0 then cpolicy
                       else override),
                      s2n_security_policy_size))
                [word_sub stackpointer (word 80),80;
                 hs,s2n_handshake_hashes_size]) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub stackpointer (word 80),80;
                 hs,s2n_handshake_hashes_size]) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size))
                [word_sub stackpointer (word 80),80;
                 hs,s2n_handshake_hashes_size] /\
               (~(kem = word 0)
                ==> ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     [word_sub stackpointer (word 80),80;
                      hs,s2n_handshake_hashes_size])) /\
          (~(spcurve = word 0)
           ==> ALL (nonoverlapping (spcurve,2))
                [word_sub stackpointer (word 80),80;
                 hs,s2n_handshake_hashes_size]) /\
          (~(cpcurve = word 0)
           ==> ALL (nonoverlapping (cpcurve,2))
                [word_sub stackpointer (word 80),80;
                 hs,s2n_handshake_hashes_size]) /\
          s2n_evp_keys_freeable kv m [spkey; cpkey; spk; cpk] /\
          ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5; b6] /\
          s2n_blobs_distinct [b1; b2; b3; b4; b5; b6] /\
          (~(len = word 0)
           ==> ~(es = word 0) /\ s2n_psk_size <= val es /\
               val len * val es <= val asz /\ val asz <= val aal /\
               (~(asz = word 0) ==> bit 0 ag) /\ ~(ad = word 0) /\
               MEM (ad,val aal) (live h) /\
               ~MEM ad (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6]) /\
               ALL (s2n_blob_freeable (live h))
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               s2n_blobs_distinct
                (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
               ALL (\v. ~(s2n_blobv_data v = ad) /\
                        (s2n_blobv_data v = word 0 \/
                         ~MEM (s2n_blobv_data v)
                              (MAP s2n_blobv_data
                                [b1; b2; b3; b4; b5; b6])))
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_secrets_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               actual /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = cmode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv /\
               (33 < val(s2n_connection_protocol_version_gcc13_O2
                          actual cmode cv sv)
                ==>
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__finished_len))) s =
               fl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 16))) s =
               word(pc + s2n_derive_client_early_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 24))) s =
               word(pc + s2n_derive_client_early_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 32))) s =
               word(pc + s2n_derive_server_handshake_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 40))) s =
               word(pc + s2n_derive_client_handshake_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 48))) s =
               word(pc + s2n_derive_server_application_traffic_secret) /\
               read (memory :> bytes64
                      (word(pc + data_derive_methods + 56))) s =
               word(pc + s2n_derive_client_application_traffic_secret) /\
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
                 data_s2n_tls13_label_exporter_master_secret_data
                 "exp master" s /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_resumption_master_secret
                 data_s2n_tls13_label_resumption_master_secret
                 data_s2n_tls13_label_resumption_master_secret_data
                 "res master" s /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               read (memory :> bytes8 conn) s = qflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb))) s = scb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb_context))) s = sctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__client_hello__random),32)) s =
               cr /\
               (~(config = word 0)
                ==> read (memory :> bytes8 config) s = fflags /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_cb))) s = kcb /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_ctx))) s = kctx) /\
               read (memory :> bytes8(word(pc + data_s2n_in_unit_test_value)))
                    s = u /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               (val est < val stype
                ==> read (memory :> bytes64
                           (word(pc + data_extract_methods + 8))) s =
                    word(pc + s2n_extract_early_secret_for_schedule) /\
                    read (memory :> bytes64
                           (word(pc + data_extract_methods + 24))) s =
                    word(pc + s2n_extract_master_secret) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk)))
                         s = psk /\
                    (~(psk = word 0)
                     ==> read (memory :> bytes32(word_add psk
                                (word s2n_psk__hmac_alg))) s = palg /\
                         read (memory :> bytes64(word_add psk
                                (word s2n_psk__early_secret__data))) s =
                         edata /\
                         read (memory :> bytes32(word_add psk
                                (word s2n_psk__early_secret__size))) s =
                         esize /\
                         read (memory :> bytelist(edata,val esize)) s =
                         eb) /\
                    s2n_tls13_empty_digests_gcc13_O2 H pc s /\
                    s2n_tls13_label_gcc13_O2 pc
                      got_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret_data "derived" s /\
                    read (memory :> bytes(word(pc + data_zero_value_bytes),
                                          48)) s = 0) /\
               (val est < 2 /\ 2 <= val stype
                ==> read (memory :> bytes64
                           (word(pc + data_extract_methods + 16))) s =
                    word(pc + s2n_extract_handshake_secret) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__ecc_preferences)))
                                    s = prefs)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = scurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_pkey))) s = spkey /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_curve))) s = ccurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_pkey))) s = cpkey /\
                    (~(scurve = word 0)
                     ==> read (memory :> bytes16 scurve) s = iana) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_ckss))) s = kssd /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_pqss_ckss_sz))) s = kssz /\
                    (~(kssd = word 0)
                     ==> read (memory :> bytelist(kssd,val kssz)) s = kss) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_pq_skg))) s = kg /\
                    (~(kg = word 0)
                     ==> read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__kem))) s = kem /\
                         read (memory :> bytes64(word_add kg
                                (word s2n_kem_group__curve))) s = curve /\
                         read (memory :> bytes8(word_add kg
                                (word s2n_kem_group__send_kem_first))) s =
                         kfirst /\
                         (~(kem = word 0)
                          ==> read (memory :> bytes16(word_add kem
                                     (word s2n_kem__shared_secret_key_length)))
                                   s = ksl)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_ecc))) s = spcurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_kss_hpe_pkey))) s = spk /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_cecc))) s = cpcurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_pqss_cecc_pkey))) s = cpk /\
                    (~(spcurve = word 0)
                     ==> read (memory :> bytes16 spcurve) s = spiana) /\
                    (~(cpcurve = word 0)
                     ==> read (memory :> bytes16 cpcurve) s = cpiana) /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spub),
                                          24)) s = b1 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spriv),
                                          24)) s = b2 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_sss),
                                          24)) s = b3 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpub),
                                          24)) s = b4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpriv),
                                          24)) s = b5 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_css),
                                          24)) s = b6 /\
                    read (memory :> bytes64(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__data)))) s =
                    ad /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__size)))) s =
                    asz /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__allocated))))
                         s = aal /\
                    read (memory :> bytes8(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__growable))))
                         s = ag /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__len)))) s = len /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__element_size))))
                         s = es /\
                    read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none)))
                         s = word(pc + data_s2n_ecc_curve_none) /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_check_fips)))
                         s = kff /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_check_key)))
                         s = kcf /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_free))) s =
                    eff /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new)))
                         s = cxf /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_derive_init))) s = kdf /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_derive_set_peer))) s =
                    spf /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_derive)))
                         s = dvf /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free)))
                         s = cff /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
                    pff) /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)))
          (\s. read PC s = returnaddress /\
               (if 33 < val(s2n_connection_protocol_version_gcc13_O2
                             actual cmode cv sv)
                then
                  (if val est < 2 /\ 2 <= val stype then
                     ?m' h'.
                       read (memory :> bytes(ka,kl)) s = m' /\
                       heap_repr h' s /\
                       (s2n_tsu_hframe_gcc13_O2 mdr kv rest m (ctx 0)
                          [spkey; cpkey; spk; cpk] m' /\
                        s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
                        live h' =
                        s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                          (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))
                          (live h) /\
                        ALL (\blk. read (memory :> bytes blk) s =
                                   (if blk = (ad,val aal)
                                    then s2n_pw_wiped (cont blk) (val es)
                                                      (val len)
                                    else cont blk))
                            (live h') \/
                        s2n_tsu_hframe_gcc13_O2 mdr kv rest m (ctx 0) [] m' /\
                        live h' = live h /\
                        ALL (\blk. read (memory :> bytes blk) s = cont blk)
                            (live h) /\
                        read X0 s = word 0xffffffff)
                   else
                     (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                           s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                             [ctx 0; word 0] m') /\
                     (?h'. heap_repr h' s /\ live h' = live h) /\
                     ALL (\blk. read (memory :> bytes blk) s = cont blk)
                         (live h)) /\
                  (if val stype = 0 then
                     (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                           (val mn) = CLIENT_FINISHED
                      then
                        read X0 s = word 0 /\ est = word 3 /\
                        read (memory :> bytelist
                               (word_add conn
                                 (word s2n_tls13_secret_resumption),
                                EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                             s =
                        s2n_tsu_ds_gcc13_O2 H (val alg) sb "res master" ms \/
                        read X0 s = word 0xffffffff
                      else read X0 s = word 0)
                   else
                     (val stype < val est ==> read X0 s = word 0xffffffff) /\
                     (read X0 s = word 0 /\
                      s2n_tsu_secrets_gcc13_O2 H conn (val alg) (val stype)
                        sb2 ms s \/
                      read X0 s = word 0xffffffff))
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if 33 < val(s2n_connection_protocol_version_gcc13_O2
                         actual cmode cv sv) /\
               (~(val stype = 0) \/
                s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
                CLIENT_FINISHED)
            then
             (if val stype = 0 then
               MAYCHANGE (MAP (\r. memory :> bytes r)
                 [word_sub stackpointer (word(sk + 2048)),sk + 2048;
                  word_add hs (word
                    s2n_handshake_hashes__transcript_hash_digest),48;
                  word_add hs (word s2n_handshake_hashes__hash_workspace),24;
                  word_add conn (word s2n_tls13_secret_resumption),48;
                  ka,kl;
                  tlsb,libs2n_tls_size])
              else if val stype = 1 then
               MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
                 2048)),sk + 2048);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__transcript_hash_digest),48);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__hash_workspace),24);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_extract),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__secrets__extract_secret_type),4);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_client_early),48);
                          memory :> bytes(ka,kl);
                          memory :> bytes(tlsb,libs2n_tls_size);
                          memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)
              else if val stype = 2 then
               (if val est < 2 then
                 MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
                   2048)),sk + 2048);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__transcript_hash_digest),48);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__hash_workspace),24);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_extract),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__secrets__extract_secret_type),4);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_client_hs),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_server_hs),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__client_finished),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__server_finished),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__finished_len),1);
                          memory :> bytes(ka,kl);
                          memory :> bytes(tlsb,libs2n_tls_size);
                          memory :> bytes(fr,frl);
                          memory :> bytes(word_add conn (word
                            s2n_wak_sekey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cekey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_skkey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_ckkey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_spub),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_spriv),24);
                          memory :> bytes(word_add conn (word s2n_wak_sss),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cpub),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cpriv),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_css),24)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)
                else
                 MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
                   2048)),sk + 2048);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__transcript_hash_digest),48);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__hash_workspace),24);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_extract),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__secrets__extract_secret_type),4);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_client_hs),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_server_hs),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__client_finished),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__server_finished),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__handshake__finished_len),1);
                          memory :> bytes(ka,kl);
                          memory :> bytes(tlsb,libs2n_tls_size);
                          memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions))
              else
               (if val est < 2 then
                 MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
                   2048)),sk + 2048);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__transcript_hash_digest),48);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__hash_workspace),24);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_extract),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__secrets__extract_secret_type),4);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_client_app),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_server_app),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_exporter),48);
                          memory :> bytes(ka,kl);
                          memory :> bytes(tlsb,libs2n_tls_size);
                          memory :> bytes(fr,frl);
                          memory :> bytes(word_add conn (word
                            s2n_wak_sekey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cekey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_skkey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_ckkey),8);
                          memory :> bytes(word_add conn (word
                            s2n_wak_spub),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_spriv),24);
                          memory :> bytes(word_add conn (word s2n_wak_sss),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cpub),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_cpriv),24);
                          memory :> bytes(word_add conn (word
                            s2n_wak_css),24)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)
                else
                 MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
                   2048)),sk + 2048);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__transcript_hash_digest),48);
                          memory :> bytes(word_add hs (word
                            s2n_handshake_hashes__hash_workspace),24);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_extract),48);
                          memory :> bytes(word_add conn (word
                            s2n_connection__secrets__extract_secret_type),4);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_client_app),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_server_app),48);
                          memory :> bytes(word_add conn (word
                            s2n_tls13_secret_exporter),48);
                          memory :> bytes(ka,kl);
                          memory :> bytes(tlsb,libs2n_tls_size);
                          memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)))
            else
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word
                80),80)]))`;;


let S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
