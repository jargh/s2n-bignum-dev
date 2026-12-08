(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_derive_secret(conn, secret_type, mode, secret) in the image,    *)
(* for every state of the extract secret of the struct s2n_connection at     *)
(* conn, for the secret types stype 1 (early), 2 (handshake) and 3 (master). *)
(* The statement of s2n_tls13_derive_secret_spec.ml covers the secrets of    *)
(* the types already extracted (stype at most the type est of the extract    *)
(* secret, when s2n_tls13_extract_secret returns 0 and writes nothing) and   *)
(* says nothing about what the call leaves in the extract secret; this one   *)
(* covers the extraction steps too, which s2n_tls13_secrets_update needs:    *)
(* the first secret that it derives at CLIENT_HELLO, SERVER_HELLO and        *)
(* SERVER_FINISHED brings the extract secret up to the type of the secret    *)
(* (the Early Secret, the Handshake Secret, the Master Secret) with          *)
(* s2n_tls13_extract_secret, and the second call finds it extracted.         *)
(*                                                                           *)
(* The function is as described in s2n_tls13_derive_secret_spec.ml: it tests *)
(* conn, out, the crypto parameters sec, their cipher suite cs and the       *)
(* handshake hashes hs for NULL, calls s2n_tls13_extract_secret(conn, stype) *)
(* (the result is -1 if that fails), then the method for the type and the    *)
(* mode from the table data_derive_methods with conn and out, and, if that   *)
(* returns 0, s2n_call_secret_callbacks (as in that spec; the contracts of   *)
(* the callbacks and of the allocator are the same).                         *)
(*                                                                           *)
(* The statement assumes, besides the hypotheses of that one, that the type  *)
(* is 1, 2 or 3 and that the current message is the one after which the      *)
(* secret of the type is derived (s2n_tls13_derive_emt_gcc13_O2:             *)
(* CLIENT_HELLO, SERVER_HELLO or SERVER_FINISHED). For est below stype it    *)
(* assumes the hypotheses of s2n_tls13_extract_secret_spec.ml for its        *)
(* extraction steps (which exclude the client with early data requested),    *)
(* the early secret of the chosen pre-shared key having the length of the    *)
(* digests when the Early Secret is taken from it, and those of the          *)
(* Handshake Secret (the key exchange, the key shares, the pre-shared keys,  *)
(* the allocator) when est is below 2 and stype is 2 or 3, with the digest   *)
(* of the transcript and the structures that the method and the callbacks    *)
(* read afterwards apart from the owned regions that the extraction may      *)
(* change.                                                                   *)
(*                                                                           *)
(* The result, with sb2 the extract secret after the call,                   *)
(* s2n_tdx_secret_gcc13_O2 below (sb for stype at most est; the Early Secret *)
(* for the type 1, tls_hkdf_extract of zeros without a pre-shared key and    *)
(* its early secret eb with one; the Master Secret from the Handshake Secret *)
(* sb for est 2 and the type 3; otherwise s2n_tes_secret_gcc13_O2, the       *)
(* Handshake Secret and then the Master Secret from the Early Secret, with   *)
(* the shared secret ss of the key exchange): for est at most stype, on      *)
(* success (W0 is 0) the extract secret type is stype, the extract secret is *)
(* sb2, and the size of out is the length hl of the digests of the PRF alg,  *)
(* with the hl bytes tls_derive_secret H alg sb2 label ms of the statement   *)
(* of s2n_tls13_derive_secret_spec.ml (and for the handshake secrets the     *)
(* finished length and the Finished field of the mode); otherwise the result *)
(* is -1 (and S2N_ERR_SECRET_SCHEDULE_STATE for est above stype). When the   *)
(* Handshake Secret is extracted, success leaves the key shares and the      *)
(* secrets of the pre-shared keys wiped and the allocator with the blocks    *)
(* that remain (s2n_tcss_kept_gcc13_O2, with the contents of s2n_pw_wiped),  *)
(* and failure either that or the heap unchanged; AWS-LC's region changes as *)
(* s2n_ehs_frame_gcc13_O2 says (otherwise as evp_md_ctx_frame says). The     *)
(* frame is that of the committed statement and, for the Handshake Secret,   *)
(* the key shares of the connection, except that it lists the Finished key   *)
(* of the mode only (and the finished length) for the type 2 and nothing of  *)
(* the Finished keys for the other types, instead of both Finished fields:   *)
(* the code writes only that one, and the caller needs the Finished key of   *)
(* the first call to survive the second.                                     *)
(*                                                                           *)
(* The regions that are written after the extraction of the Handshake Secret *)
(* must not touch what the result claims about the connection (the extract   *)
(* secret and its type, and the key-share fields that                        *)
(* s2n_tcss_wiped_gcc13_O2 says are wiped): the output out (its blob head)   *)
(* and the region fr,frl of the callbacks are stated apart from the whole    *)
(* connection, and the output buffer odata,olen apart from the ten key-share *)
(* fields, which the extraction wipes before the method writes the buffer    *)
(* (the buffer is a slot inside the connection for the caller, so it cannot  *)
(* be stated apart from the whole connection). The configuration is stated   *)
(* apart from the allocator's regions, as the caller has it: the callbacks   *)
(* read its flags byte after the extraction, whose frame has the regions.    *)
(*                                                                           *)
(* The only caller of s2n_tls13_derive_secret in the image is                *)
(* s2n_tls13_secrets_update, which uses this statement, so no other proof    *)
(* has to be restated; the committed statement stays for the paths where est *)
(* is already at least stype.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_derive_secret"; "s2n_tls13_extract_secret";
   "s2n_connection__mode"; "s2n_connection__early_data_state";
   "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__security_policy_override";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_tls13_secret_extract"; "s2n_wak_sekey"; "s2n_wak_cekey";
   "s2n_wak_skkey"; "s2n_wak_ckkey"; "s2n_wak_spub"; "s2n_wak_spriv";
   "s2n_wak_sss"; "s2n_wak_cpub"; "s2n_wak_cpriv"; "s2n_wak_css";
   "s2n_psk_size"; "s2n_config_size"; "s2n_security_policy_size";
   "s2n_kem_group_size"; "S2N_CLIENT"; "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The extract secret after s2n_tls13_derive_secret(conn, stype, ..): sb for *)
(* a type already extracted (stype at most est), the Early Secret for the    *)
(* type 1 (HKDF-Extract(0, 0) without a pre-shared key, nopsk, and the early *)
(* secret eb of the key with one), the Master Secret from the Handshake      *)
(* Secret sb for est 2, and the secret of s2n_tes_secret_gcc13_O2 of         *)
(* s2n_tls13_extract_secret_spec.ml otherwise (est 0 or 1, stype 2 or 3).    *)
(* ------------------------------------------------------------------------- *)

let s2n_tdx_secret_gcc13_O2 = new_definition
 `s2n_tdx_secret_gcc13_O2 (H:num->byte list->byte list) alg est stype
                          (sb:byte list) nopsk (eb:byte list)
                          (ss:byte list) =
    if stype <= est then sb
    else if stype = 1 then
      (if nopsk
       then tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg)
              (s2n_hmac_block_gcc13_O2 alg)
              (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0))
              (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0))
       else eb)
    else if est = 2
    then s2n_tes_next_gcc13_O2 H alg sb
           (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0))
    else s2n_tes_secret_gcc13_O2 H alg est stype sb nopsk eb ss`;;

(* --------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* --------------------------------------------------------------------- *)

let S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stype mode out sec cs alg est hs sb sb2 ms odata osize olen sm htype
   mn hs12 fl fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   qflags scb sctx config fflags u kcb kctx cr h cont regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff fr frl
   cmode eds psk palg edata esize eb override cpolicy prefs scurve spkey
   ccurve cpkey own peer iana g k pp kssd kssz kss kg kem curve kfirst ksl
   spcurve spk cpcurve cpk spiana cpiana pcurve hown qcurve hpeer piana
   qiana hg hk hpp b1 b2 b3 b4 b5 b6 ad asz aal ag len es ss gkf kff kcf
   eff cxf kdf spf dvf cff pff
   (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K)
   (dh:num->num->byte list->byte list).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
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
     s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align heap_repr
       live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl /\
     (~(scb = word 0)
      ==> !t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl
                  t b) /\
     (~(kcb = word 0)
      ==> !l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l) /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen /\
     ~bit 0 fips /\ val htype < 256 /\ val mn < 32 /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(sec = word 0) /\
     ~(cs = word 0) /\ ~(hs = word 0) /\
     1 <= val stype /\ val stype <= 3 /\ val est <= 3 /\ val mode <= 1 /\
     s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
     s2n_tls13_derive_emt_gcc13_O2 (val stype) /\
     s2n_tdx_secret_gcc13_O2 H (val alg) (val est) (val stype) sb
       (psk = word 0) eb ss = sb2 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          out,12; fr,frl] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__secure),8))
         [out,12; odata,olen] /\
     ALL (nonoverlapping (sec,8))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1968)),sk + 1968))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          word_add hs (word s2n_handshake_hashes__transcript_hash_digest),48;
          out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping
           (word_add hs (word s2n_handshake_hashes__transcript_hash_digest),
            48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (word_add conn
            (word s2n_connection__secrets__extract_secret_type),4))
         [out,12; odata,olen] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1] /\
     ALL (nonoverlapping (fr,frl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; word_sub stackpointer (word(sk + 1968)),sk + 1968;
          tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__server_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1;
          word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__client_hello__random),32] /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 1968)),sk + 1968;
       fr,frl; ka,kl; conn,s2n_connection_size; out,12; odata,olen]
      regions /\
     ALL (nonoverlapping (out,12))
         [conn,1; word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__secret_cb),16;
          word_add conn (word s2n_connection__client_hello__random),32] /\
     ALL (nonoverlapping (odata,olen))
         [conn,1; word_add conn (word s2n_connection__config),8;
          word_add conn (word s2n_connection__secret_cb),16;
          word_add conn (word s2n_connection__client_hello__random),32;
          fr,frl] /\
     (~(config = word 0)
      ==> ALL (nonoverlapping (config,1))
           [word_sub stackpointer (word(sk + 1968)),sk + 1968;
            tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
            out,12; odata,olen] /\
          ALL (nonoverlapping
                (word_add config (word s2n_config__key_log_cb),16))
           (APPEND regions
            [word_sub stackpointer (word(sk + 1968)),sk + 1968;
             tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
             out,12; odata,olen; fr,frl])) /\
     (val est < val stype
      ==> ~(cmode = word S2N_CLIENT /\ eds = word 1) /\
          (val est = 0 /\ ~(psk = word 0)
           ==> val esize = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) /\
     (val est < val stype /\ ~(psk = word 0)
      ==> val esize <= 48 /\ (~(esize = word 0) ==> ~(edata = word 0)) /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 1968)),
                               sk + 1968))
            [psk,s2n_psk_size; edata,val esize] /\
          ALL (nonoverlapping (edata,val esize))
            [tlsb,libs2n_tls_size; ka,kl]) /\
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
          ALL (nonoverlapping (sec,8)) regions /\
          ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),
                               4)) regions /\
          ALL (nonoverlapping
                (word_add hs
                  (word s2n_handshake_hashes__transcript_hash_digest),48))
              regions /\
          ALL (nonoverlapping (odata,olen))
              [word_add conn (word s2n_wak_sekey),8;
               word_add conn (word s2n_wak_cekey),8;
               word_add conn (word s2n_wak_skkey),8;
               word_add conn (word s2n_wak_ckkey),8;
               word_add conn (word s2n_wak_spub),24;
               word_add conn (word s2n_wak_spriv),24;
               word_add conn (word s2n_wak_sss),24;
               word_add conn (word s2n_wak_cpub),24;
               word_add conn (word s2n_wak_cpriv),24;
               word_add conn (word s2n_wak_css),24] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word(sk + 1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
               ALL (nonoverlapping (config,s2n_config_size)) regions /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy
                            else override),
                           s2n_security_policy_size))
                     [word_sub stackpointer (word(sk + 1968)),sk + 1968;
                      tlsb,libs2n_tls_size; ka,kl;
                      conn,s2n_connection_size])) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub stackpointer (word(sk + 1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 1968)),sk + 1968;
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
                      word_sub stackpointer (word(sk + 1968)),
                      sk + 1968; conn,s2n_connection_size])) /\
          (~(spcurve = word 0)
           ==> ALL (nonoverlapping (spcurve,2))
                [word_sub stackpointer (word(sk + 1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(cpcurve = word 0)
           ==> ALL (nonoverlapping (cpcurve,2))
                [word_sub stackpointer (word(sk + 1968)),sk + 1968;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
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
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_derive_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = stype /\ read W2 s = mode /\
               read X3 s = out /\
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
               read (memory :> bytelist(word_add hs
                      (word s2n_handshake_hashes__transcript_hash_digest),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
               tls_transcript_hash (s2n_hmac_hash_gcc13_O2 H (val alg)) ms /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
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
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = cmode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if val est < 2 /\ 2 <= val stype then
                  ?m' h'.
                    read (memory :> bytes(ka,kl)) s = m' /\ heap_repr h' s /\
                    (s2n_ehs_frame_gcc13_O2 mdr kv rest m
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
                     s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m' /\
                     live h' = live h /\
                     ALL (\blk. read (memory :> bytes blk) s = cont blk)
                         (live h) /\
                     read X0 s = word 0xffffffff)
                else
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        evp_md_ctx_frame mdr ko m (word 0) m') /\
                  (?h'. heap_repr h' s /\ live h' = live h) /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h)) /\
               (if val est <= val stype then
                  read W0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb2
                    (tls_ascii(s2n_tls13_derive_label_gcc13_O2 (val stype)
                                 (val mode))) ms /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__secrets__extract_secret_type)))
                       s = stype /\
                  read (memory :> bytelist
                         (word_add conn (word s2n_tls13_secret_extract),
                          EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                  sb2 /\
                  (val stype = 2
                   ==> read (memory :> bytes8(word_add conn
                              (word s2n_connection__handshake__finished_len)))
                            s =
                       word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                       read (memory :> bytelist
                              (word_add conn
                                (word(s2n_tls13_derive_finished_gcc13_O2
                                        (val mode))),
                               EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                            s =
                       tls_hkdf_expand_label
                         (s2n_hmac_hash_gcc13_O2 H (val alg))
                         (s2n_hmac_block_gcc13_O2 (val alg))
                         (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                         (tls_derive_secret
                            (s2n_hmac_hash_gcc13_O2 H (val alg))
                            (s2n_hmac_block_gcc13_O2 (val alg))
                            (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb2
                            (tls_ascii(s2n_tls13_derive_label_gcc13_O2
                                         (val stype) (val mode))) ms)
                         (tls_ascii "finished") []
                         (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if val est < 2 /\ 2 <= val stype
            then
              (if val stype = 2
               then
                 MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 1968)),sk + 1968);
                  memory :> bytes(word_add out (word 8),4);
                  memory :> bytes(odata,olen);
                  memory :> bytes(word_add conn
                             (word s2n_tls13_secret_extract),48);
                  memory :> bytes(word_add conn (word
                    s2n_connection__secrets__extract_secret_type),4);
                  memory :> bytes(word_add conn
                    (word(s2n_tls13_derive_finished_gcc13_O2 (val mode))),48);
                  memory :> bytes(word_add conn
                    (word s2n_connection__handshake__finished_len),1);
                  memory :> bytes(ka,kl);
                  memory :> bytes(tlsb,libs2n_tls_size);
                  memory :> bytes(fr,frl);
                  memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                  memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                  memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                  memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                  memory :> bytes(word_add conn (word s2n_wak_spub),24);
                  memory :> bytes(word_add conn (word s2n_wak_spriv),24);
                  memory :> bytes(word_add conn (word s2n_wak_sss),24);
                  memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                  memory :> bytes(word_add conn (word s2n_wak_cpriv),24);
                  memory :> bytes(word_add conn (word s2n_wak_css),24)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) regions)
               else
                 MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 1968)),sk + 1968);
                  memory :> bytes(word_add out (word 8),4);
                  memory :> bytes(odata,olen);
                  memory :> bytes(word_add conn
                             (word s2n_tls13_secret_extract),48);
                  memory :> bytes(word_add conn (word
                    s2n_connection__secrets__extract_secret_type),4);
                  memory :> bytes(ka,kl);
                  memory :> bytes(tlsb,libs2n_tls_size);
                  memory :> bytes(fr,frl);
                  memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                  memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                  memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                  memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                  memory :> bytes(word_add conn (word s2n_wak_spub),24);
                  memory :> bytes(word_add conn (word s2n_wak_spriv),24);
                  memory :> bytes(word_add conn (word s2n_wak_sss),24);
                  memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                  memory :> bytes(word_add conn (word s2n_wak_cpriv),24);
                  memory :> bytes(word_add conn (word s2n_wak_css),24)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) regions))
            else
              (if val stype = 2
               then
                 MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 1968)),sk + 1968);
                  memory :> bytes(word_add out (word 8),4);
                  memory :> bytes(odata,olen);
                  memory :> bytes(word_add conn
                             (word s2n_tls13_secret_extract),48);
                  memory :> bytes(word_add conn (word
                    s2n_connection__secrets__extract_secret_type),4);
                  memory :> bytes(word_add conn
                    (word(s2n_tls13_derive_finished_gcc13_O2 (val mode))),48);
                  memory :> bytes(word_add conn
                    (word s2n_connection__handshake__finished_len),1);
                  memory :> bytes(ka,kl);
                  memory :> bytes(tlsb,libs2n_tls_size);
                  memory :> bytes(fr,frl)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) regions)
               else
                 MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 1968)),sk + 1968);
                  memory :> bytes(word_add out (word 8),4);
                  memory :> bytes(odata,olen);
                  memory :> bytes(word_add conn
                             (word s2n_tls13_secret_extract),48);
                  memory :> bytes(word_add conn (word
                    s2n_connection__secrets__extract_secret_type),4);
                  memory :> bytes(ka,kl);
                  memory :> bytes(tlsb,libs2n_tls_size);
                  memory :> bytes(fr,frl)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) regions))))`;;


let S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
