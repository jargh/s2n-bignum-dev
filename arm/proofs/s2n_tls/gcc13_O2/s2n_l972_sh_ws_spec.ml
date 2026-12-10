(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_secrets_update with the decoders of the environment of the      *)
(* top-level statement (a corollary of the theorem of                        *)
(* s2n_tls13_secrets_update_ws_spec.ml, proved in s2n_l972_sh_ws_proof.ml).  *)
(*                                                                           *)
(* WHY. The theorem of the secrets update has three decoders of AWS-LC's     *)
(* region of one type, ko (the objects other than the digest contexts, which *)
(* the digest functions keep), ko2 (the objects other than the key exchange  *)
(* objects, which the key exchange functions keep) and rest (the other       *)
(* objects, which both keep), tied by s2n_ehs_decoders_gcc13_O2. The         *)
(* environment of the drivers (s2n_lib_digest, s2n_lib_kex, s2n_lib_ties)    *)
(* has them in the types K (mo) and M (kko), and the views of the objects    *)
(* that the invariant reads, aeadv, blkv, cipv and pkv. For the secrets of   *)
(* the type 2 (the ServerHello: the key exchange of the connection is used   *)
(* and wiped) the lift of the write pass needs the theorem with the          *)
(* environment's decoders: here ko2 is kko and rest is the tuple of the      *)
(* views aeadv, blkv, cipv and pkv (the ties of the environment make the     *)
(* ties of s2n_ehs_decoders_gcc13_O2 for them, s2n_l972sh_ties), and the     *)
(* relation of the regions before and after the call (the digest relations   *)
(* of the contexts other than the workspace, the key objects other than the  *)
(* four freed keys, the views of the other objects) is s2n_l972sh_hframe.    *)
(* The statement is that of the theorem with these changes only.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;

(* the change of AWS-LC's region by the secrets update (the post of the ws   *)
(* theorem, s2n_tsu_hframe_gcc13_O2, with the rest of the objects given by   *)
(* the views of the invariant)                                               *)
let s2n_l972sh_hframe = new_definition
 `s2n_l972sh_hframe (mdr:num->int64->num->byte list->bool)
    (kv:num->int64->kex_obj option)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option)
    (m:num) (w:int64) (ks:int64 list) (m':num) <=>
    (!q a bs. ~(q = w) /\ ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs) /\
    (!q. ~(q = word 0) /\ ~MEM q ks ==> kv m' q = kv m q) /\
    ALL (\q. ~(q = word 0) ==> kv m' q = NONE) ks /\
    aeadv m' = aeadv m /\ blkv m' = blkv m /\ cipv m' = cipv m /\
    pkv m' = pkv m`;;

(* the ties of the decoders ko (digest contracts) and kko (key exchange      *)
(* contracts) to the views, as s2n_lib_ties of the environment has them      *)
let s2n_l972sh_ties = new_definition
 `s2n_l972sh_ties (mdr:num->int64->num->byte list->bool) (ko:num->K)
    (kko:num->M) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (pkv:num->int64->num option) <=>
    (!m1 m2. ko m1 = ko m2
             ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                 cipv m1 = cipv m2 /\ kv m1 = kv m2 /\ pkv m1 = pkv m2) /\
    (!m1 m2. kko m1 = kko m2
             ==> mdr m1 = mdr m2 /\ aeadv m1 = aeadv m2 /\
                 blkv m1 = blkv m2 /\ cipv m1 = cipv m2 /\
                 pkv m1 = pkv m2)`;;

let S2N_L972SH_WS_ENV_STMT =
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
   (kv:num->int64->kex_obj option) (kko:num->M)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option)
   (pkv:num->int64->num option)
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
                       (s2n_l972sh_hframe mdr kv aeadv blkv cipv pkv m (ctx 0)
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
                        s2n_l972sh_hframe mdr kv aeadv blkv cipv pkv m (ctx 0)
                          [] m' /\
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
                      read X0 s = word 0xffffffff)) /\
                  ((val stype = 0 /\
                    s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                      (val mn) = CLIENT_FINISHED \/
                    val stype = 2 \/ val stype = 3) /\ read X0 s = word 0
                   ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                            s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                              (\a. if a = 0 then [] else bss a)
                              (EL (val alg) s2n_hmac_hash_algs_gcc13_O2) F s)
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

let () = if frees S2N_L972SH_WS_ENV_STMT <> []
         then failwith "S2N_L972SH_WS_ENV_STMT: free variables";;

let S2N_L972SH_WS_ENV = assume_spec S2N_L972SH_WS_ENV_STMT;;
