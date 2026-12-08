(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_finish_read(conn) in the image completes the handshake message that   *)
(* the struct s2n_connection at conn has just read, in five steps, and       *)
(* returns 0 if all of them succeed and -1 otherwise (at the first step that *)
(* fails: the later ones are not run). If conn is NULL the error             *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise:                 *)
(*                                                                           *)
(*  1. s2n_handshake_transcript_update(conn) adds the bytes d of the         *)
(*     message, the wc bytes at iodata of the stuffer handshake.io up to its *)
(*     write cursor, to the transcript hashes (see its spec file): a NULL    *)
(*     iodata is the error S2N_ERR_NULL, a failure of AWS-LC the error       *)
(*     S2N_ERR_HASH_UPDATE_FAILED.                                           *)
(*  2. s2n_stuffer_wipe(&conn->handshake.io) overwrites the hwm bytes at     *)
(*     iodata, up to the high water mark of the stuffer, with the wipe       *)
(*     pattern 0x77, resets its cursors and its high water mark to 0 and     *)
(*     clears its tainted flag (bit 2 of its flags byte flb).                *)
(*  3. s2n_tls13_secrets_update(conn) derives the secrets of the TLS 1.3 key *)
(*     schedule that the message makes available (nothing for a version up   *)
(*     to TLS 1.2) from the messages ms1 that the hashes have absorbed after *)
(*     step 1 (see its spec file, of which the statement includes the        *)
(*     hypotheses and the state).                                            *)
(*  4. s2n_tls13_key_schedule_update(conn) switches the record keys by the   *)
(*     key schedule of the mode of the connection (nothing for a version up  *)
(*     to TLS 1.2); see its spec file.                                       *)
(*  5. s2n_advance_message(conn) moves the handshake to its next message,    *)
(*     s2n_advance_message_next_gcc13_O2, and corks or uncorks the socket    *)
(*     (see its spec file); a negative result is the result -1.              *)
(*                                                                           *)
(* The key schedules are not proved yet: as in                               *)
(* s2n_tls13_key_schedule_update_spec.ml, they are the contracts (n, nl, ws, *)
(* a precondition and Q, the postcondition on the result) of the hypotheses. *)
(* The precondition is the predicate s2n_finish_read_ks_pre_gcc13_O2 below:  *)
(* a predicate Ik of the state before the first step that the first three    *)
(* steps keep (the hypothesis on s2n_finish_read_cpre_gcc13_O2, the union of *)
(* their frames for the type of the secrets), PA of AWS-LC's region (which   *)
(* must depend only on the objects other than the key exchange ones, rest,   *)
(* which the hash and the key exchange steps keep), and the secrets of step  *)
(* 3 for the type stype that it derives, so that the key schedule finds the  *)
(* secrets of the message it processes, the ones of the earlier messages     *)
(* being in Ik (the frame of step 3 lists only the fields of its type). Q r, *)
(* the postcondition of the key schedule, must be kept by the frame of step  *)
(* 5.                                                                        *)
(*                                                                           *)
(* The statement has the hypotheses of the callees, stated for one window of *)
(* stack below the stack pointer, of sk + 2080 bytes (n is at most sk +      *)
(* 2016), that covers the frames of this function (32 bytes) and of all its  *)
(* callees (sk + 240, 48, sk + 2048, n + 32 and 96 bytes below it), and the  *)
(* facts that its callees need to be disjoint: the stuffer handshake.io and  *)
(* the message at iodata (of hwm bytes, wc <= hwm), the regions ws that the  *)
(* key schedule writes (apart from the connection fields that the later      *)
(* steps read, and from the secrets and the stuffer fields that the          *)
(* statement gives at the end), the byte of the receive IO context that      *)
(* s2n_advance_message may set. The result is the error code of the first    *)
(* step that fails, the wiped stuffer (step 2), the secrets (step 3), Q 0    *)
(* (step 4) and the next message number (step 5) on success, and AWS-LC's    *)
(* region and the allocator as s2n_tls13_secrets_update_spec.ml says after   *)
(* the transcript update (the hashes frame of step 1), whatever the result.  *)
(* The frame is the union of the frames of the steps; the one of step 3      *)
(* keeps the secrets of the other types of message.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_transcript_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_finish_read"; "s2n_handshake_transcript_update"; "s2n_stuffer_wipe";
   "s2n_tls13_secrets_update"; "s2n_tls13_key_schedule_update";
   "s2n_advance_message"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"; "s2n_connection__mode";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__recv_io_context"; "data_s2n_evp_hash"; "s2n_hash__update";
   "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate"; "got_memset"; "got_setsockopt";
   "got_tls_get_addr"; "data_key_schedules"; "data_tls13_handshakes";
   "data_tls13_state_machine"; "data_handshakes"; "data_state_machine";
   "s2n_server_key_schedule"; "s2n_client_key_schedule";
   "S2N_ERR_NULL"; "APPLICATION_DATA"; "CLIENT_FINISHED"];;


(* ------------------------------------------------------------------------- *)
(* The precondition of the key schedule, and the frame of the steps before   *)
(* it, for the type of the secrets: see the header.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_finish_read_ks_pre_gcc13_O2 = new_definition
 `s2n_finish_read_ks_pre_gcc13_O2 (Ik:armstate->bool) (PA:num->bool)
    (ka:int64) (kl:num) (H:num->byte list->byte list) (conn:int64) alg
    (stype:int32) (sb2:byte list) (ms1:(byte list)list) (s:armstate) <=>
    Ik s /\ PA(read (memory :> bytes(ka,kl)) s) /\
    (val stype = 0 \/
     s2n_tsu_secrets_gcc13_O2 H conn alg (val stype) sb2 ms1 s)`;;

let s2n_finish_read_heap_gcc13_O2 = new_definition
 `s2n_finish_read_heap_gcc13_O2 (mdr:num->int64->num->byte list->bool)
   (ko:num->K) (kv:num->int64->kex_obj option) (rest:num->K) (m1:num)
   (ctx:num->int64) (est:int32) (stype:int32) (spkey:int64) (cpkey:int64)
   (spk:int64) (cpk:int64) (conn:int64) (b1:num) (b2:num) (b3:num) (b4:num)
   (b5:num) (b6:num) (live:H->(int64#num)list) (cont:int64#num->num)
   (ad:int64) (aal:int32) (es:int32) (len:int32) (h:H)
   (heap_repr:H->armstate->bool) (ka:int64) (kl:num) (ef:bool) (s:armstate) <=>
    (if val est < 2 /\ 2 <= val stype then ?m' h'. read (memory :>
      bytes(ka,kl)) s = m' /\ heap_repr h' s /\ (s2n_tsu_hframe_gcc13_O2 mdr
      kv rest m1 (ctx 0) [spkey; cpkey; spk; cpk] m' /\
      s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
      live h' = s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6 (s2n_pw_blobs
      (cont(ad,val aal)) (val es) (val len)) (live h) /\
      ALL (\blk. read (memory :> bytes blk) s = (if blk = (ad,val aal) then
      s2n_pw_wiped (cont blk) (val es) (val len) else cont blk)) (live h') \/
      s2n_tsu_hframe_gcc13_O2 mdr kv rest m1 (ctx 0) [] m' /\
      live h' = live h /\ ALL (\blk. read (memory :> bytes blk) s = cont blk)
      (live h) /\ ef) else (?m'. read (memory :> bytes(ka,kl)) s = m' /\
      s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 [ctx 0; word 0] m') /\
      (?h'. heap_repr h' s /\ live h' = live h) /\
      ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))`;;

let s2n_finish_read_alloc_gcc13_O2 = new_definition
 `s2n_finish_read_alloc_gcc13_O2 (est:int32) (stype:int32) (conn:int64)
   (b1:num) (b2:num) (b3:num) (b4:num) (b5:num) (b6:num)
   (live:H->(int64#num)list) (cont:int64#num->num) (ad:int64) (aal:int32)
   (es:int32) (len:int32) (h:H) (heap_repr:H->armstate->bool) (s:armstate) <=>
    (if val est < 2 /\ 2 <= val stype then ?h'. heap_repr h' s /\
      s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
      live h' = s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6 (s2n_pw_blobs
      (cont(ad,val aal)) (val es) (val len)) (live h) /\
      ALL (\blk. read (memory :> bytes blk) s = (if blk = (ad,val aal) then
      s2n_pw_wiped (cont blk) (val es) (val len) else cont blk)) (live h')
      else (?h'. heap_repr h' s /\ live h' = live h) /\
      ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))`;;

let s2n_finish_read_result_gcc13_O2 = new_definition
 `s2n_finish_read_result_gcc13_O2 (H:num->byte list->byte list) (conn:int64)
   (alg:int32) (stype:int32) (sb:byte list) (sb2:byte list) (ms1:(byte
   list)list) (est:int32) (sm:int32) (hs12:num) (htype:int32) (mn:int32)
   (s:armstate) <=>
    (if val stype = 0
     then (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn) =
              CLIENT_FINISHED
           then est = word 3 /\
                read (memory :> bytelist
                       (word_add conn (word s2n_tls13_secret_resumption),
                        EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                s2n_tsu_ds_gcc13_O2 H (val alg) sb "res master" ms1
           else T)
     else ~(val stype < val est) /\
          s2n_tsu_secrets_gcc13_O2 H conn (val alg) (val stype) sb2 ms1 s)`;;

let s2n_finish_read_cpre_gcc13_O2 = new_definition
 `s2n_finish_read_cpre_gcc13_O2 (conn:int64) (iodata:int64) (hwm:int32)
   (hs:int64) (ka:int64) (kl:num) (tlsb:int64) (fr:int64) (frl:num)
   (regions:(int64#num)list) (stype:int32) (est:int32) (sm:int32) (hs12:num)
   (htype:int32) (mn:int32) (stackpointer:int64) (sk:num) =
    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
    MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
    (if val stype = 0 then
               (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn)
                 = CLIENT_FINISHED then MAYCHANGE (MAP (\r. memory :> bytes r)
                [word_sub stackpointer (word(sk + 2080)),sk + 2080;
                 hs,392;
                 word_add conn (word(s2n_connection__handshake__io + 24)),13;
                 iodata,val hwm;
                 ka,kl;
                 tlsb,libs2n_tls_size;
                 word_add hs (word
                   s2n_handshake_hashes__transcript_hash_digest),48;
                 word_add hs (word s2n_handshake_hashes__hash_workspace),24;
                 word_add conn (word s2n_tls13_secret_resumption),48]) else
                   MAYCHANGE (MAP (\r. memory :> bytes r)
                [word_sub stackpointer (word(sk + 2080)),sk + 2080;
                 hs,392;
                 word_add conn (word(s2n_connection__handshake__io + 24)),13;
                 iodata,val hwm;
                 ka,kl;
                 tlsb,libs2n_tls_size]))
              else if val stype = 1 then MAYCHANGE [memory :> bytes(word_sub
                stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)
              else if val stype = 2 then
               (if val est < 2 then MAYCHANGE [memory :> bytes(word_sub
                 stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_spub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_spriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_sss),24);
                         memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_cpriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_css),24)]
                           ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions) else MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word(sk + 2080)),sk +
                 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions))
              else
               (if val est < 2 then MAYCHANGE [memory :> bytes(word_sub
                 stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_spub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_spriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_sss),24);
                         memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_cpriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_css),24)]
                           ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions) else MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word(sk + 2080)),sk +
                 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) regions)))`;;

(* --------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* --------------------------------------------------------------------- *)

let S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual cmode cv sv (stype:int32) sec cs alg est hs sb sb2 ms ms1
   (ctx:num->int64) (bss:num->byte list) wa wr sm htype mn hs12 sm12 fl fips
   mds (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga
   nwf fcf dif mdf duf szf fnf xff cpf mmf msf sk n ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   qflags scb sctx config fflags u kcb kctx cr h cont regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff fr frl
   eds psk palg edata esize eb override cpolicy prefs scurve spkey
   ccurve cpkey own peer iana g k pp kssd kssz kss kg kem curve kfirst ksl
   spcurve spk cpcurve cpk spiana cpiana pcurve hown qcurve hpeer piana
   qiana hg hk hpp b1 b2 b3 b4 b5 b6 ad asz aal ag len es ss gkf kff kcf
   eff cxf kdf spf dvf cff pff
   (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K)
   (dh:num->num->byte list->byte list)
   iodata wc hwm flb (d:byte list) rq (nl:(int64#num)list)
   (ws:(int64#num)list) (Ik:armstate->bool) (PA:num->bool)
   (Q:int32->armstate->bool) cfl sendf sioc rctx qb sof eloc.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     memset_contract msf ea el ev /\
     s2n_socket_write_cork_setsockopt_contract sof eloc ea el ev /\
     sk + 2080 <= 2 EXP 64 /\ n <= sk + 2016 /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk + 2080))
         [word 0,1; word pc,libs2n_size; word(pc +
           libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el; ka,kl;
           eloc,4] /\
     ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
           ka,kl] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
           tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
         [word 0,1] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
            [word_sub stackpointer (word(sk + 2080)),sk + 2080;
              word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
              tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
             eloc,4; hs,s2n_handshake_hashes_size] /\
          ~(word_add conn (word s2n_connection__handshake__io) = word 0) /\
          val htype < 256 /\ val mn < 30 /\
          (~(sm = word 2)
           ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn) <= APPLICATION_DATA /\
               s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn + 1) <= APPLICATION_DATA) /\
          word_zx cfl = qflags /\
          (bit 8 cfl /\ ~(rctx = word 0)
           ==> ALL (nonoverlapping (word_add rctx (word 4),1))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  conn,s2n_connection_size; word_sub stackpointer (word(sk +
                  2080)),sk + 2080; tlsb,libs2n_tls_size;
                 ea,el; eloc,4; ka,kl]) /\
          (bit 0 cfl /\ bit 7 cfl /\ ~(sendf = word 0) /\ ~(sioc = word 0)
           ==> nonoverlapping (word_add sioc (word 8),4) (word_sub
             stackpointer (word(sk + 2080)),sk + 2080)) /\
          (~(iodata = word 0)
           ==> ALL (nonoverlapping (iodata,val hwm))
                [word_sub stackpointer (word(sk + 2080)),sk + 2080;
                  word pc,libs2n_size; word(pc +
                  libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
                  ka,kl;
                 conn,s2n_connection_size; hs,s2n_handshake_hashes_size;
                 eloc,4] /\
               ~(hs = word 0) /\ val wc <= val hwm /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  tlsb,libs2n_tls_size; ea,el; ka,kl;
                  word_sub stackpointer (word(sk + 2080)),sk + 2080; eloc,4] /\
               ALL (\a. LENGTH(bss a) + val wc < 2 EXP 64)
                   [1; 2; 3; 4; 5; 6; 7] /\
               (if s2n_conn_hash_updated_gcc13_O2 rq (val alg)
                then APPEND (bss (val alg)) d else bss (val alg)) =
               tls_transcript (H (val alg)) ms1) /\
          (~(iodata = word 0) /\ bit 8 cfl /\ ~(rctx = word 0)
           ==> nonoverlapping (word_add rctx (word 4),1)
                              (hs,s2n_handshake_hashes_size) /\
               nonoverlapping (word_add rctx (word 4),1) (iodata,val hwm)) /\
          (33 < val(s2n_connection_protocol_version_gcc13_O2 actual cmode cv
            sv)
           ==> ~(config = word 0) /\ tls_get_addr_contract tga ea el ev
             (s2n_tls_vars_gcc13_O2 pc tlsb) /\ evp_md_ctx_new_contract nwf ea
             el ev sk ka kl mdr ko /\ evp_md_ctx_free_contract fcf ea el ev sk
             ka kl mdr ko /\ evp_digestinit_ex_contract dif ea el ev sk ka kl
             mdr ko mds /\ evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr
             mds /\ evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
             evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
             evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
             evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
             evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
             memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
             allocator_model regions align heap_repr live alloc free /\
             s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align
             heap_repr live alloc free fm ff sk tga msf mmf tlsb ea el ev fr
             frl /\ (~(scb = word 0) ==> !t b. s2n_secret_cb_contract_gcc13_O2
             scb sk pc ea el ev fr frl t b) /\ (~(kcb = word 0) ==> !l.
             s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l) /\
             (val alg = 4 \/ val alg = 5) /\ HL(val alg) = EL (val alg)
             s2n_hash_digest_sizes_gcc13_O2 /\ ~bit 0 fips /\
             val htype < 256 /\ val mn < 32 /\ ~(sec = word 0) /\
             ~(cs = word 0) /\ ~(hs = word 0) /\ val est <= 3 /\
             sk + 2048 <= 2 EXP 64 /\ val hs + s2n_handshake_hashes_size <= 2
             EXP 64 /\ bss (val alg) = tls_transcript (H (val alg)) ms /\
             val stype = s2n_tsu_stype_gcc13_O2
             (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))
             (val eds) /\ s2n_tdx_secret_gcc13_O2 H (val alg) (val est) (val
             stype) sb (psk = word 0) eb ss = sb2 /\
             ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size;
             word(pc + libs2n_data),libs2n_data_size; ea,el] /\
             ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size;
             word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl] /\
             ALL (nonoverlapping (word(pc +
             libs2n_data):int64,libs2n_data_size)) [word 0,1] /\
             ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk +
             2080)) [word pc,libs2n_size; word(pc +
             libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
             ka,kl; word 0,1; conn,s2n_connection_size; sec,8;
             word_add cs (word s2n_cipher_suite__prf_alg),4;
             hs,s2n_handshake_hashes_size; fr,frl] /\
             ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk +
             2080)) [word 0,1; tlsb,libs2n_tls_size; ea,el; ka,kl;
             word(pc + libs2n_data),libs2n_data_size; sec,8;
             word_add cs (word s2n_cipher_suite__prf_alg),4;
             hs,s2n_handshake_hashes_size; fr,frl] /\
             ALL (nonoverlapping (conn,s2n_connection_size)) [word
             pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
             word_add cs (word s2n_cipher_suite__prf_alg),4;
             hs,s2n_handshake_hashes_size; fr,frl] /\
             ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) [word
             pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
             word_add cs (word s2n_cipher_suite__prf_alg),4; fr,frl] /\
             ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl;
             fr,frl] /\ ALL (nonoverlapping (word_add cs (word
             s2n_cipher_suite__prf_alg), 4)) [tlsb,libs2n_tls_size; ka,kl;
             fr,frl] /\ ALL (nonoverlapping (fr,frl)) [word pc,libs2n_size;
             word(pc + libs2n_data),libs2n_data_size; ea,el;
             tlsb,libs2n_tls_size; ka,kl] /\ ALLPAIRS nonoverlapping [word
             0,1; word pc,libs2n_size; word(pc +
             libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
             word_sub stackpointer (word(sk + 2080)),sk + 2080;
             word_sub stackpointer (word(sk + 2080)),sk + 2080; fr,frl; ka,kl;
             conn,s2n_connection_size; sec,8; word_add cs (word
             s2n_cipher_suite__prf_alg),4; hs,s2n_handshake_hashes_size]
             regions /\ ALL (nonoverlapping (config,s2n_config_size))
             [word_sub stackpointer (word(sk + 2080)),sk + 2080;
             word_sub stackpointer (word(sk + 2080)),sk + 2080;
             tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
             hs,s2n_handshake_hashes_size; fr,frl] /\
             ALL (nonoverlapping (config,s2n_config_size)) regions /\
             (val est < val stype ==> ~(cmode = word S2N_CLIENT /\
             eds = word 1) /\ (val est = 0 /\ ~(psk = word 0) ==> val esize =
             EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) /\
             (val est < val stype /\ ~(psk = word 0) ==> val esize <= 48 /\
             (~(esize = word 0) ==> ~(edata = word 0)) /\
             ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk +
             2080)) [psk,s2n_psk_size; edata,val esize] /\
             ALL (nonoverlapping (edata,val esize)) [tlsb,libs2n_tls_size;
             ka,kl]) /\ (val est < val stype /\ ~(psk = word 0) ==> ALL
             (nonoverlapping (psk,s2n_psk_size)) [word_sub stackpointer
             (word(sk + 2080)),sk + 2080; hs,s2n_handshake_hashes_size;
             tlsb,libs2n_tls_size; ka,kl] /\ ALL (nonoverlapping (edata,val
             esize)) [word_sub stackpointer (word(sk + 2080)),sk + 2080;
             hs,s2n_handshake_hashes_size]) /\ (val est < 2 /\
             2 <= val stype ==> malloc_contract fm ea el ev sk regions
             heap_repr live alloc /\ free_contract ff ea el ev sk regions
             heap_repr live free /\ evp_pkey_get1_ec_key_contract gkf ea el ev
             sk ka kl kv ko2 /\ ec_key_check_contract kff ea el ev sk ka kl kv
             ko2 /\ ec_key_check_contract kcf ea el ev sk ka kl kv ko2 /\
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
             (~(own = word 0) /\ ~(peer = word 0) ==> kv m own =
             SOME(Kex_pkey(Evp_pkey_pair g k)) /\ kv m peer =
             SOME(Kex_pkey(Evp_pkey_public g pp))) /\
             pcurve = (if cmode = word 1 then cpcurve else spcurve) /\
             hown = (if cmode = word 1 then cpk else spk) /\
             qcurve = (if cmode = word 1 then spcurve else cpcurve) /\
             hpeer = (if cmode = word 1 then spk else cpk) /\
             piana = (if cmode = word 1 then cpiana else spiana) /\
             qiana = (if cmode = word 1 then spiana else cpiana) /\
             (~(hown = word 0) /\ ~(hpeer = word 0) ==> kv m hown =
             SOME(Kex_pkey(Evp_pkey_pair hg hk)) /\
             kv m hpeer = SOME(Kex_pkey(Evp_pkey_public hg hpp))) /\
             (~(curve = word(pc + data_s2n_ecc_curve_none)) ==> LENGTH(dh hg
             hk hpp) + val kssz < 2 EXP 32) /\ s2n_tcss_secret_gcc13_O2 (kg =
             word 0) (dh g k pp) (s2n_pqss_secret_gcc13_O2 (curve = word(pc +
             data_s2n_ecc_curve_none)) (bit 0 kfirst) kss (dh hg hk hpp)) = ss
             /\ (~(config = word 0) ==> ALL (nonoverlapping
             (config,s2n_config_size)) [word_sub stackpointer (word(sk +
             2080)),sk + 2080; tlsb,libs2n_tls_size; ka,kl;
             conn,s2n_connection_size] /\ (~(override = word 0 /\
             cpolicy = word 0) ==> ALL (nonoverlapping ((if override = word 0
             then cpolicy else override), s2n_security_policy_size)) [word_sub
             stackpointer (word(sk + 2080)),sk + 2080; tlsb,libs2n_tls_size;
             ka,kl; conn,s2n_connection_size])) /\
             (~(scurve = word 0) ==> ALL (nonoverlapping (scurve,2)) [word_sub
             stackpointer (word(sk + 2080)),sk + 2080; tlsb,libs2n_tls_size;
             ka,kl; conn,s2n_connection_size]) /\ (~(kssd = word 0) ==> MEM
             (kssd,val kssz) (live h)) /\ (~(kg = word 0) ==> ALL
             (nonoverlapping (kg,s2n_kem_group_size)) regions /\
             ALL (nonoverlapping (kg,s2n_kem_group_size))
             [tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word(sk +
             2080)),sk + 2080; conn,s2n_connection_size] /\
             (~(kem = word 0) ==> ALL (nonoverlapping (word_add kem (word
             s2n_kem__shared_secret_key_length),2)) regions /\
             ALL (nonoverlapping (word_add kem (word
             s2n_kem__shared_secret_key_length),2)) [tlsb,libs2n_tls_size;
             ka,kl; word_sub stackpointer (word(sk + 2080)),sk + 2080;
             conn,s2n_connection_size])) /\ (~(spcurve = word 0) ==> ALL
             (nonoverlapping (spcurve,2)) [word_sub stackpointer (word(sk +
             2080)),sk + 2080; tlsb,libs2n_tls_size; ka,kl;
             conn,s2n_connection_size]) /\ (~(cpcurve = word 0) ==> ALL
             (nonoverlapping (cpcurve,2)) [word_sub stackpointer (word(sk +
             2080)),sk + 2080; tlsb,libs2n_tls_size; ka,kl;
             conn,s2n_connection_size]) /\ (~(override = word 0 /\
             cpolicy = word 0) ==> ALL (nonoverlapping ((if override = word 0
             then cpolicy else override), s2n_security_policy_size)) [word_sub
             stackpointer (word(sk + 2080)),sk + 2080;
             hs,s2n_handshake_hashes_size]) /\ (~(scurve = word 0) ==> ALL
             (nonoverlapping (scurve,2)) [word_sub stackpointer (word(sk +
             2080)),sk + 2080; hs,s2n_handshake_hashes_size]) /\
             (~(kg = word 0) ==> ALL (nonoverlapping (kg,s2n_kem_group_size))
             [word_sub stackpointer (word(sk + 2080)),sk + 2080;
             hs,s2n_handshake_hashes_size] /\ (~(kem = word 0) ==> ALL
             (nonoverlapping (word_add kem (word
             s2n_kem__shared_secret_key_length),2)) [word_sub stackpointer
             (word(sk + 2080)),sk + 2080; hs,s2n_handshake_hashes_size])) /\
             (~(spcurve = word 0) ==> ALL (nonoverlapping (spcurve,2))
             [word_sub stackpointer (word(sk + 2080)),sk + 2080;
             hs,s2n_handshake_hashes_size]) /\ (~(cpcurve = word 0) ==> ALL
             (nonoverlapping (cpcurve,2)) [word_sub stackpointer (word(sk +
             2080)),sk + 2080; hs,s2n_handshake_hashes_size]) /\
             s2n_evp_keys_freeable kv m [spkey; cpkey; spk; cpk] /\
             ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5; b6] /\
             s2n_blobs_distinct [b1; b2; b3; b4; b5; b6] /\
             (~(len = word 0) ==> ~(es = word 0) /\ s2n_psk_size <= val es /\
             val len * val es <= val asz /\ val asz <= val aal /\
             (~(asz = word 0) ==> bit 0 ag) /\ ~(ad = word 0) /\
             MEM (ad,val aal) (live h) /\ ~MEM ad (MAP s2n_blobv_data [b1; b2;
             b3; b4; b5; b6]) /\ ALL (s2n_blob_freeable (live h))
             (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
             s2n_blobs_distinct (s2n_pw_blobs (cont(ad,val aal)) (val es) (val
             len)) /\ ALL (\v. ~(s2n_blobv_data v = ad) /\
             (s2n_blobv_data v = word 0 \/ ~MEM (s2n_blobv_data v) (MAP
             s2n_blobv_data [b1; b2; b3; b4; b5; b6]))) (s2n_pw_blobs
             (cont(ad,val aal)) (val es) (val len)))) /\
               PA m /\
               val cmode <= 1 /\
          (cmode = word 0
           ==> s2n_key_schedule_contract_gcc13_O2
                 (word(pc + s2n_server_key_schedule)) n pc conn nl ws
                 (s2n_finish_read_ks_pre_gcc13_O2 Ik PA ka kl H conn (val alg)
                   stype sb2 ms1) Q) /\
          (cmode = word 1
           ==> s2n_key_schedule_contract_gcc13_O2
                 (word(pc + s2n_client_key_schedule)) n pc conn nl ws
                 (s2n_finish_read_ks_pre_gcc13_O2 Ik PA ka kl H conn (val alg)
                   stype sb2 ms1) Q) /\
          s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer (word
            32)) Ik /\
          (!r. s2n_key_schedule_update_kept_gcc13_O2 (word_sub stackpointer
            (word 32)) (Q r)) /\
          (!s s'. Ik s /\ s2n_finish_read_cpre_gcc13_O2 conn iodata hwm hs ka
            kl tlsb fr frl regions stype est sm hs12 htype mn stackpointer sk
            s s'
                  ==> Ik s') /\
          (!m1 m2. rest m1 = rest m2 ==> (PA m1 <=> PA m2)) /\
          s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
          (!r s s'. Q r s /\
                    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                     MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
                     MAYCHANGE (MAP (\r. memory :> bytes r)
                                [word_sub stackpointer (word(sk + 2080)),sk +
                                  2080;
                                 word_add conn
                                  (word
                                    s2n_connection__handshake__message_number),
                                  4;
                                 eloc,4; word_add rctx (word 4),1;
                                 tlsb,libs2n_tls_size])) s s'
                    ==> Q r s') /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk +
            2080)) nl /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 2080)),sk +
            2080)) ws /\
          ALL (nonoverlapping (word pc,libs2n_size)) ws /\
          ALL (nonoverlapping (word(pc + libs2n_data),libs2n_data_size)) ws /\
          ALL (nonoverlapping (ea,el)) ws /\
          ALL (\r. ALL (nonoverlapping r) regions) ws /\
          ALL (nonoverlapping (eloc,4)) regions /\
               ALLPAIRS nonoverlapping
               [word_add conn (word
                 s2n_connection__handshake__state_machine),4;
                 word_add conn (word
                   s2n_connection__handshake__handshake_type),4;
                 word_add conn (word
                   s2n_connection__handshake__message_number),4;
                 word_add conn (word s2n_connection__mode),4;
                 conn,4;
                 word_add conn (word s2n_connection__send),8;
                 word_add conn (word s2n_connection__send_io_context),8;
                 word_add conn (word s2n_connection__recv_io_context),8;
                 word_add conn (word s2n_tls13_secret_extract),48;
                 word_add conn (word
                   s2n_connection__secrets__extract_secret_type),4;
                 word_add conn (word s2n_tls13_secret_client_early),48;
                 word_add conn (word s2n_tls13_secret_client_hs),48;
                 word_add conn (word s2n_tls13_secret_server_hs),48;
                 word_add conn (word s2n_tls13_secret_client_app),48;
                 word_add conn (word s2n_tls13_secret_server_app),48;
                 word_add conn (word s2n_tls13_secret_resumption),48;
                 word_add conn (word s2n_tls13_secret_exporter),48;
                 word_add conn (word
                   s2n_connection__handshake__client_finished),48;
                 word_add conn (word
                   s2n_connection__handshake__server_finished),48;
                 word_add conn (word
                   s2n_connection__handshake__finished_len),1;
                 word_add conn (word(s2n_connection__handshake__io + 24)),13;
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
               (~(iodata = word 0)
           ==> ALL (nonoverlapping (iodata,val hwm)) ws /\
               ALL (nonoverlapping (iodata,val hwm)) regions /\
               nonoverlapping (iodata,val hwm) (fr,frl) /\
               nonoverlapping (iodata,val hwm) (sec,8) /\
               nonoverlapping (iodata,val hwm)
                 (word_add cs (word s2n_cipher_suite__prf_alg),4) /\
               nonoverlapping (iodata,val hwm) (config,s2n_config_size)) /\
          (~(iodata = word 0) /\ ~(override = word 0 /\ cpolicy = word 0)
           ==> nonoverlapping (iodata,val hwm)
                 ((if override = word 0 then cpolicy else override),
                  s2n_security_policy_size)) /\
          (~(iodata = word 0) /\ ~(scurve = word 0)
           ==> nonoverlapping (iodata,val hwm) (scurve,2)) /\
          (~(iodata = word 0) /\ ~(kg = word 0)
           ==> nonoverlapping (iodata,val hwm) (kg,s2n_kem_group_size) /\
               (~(kem = word 0)
                ==> nonoverlapping (iodata,val hwm)
                      (word_add kem (word s2n_kem__shared_secret_key_length),
                       2))) /\
          (~(iodata = word 0) /\ ~(spcurve = word 0)
           ==> nonoverlapping (iodata,val hwm) (spcurve,2)) /\
          (~(iodata = word 0) /\ ~(cpcurve = word 0)
           ==> nonoverlapping (iodata,val hwm) (cpcurve,2)) /\
          (val est < val stype /\ ~(psk = word 0)
           ==> ALL (nonoverlapping (conn,s2n_connection_size))
                [psk,s2n_psk_size; edata,val esize]) /\
          (~(iodata = word 0) /\ val est < val stype /\ ~(psk = word 0)
           ==> nonoverlapping (iodata,val hwm) (psk,s2n_psk_size) /\
               nonoverlapping (iodata,val hwm) (edata,val esize)) /\
          (bit 8 cfl /\ ~(rctx = word 0)
           ==> ALL (nonoverlapping (word_add rctx (word 4),1)) ws /\
               ALL (nonoverlapping (word_add rctx (word 4),1)) regions /\
               nonoverlapping (word_add rctx (word 4),1) (fr,frl))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_finish_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               (~(conn = word 0) ==> read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               iodata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               flb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               (~(iodata = word 0)
                ==> read (memory :> bytelist(iodata,val wc)) s = d /\
                    ALL (\a. read (memory :> bytes8
                               (word_add conn
                 (word(s2n_connection__handshake__required_hash_algs + a))))
                               s = rq a)
                        [1; 2; 3; 4; 5; 6] /\
                    s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa
                      wr s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes(ka,kl)) s = m /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = cmode /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = sioc /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = rctx /\
               (bit 8 cfl /\ ~(rctx = word 0)
                ==> read (memory :> bytes8(word_add rctx (word 4))) s = qb) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s = num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s = num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64(word(pc + got_setsockopt))) s = sof /\
               read (memory :> bytes64(word(pc + data_key_schedules))) s =
               word(pc + s2n_server_key_schedule) /\
               read (memory :> bytes64(word(pc + data_key_schedules + 8))) s =
               word(pc + s2n_client_key_schedule) /\
               (33 < val(s2n_connection_protocol_version_gcc13_O2 actual cmode
                 cv sv) ==> Ik s) /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__actual_protocol_version))) s = actual /\
                 read (memory :> bytes32(word_add conn (word
                 s2n_connection__mode))) s = cmode /\
                 read (memory :> bytes8(word_add conn (word
                 s2n_connection__client_protocol_version))) s = cv /\
                 read (memory :> bytes8(word_add conn (word
                 s2n_connection__server_protocol_version))) s = sv /\
                 (33 < val(s2n_connection_protocol_version_gcc13_O2 actual
                 cmode cv sv) ==> read (memory :> bytes32(word_add conn (word
                 s2n_connection__early_data_state))) s = eds /\
                 read (memory :> bytes32(word_add conn (word
                 s2n_connection__secrets__extract_secret_type))) s = est /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__secure))) s = sec /\
                 read (memory :> bytes64(word_add sec (word
                 s2n_crypto_parameters__cipher_suite))) s = cs /\
                 read (memory :> bytes32(word_add cs (word
                 s2n_cipher_suite__prf_alg))) s = alg /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__handshake__hashes))) s = hs /\
                 read (memory :> bytelist(word_add conn (word
                 s2n_tls13_secret_extract), EL (val alg)
                 s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
                 read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake__finished_len))) s = fl /\
                 read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake__state_machine))) s = sm /\
                 read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake__handshake_type))) s = htype /\
                 read (memory :> bytes32(word_add conn (word
                 s2n_connection__handshake__message_number))) s = mn /\
                 read (memory :> bytes(word(pc +
                 data_tls13_handshakes),32768)) s = num_of_wordlist
                 tls13_handshakes_gcc13_O2 /\ read (memory :> bytes(word(pc +
                 data_handshakes),32768)) s = hs12 /\
                 read (memory :> bytes64 (word(pc + data_derive_methods +
                 16))) s = word(pc + s2n_derive_client_early_traffic_secret)
                 /\ read (memory :> bytes64 (word(pc + data_derive_methods +
                 24))) s = word(pc + s2n_derive_client_early_traffic_secret)
                 /\ read (memory :> bytes64 (word(pc + data_derive_methods +
                 32))) s = word(pc +
                 s2n_derive_server_handshake_traffic_secret) /\
                 read (memory :> bytes64 (word(pc + data_derive_methods +
                 40))) s = word(pc +
                 s2n_derive_client_handshake_traffic_secret) /\
                 read (memory :> bytes64 (word(pc + data_derive_methods +
                 48))) s = word(pc +
                 s2n_derive_server_application_traffic_secret) /\
                 read (memory :> bytes64 (word(pc + data_derive_methods +
                 56))) s = word(pc +
                 s2n_derive_client_application_traffic_secret) /\
                 s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_early_traffic_secret
                 data_s2n_tls13_label_client_early_traffic_secret
                 data_s2n_tls13_label_client_early_traffic_secret_data
                 "c e traffic" s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret_data
                 "c hs traffic" s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_server_handshake_traffic_secret
                 data_s2n_tls13_label_server_handshake_traffic_secret
                 data_s2n_tls13_label_server_handshake_traffic_secret_data
                 "s hs traffic" s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_application_traffic_secret
                 data_s2n_tls13_label_client_application_traffic_secret
                 data_s2n_tls13_label_client_application_traffic_secret_data
                 "c ap traffic" s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_server_application_traffic_secret
                 data_s2n_tls13_label_server_application_traffic_secret
                 data_s2n_tls13_label_server_application_traffic_secret_data
                 "s ap traffic" s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_finished data_s2n_tls13_label_finished
                 data_s2n_tls13_label_finished_data "finished" s /\
                 s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_exporter_master_secret
                 data_s2n_tls13_label_exporter_master_secret
                 data_s2n_tls13_label_exporter_master_secret_data "exp master"
                 s /\ s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_resumption_master_secret
                 data_s2n_tls13_label_resumption_master_secret
                 data_s2n_tls13_label_resumption_master_secret_data
                 "res master" s /\ read (memory :> bytes8(word(pc +
                 data_s2n_fips_mode_enabled))) s = fips /\
                 read (memory :> bytes64 (word(pc + data_s2n_evp_hash +
                 s2n_hash__init))) s = word(pc + s2n_evp_hash_init) /\
                 read (memory :> bytes64 (word(pc + data_s2n_evp_hash +
                 s2n_hash__update))) s = word(pc + s2n_evp_hash_update) /\
                 read (memory :> bytes64 (word(pc + data_s2n_evp_hash +
                 s2n_hash__digest))) s = word(pc + s2n_evp_hash_digest) /\
                 read (memory :> bytes64 (word(pc + data_s2n_evp_hash +
                 s2n_hash__copy))) s = word(pc + s2n_evp_hash_copy) /\
                 read (memory :> bytes64 (word(pc + data_s2n_evp_hash +
                 s2n_hash__free))) s = word(pc + s2n_evp_hash_free) /\
                 read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\ read (memory :> bytes64(word(pc +
                 got_tls_get_addr))) s = tga /\ read (memory :>
                 bytes64(word(pc + got_EVP_MD_CTX_new))) s = nwf /\
                 read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
                 fcf /\ read (memory :> bytes64(word(pc +
                 got_EVP_DigestInit_ex))) s = dif /\
                 read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
                 mdf /\ read (memory :> bytes64(word(pc +
                 got_EVP_DigestUpdate))) s = duf /\
                 read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
                 szf /\ read (memory :> bytes64(word(pc +
                 got_EVP_DigestFinal_ex))) s = fnf /\
                 read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s
                 = xff /\ read (memory :> bytes64(word(pc +
                 got_EVP_MD_CTX_copy_ex))) s = cpf /\
                 read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
                 read (memory :> bytes64(word(pc + got_memset))) s = msf /\
                 read (memory :> bytes8 (word(pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytes8 conn) s = qflags /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__secret_cb))) s = scb /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__secret_cb_context))) s = sctx /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__config))) s = config /\
                 read (memory :> bytelist(word_add conn (word
                 s2n_connection__client_hello__random),32)) s = cr /\
                 (~(config = word 0) ==> read (memory :> bytes8 config) s =
                 fflags /\ read (memory :> bytes64(word_add config (word
                 s2n_config__key_log_cb))) s = kcb /\
                 read (memory :> bytes64(word_add config (word
                 s2n_config__key_log_ctx))) s = kctx) /\
                 read (memory :> bytes8(word(pc +
                 data_s2n_in_unit_test_value))) s = u /\
                 read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
                 read (memory :> bytes64(word(pc + got_free))) s = ff /\
                 read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s
                 = word(pc + s2n_mem_malloc_no_mlock_impl) /\
                 read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
                 word(pc + s2n_mem_free_no_mlock_impl) /\
                 read (memory :> bytes8(word(pc + data_initialized))) s = word
                 1 /\ (val est < val stype ==> read (memory :> bytes64
                 (word(pc + data_extract_methods + 8))) s = word(pc +
                 s2n_extract_early_secret_for_schedule) /\
                 read (memory :> bytes64 (word(pc + data_extract_methods +
                 24))) s = word(pc + s2n_extract_master_secret) /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__psk_params__chosen_psk))) s = psk /\
                 (~(psk = word 0) ==> read (memory :> bytes32(word_add psk
                 (word s2n_psk__hmac_alg))) s = palg /\
                 read (memory :> bytes64(word_add psk (word
                 s2n_psk__early_secret__data))) s = edata /\
                 read (memory :> bytes32(word_add psk (word
                 s2n_psk__early_secret__size))) s = esize /\
                 read (memory :> bytelist(edata,val esize)) s = eb) /\
                 s2n_tls13_empty_digests_gcc13_O2 H pc s /\
                 s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret_data "derived" s /\
                 read (memory :> bytes(word(pc + data_zero_value_bytes),
                 48)) s = 0) /\ (val est < 2 /\ 2 <= val stype ==> read
                 (memory :> bytes64 (word(pc + data_extract_methods + 16))) s
                 = word(pc + s2n_extract_handshake_secret) /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_connection__security_policy_override))) s = override /\
                 (~(config = word 0) ==> read (memory :> bytes64(word_add
                 config (word s2n_config__security_policy))) s = cpolicy /\
                 (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64(word_add (if override = word 0 then cpolicy else
                 override) (word s2n_security_policy__ecc_preferences))) s =
                 prefs)) /\ read (memory :> bytes64(word_add conn (word
                 s2n_ecdhe_server_curve))) s = scurve /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_ecdhe_server_pkey))) s = spkey /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_ecdhe_client_curve))) s = ccurve /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_ecdhe_client_pkey))) s = cpkey /\
                 (~(scurve = word 0) ==> read (memory :> bytes16 scurve) s =
                 iana) /\ read (memory :> bytes64(word_add conn (word
                 s2n_pqss_ckss))) s = kssd /\ read (memory :> bytes32(word_add
                 conn (word s2n_pqss_ckss_sz))) s = kssz /\
                 (~(kssd = word 0) ==> read (memory :> bytelist(kssd,val
                 kssz)) s = kss) /\ read (memory :> bytes64(word_add conn
                 (word s2n_kss_pq_skg))) s = kg /\
                 (~(kg = word 0) ==> read (memory :> bytes64(word_add kg (word
                 s2n_kem_group__kem))) s = kem /\ read (memory :>
                 bytes64(word_add kg (word s2n_kem_group__curve))) s = curve
                 /\ read (memory :> bytes8(word_add kg (word
                 s2n_kem_group__send_kem_first))) s = kfirst /\
                 (~(kem = word 0) ==> read (memory :> bytes16(word_add kem
                 (word s2n_kem__shared_secret_key_length))) s = ksl)) /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_kss_hpe_ecc))) s = spcurve /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_kss_hpe_pkey))) s = spk /\ read (memory :>
                 bytes64(word_add conn (word s2n_pqss_cecc))) s = cpcurve /\
                 read (memory :> bytes64(word_add conn (word
                 s2n_pqss_cecc_pkey))) s = cpk /\ (~(spcurve = word 0) ==>
                 read (memory :> bytes16 spcurve) s = spiana) /\
                 (~(cpcurve = word 0) ==> read (memory :> bytes16 cpcurve) s =
                 cpiana) /\ read (memory :> bytes(word_add conn (word
                 s2n_wak_spub), 24)) s = b1 /\ read (memory :> bytes(word_add
                 conn (word s2n_wak_spriv), 24)) s = b2 /\
                 read (memory :> bytes(word_add conn (word s2n_wak_sss),
                 24)) s = b3 /\ read (memory :> bytes(word_add conn (word
                 s2n_wak_cpub), 24)) s = b4 /\ read (memory :> bytes(word_add
                 conn (word s2n_wak_cpriv), 24)) s = b5 /\
                 read (memory :> bytes(word_add conn (word s2n_wak_css),
                 24)) s = b6 /\ read (memory :> bytes64(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__mem__data)))) s = ad /\
                 read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__mem__size)))) s = asz /\
                 read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__mem__allocated)))) s = aal /\
                 read (memory :> bytes8(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__mem__growable)))) s = ag /\
                 read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__len)))) s = len /\
                 read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                 s2n_psk_parameters__psk_list__element_size)))) s = es /\
                 read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s
                 = word(pc + data_s2n_ecc_curve_none) /\
                 read (memory :> bytes64 (word(pc +
                 got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
                 read (memory :> bytes64(word(pc + got_EC_KEY_check_fips))) s
                 = kff /\ read (memory :> bytes64(word(pc +
                 got_EC_KEY_check_key))) s = kcf /\
                 read (memory :> bytes64(word(pc + got_EC_KEY_free))) s = eff
                 /\ read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new)))
                 s = cxf /\ read (memory :> bytes64 (word(pc +
                 got_EVP_PKEY_derive_init))) s = kdf /\
                 read (memory :> bytes64 (word(pc +
                 got_EVP_PKEY_derive_set_peer))) s = spf /\
                 read (memory :> bytes64(word(pc + got_EVP_PKEY_derive))) s =
                 dvf /\ read (memory :> bytes64(word(pc +
                 got_EVP_PKEY_CTX_free))) s = cff /\
                 read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
                 pff) /\ heap_repr h s /\ ALL (\blk. read (memory :> bytes
                 blk) s = cont blk) (live h))))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  (read X0 s = word 0 \/ read X0 s = word 0xffffffff) /\
                  (iodata = word 0
                   ==> read X0 s = word 0xffffffff /\
                       read (memory :> bytes32(word_add tlsb
                              (word tls_s2n_errno))) s = word S2N_ERR_NULL) /\
                  (~(33 < val(s2n_connection_protocol_version_gcc13_O2 actual
                    cmode cv sv))
                   ==> ?m1. read (memory :> bytes(ka,kl)) s = m1 /\
                            s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                              (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m1 /\
                            (read X0 s = word 0
                             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m1
                                   hs ctx
                                   (\a. if s2n_conn_hash_updated_gcc13_O2 rq a
                                        then APPEND (bss a) d else bss a)
                                   wa wr s)) /\
                  (33 < val(s2n_connection_protocol_version_gcc13_O2 actual
                    cmode cv sv)
                   ==> ?m1. s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                              (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m1 /\
                            (s2n_finish_read_heap_gcc13_O2 mdr ko kv rest m1
                              ctx est stype spkey cpkey spk cpk conn b1 b2 b3
                              b4 b5 b6 live cont ad aal es len h heap_repr ka
                              kl (read X0 s = word 0xffffffff) s \/
                             s2n_finish_read_alloc_gcc13_O2 est stype conn b1
                               b2 b3 b4 b5 b6 live cont ad aal es len h
                               heap_repr s /\ (?r. Q r s))) /\
                  (read X0 s = word 0
                   ==> ~(iodata = word 0) /\
                       read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                       s = word 0 /\
                  read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
                  word_and flb (word 0xfb) /\
                  read (memory :> bytelist(iodata,val hwm)) s =
                  REPLICATE (val hwm) (word 0x77) /\
                       (33 < val(s2n_connection_protocol_version_gcc13_O2
                         actual cmode cv sv) ==>
                         s2n_finish_read_result_gcc13_O2 H conn alg stype sb
                         sb2 ms1 est sm hs12 htype mn s /\ Q (word 0) s) /\
                       read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
                 word(s2n_advance_message_next_gcc13_O2 sm cmode (val htype)
                       (val mn)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE (MAP (\r. memory :> bytes r)
                [word_sub stackpointer (word(sk + 2080)),sk + 2080;
                 tlsb,libs2n_tls_size])
            else if ~(33 < val(s2n_connection_protocol_version_gcc13_O2 actual
              cmode cv sv))
            then MAYCHANGE (MAP (\r. memory :> bytes r)
                [word_sub stackpointer (word(sk + 2080)),sk + 2080;
                 hs,392;
                 word_add conn (word(s2n_connection__handshake__io + 24)),13;
                 iodata,val hwm;
                 ka,kl;
                 tlsb,libs2n_tls_size;
                 word_add conn (word
                   s2n_connection__handshake__message_number),4;
                 eloc,4;
                 word_add rctx (word 4),1])
            else (if val stype = 0 then
               (if s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn)
                 = CLIENT_FINISHED then MAYCHANGE [memory :> bytes(word_sub
                 stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
                         memory :> bytes(word_add hs (word
                           s2n_handshake_hashes__transcript_hash_digest),48);
                         memory :> bytes(word_add hs (word
                           s2n_handshake_hashes__hash_workspace),24);
                         memory :> bytes(word_add conn (word
                           s2n_tls13_secret_resumption),48);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) ws) else MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word(sk + 2080)),sk +
                 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) ws))
              else if val stype = 1 then MAYCHANGE [memory :> bytes(word_sub
                stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND regions ws))
              else if val stype = 2 then
               (if val est < 2 then MAYCHANGE [memory :> bytes(word_sub
                 stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_spub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_spriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_sss),24);
                         memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_cpriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_css),24);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND regions ws))
                 else MAYCHANGE [memory :> bytes(word_sub stackpointer
                 (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND regions ws)))
              else
               (if val est < 2 then MAYCHANGE [memory :> bytes(word_sub
                 stackpointer (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                         memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                         memory :> bytes(word_add conn (word s2n_wak_spub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_spriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_sss),24);
                         memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                         memory :> bytes(word_add conn (word
                           s2n_wak_cpriv),24);
                         memory :> bytes(word_add conn (word s2n_wak_css),24);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND regions ws))
                 else MAYCHANGE [memory :> bytes(word_sub stackpointer
                 (word(sk + 2080)),sk + 2080);
                         memory :> bytes(hs,392);
                         memory :> bytes(word_add conn
                           (word(s2n_connection__handshake__io + 24)),13);
                         memory :> bytes(iodata,val hwm);
                         memory :> bytes(ka,kl);
                         memory :> bytes(tlsb,libs2n_tls_size);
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
                         memory :> bytes(fr,frl);
                         memory :> bytes(word_add conn (word
                           s2n_connection__handshake__message_number),4);
                         memory :> bytes(eloc,4);
                         memory :> bytes(word_add rctx (word 4),1)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND regions
                 ws))))))`;;

let S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
