(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_shutdown(conn, blocked) in the image closes the struct s2n_connection *)
(* at conn (RFC 8446, 6.1): it closes the write side and then waits for the  *)
(* peer's close_notify. If conn or blocked is NULL, the error S2N_ERR_NULL   *)
(* is reported and the result is -1. Otherwise the 32-bit s2n_blocked_status *)
(* at blocked becomes 0 and:                                                 *)
(*                                                                           *)
(*  - s2n_shutdown_send(conn, blocked) sends what is pending and the closing *)
(*    alert (see s2n_shutdown_send_spec.ml); if that fails, the result is    *)
(*    -1;                                                                    *)
(*  - if an error alert has been received (error_alert_received ear not 0),  *)
(*    an alert is pending (writer_alert_out w or reader_alert_out r not 0,   *)
(*    one 16-bit load), the handshake is not complete                        *)
(*    (s2n_handshake_is_complete), QUIC is enabled (bit 2 of the 32-bit      *)
(*    flags cfl) or the blinding delay is not 0, the connection is closed    *)
(*    without waiting: s2n_connection_set_closed sets read_closed and        *)
(*    write_closed, *blocked becomes 0 and the result is 0;                  *)
(*  - otherwise *blocked becomes 1 (S2N_BLOCKED_ON_READ) and the loop reads  *)
(*    records until the flag close_notify_received (cnr) is set: when it is  *)
(*    set, *blocked becomes 0 and the result is 0; otherwise                 *)
(*    s2n_read_full_record reads a record (-1 if that fails), an SSL 2.0     *)
(*    record gives S2N_ERR_BAD_MESSAGE, a record whose content type is alert *)
(*    (21) is processed by s2n_process_alert_fragment (-1 if that fails: a   *)
(*    malformed or fatal alert; a close_notify sets close_notify_received    *)
(*    and read_closed; an ignored alert, user_canceled under TLS 1.3, wipes  *)
(*    alert_in), and s2n_record_wipe discards the record (-1 if that fails). *)
(*                                                                           *)
(* The loop is covered for the records that the peer sends: the bytes of the *)
(* stream of records (hb in header_in, ub left to read in buffer_in, and the *)
(* input inp rst of the receive callback, as in                              *)
(* s2n_read_full_record_spec.ml) are those of a list recs of whole records   *)
(* (t, v, f), tls_list tls_record recs (common/tls13.ml: content type t,     *)
(* version v, fragment f), followed by an incomplete one tl                  *)
(* (s2n_shutdown_tail_gcc13_O2 below: fewer than 5 bytes, or a header whose  *)
(* fragment has not fully arrived). The loop terminates: the result is 0     *)
(* with *blocked 0 and close_notify_received not 0 (a close_notify was       *)
(* received, which also sets read_closed; the statement gives neither flag   *)
(* otherwise, as the statement of s2n_process_alert_fragment leaves both     *)
(* open after an ignored alert), or -1 with *blocked 1 (a read failed, e.g.  *)
(* at the end of the records that have arrived, or an alert was malformed or *)
(* fatal); the receive callback has then consumed some bytes of its input.   *)
(* The records are read under the crypto parameters prm of the peer          *)
(* (s2n_record_parse_params_gcc13_O2 for a complete handshake: spp for a     *)
(* client, cp for a server) with an AEAD cipher of TLS 1.3 and a session key *)
(* whose AEAD context holds an algorithm (a not 0; as in                     *)
(* s2n_record_parse_spec.ml; the null cipher, CBC, composite, other stream   *)
(* ciphers and TLS 1.2 AEAD are excluded). With whole records to read, the   *)
(* statement assumes that recv_buffering (bit 21 of cfl) is off, that the    *)
(* bytes already buffered do not go beyond the first record, and that each   *)
(* record fits in buffer_in (5 + LENGTH f <= bsize, and the first one from   *)
(* its read cursor), so that buffer_in is consumed by each record and        *)
(* s2n_stuffer_shift is never called; with no whole record to read,          *)
(* recv_buffering may be on.                                                 *)
(*                                                                           *)
(* On all the paths after s2n_shutdown_send succeeds, the output of the send *)
(* callback has the pending bytes p and the records of the fragments of      *)
(* s2n_shutdown_send_spec.ml appended (the closing alert, close_notify if no *)
(* error alert is pending, unless an error alert was received or an alert    *)
(* was sent before); when it fails, a prefix of those bytes.                 *)
(*                                                                           *)
(* The write side is that of s2n_shutdown_send_spec.ml, whose conditions the *)
(* statement takes: TLS 1.3 (the byte actual_protocol_version is 34), kernel *)
(* TLS off for sending (bit 17 of cfl clear), room in out for the closing    *)
(* alert (at least 24 bytes in its buffer), an AEAD cipher for the writing   *)
(* direction with its context actx_o in AWS-LC's state am (the one of the    *)
(* key key_o, with the algorithm a_o and the key k_o), which is not the      *)
(* context actx of the peer's key, and the contract                          *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_writev for the   *)
(* content type alert (its theorem meets it,                                 *)
(* s2n_contracts_discharged_writev.ml). The two directions have the same     *)
(* crypto parameters prm (the client and the server parameters are the same, *)
(* as after the handshake of TLS 1.3): the sequence number at sa (8 bytes),  *)
(* the implicit IV ivp_o and the key key_o of the writing side are the       *)
(* fields of prm of the other direction than the peer's (ivp, seqp and key). *)
(* The send changes AWS-LC's region (ka,kl) only at the context actx_o       *)
(* (aead_frame), so that the AEAD context actx of the peer keeps its         *)
(* algorithm a and its key k, and the loop reads the records under it.       *)
(*                                                                           *)
(* The statement takes the assumptions of the specs of its callees, with the *)
(* regions of the send and the receive callbacks separate, and assumes that  *)
(* the connection has a send callback, that the region (sa,sl) is separate   *)
(* from the state of the read side (the fields of the peer in prm and        *)
(* AWS-LC's region (ka,kl)) and that the blob of in, which the error         *)
(* blinding of s2n_read_full_record may change, is separate from the         *)
(* configuration, the crypto parameters, the cipher structures and the code  *)
(* of the cache callback. The error blinding of s2n_read_full_record is      *)
(* given by the contract s2n_blinding_contract_gcc13_O2 of                   *)
(* s2n_connection_apply_error_blinding_spec.ml, as in                        *)
(* s2n_read_full_record_spec.ml and s2n_recv_impl_spec.ml, with the          *)
(* contracts of the library functions that the error blinding calls          *)
(* (nanosleep and RAND_public_bytes, with their GOT slots nsf and rpf and    *)
(* the decoder rko of AWS-LC's region; the contract                          *)
(* s2n_public_random_contract_gcc13_O2 of s2n_public_random, which has no    *)
(* proof: the rejection loop of that function ends only if the random        *)
(* generator does not return rejected numbers for ever, an environment       *)
(* hypothesis of a final claim that rests on this statement) and the clock   *)
(* callback clk of the configuration with the context cctx and its own       *)
(* region, the errno location (eloc,4). The facts that these contracts need  *)
(* are among the hypotheses: the configuration at cfg (not NULL, inside the  *)
(* address space) with its clock callback and context, the two GOT slots,    *)
(* the high water mark ihwm of the stuffer in (at most isize), and the data  *)
(* of in apart from the TLS block, the connection, AWS-LC's region and       *)
(* errno. The clock callback is also called by s2n_shutdown_send (through    *)
(* s2n_timer_elapsed) with its own region (fr,frl), which the statement of   *)
(* s2n_shutdown_send keeps apart from errno: this statement takes the        *)
(* contract of the callback for both regions, so that a callback that meets  *)
(* them changes neither. The default clock, which sets errno when            *)
(* clock_gettime fails, meets only the (eloc,4) contract, so s2n_shutdown is *)
(* not usable with the default clock until s2n_shutdown_send is restated.    *)
(* As the statements of s2n_flush and of s2n_shutdown_send do, it also asks  *)
(* that the cipher suite, the record algorithm and the cipher (cs, ra, c)    *)
(* are apart from NULL, the code of the image and errno, and from the        *)
(* regions that the function writes; not from the data of the image, in      *)
(* which the library's own cipher suites are (a first version of the         *)
(* restated statements asked it and was false for them).                     *)
(*                                                                           *)
(* Compared with the statement before the record layer was restated, it no   *)
(* longer covers a connection that is not TLS 1.3, one with kernel TLS on    *)
(* for sending, one with less than 24 bytes in the buffer of out, crypto     *)
(* parameters that differ between the two directions, and the null cipher on *)
(* the writing side (the read side was already restricted to an AEAD         *)
(* cipher); it needs a send callback, as before, and a different context for *)
(* each direction. It uses 80 bytes of stack for its frame and 4624 more for *)
(* its callees (s2n_read_full_record), below a stack pointer of at least     *)
(* 4704.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_closed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_alert_fragment_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_shutdown"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__recv"; "s2n_connection__send_io_context";
   "s2n_connection__recv_io_context"; "s2n_connection__write_timer";
   "s2n_connection__delay"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor";
   "s2n_connection__writer_alert_out"; "s2n_connection__reader_alert_out";
   "s2n_connection__reader_warning_out"; "s2n_connection__alert_sent";
   "s2n_connection__error_alert_received";
   "s2n_connection__close_notify_received";
   "s2n_connection__wire_bytes_out"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_connection__in_status"; "s2n_connection__header_in_data";
   "s2n_connection__header_in"; "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__write_cursor"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__alloced";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "s2n_connection_apply_error_blinding";
   "data_tls13_handshakes"; "data_tls13_state_machine"; "data_handshakes";
   "data_state_machine"; "libs2n_data"; "libs2n_data_size";
   "got_errno_location"; "got_memmove"; "got_memset"; "TLS_ALERT";
   "TLS_APPLICATION_DATA"; "S2N_SERVER"; "APPLICATION_DATA"; "S2N_ERR_NULL";
   "s2n_record_writev"; "s2n_config__send_buffer_size_override";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_record_algorithm__hmac_alg"; "s2n_cipher__io__aead__encrypt";
   "s2n_cipher__io__stream__encrypt"; "got_EVP_AEAD_CTX_seal";
   "got_s2n_unknown_protocol_version"; "data_s2n_unknown_protocol_version";
   "s2n_process_alert_fragment"; "s2n_record_wipe";
   "s2n_connection__header_in__high_water_mark";
   "s2n_connection__header_in__alloced";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__initial";
   "s2n_connection__in__high_water_mark"; "got_nanosleep";
   "got_RAND_public_bytes"; "got_clock_gettime"; "s2n_public_random";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__session_id_len";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__alert_in_data";
   "s2n_connection__alert_in"; "s2n_connection__alert_in__blob__size";
   "s2n_connection__alert_in__read_cursor";
   "s2n_connection__alert_in__write_cursor";
   "s2n_connection__alert_in__high_water_mark";
   "s2n_connection__alert_in__alloced"; "s2n_config__cache_delete";
   "s2n_config__cache_delete_data";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_config__alert_behavior";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm_size";
   "s2n_record_algorithm__flags"; "s2n_cipher_size";
   "s2n_cipher__io__stream__decrypt"; "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "s2n_cipher__io__aead__decrypt"; "s2n_session_key__evp_aead_ctx";
   "s2n_stream_cipher_null_endecrypt"; "data_s2n_null_cipher";
   "got_s2n_null_cipher"; "data_s2n_evp_hash"; "s2n_hash__copy";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_evp_hash_copy";
   "s2n_evp_hash_update"; "s2n_evp_hash_digest"; "got_EVP_MD_CTX_md";
   "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "got_EVP_DigestUpdate"; "got_EVP_AEAD_CTX_open"];;

(* ------------------------------------------------------------------------- *)
(* The records that the loop reads: a whole record (t, v, f) of the stream,  *)
(* with a content type whose bit 7 is clear (no SSL 2.0 header) and a        *)
(* fragment that fits in a buffer_in of bsz bytes; and the incomplete tail   *)
(* tl, read from the r-th byte of buffer_in (fewer than 5 bytes, or the      *)
(* header CONS t (APPEND (tls_u16 v) (tls_u16 len)) of a record of which     *)
(* fewer than 5 + len bytes have arrived).                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_shutdown_record_ok_gcc13_O2 = define
 `s2n_shutdown_record_ok_gcc13_O2 bsz (t:byte,v:int16,f:byte list) <=>
    ~bit 7 t /\ LENGTH f < 2 EXP 16 /\ 5 + LENGTH f <= bsz`;;

let s2n_shutdown_tail_gcc13_O2 = new_definition
 `s2n_shutdown_tail_gcc13_O2 r bsz (tl:byte list) <=>
    LENGTH tl < 5 /\ r <= bsz \/
    ?t v len. SUB_LIST(0,5) tl = CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
              ~bit 7 t /\ LENGTH tl < 5 + val len /\ r + val len <= bsz`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags clk cctx sendf recvf ctx rctx wrn w r asent
   ear cnr time0 delay odata osize orc owc p wbo cv1 mx rcd nxt sa sl sv st
   fr frl sm htype mn hs12 sm12 isv hwc hhwm hfl hb bdata bsize brc bwc bhwm
   bfl ub idata isize ic ifl wb rcl est eds mode cpv spv sidlen cov ctype
   arc awc ahwm afl cdel cdata fov ftype beh cb cbl cbv cw cwl ip cp spp prm
   cs ra c flg ivp mac seqp key ivb seq actx decf a k ovr mfl ivp_o ivb_o
   key_o actx_o encf_o a_o k_o (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (rko:num->R)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   am ka kl recs tl rst pc returnaddress stackpointer tga errf eloc mmf msf
   slf mdf szf fnf xff cpf duf opf nsf rpf ihwm tlsb ea el ev io iol outp
   intr rio riol inp rintr cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4704 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
      tga tlsb ea el ev eloc ctx io iol outp intr /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc rctx rio riol inp rintr) /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp prm cs ra c flg (word 2) (word 12) (word 0) (word 16)
      ivp_o ivb_o key_o actx_o encf_o a_o k_o cv1 mx rcd nxt sa sl /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx cgf /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev eloc 4 cctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl rko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl rko tlsb ea el ev /\
     s2n_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk cctx eloc 4 ka kl rko cgf /\
     s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
     (bit 3 fflags /\ ~(sidlen = word 0)
      ==> s2n_process_alert_fragment_cache_delete_contract_gcc13_O2
           cdel 256 cb cbl cbv cw cwl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4704),4704))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     nonoverlapping (word_sub stackpointer (word 4704),4704) (word 0,1) /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ~(cfg = word 0) /\ ~(odata = word 0) /\ ~(sendf = word 0) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val cfg + s2n_config_size <= 2 EXP 64 /\ val ihwm <= val isize /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          24 <= val osize /\ val odata + 5 < 2 EXP 64 /\ ~bit 17 cfl /\
          val htype < 256 /\ val mn < 32 /\
          (~(sm = word 2)
           ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn) <= APPLICATION_DATA) /\
          ~(isv = word 1) /\ ~bit 18 cfl /\
          val hwc <= val hhwm /\ val hhwm <= 5 /\
          ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
          val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
          ~bit 0 ifl /\
          val arc <= val awc /\ val awc <= val ahwm /\ val ahwm <= 2 /\
          ~bit 1 afl /\
          ~(c = word(pc + data_s2n_null_cipher)) /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0) /\
          aeadv am actx_o = SOME(a_o,k_o) /\ ~(actx = actx_o) /\
          (if mode = word 1 then spp else cp) = prm /\
          s2n_record_parse_peer_gcc13_O2 mode prm
            s2n_crypto_parameters__client_implicit_iv
            s2n_crypto_parameters__server_implicit_iv = ivp /\
          s2n_record_parse_peer_gcc13_O2 mode prm
            s2n_crypto_parameters__client_record_mac
            s2n_crypto_parameters__server_record_mac = mac /\
          s2n_record_parse_peer_gcc13_O2 mode prm
            s2n_crypto_parameters__client_sequence_number
            s2n_crypto_parameters__server_sequence_number = seqp /\
          s2n_record_parse_peer_gcc13_O2 mode prm
            s2n_crypto_parameters__client_key
            s2n_crypto_parameters__server_key = key /\
          APPEND hb (APPEND ub (inp rst)) =
          APPEND (tls_list tls_record recs) tl /\
          ALL (s2n_shutdown_record_ok_gcc13_O2 (val bsize)) recs /\
          (~(recs = [])
           ==> ~bit 21 cfl /\
               LENGTH hb + LENGTH ub <= 5 + LENGTH(SND(SND(HD recs))) /\
               (val brc + 5) - val hwc + LENGTH(SND(SND(HD recs))) <=
               val bsize) /\
          s2n_shutdown_tail_gcc13_O2
           (if recs = [] then (val brc + 5) - val hwc else 5) (val bsize) tl /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl;
            bdata,val bsize; rio,riol; prm,s2n_crypto_parameters_size;
            ka,kl; cb,cbl; cw,cwl] /\
          ALL (nonoverlapping (sa,sl))
           [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl;
            bdata,val bsize; rio,riol; prm,8; ivp,12; seqp,8;
            word_add key (word 8),8; ka,kl; cb,cbl; cw,cwl] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; sa,sl; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl;
            bdata,val bsize; rio,riol; idata,val isize;
            prm,s2n_crypto_parameters_size; ka,kl; cw,cwl]
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 4704),4704; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; sa,sl; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl; bdata,val bsize;
            rio,riol; idata,val isize; prm,s2n_crypto_parameters_size; ka,kl;
            cw,cwl]
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size] /\
          PAIRWISE nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size] /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size]
           [word 0,1; word pc,libs2n_size; ea,el] /\
          ALLPAIRS nonoverlapping
           [tlsb,libs2n_tls_size; odata,val osize; io,iol; eloc,4;
            blocked,4; cfg,s2n_config_size; fr,frl; ka,kl]
           [word 0,1] /\
          nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
          nonoverlapping (prm,s2n_crypto_parameters_size) (word 0,1) /\
          ALL (nonoverlapping (idata,val isize))
           [word_sub stackpointer (word 4704),4704; io,iol; blocked,4;
            rio,riol; cfg,s2n_config_size; prm,s2n_crypto_parameters_size;
            cb,cbl; tlsb,libs2n_tls_size; conn,s2n_connection_size; ka,kl;
            eloc,4])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_shutdown) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock))) s = clk /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock_ctx))) s =
                    cctx /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__cache_delete))) s = cdel /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__cache_delete_data))) s =
                    cdata /\
                    read (memory :> bytes8(word_add cfg
                     (word s2n_config__client_cert_auth_type_overridden))) s =
                    fov /\
                    read (memory :> bytes32(word_add cfg
                     (word s2n_config__client_cert_auth_type))) s = ftype /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__alert_behavior))) s = beh) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = rctx /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = wrn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__writer_alert_out))) s = w /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_alert_out))) s = r /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__alert_sent))) s = asent /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__error_alert_received))) s = ear /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__close_notify_received))) s =
               cnr /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__write_timer))) s = time0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__delay))) s = delay /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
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
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               hwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__high_water_mark))) s =
               hhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__header_in__alloced))) s = hfl /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),val hwc)) s =
               hb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ub /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ic /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = ic /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__high_water_mark))) s =
               ihwm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cpv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sidlen /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_cert_auth_type_overridden))) s =
               cov /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__client_cert_auth_type))) s =
               ctype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__alert_in))) s =
               word_add conn (word s2n_connection__alert_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__blob__size))) s =
               word 2 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__read_cursor))) s =
               arc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__write_cursor))) s =
               awc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__high_water_mark))) s =
               ahwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__alert_in__alloced))) s = afl /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 prm) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = word 2 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s =
               word 12 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s =
               word 0 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = word 16 /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__decrypt))) s = decf /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf_o /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytelist(ivp_o,12)) s = ivb_o /\
               read (memory :> bytes64(word_add key_o
                      (word s2n_session_key__evp_aead_ctx))) s = actx_o /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes(rio,riol)) s = rst /\
               read (memory :> bytes(cb,cbl)) s = cbv /\
               read (memory :> bytes(ka,kl)) s = am /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_nanosleep))) s = nsf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0xffffffff /\
                  (?m. m <= LENGTH p +
                            LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                    (s2n_shutdown_send_fragments_gcc13_O2
                                      (bit 2 cfl \/ bit 1 fflags) ear asent
                                      wrn w r)) /\
                       outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (s2n_records_gcc13_O2 rcd nxt sv
                              (s2n_shutdown_send_fragments_gcc13_O2
                                (bit 2 cfl \/ bit 1 fflags) ear asent
                                wrn w r))))) \/
                  outp(read (memory :> bytes(io,iol)) s) =
                  APPEND (outp st)
                   (APPEND p
                     (s2n_records_gcc13_O2 rcd nxt sv
                       (s2n_shutdown_send_fragments_gcc13_O2
                         (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r))) /\
                  (if ~(ear = word 0) \/ ~(w = word 0) \/ ~(r = word 0) \/
                      ~(s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12
                         (val htype) (val mn) \/ bit 20 cfl) \/
                      bit 2 cfl \/ ~(delay = word 0)
                   then
                     read X0 s = word 0 /\
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__write_closed))) s = word 1
                   else if ~(cnr = word 0) then
                     read X0 s = word 0 /\
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__write_closed))) s = word 1
                   else
                     (read X0 s = word 0 /\
                      read (memory :> bytes32 blocked) s = word 0 /\
                      ~(read (memory :> bytes32(word_add conn
                         (word s2n_connection__close_notify_received))) s =
                        word 0) \/
                      read X0 s = word 0xffffffff /\
                      read (memory :> bytes32 blocked) s = word 1) /\
                     (?m. m <= LENGTH(inp rst) /\
                          inp(read (memory :> bytes(rio,riol)) s) =
                          SUB_LIST(m,LENGTH(inp rst) - m) (inp rst)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4704),
                                            4704);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4704),
                                            4704);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,s2n_connection_size);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(fr,frl);
                            memory :> bytes(bdata,val bsize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(seqp,8);
                            memory :> bytes(mac,432);
                            memory :> bytes(ka,kl);
                            memory :> bytes(cw,cwl);
                            memory :> bytes(rio,riol)]))`;;

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
