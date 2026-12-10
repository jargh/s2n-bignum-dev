(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_recv_impl(conn, buf, size, blocked) in the image reads application    *)
(* data from the struct s2n_connection at conn into the size bytes at buf    *)
(* (RFC 8446, 5.2) and reports in the 32-bit s2n_blocked_status at blocked   *)
(* whether it stopped for lack of data. It returns the number of bytes       *)
(* copied, or -1. The code does the following.                               *)
(*                                                                           *)
(*   - A negative size (bit 63 of the 64-bit size) reports S2N_ERR_SAFETY    *)
(*     and returns -1 before anything else.                                  *)
(*                                                                           *)
(*   - It initialises a local blob that points to buf (s2n_blob_init) with   *)
(*     the size 0, sets *blocked to 1 and asks                               *)
(*     s2n_connection_check_io_status whether the connection is readable     *)
(*     (this depends on its read_closed and write_closed flags and on the    *)
(*     protocol version). If it is not, a connection that has received a     *)
(*     close_notify (s2n_atomic_flag_test of close_notify_received) sets     *)
(*     *blocked to 0 and returns 0; any other reports S2N_ERR_CLOSED and     *)
(*     returns -1.                                                           *)
(*                                                                           *)
(*   - If QUIC is enabled (bit 2 of the first byte of the connection or bit  *)
(*     1 of the first byte of its configuration) it reports                  *)
(*     S2N_ERR_UNSUPPORTED_WITH_QUIC and returns -1; if                      *)
(*     s2n_early_data_validate_recv fails (S2N_ERR_EARLY_DATA_NOT_ALLOWED)   *)
(*     it returns -1.                                                        *)
(*                                                                           *)
(*   - For a size of 0 the loop is skipped: *blocked becomes 0 if the        *)
(*     stuffer in has no unread byte (its read and write cursors are equal)  *)
(*     and the result is 0.                                                  *)
(*                                                                           *)
(*   - Otherwise a loop runs, until the bytes wanted have been copied or a   *)
(*     record gives nothing more. An iteration checks again that the         *)
(*     connection is readable (if not it exits as below), then calls         *)
(*     s2n_read_full_record. If that fails with nothing copied yet and the   *)
(*     error S2N_ERR_IO_BLOCKED, the result is -1; with another error (after *)
(*     some bytes were copied, one other than S2N_ERR_CLOSED and             *)
(*     S2N_ERR_IO_BLOCKED, which end the loop with the bytes copied) the     *)
(*     code asks s2n_allowed_to_cache_connection and, if it says yes and the *)
(*     connection has a session id, calls the cache_delete callback of the   *)
(*     configuration with the session id; the result is -1.                  *)
(*                                                                           *)
(*   - A record in the SSL 2.0 format, a leftover post_handshake.in with a   *)
(*     nonzero high water mark, or a record of another content type than     *)
(*     those below report S2N_ERR_BAD_MESSAGE (-1); an allocated             *)
(*     post_handshake.in is freed (-1 if that fails). A handshake record     *)
(*     (22) goes to s2n_post_handshake_recv (an error S2N_ERR_IO_BLOCKED is  *)
(*     ignored, any other applies the error blinding and gives -1) and an    *)
(*     alert (21) to s2n_process_alert_fragment (-1 if it fails); after      *)
(*     these, and for a change cipher spec (20), s2n_record_wipe discards    *)
(*     the record (-1 if it fails) and the loop goes on.                     *)
(*                                                                           *)
(*   - For application data (23) min(bytes available in the stuffer in,      *)
(*     bytes still wanted) bytes are copied to the output by                 *)
(*     s2n_stuffer_erase_and_read (they are overwritten with zeros in the    *)
(*     stuffer). If the stuffer in is then empty, s2n_record_wipe discards   *)
(*     the record. The loop goes on while bytes are still wanted, provided   *)
(*     nothing has been copied yet or bit 15 of the first 32-bit word of the *)
(*     configuration is set.                                                 *)
(*                                                                           *)
(*   - On exit *blocked becomes 0 if the stuffer in has no unread byte, and  *)
(*     stays 1 otherwise; the result is the number of bytes copied.          *)
(*                                                                           *)
(* The statement covers the early exits (a negative size, a connection that  *)
(* is not readable, QUIC, early data, a size of 0) and the first iteration   *)
(* of the loop for a stream (the bytes of header_in, of buffer_in and the    *)
(* input inp of the receive callback, as in s2n_read_full_record_spec.ml)    *)
(* that starts with one authentic record of application data of TLS 1.3      *)
(* (type 23, version 0x0303, fragment f, tl the bytes after it; the AEAD     *)
(* opening of f gives pt, whose padding removed is the content cn, with 1 <= *)
(* LENGTH cn). The post_handshake.in stuffer is empty, the stuffer in has no *)
(* unread byte, and either bit 15 of the first word of the configuration is  *)
(* clear or sz <= LENGTH cn, so that the loop ends after the first record.   *)
(*                                                                           *)
(* The result is -1 with *blocked 1 (the read failed: the error              *)
(* S2N_ERR_IO_BLOCKED, or another one, with the callbacks of the cache) or   *)
(* MIN (LENGTH cn) (val sz), with the first bytes of cn at buf. If the       *)
(* record fitted (LENGTH cn <= val sz) the stuffer in was wiped: *blocked is *)
(* 0 and in_status is 0, as are the cursors of in; otherwise *blocked stays  *)
(* 1, in_status is 1 and the read cursor of in is val sz, its write cursor   *)
(* LENGTH cn.                                                                *)
(*                                                                           *)
(* The theorem of s2n_read_full_record that the code uses here is that of    *)
(* s2n_read_full_record_keep_spec.ml (proved in                              *)
(* s2n_read_full_record_keep_proof.ml): the statement of                     *)
(* s2n_read_full_record_spec.ml with one addition to the precondition and    *)
(* the postcondition, the length of the session id of the connection (sid0), *)
(* which the code of s2n_read_full_record and its callees do not write, and  *)
(* which is kept, as the configuration pointer cfg, when it returns -1 (the  *)
(* statement of s2n_read_full_record_spec.ml does not give them because its  *)
(* frame is the whole connection). The statement below is relative to this   *)
(* theorem, as it is to those of the other callees (the proof of             *)
(* s2n_recv_impl leaves it as a hypothesis), and so to the contracts that    *)
(* the theorem takes as antecedents: the contract                            *)
(* s2n_blinding_contract_gcc13_O2 of the error blinding                      *)
(* (s2n_connection_apply_error_blinding_spec.ml; its discharge lemma is      *)
(* S2N_BLINDING_CONTRACT_DISCHARGE in s2n_contracts_discharged_blinding.ml), *)
(* the contracts of the library functions that the error blinding calls (the *)
(* monotonic clock callback clk of the configuration with its context cctx   *)
(* and its own region, which is the errno location (eloc,4), nanosleep and   *)
(* RAND_public_bytes with their GOT slots nsf and rpf and the decoder rko of *)
(* AWS-LC's region) and the contract s2n_public_random_contract_gcc13_O2 of  *)
(* s2n_public_random, which has no proof (the rejection loop of that         *)
(* function ends only if the random generator does not return rejected       *)
(* numbers for ever: an environment hypothesis of the final theorem,         *)
(* CONTRACT_AUDIT.md). They stand as antecedents of the statement below      *)
(* where the contract of the earlier version stood, and the facts that their *)
(* preconditions need are among its hypotheses: the clock callback and its   *)
(* context in the configuration at cfg, the GOT slots, and the high water    *)
(* mark ihwm of the stuffer in (at most isize); the regions that the error   *)
(* blinding needs apart (the configuration, the data of in) are among the    *)
(* pairwise disjoint regions below. The statement is otherwise unchanged     *)
(* except that it no longer has the region (sa,sl) that the earlier contract *)
(* changed: the error blinding writes the region of the clock callback,      *)
(* which is the errno location (eloc,4).                                     *)
(*                                                                           *)
(* It uses 128 bytes of stack for its frame and 4624 more for its callees    *)
(* (4752 below the stack pointer in all).                                    *)
(* ========================================================================= *)
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_allowed_to_cache_connection_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_alert_fragment_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_recv_impl"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__config"; "s2n_connection__session_id_len";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__mode"; "s2n_connection__early_data_state";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_connection__close_notify_received"; "s2n_connection__in_status";
   "s2n_connection__header_in_data"; "s2n_connection__header_in";
   "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__header_in__high_water_mark";
   "s2n_connection__header_in__alloced"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark";
   "s2n_connection__buffer_in__alloced"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__blob__allocated";
   "s2n_connection__in__blob__growable"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__high_water_mark";
   "s2n_connection__in__alloced"; "s2n_connection__in__tainted";
   "s2n_connection__recv"; "s2n_connection__recv_io_context";
   "s2n_connection__wire_bytes_in"; "s2n_connection__initial";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__post_handshake__in";
   "s2n_connection__post_handshake__in__high_water_mark";
   "s2n_config__cache_delete"; "s2n_config__cache_delete_data";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type";
   "s2n_crypto_parameters_size"; "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_crypto_parameters__server_record_mac";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_crypto_parameters__client_key"; "s2n_crypto_parameters__server_key";
   "s2n_cipher_suite_size"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm_size"; "s2n_record_algorithm__flags";
   "s2n_cipher_size"; "s2n_cipher__io__stream__decrypt";
   "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "s2n_cipher__io__aead__decrypt"; "s2n_session_key__evp_aead_ctx";
   "s2n_stream_cipher_null_endecrypt"; "data_s2n_null_cipher";
   "got_s2n_null_cipher"; "data_s2n_evp_hash"; "s2n_hash__copy";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_evp_hash_copy";
   "s2n_evp_hash_update"; "s2n_evp_hash_digest"; "data_tls13_handshakes";
   "data_tls13_state_machine"; "data_handshakes"; "data_state_machine";
   "libs2n_data"; "libs2n_data_size"; "got_errno_location"; "got_memmove";
   "got_memset"; "got_EVP_AEAD_CTX_open"; "S2N_TLS13";
   "TLS_APPLICATION_DATA"; "S2N_SERVER"; "END_OF_EARLY_DATA";
   "S2N_ERR_SAFETY"; "S2N_ERR_CLOSED"; "S2N_ERR_UNSUPPORTED_WITH_QUIC";
   "S2N_ERR_EARLY_DATA_NOT_ALLOWED"; "s2n_read_full_record";
   "s2n_public_random"; "got_nanosleep"; "got_RAND_public_bytes";
   "got_clock_gettime"; "s2n_config__monotonic_clock";
   "s2n_config__monotonic_clock_ctx"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn buf sz blocked b0 cfl cfb cfg cfw fflags cdel cdata fov ftype rcl wcl
   cnr sidlen isv hwc hhwm hfl hb bdata bsize brc bwc bhwm bfl ub idata isize
   ic ifl recvf ctx wb est apv eds mode cpv spv sm htype mn hs12 sm12 ip cp
   spp prm cs ra c flg ivp mac seqp key ivb seq actx decf a k t v len f tl pt
   np cn cb cbl cbv cw cwl cr0 cr1 cr2 cr3 cr4 cr5 cr6 cr7 cr8 cr9
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (rko:num->R)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am ka kl nsf rpf clk cctx ihwm pc returnaddress stackpointer tga errf
   eloc mmf msf opf tlsb ea el ev io iol st inp intr cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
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
     nonoverlapping (word_sub stackpointer (word 4752),4752) (word 0,1) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(blocked = word 0) /\
     ~(cfg = word 0) /\ val cfg + s2n_config_size <= 2 EXP 64 /\
     val ihwm <= val isize /\
     ~(buf = word 0) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     ~(isv = word 1) /\ ~bit 18 cfl /\ ~bit 21 cfl /\
     val hwc <= val hhwm /\ val hhwm <= 5 /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     ~bit 0 ifl /\
     ~(c = word(pc + data_s2n_null_cipher)) /\
     bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0) /\
     apv = word S2N_TLS13 /\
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
     t = word TLS_APPLICATION_DATA /\ v = word 0x303 /\ LENGTH f = val len /\
     APPEND hb (APPEND ub (inp st)) =
     APPEND (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) f) tl /\
     LENGTH hb + LENGTH ub <= 5 + val len /\
     (val brc + 5) - val hwc + val len <= val bsize /\
     OPEN a k (tls_record_nonce ivb (tls_num seq))
          (CONS t (APPEND (tls_u16 v) (tls_u16 len))) f = SOME pt /\
     tls_unpad 0 (REVERSE pt) = SOME(cn,word TLS_APPLICATION_DATA,np) /\
     1 <= LENGTH cn /\ (~bit 15 cfw \/ val sz <= LENGTH cn) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4752),4752; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; blocked,4; bdata,val bsize;
       prm,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4;
       idata,val isize; cw,cwl] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4752),4752; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; blocked,4; bdata,val bsize;
       prm,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4;
       idata,val isize; cw,cwl]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; cb,cbl; cfg,s2n_config_size; cs,s2n_cipher_suite_size;
       ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     (~bit 63 sz
      ==> ALL (nonoverlapping (buf,val sz))
           [word_sub stackpointer (word 4752),4752; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; blocked,4; bdata,val bsize;
            prm,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4;
            idata,val isize; cw,cwl; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el; cb,cbl;
            cfg,s2n_config_size; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size; c,s2n_cipher_size]) /\
     nonoverlapping (cb,cbl) (cw,cwl) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (prm,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_recv_impl) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = buf /\ read X2 s = sz /\
               read X3 s = blocked /\
               read (memory :> bytes32 blocked) s = b0 /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes8 conn) s = cfb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes32 cfg) s = cfw /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock_ctx))) s = cctx /\
               read (memory :> bytes8 cfg) s = fflags /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__cache_delete))) s = cdel /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__cache_delete_data))) s = cdata /\
               read (memory :> bytes8(word_add cfg
                (word s2n_config__client_cert_auth_type_overridden))) s =
               fov /\
               read (memory :> bytes32(word_add cfg
                      (word s2n_config__client_cert_auth_type))) s = ftype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__write_closed))) s = wcl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__close_notify_received))) s =
               cnr /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__session_id_len))) s = sidlen /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cpv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__post_handshake__in))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__post_handshake__in__high_water_mark)))
                    s = word 0 /\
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
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes(conn,576)) s = cr0 /\
               read (memory :> bytes(word_add conn (word 592),1032)) s =
               cr1 /\
               read (memory :> bytes(word_add conn (word 1629),27)) s =
               cr2 /\
               read (memory :> bytes(word_add conn (word 1668),28)) s =
               cr3 /\
               read (memory :> bytes(word_add conn (word 1709),3)) s =
               cr4 /\
               read (memory :> bytes(word_add conn (word 1752),40)) s =
               cr5 /\
               read (memory :> bytes(word_add conn (word 1796),300)) s =
               cr6 /\
               read (memory :> bytes(word_add conn (word 2104),16)) s =
               cr7 /\
               read (memory :> bytes(word_add conn (word 2124),1461)) s =
               cr8 /\
               read (memory :> bytes(word_add conn (word 3587),693)) s =
               cr9 /\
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
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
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
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(io,iol)) s = st /\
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
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if bit 63 sz then
                  read X0 s = word 0xffffffffffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes32 blocked) s = b0
                else if ~s2n_io_status_gcc13_O2 (word 1) (~(rcl = word 0))
                          (~(wcl = word 0))
                          (s2n_connection_protocol_version_gcc13_O2
                            apv mode cpv spv) then
                  (if ~(cnr = word 0) then
                     read X0 s = word 0 /\
                     read (memory :> bytes32 blocked) s = word 0
                   else
                     read X0 s = word 0xffffffffffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_CLOSED /\
                     read (memory :> bytes32 blocked) s = word 1)
                else if bit 2 cfb \/ bit 1 fflags then
                  read X0 s = word 0xffffffffffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_WITH_QUIC /\
                  read (memory :> bytes32 blocked) s = word 1
                else if s2n_early_data_io_gcc13_O2
                          (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn)) cfl mode eds /\
                        ~(bit 9 cfl /\ mode = word S2N_SERVER /\
                          eds = word 3 /\
                          s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn) = END_OF_EARLY_DATA) then
                  read X0 s = word 0xffffffffffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_EARLY_DATA_NOT_ALLOWED /\
                  read (memory :> bytes32 blocked) s = word 1
                else if sz = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32 blocked) s = word 0
                else
                  read X0 s = word 0xffffffffffffffff /\
                  read (memory :> bytes32 blocked) s = word 1 \/
                  read X0 s = word(MIN (LENGTH cn) (val sz)) /\
                  read (memory :> bytelist(buf,MIN (LENGTH cn) (val sz))) s =
                  SUB_LIST(0,MIN (LENGTH cn) (val sz)) cn /\
                  (if LENGTH cn <= val sz then
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in_status))) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__read_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__write_cursor))) s =
                     word 0
                   else
                     read (memory :> bytes32 blocked) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in_status))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__read_cursor))) s =
                     word(val sz) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__write_cursor))) s =
                     word(LENGTH cn))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4752),4752);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(blocked,4);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(buf,val sz);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(cw,cwl)])`;;

let () = if frees S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
         then failwith "S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT";;

let S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
