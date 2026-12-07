(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_key_update_send(conn, blocked) in the image sends a KeyUpdate message *)
(* (RFC 8446, 4.6.3) and updates the sending keys of the struct              *)
(* s2n_connection at conn, if the keys have protected as many records as     *)
(* their cipher allows or an update was requested; the 32-bit flag           *)
(* key_update_pending of the connection (kup, a struct s2n_atomic_flag at    *)
(* s2n_connection__key_update_pending) tells whether one was. In order:      *)
(*                                                                           *)
(*  - if conn is NULL, or the pointer secure of the connection (the crypto   *)
(*    parameters in use, which the statement takes to be those of the        *)
(*    writing side, cpar) is NULL, the error S2N_ERR_NULL is reported, and   *)
(*    if the protocol version (the byte actual_protocol_version) is at most  *)
(*    33 the error S2N_ERR_SAFETY is, and the result is -1 (the statement    *)
(*    assumes conn and secure not NULL and the version 34, TLS 1.3, which    *)
(*    its callers ensure);                                                   *)
(*  - s2n_connection_get_sequence_number gives the blob over the 8-byte      *)
(*    sequence number sv of the writing side (at sa in cpar), and            *)
(*    s2n_check_record_limit sets the flag if the limit of the cipher        *)
(*    (lim, the encryption_limit of its record algorithm) is at most that    *)
(*    number (tls_num of its 8 bytes in network order); neither fails for    *)
(*    the 32-bit mode (0 or 1, which the statement assumes) and pointers     *)
(*    that the statement assumes;                                            *)
(*  - if the flag is not set, the result is 0 and nothing else changes (the *)
(*    frame has the flag, which s2n_check_record_limit may write);           *)
(*  - otherwise (the statement assumes kernel TLS off: bit 17 of the flags   *)
(*    word cfl clear; with it set the code reports S2N_ERR_KTLS_KEYUPDATE   *)
(*    and the result is -1): s2n_flush(conn, blocked) sends the bytes p      *)
(*    pending in the output stuffer out and the pending warning alert w      *)
(*    (as in s2n_flush_spec.ml; a failure gives the result -1), then the     *)
(*    5 bytes of the message [24; 0; 0; 1; rv], tls_handshake (24,[rv]) of   *)
(*    common/tls13.ml with the request rv, the byte at                       *)
(*    data_key_update_request_val, are written in the frame by               *)
(*    s2n_key_update_write over a blob made by s2n_blob_init, and            *)
(*    s2n_record_write(conn, TLS_HANDSHAKE, blob) writes them as one record  *)
(*    into the empty out with the old keys (a failure gives the result -1,   *)
(*    and the record stays unsent in out). Then                              *)
(*    s2n_update_application_traffic_keys(conn, mode, SENDING) derives the   *)
(*    next traffic secret (RFC 8446, 7.2) and from it a new key and IV: it   *)
(*    replaces the secret in the connection, resets the sequence number to   *)
(*    0, sets the IV and the key of the AEAD context in AWS-LC's state, and  *)
(*    counts the update in the byte send_key_updated (saturating at 255).    *)
(*    The flag is cleared by s2n_atomic_flag_clear and s2n_flush sends the   *)
(*    record (a failure gives the result -1); the result is 0.               *)
(*                                                                           *)
(* On success the output of the send callback (outp of its state) has p, the *)
(* records of the alert (none for QUIC or w = 0) and the KeyUpdate record    *)
(* appended, out is empty, the pending alert w and the flag are 0, *blocked  *)
(* is 0, the sequence number is 0 and the record layer has new keys: the     *)
(* contract of s2n_record_writev (s2n_record_write_writev_contract2_gcc13_   *)
(* O2) holds again, for each content type but change_cipher_spec, for some   *)
(* view cv1', IV ivb', key k', AWS-LC state m' and record functions rcd' and *)
(* nxt'. On failure some prefix of those bytes has been sent.                *)
(*                                                                           *)
(* s2n_update_application_traffic_keys is not proved: it is the hypothesis   *)
(* s2n_uatk_contract_gcc13_O2 below, of a fixed form that states what the    *)
(* statement uses: the result, the counter, the sequence number and the new  *)
(* record layer, and that the function writes only the n bytes of stack      *)
(* window, the thread-local block, the secrets of the connection (the client *)
(* and server application traffic secrets, 96 bytes at 376), the counter,    *)
(* the sequence number, the IV and AWS-LC's region. The rest of the          *)
(* statement assumes what s2n_flush_spec.ml and s2n_record_write_spec.ml do  *)
(* (TLS 1.3, the contract s2n_record_write_writev_contract2_gcc13_O2, an     *)
(* AEAD context in AWS-LC's state mst for an AEAD cipher, valid stuffers, a  *)
(* configuration that is not NULL, and separate regions), and room in the    *)
(* empty out for the record of the message (its 5 bytes fit in one record: 5 *)
(* <= mx; plus 5 or 22 bytes of overhead) and for an alert (24 bytes). The   *)
(* function uses 128 bytes of stack for its frame, and below it sk bytes for *)
(* its callees.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_record_limit_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_clear_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_key_update_send"; "s2n_update_application_traffic_keys";
   "s2n_record_writev"; "s2n_connection_size"; "s2n_connection__secure";
   "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__send_io_context"; "s2n_connection__mode";
   "s2n_connection__key_update_pending"; "s2n_connection__send_key_updated";
   "s2n_connection__out"; "s2n_connection__out__blob__size";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__reader_warning_out"; "s2n_connection__wire_bytes_out";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__initial"; "s2n_connection__actual_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_config_size"; "s2n_config__send_buffer_size_override";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm_size";
   "s2n_record_algorithm__hmac_alg"; "s2n_record_algorithm__flags";
   "s2n_record_algorithm__encryption_limit"; "s2n_cipher_size";
   "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size";
   "s2n_cipher__io__aead__tag_size"; "s2n_cipher__io__aead__encrypt";
   "s2n_cipher__io__stream__encrypt"; "s2n_session_key__evp_aead_ctx";
   "data_s2n_null_cipher"; "got_s2n_null_cipher";
   "data_s2n_unknown_protocol_version"; "got_s2n_unknown_protocol_version";
   "data_key_update_request_val"; "got_EVP_AEAD_CTX_seal"; "got_memmove";
   "got_errno_location"; "libs2n_data"; "libs2n_data_size"; "TLS_HANDSHAKE";
   "TLS_ALERT"; "s2n_stream_cipher_null_endecrypt"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_update_application_traffic_keys at f for the sending  *)
(* side (its third argument 0, SENDING) of the connection conn with the mode *)
(* in w1 and the record layer of the contract                                *)
(* s2n_record_write_writev_contract2_gcc13_O2 (the same parameters, without  *)
(* the contents ivb, k and cv1, which the contract takes for any value): for *)
(* a 16-byte aligned stack pointer whose window of n bytes below it is apart *)
(* from the regions nl, called with the view cv1 of the connection (its      *)
(* bytes from 4 to out), the counter c0 (the byte send_key_updated), the     *)
(* sequence number sv at sa, the IV ivb at ivp and AWS-LC's state m (with    *)
(* the AEAD context of key k for an AEAD cipher), it returns a result in w0  *)
(* that is negative (a failure; it may have changed any of the regions that  *)
(* it is allowed to) or 0, and then the counter is c0 plus 1 (saturating at  *)
(* 255), the sequence number is 0, and the record layer is a new one: for a  *)
(* view cv1', an IV ivb', a key k', a state m' of AWS-LC (the AEAD context   *)
(* with the key k', for an AEAD cipher) and record functions rcd' and nxt',  *)
(* the contract of s2n_record_writev holds for each content type but         *)
(* change_cipher_spec, with the same connection and cipher as before. The    *)
(* function changes only the registers that the ABI allows, x18 and x30, the *)
(* window, the thread-local block, the 96 bytes of secrets of the connection *)
(* (the client and server application traffic secrets, at offset 376), the   *)
(* counter, the sequence number, the IV and AWS-LC's region.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_uatk_contract_gcc13_O2 = new_definition
 `s2n_uatk_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (slf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (conn:int64) (cfg:int64) (ovr:int32) (mfl:int16) (htype:int32)
    (mode:int32) (spv:byte) (ip:int64) (cp:int64) (spp:int64) (p:int64)
    (cs:int64) (ra:int64) (c:int64) (flg:int32) (cty:int32) (fiv:byte)
    (riv:byte) (tag:byte) (ivp:int64) (keyp:int64) (actx:int64)
    (encf:int64) (a:num) (mx:num) (sa:int64) (sl:num)
    (nl:(int64#num)list) <=>
  !cv1 ivb k m sv c0 returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n)) nl
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = mode /\ read W2 s = word 0 /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__send_key_updated))) s = c0 /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes(ka,kl)) s = m /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (bit 31 (read X0 s) \/
                read X0 s = word 0 /\
                read (memory :> bytes8(word_add conn
                       (word s2n_connection__send_key_updated))) s =
                (if c0 = word 255 then c0 else word_add c0 (word 1)) /\
                read (memory :> bytes(sa,sl)) s = 0 /\
                (?cv1' ivb' k' m' rcd' nxt'.
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1' /\
                   read (memory :> bytelist(ivp,12)) s = ivb' /\
                   read (memory :> bytes(ka,kl)) s = m' /\
                   (~(c = word(pc + data_s2n_null_cipher))
                    ==> aeadv m' actx = SOME(a,k')) /\
                   (!ct. ~(ct = word 20)
                         ==> s2n_record_write_writev_contract2_gcc13_O2
                              (word(pc + s2n_record_writev)) pc tga mmf slf
                              tlsb ea el ev ka kl aeadv blkv cipv ko SEAL
                              conn ct cfg ovr mfl htype mode spv ip cp spp p
                              cs ra c flg cty fiv riv tag ivp ivb' keyp actx
                              encf a k' cv1' mx rcd' nxt' sa sl))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn (word 376),96);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__send_key_updated),1);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ivp,12);
                      memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags w sendf ctx cv1 odata osize orc owc p wbo kup
   c0 rv lim mx rcd nxt sa sl sv io iol st outp intr ovr mfl htype mode spv
   ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k mst
   ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer sk tga errf eloc mmf slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4400 <= val stackpointer /\ 4272 <= sk /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     (!ct. ~(ct = word 20)
           ==> s2n_record_write_writev_contract2_gcc13_O2
                (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev
                ka kl aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode
                spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp
                actx encf a k cv1 mx rcd nxt sa sl) /\
     s2n_uatk_contract_gcc13_O2
      (word(pc + s2n_update_application_traffic_keys)) sk pc tga mmf slf
      tlsb ea el ev ka kl aeadv blkv cipv ko SEAL conn cfg ovr mfl htype mode
      spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp keyp actx encf a mx
      sa sl
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
       odata,val osize; cpar,s2n_crypto_parameters_size; io,iol; eloc,4;
       blocked,4; ka,kl; cs,s2n_cipher_suite_size;
       ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),sk + 128))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ~(conn = word 0) /\ ~(blocked = word 0) /\ ~(odata = word 0) /\
     ~(cfg = word 0) /\ ~bit 17 cfl /\ val mode <= 1 /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv mst actx = SOME(a,k)) /\
     (~(w = word 0) ==> 24 <= val osize) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     5 <= mx /\
     5 + (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <=
     val osize /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word(sk + 128)),sk + 128;
       tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     ALLPAIRS nonoverlapping
      [conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl]
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      [word 0,1; word pc,libs2n_size; ea,el] /\
     ALL (nonoverlapping (cfg,s2n_config_size))
      [word_sub stackpointer (word(sk + 128)),sk + 128; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4; ka,kl;
       cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_update_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = cpar /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes8 cfg) s = fflags /\
               read (memory :> bytes32(word_add cfg
                      (word s2n_config__send_buffer_size_override))) s =
               ovr /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = w /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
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
                      (word s2n_connection__key_update_pending))) s = kup /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__send_key_updated))) s = c0 /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes64(word_add ra
                      (word s2n_record_algorithm__encryption_limit))) s =
               lim /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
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
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes8
                      (word(pc + data_key_update_request_val))) s = rv /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = mst)
          (\s. read PC s = returnaddress /\
               (if (if val lim <= tls_num(bytelist_of_num 8 sv)
                    then word 1 else kup) = word 0
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__key_update_pending))) s = kup
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (APPEND
                        (s2n_records_gcc13_O2 rcd nxt sv
                          (s2n_flush_alerts_gcc13_O2
                            (bit 2 cfl \/ bit 1 fflags) w))
                        (rcd (s2n_record_state_gcc13_O2 nxt sv
                               (s2n_flush_alerts_gcc13_O2
                                 (bit 2 cfl \/ bit 1 fflags) w))
                             (word TLS_HANDSHAKE)
                             (tls_handshake(word 24,[rv]))))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH p +
                          LENGTH
                           (APPEND
                             (s2n_records_gcc13_O2 rcd nxt sv
                               (s2n_flush_alerts_gcc13_O2
                                 (bit 2 cfl \/ bit 1 fflags) w))
                             (rcd (s2n_record_state_gcc13_O2 nxt sv
                                    (s2n_flush_alerts_gcc13_O2
                                      (bit 2 cfl \/ bit 1 fflags) w))
                                  (word TLS_HANDSHAKE)
                                  (tls_handshake(word 24,[rv])))))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__key_update_pending))) s =
                   word 0 /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__send_key_updated))) s =
                   (if c0 = word 255 then c0 else word_add c0 (word 1)) /\
                   read (memory :> bytes(sa,sl)) s = 0 /\
                   (?cv1' ivb' k' m' rcd' nxt'.
                      read (memory :> bytes(word_add conn (word 4),1748)) s =
                      cv1' /\
                      read (memory :> bytelist(ivp,12)) s = ivb' /\
                      read (memory :> bytes(ka,kl)) s = m' /\
                      (~(c = word(pc + data_s2n_null_cipher))
                       ==> aeadv m' actx = SOME(a,k')) /\
                      (!ct. ~(ct = word 20)
                            ==> s2n_record_write_writev_contract2_gcc13_O2
                                 (word(pc + s2n_record_writev)) pc tga mmf
                                 slf tlsb ea el ev ka kl aeadv blkv cipv ko
                                 SEAL conn ct cfg ovr mfl htype mode spv ip
                                 cp spp cpar cs ra c flg cty fiv riv tag ivp
                                 ivb' keyp actx encf a k' cv1' mx rcd' nxt'
                                 sa sl))) \/
                   read X0 s = word 0xffffffff /\
                   ?m. outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (APPEND
                              (s2n_records_gcc13_O2 rcd nxt sv
                                (s2n_flush_alerts_gcc13_O2
                                  (bit 2 cfl \/ bit 1 fflags) w))
                              (rcd (s2n_record_state_gcc13_O2 nxt sv
                                     (s2n_flush_alerts_gcc13_O2
                                       (bit 2 cfl \/ bit 1 fflags) w))
                                   (word TLS_HANDSHAKE)
                                   (tls_handshake(word 24,[rv]))))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if (if val lim <= tls_num(bytelist_of_num 8 sv)
                then word 1 else kup) = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 128)),sk + 128);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__key_update_pending),4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                              (word(sk + 128)),sk + 128);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn (word 376),96);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__key_update_pending),5);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(ivp,12);
                            memory :> bytes(ka,kl)]))`;;

let S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
