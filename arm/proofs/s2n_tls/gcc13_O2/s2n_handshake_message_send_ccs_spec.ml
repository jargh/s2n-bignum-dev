(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, ct, blocked) in the image for the        *)
(* content type TLS_CHANGE_CIPHER_SPEC (20), the compatibility               *)
(* change_cipher_spec message that the server of a TLS 1.3 handshake sends   *)
(* after its ServerHello (RFC 8446, 5 and D.4; its payload is the single     *)
(* byte 1, see s2n_ccs_send_spec.ml). It is the statement of                 *)
(* s2n_handshake_message_send_spec.ml (read its header for what the function *)
(* does: the unread bytes xl of the stuffer handshake.io are written as      *)
(* records of the content type, each of at most mx bytes of payload, and     *)
(* each is sent by s2n_flush), for the content type that that statement      *)
(* excludes, and for no pending warning alert, with these changes:           *)
(*                                                                           *)
(*  - the record is written under the initial crypto parameters ip of the    *)
(*     connection with the null cipher, in either mode: s2n_record_writev    *)
(*     takes the parameters of a change_cipher_spec record from ip, not from *)
(*     the client or the server pointer that it takes for the other content  *)
(*     types (s2n_record_writev_params_gcc13_O2), and swaps those pointers   *)
(*     for the record and puts them back (the view cv1 of the connection is  *)
(*     restored). After the ServerHello conn->server is already the secure   *)
(*     parameters (an AEAD cipher), but ip is not. So the contract           *)
(*     s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_writev is a  *)
(*     hypothesis for this content type and for ip as the crypto parameters  *)
(*     (the cipher suite cs, the record algorithm ra and the null cipher of  *)
(*     the image, which the contract requires for this content type); the    *)
(*     record layer (sa,sl) is the 8-byte sequence number of ip, and the     *)
(*     room for the first record is its 5 bytes of header and MIN(len,mx)    *)
(*     bytes of payload;                                                     *)
(*                                                                           *)
(*  - no warning alert is pending: the byte reader_warning_out of the        *)
(*     connection is 0, and stays 0. The flush after each record therefore   *)
(*     sends the bytes of out and nothing else, and the statement has no     *)
(*     contract of s2n_record_writev for TLS_ALERT, no room for an alert and *)
(*     no crypto parameters for it (the record of an alert is written under  *)
(*     conn->server or conn->client, which differ from ip, and the committed *)
(*     s2n_flush has that contract as a hypothesis). The callee is the flush *)
(*     for w = 0 in its fair form, s2n_iow_flush_fair_spec.ml;               *)
(*                                                                           *)
(*  - the other hypotheses and the postcondition are those of the committed  *)
(*     statement with the content type, the byte w = 0 and the null cipher   *)
(*     put in: the records are those of the fragments                        *)
(*     s2n_handshake_fragments_gcc13_O2 (word TLS_CHANGE_CIPHER_SPEC) F      *)
(*     (word 0) of the chunks, the bytes sent are those pending in out       *)
(*     followed by the records (or the message itself for QUIC), and the     *)
(*     sequence number of ip is advanced by the number of records. The cases *)
(*     of a NULL connection, of nothing to send, of QUIC and of a NULL       *)
(*     message are those of the committed statement;                         *)
(*                                                                           *)
(*  - the send callback of the connection meets the contract                 *)
(*     s2n_send_contract_of1 fair f n of s2n_io_fair.ml, as in               *)
(*     s2n_iow_flush_fair_spec.ml, which this function calls through         *)
(*     s2n_flush: n is the window of the stack of the callback, inp the      *)
(*     other decoder of the region (io,iol) of the callbacks, which the      *)
(*     function keeps on every path (inp of the region after the call is inp *)
(*     of the region before: for a NULL connection the region (io,iol) is    *)
(*     stated apart from the stack region and the TLS block, which are then  *)
(*     all that the function writes), and fair says that the callback is     *)
(*     fair (it sends a byte or fails with an errno other than EAGAIN when   *)
(*     asked for some). The stack region of the statement has the n bytes of *)
(*     the window of the callback in addition to the sk + 4368 bytes of      *)
(*     s2n_handshake_message_send_spec.ml (96 bytes of frame, 4272 bytes     *)
(*     below it for the callees and the window of sk bytes of the            *)
(*     allocator): it is the (sk + n) + 4368 bytes below the stack pointer,  *)
(*     and (sk + n) + 4368 <= val stackpointer is the only condition on the  *)
(*     stack pointer (in place of 4368 <= val stackpointer). The contracts   *)
(*     of the allocator are those for the window sk.                         *)
(*                                                                           *)
(* As there, the statement assumes that out has a buffer (odata is not NULL: *)
(* the first record of a handshake allocates it, which is not covered here), *)
(* that blocked is not NULL, that the stuffers are valid and their data do   *)
(* not wrap around, that the regions (the stack, the TLS block, the          *)
(* connection, the buffer of out, the message, the crypto parameters ip and  *)
(* AWS-LC's region, the region of the callback, errno and *blocked) are      *)
(* separate and outside the regions that the allocator owns, that out is not *)
(* growable when it is full (QUIC), and TLS 1.3 with kernel TLS off. The     *)
(* first record, of the first MIN(len,mx) bytes of the message, fits after   *)
(* the pending bytes of out (a later record finds out empty, as s2n_flush    *)
(* empties it). It uses 96 bytes of stack for its frame and below it 4272    *)
(* bytes for its callees, or sk + 224 for s2n_quic_write_handshake_message.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;

let () = ignore(layout "TLS_CHANGE_CIPHER_SPEC");;

let S2N_HANDSHAKE_MESSAGE_SEND_CCS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags sendf ctx cv1 odata osize oalloc
   og orc owc ohwm ofl p wbo iodata irc iwc iofl xl mx rcd nxt sa sl sv io
   iol st outp intr h cont ovr mfl htype mode spv ip cp spp cs ra flg
   fiv riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga errf eloc mmf
   msf slf tlsb ea el ev (inp:num->byte list) (fair:bool) n.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ (sk + n) + 4368 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf n pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_CHANGE_CIPHER_SPEC) cfg ovr mfl
      htype mode spv ip cp spp ip cs ra (word(pc + data_s2n_null_cipher)) flg
      (word 0) fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word((sk + n) + 4368)),(sk + n) + 4368;
       tlsb,libs2n_tls_size]
      regions /\
     ALL (nonoverlapping
           (word_sub stackpointer (word((sk + n) + 4368)),(sk + n) + 4368))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALL (nonoverlapping (io,iol))
      [word_sub stackpointer (word((sk + n) + 4368)),(sk + n) + 4368;
       tlsb,libs2n_tls_size] /\
     (~(conn = word 0)
      ==> ~(blocked = word 0) /\ ~(odata = word 0) /\ ~bit 17 cfl /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          (~(iwc = irc)
           ==> val owc + MIN (val(word_sub iwc irc)) mx +
               5 <= val osize) /\
          (val osize < val owc + val(word_sub iwc irc) ==> ~bit 1 ofl) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word((sk + n) + 4368)),(sk + n) + 4368;
            tlsb,libs2n_tls_size; conn,s2n_connection_size;
            odata,val osize; ip,s2n_crypto_parameters_size; io,iol;
            eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size;
            word(pc + data_s2n_null_cipher),s2n_cipher_size;
            word_add iodata (word(val irc)),val(word_sub iwc irc)] /\
          ALLPAIRS nonoverlapping
           [conn,s2n_connection_size; odata,val osize;
            ip,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; word_add iodata (word(val irc)),val(word_sub iwc irc)]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size)
             (CONS (word(pc + libs2n_data),libs2n_data_size)
              (CONS (ea,el) regions)))) /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            word(pc + data_s2n_null_cipher),s2n_cipher_size]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                (CONS (word_sub stackpointer (word((sk + n) + 4368)),
                       (sk + n) + 4368)
                 (CONS (tlsb,libs2n_tls_size)
                  (CONS (conn,s2n_connection_size)
                   (CONS (odata,val osize)
                    (CONS (ip,s2n_crypto_parameters_size)
                     (CONS (io,iol)
                      (CONS (eloc,4)
                       (CONS (blocked,4)
                        (CONS (ka,kl)
                         (CONS (cs,s2n_cipher_suite_size)
                          (CONS (ra,s2n_record_algorithm_size)
                           (CONS (word(pc + data_s2n_null_cipher),
                                  s2n_cipher_size)
                            (CONS (word_add iodata (word(val irc)),
                                   val(word_sub iwc irc))
                             regions)))))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s =
               word TLS_CHANGE_CIPHER_SPEC /\
               read X2 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = word 0 /\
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
                      (word s2n_connection__out__blob__allocated))) s =
               oalloc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__blob__growable))) s = og /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__alloced))) s = ofl /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               iodata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               iwc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               iofl /\
               read (memory :> bytelist(word_add iodata (word(val irc)),
                                        val(word_sub iwc irc))) s = xl /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64 ip) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s =
               word(pc + data_s2n_null_cipher) /\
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
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = mst /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if iwc = irc then
                  read X0 s = word 0 /\
                  read (memory :> bytes(io,iol)) s = st
                else
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                       then xl
                       else s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2
                               (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                               (s2n_handshake_chunks_gcc13_O2 mx xl
                                 (LENGTH xl) 0)))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                     (word s2n_connection__handshake__io__read_cursor))) s =
                   iwc /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH p +
                          LENGTH(if bit 2 cfl \/
                                    ~(cfg = word 0) /\ bit 1 fflags
                                 then xl
                                 else s2n_records_gcc13_O2 rcd nxt sv
                                       (s2n_handshake_fragments_gcc13_O2
                                         (word TLS_CHANGE_CIPHER_SPEC) F
                                         (word 0)
                                         (s2n_handshake_chunks_gcc13_O2 mx
                                           xl (LENGTH xl) 0))))) /\
                   read (memory :> bytes(sa,sl)) s =
                   (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                    then sv
                    else s2n_record_state_gcc13_O2 nxt sv
                          (s2n_handshake_fragments_gcc13_O2
                            (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                            (s2n_handshake_chunks_gcc13_O2 mx xl
                              (LENGTH xl) 0))) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m') \/
                   read X0 s = word 0xffffffff /\
                   ?m. outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                             then xl
                             else s2n_records_gcc13_O2 rcd nxt sv
                                   (s2n_handshake_fragments_gcc13_O2
                                     (word TLS_CHANGE_CIPHER_SPEC) F (word 0)
                                     (s2n_handshake_chunks_gcc13_O2 mx xl
                                       (LENGTH xl) 0))))))) /\
               inp(read (memory :> bytes(io,iol)) s) = inp st)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word((sk + n) + 4368)),
                                            (sk + n) + 4368);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word((sk + n) + 4368)),
                                            (sk + n) + 4368);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__read_cursor),
                                            4);
                            memory :> bytes(word_add conn
                             (word s2n_connection__handshake__io__alloced),1);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(word_add odata (word(val owc)),
                                            val(word_sub iwc irc));
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () =
  if frees
      S2N_HANDSHAKE_MESSAGE_SEND_CCS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_HANDSHAKE_MESSAGE_SEND_CCS_..._STMT: free variables";;

let S2N_HANDSHAKE_MESSAGE_SEND_CCS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_MESSAGE_SEND_CCS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
