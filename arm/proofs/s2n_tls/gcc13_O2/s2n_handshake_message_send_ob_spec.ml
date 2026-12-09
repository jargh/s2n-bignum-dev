(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, TLS_HANDSHAKE, blocked) in the image for *)
(* a connection whose output stuffer out HAS a buffer: the messages of a     *)
(* handshake after the first record (the first record allocates the buffer,  *)
(* s2n_iow_message_send_alloc_spec.ml), with the cipher of the connection:   *)
(* the null cipher (the ServerHello after a HelloRetryRequest) or an AEAD    *)
(* cipher. It is the statement of s2n_handshake_message_send_spec.ml (read   *)
(* its header for what the function does: the unread bytes xl of the stuffer *)
(* handshake.io are written as records of the content type, each of at most  *)
(* mx bytes of payload, and each is sent by s2n_flush), by the changes that  *)
(* the statements of the driver need, in the style of                        *)
(* s2n_handshake_message_send_ccs_spec.ml (the change_cipher_spec record):   *)
(*                                                                           *)
(*  - the content type is the constant TLS_HANDSHAKE (22) and the byte       *)
(*    reader_warning_out of the connection is the constant 0, so that no     *)
(*    alert is pending: the flush after each record is s2n_iow_flush (no     *)
(*    alert path), the statement has no instance of the contract of          *)
(*    s2n_record_writev for TLS_ALERT and no room for an alert. The record   *)
(*    layer is that of the committed statement for the content types other   *)
(*    than change_cipher_spec: the parameters of the writing side (cpar),    *)
(*    the cipher c of the connection (the null cipher or an AEAD cipher with *)
(*    its context in AWS-LC's state: aeadv mst actx = SOME(a,k)), one        *)
(*    instance of s2n_record_write_writev_contract2_gcc13_O2 for every       *)
(*    record;                                                                *)
(*  - QUIC is off: ~bit 2 of the first word of the connection and no QUIC    *)
(*    flag in the configuration (~(~(cfg = word 0) /\ bit 1 fflags)), which  *)
(*    s2n_cfg_ok pins. The premise of the committed statement for the QUIC   *)
(*    path, that a full out is not growable (val osize < val owc + len ==>   *)
(*    ~bit 1 ofl), is dropped: out is growable in the invariant (the flags   *)
(*    byte 3), and a message longer than out (a long chain of certificates)  *)
(*    is written as records of at most mx bytes with a flush after each, so  *)
(*    that out never grows. The postcondition has the branches for QUIC      *)
(*    resolved: the bytes sent are those pending in out and then the         *)
(*    records of the fragments of the chunks of xl;                          *)
(*  - the cases of a NULL connection and of nothing to send (iwc = irc) are  *)
(*    those of the committed statement; out has a buffer (odata is not NULL; *)
(*    for the first record, which allocates it, see the file above), and the *)
(*    first record, of the first MIN(len,mx) bytes of the message, fits      *)
(*    after the pending bytes of out (a later record finds out empty, as     *)
(*    s2n_flush empties it): with the invariant of the drivers (the pending  *)
(*    bytes are none after the flush, the override of the size of the send   *)
(*    buffer is 0, so mx = MIN mfl 16384, and MIN mfl 16384 + 22 <= osize)   *)
(*    the room premise follows;                                              *)
(*  - the failure is -1 and one of three things, as for the first record     *)
(*    of a handshake in s2n_iow_message_send_alloc_spec.ml (K4): F1, the     *)
(*    first record was not written (s2n_record_writev failed: its contract   *)
(*    has no error code and no cursors, so nothing is said but that nothing  *)
(*    was sent); F2, the flush of the first record failed, which the         *)
(*    statement of s2n_flush (s2n_iow_flush_spec.ml, no alert) describes:    *)
(*    *blocked is 2, the view of the connection is restored, the read        *)
(*    cursor of handshake.io is past the first chunk, the code is            *)
(*    IO_BLOCKED if the callback had errno 11 (EAGAIN) and IO otherwise, a   *)
(*    prefix of the pending bytes and the record has been sent and the       *)
(*    cursors of out say how much; F3, a later record failed (the message    *)
(*    has more than mx bytes): a prefix of what the success sends was sent   *)
(*    and nothing more is known (the loop of the committed proof gives no    *)
(*    more). A failed s2n_record_writev has no code until its contract has   *)
(*    one (a contract with the errno and the cursors of a failed writev):    *)
(*    F1 and F3 are then unclassified for a driver (s2n_drv_ufail at that    *)
(*    site), F2 is a write that blocked (or failed in the callback).         *)
(*                                                                           *)
(* The hypotheses (the regions, the allocator, the callbacks), the frame and *)
(* the stack (96 bytes for the frame and 4272 below for the callees) are     *)
(* those of the committed statement.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_spec.ml";;

let () = ignore(layout "TLS_HANDSHAKE");;

let S2N_HANDSHAKE_MESSAGE_SEND_OB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags sendf ctx cv1 odata osize oalloc
   og orc owc ohwm ofl p wbo iodata irc iwc iofl xl mx rcd nxt sa sl sv io
   iol st outp intr h cont ovr mfl htype mode spv ip cp spp cpar cs ra c flg
   cty fiv riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga errf eloc mmf
   msf slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4368 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_HANDSHAKE) cfg ovr mfl htype
        mode spv ip cp spp cpar
      cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt
      sa sl /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word(sk + 4368)),sk + 4368;
       tlsb,libs2n_tls_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 4368)),sk + 4368))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     (~(conn = word 0)
      ==> ~(blocked = word 0) /\ ~(odata = word 0) /\
          ~bit 17 cfl /\ ~bit 2 cfl /\
          ~(~(cfg = word 0) /\ bit 1 fflags) /\
          (~(c = word(pc + data_s2n_null_cipher))
           ==> aeadv mst actx = SOME(a,k)) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          (~(iwc = irc)
           ==> val owc + MIN (val(word_sub iwc irc)) mx +
               (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <=
               val osize) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word(sk + 4368)),sk + 4368;
            tlsb,libs2n_tls_size; conn,s2n_connection_size;
            odata,val osize; cpar,s2n_crypto_parameters_size; io,iol;
            eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size; c,s2n_cipher_size;
            word_add iodata (word(val irc)),val(word_sub iwc irc)] /\
          ALLPAIRS nonoverlapping
           [conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; word_add iodata (word(val irc)),val(word_sub iwc irc)]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size)
             (CONS (word(pc + libs2n_data),libs2n_data_size)
              (CONS (ea,el) regions)))) /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size]
           (CONS (word 0,1)
            (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                (CONS (word_sub stackpointer (word(sk + 4368)),sk + 4368)
                 (CONS (tlsb,libs2n_tls_size)
                  (CONS (conn,s2n_connection_size)
                   (CONS (odata,val osize)
                    (CONS (cpar,s2n_crypto_parameters_size)
                     (CONS (io,iol)
                      (CONS (eloc,4)
                       (CONS (blocked,4)
                        (CONS (ka,kl)
                         (CONS (cs,s2n_cipher_suite_size)
                          (CONS (ra,s2n_record_algorithm_size)
                           (CONS (c,s2n_cipher_size)
                            (CONS (word_add iodata (word(val irc)),
                                   val(word_sub iwc irc))
                             regions)))))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = (word TLS_HANDSHAKE) /\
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
                      (word s2n_connection__reader_warning_out))) s = (word
                        0) /\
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
               read (memory :> bytes64 cpar) s = cs /\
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
                      (s2n_records_gcc13_O2 rcd nxt sv
                        (s2n_handshake_fragments_gcc13_O2 (word
                        TLS_HANDSHAKE) F (word 0)
                        (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
                        0)))) /\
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
                          LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                            (s2n_handshake_fragments_gcc13_O2 (word
                            TLS_HANDSHAKE) F (word 0)
                            (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
                            0))))) /\
                   read (memory :> bytes(sa,sl)) s =
                   (s2n_record_state_gcc13_O2 nxt sv
                     (s2n_handshake_fragments_gcc13_O2 (word TLS_HANDSHAKE) F
                     (word 0) (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH
                     xl) 0))) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (~(c = word(pc + data_s2n_null_cipher))
                          ==> aeadv m' actx = SOME(a,k))) \/
                   read X0 s = word 0xffffffff /\
                   ((read (memory :> bytes(io,iol)) s = st) \/
                    (read (memory :> bytes32 blocked) s = word 2 /\
                     read (memory :> bytes(word_add conn (word 4),1748)) s =
                     cv1 /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__io__read_cursor))) s =
                     word(val irc + MIN (LENGTH xl) mx) /\
                     read (memory :> bytes32(word_add tlsb
                       (word tls_s2n_errno))) s =
                     (if read (memory :> bytes32 eloc) s = word 11
                      then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO) /\
                     ?m. m < LENGTH(APPEND p (rcd sv (word TLS_HANDSHAKE)
                       (SUB_LIST(0,MIN (LENGTH xl) mx) xl))) /\
                         outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st) (SUB_LIST(0,m) (APPEND p (rcd sv
                           (word TLS_HANDSHAKE) (SUB_LIST(0,MIN (LENGTH xl)
                           mx) xl)))) /\
                         read (memory :> bytelist(word_add odata
                           (word(val owc)),LENGTH (rcd sv (word
                             TLS_HANDSHAKE) (SUB_LIST(0,MIN (LENGTH xl) mx)
                             xl)))) s = (rcd sv (word TLS_HANDSHAKE)
                             (SUB_LIST(0,MIN (LENGTH xl) mx) xl)) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__read_cursor))) s =
                         word(val orc + m) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__write_cursor))) s =
                         word(val owc + LENGTH (rcd sv (word TLS_HANDSHAKE)
                           (SUB_LIST(0,MIN (LENGTH xl) mx) xl)))) \/
                    (mx < LENGTH xl /\
                     ?m. outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st) (SUB_LIST(0,m) (APPEND p
                           (s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2 (word
                             TLS_HANDSHAKE) F (word 0)
                             (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
                             0))))))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 4368)),sk + 4368);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 4368)),sk + 4368);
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
   S2N_HANDSHAKE_MESSAGE_SEND_OB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_HANDSHAKE_MESSAGE_SEND_OB_..._STMT: free variables";;

let S2N_HANDSHAKE_MESSAGE_SEND_OB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_MESSAGE_SEND_OB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The room premise from the invariant of the drivers: the send buffer      *)
(* override is 0 (s2n_cfg_ok), so that the payload of a record is MIN mfl   *)
(* 16384, out is empty at the call (the flush before the handler, kept by   *)
(* the send contracts: s2n_hsl_keepo) and out has MIN mfl 16384 + 22 bytes  *)
(* (s2n_int_out): a record of MIN len mx bytes and its overhead e of at     *)
(* most 22 bytes (5 for the null cipher, 22 for an AEAD one) fit.          *)
(* ------------------------------------------------------------------------- *)

let S2N_OB_PAYLOAD_OVR0 = prove
 (`!(mfl:int16) (htype:int32).
     s2n_record_writev_payload_gcc13_O2 mfl (word 0) htype =
     MIN (val mfl) 16384`,
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2;
              s2n_record_max_write_payload_gcc13_O2]);;

let S2N_OB_ROOM = prove
 (`!(mfl:int16) (ovr:int32) (htype:int32) owc osize len mx e.
     ovr = word 0 /\ mx = s2n_record_writev_payload_gcc13_O2 mfl ovr htype /\
     owc = 0 /\ e <= 22 /\ MIN (val mfl) 16384 + 22 <= osize
     ==> owc + MIN len mx + e <= osize`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `ovr:int32`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `mx:num`
                          then MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[S2N_OB_PAYLOAD_OVR0] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_ARITH_TAC);;
