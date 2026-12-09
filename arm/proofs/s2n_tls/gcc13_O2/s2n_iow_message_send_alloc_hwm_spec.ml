(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, ct, blocked) in the image, with the high *)
(* water mark of out on success, for a connection whose output stuffer out   *)
(* is EMPTY: no buffer (the data pointer of its blob is NULL) and both       *)
(* cursors 0, as at the first send of every handshake (the ServerHello, or   *)
(* the HelloRetryRequest). Read the header of                                *)
(* s2n_handshake_message_send_spec.ml for what the function does: the unread *)
(* bytes xl of the stuffer handshake.io are written as records of the        *)
(* content type ct, each by s2n_record_writev and sent by s2n_flush (QUIC is *)
(* not covered here: it is off). That statement assumes that out has a       *)
(* buffer with room for the first record, so it says nothing at the first    *)
(* call. Here the first call of s2n_record_writev allocates the buffer and   *)
(* writes the first record, given by the contract                            *)
(* s2n_iow_writev_contract3_aead_gcc13_O2 of                                 *)
(* s2n_iow_writev_alloc_aead_spec.ml (the contract of                        *)
(* s2n_iow_writev_alloc_spec.ml with the clause that the AEAD context of the *)
(* key is as before; an antecedent: the allocator is that of the drivers,    *)
(* regions, align, heap_repr, live, alloc, free, with the contracts of       *)
(* malloc and free, and alloc h n = (ob,h1) for n = s2n_iow_bufsize_gcc13_O2 *)
(* mfl ovr htype, the size of the buffer); the later records go through the  *)
(* contract                                                                  *)
(* s2n_record_write_writev_contract3_gcc13_O2 of                             *)
(* s2n_record_write_hwm_spec.ml (the committed contract2 with the high water *)
(* mark of out), and the flush of every record through the fair variant of   *)
(* the statement of s2n_iow_flush_spec.ml with the counter wire_bytes_out    *)
(* after a failure (s2n_iow_flush_fair_wb_spec.ml,                           *)
(* s2n_iow_flush_fair_spec.ml: the byte reader_warning_out is 0, so no alert *)
(* is pending; the flush leaves the high water mark of out open, and its     *)
(* cursors after a failure).                                                 *)
(*                                                                           *)
(* The send callback of the connection meets the contract                    *)
(* s2n_send_contract_of1 fair sendf n .. inp outp intr of s2n_io_fair.ml in  *)
(* place of the committed one: the statement has three more variables, in    *)
(* this order, the last: inp (the other decoder of the region (io,iol)),     *)
(* fair and n, the window of the callback. The stack region has the n bytes  *)
(* of the window of the callback in addition to the sk + 4368 bytes of the   *)
(* callees of the function and the allocator (the first record is written by *)
(* the contract K3 on the first sk + 4368 bytes of the region below the      *)
(* stack pointer, and each record is sent by the flush, which has 128 + n    *)
(* bytes of stack): (sk + n) + 4368 <= val stackpointer is the only          *)
(* condition on the stack pointer, and 48 <= n (the fair flush needs it:     *)
(* s2n_stuffer_skip_read writes the 48 bytes below the frame of              *)
(* s2n_connection_send_stuffer, which the window of the callback covers).    *)
(*                                                                           *)
(* The content type is neither change_cipher_spec (20, the record of which   *)
(* uses the initial parameters: a separate statement) nor application_data   *)
(* (23, which the null cipher refuses); the cipher of the first record is    *)
(* the null cipher (conn->server and conn->client are the initial            *)
(* parameters). The preconditions are those of the committed statement with  *)
(* ~(conn = word 0), the null cipher, kernel TLS and QUIC off, and without   *)
(* any condition on the room in out.                                         *)
(*                                                                           *)
(* If conn is NULL the error S2N_ERR_NULL is reported and the result is -1;  *)
(* if there is nothing to send (iwc = irc) the result is 0. Otherwise the    *)
(* message is sent in records of at most mx bytes. On success out is the new *)
(* block (ob,n) (data pointer, size and allocated n, the flags byte 3:       *)
(* alloced and growable), drained (both cursors 0), heap_repr h1 and the     *)
(* live blocks CONS (ob,n) (live h); the output of the callback has the      *)
(* records appended, blocked is set to 0, the read cursor of handshake.io is *)
(* iwc, wire_bytes_out and the record state (sa,sl) are updated, the view    *)
(* cv1 of the connection and the contents of the live blocks of h are as     *)
(* before, AWS-LC's region has changed as the aead_frame says (and, for the  *)
(* null cipher, the AEAD context actx of the key is as before: aeadv m' actx *)
(* = aeadv mst actx), and the high water mark of out is the largest length   *)
(* of the records, s2n_records_hwm_gcc13_O2 rcd nxt sv 0 0 of the fragments  *)
(* (s2n_record_write_hwm_spec.ml: every record is written at the write       *)
(* cursor 0 because the flush rewrites out, and the allocation starts the    *)
(* mark at 0), at most n: so that the cursors and the mark of out are those  *)
(* of a valid stuffer, read cursor 0 <= write cursor 0 <= mark <= n. After   *)
(* the read of the message (s2n_stuffer_raw_read, which taints the stuffer)  *)
(* the flags byte of handshake.io is its old value with the tainted bit (bit *)
(* 2) set, word_or iofl (word 4), in every outcome with a message to send,   *)
(* the failures included (its alloced and growable bits are unchanged).      *)
(*                                                                           *)
(* On failure the result is -1 and one of: nothing was sent (the data        *)
(* pointer of handshake.io is NULL: S2N_ERR_NULL; the first call of          *)
(* s2n_record_writev failed before the allocation, with one of the codes     *)
(* NULL, FRAGMENT_LENGTH_TOO_SMALL or SAFETY, or the allocation failed with  *)
(* S2N_ERR_ALLOC, out being the empty stuffer then, or the sequence number   *)
(* has reached its limit, S2N_ERR_RECORD_LIMIT, with out the block and its   *)
(* cursors 0); the flush of the first record failed (the record fits in the  *)
(* buffer, blocked is set to 2, the code is S2N_ERR_IO_BLOCKED if errno is   *)
(* EAGAIN (11) and S2N_ERR_IO otherwise; the flags word of the connection is *)
(* the old one, with bit 6 (write_fd_broken) set if errno is EPIPE (32); a   *)
(* fair callback has an errno other than 11, fair ==> ~(errno = 11); out is  *)
(* the block with the record still in its buffer, its read cursor is the     *)
(* number m of bytes sent, its write cursor and high water mark the length   *)
(* of the record, the read cursor of handshake.io is irc plus the length of  *)
(* the chunk, and the output of the callback has the m first bytes of the    *)
(* record appended; wire_bytes_out is wbo plus m and reader_warning_out is   *)
(* still 0; AWS-LC's region has changed as for the success, aead_frame and,  *)
(* for the null cipher, aeadv m' actx = aeadv mst actx); or a later record   *)
(* failed (the message is longer than mx): then out is the block and some    *)
(* prefix of the records has been sent, with no code and no cursors, as in   *)
(* the committed statement.                                                  *)
(*                                                                           *)
(* On every path the call leaves inp of the region (io,iol) as it was,       *)
(* inp(read (memory :> bytes(io,iol)) s) = inp st (for a NULL connection the *)
(* region is stated apart from the stack and the TLS block). This is the     *)
(* statement of s2n_iow_message_send_alloc_spec.ml (K4, which keeps its      *)
(* text) with the contract of the records of the loop with the high water    *)
(* mark (contract3 in place of contract2: the instance for TLS_ALERT, which  *)
(* the proof did not use, is dropped), the clause of the high water mark of  *)
(* out on success in place of its weaker clause for a message of one record, *)
(* and the bound on the length of the record of the failed flush. The frame  *)
(* has all of out (the allocation rewrites it), the regions of the allocator *)
(* and the stack: 96 bytes of frame and 4272 below it for the callees of the *)
(* function, below that the window of sk bytes of the allocator and the      *)
(* window of n bytes of the callback (the stack region is word_sub           *)
(* stackpointer (word((sk + n) + 4368)),(sk + n) + 4368).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_hwm_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_aead_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_message_send"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__blob__allocated";
   "s2n_connection__out__blob__growable"; "s2n_connection__out__alloced";
   "s2n_connection__out__high_water_mark"; "S2N_ERR_NULL"; "S2N_ERR_ALLOC";
   "S2N_ERR_RECORD_LIMIT"; "S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL";
   "S2N_ERR_SAFETY"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"];;

let
  S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
  =
 `!conn ct blocked cfl cfg fflags sendf ctx cv1 ob h1 ohwm wbo iodata irc iwc
   iofl xl mx rcd nxt sa sl sv io
   iol st outp intr h cont ovr mfl htype mode spv ip cp spp cpar cs ra c flg
   cty fiv riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga errf eloc mmf
   msf slf tlsb ea el ev (inp:num->byte list) (fair:bool) (n:num).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ (sk + n) + 4368 <= val stackpointer /\
     48 <= n /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_send_contract_of1 fair sendf n pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_record_write_writev_contract3_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp spp cpar
      cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt
      sa sl /\
     s2n_iow_writev_contract3_aead_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf msf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL regions align heap_repr live alloc free fm ff
      sk conn ct cfg ovr mfl htype mode spv ip cp spp cpar cs ra c flg cty
      fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt sa sl /\
     alloc h (s2n_iow_bufsize_gcc13_O2 mfl ovr htype) = (ob,h1) /\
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
      ==> ~(blocked = word 0) /\ ~(ct = word 20) /\ ~(ct = word 23) /\
          ~bit 17 cfl /\ ~bit 2 cfl /\ ~(~(cfg = word 0) /\ bit 1 fflags) /\
          c = word(pc + data_s2n_null_cipher) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word((sk + n) + 4368)),(sk + n) + 4368;
            tlsb,libs2n_tls_size; conn,s2n_connection_size;
            cpar,s2n_crypto_parameters_size; io,iol;
            eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size; c,s2n_cipher_size;
            word_add iodata (word(val irc)),val(word_sub iwc irc)] /\
          ALLPAIRS nonoverlapping
           [conn,s2n_connection_size;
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
                (CONS (word_sub stackpointer (word((sk + n) + 4368)),
                       (sk + n) + 4368)
                 (CONS (tlsb,libs2n_tls_size)
                  (CONS (conn,s2n_connection_size)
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
                             regions))))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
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
                      (word s2n_connection__reader_warning_out))) s =
               word 0 /\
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
                      (word s2n_connection__out))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__high_water_mark))) s =
               ohwm /\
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
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  inp(read (memory :> bytes(io,iol)) s) = inp st
                else if iwc = irc then
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  read X0 s = word 0 /\
                  read (memory :> bytes(io,iol)) s = st /\
                  inp(read (memory :> bytes(io,iol)) s) = inp st /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__out))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__high_water_mark))) s =
                  ohwm
                else
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   ~(ob = word 0) /\ heap_repr h1 s /\
                   live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                     (live h) /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__out))) s = ob /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__blob__size))) s =
                            word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__blob__allocated))) s =
                            word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                   bit 0 (read (memory :> bytes8(word_add conn
                          (word s2n_connection__out__blob__growable))) s) /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__out__alloced))) s = word 3 /\
                   inp(read (memory :> bytes(io,iol)) s) = inp st /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (s2n_records_gcc13_O2 rcd nxt sv
                      (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                        (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)))
                          /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s = word 0
                            /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s = word 0
                            /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__high_water_mark))) s =
                   word(s2n_records_hwm_gcc13_O2 rcd nxt sv 0 0
                     (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                       (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)))
                     /\
                   s2n_records_hwm_gcc13_O2 rcd nxt sv 0 0
                     (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                       (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)) <=
                   s2n_iow_bufsize_gcc13_O2 mfl ovr htype /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__handshake__io__read_cursor))) s
                            = iwc /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s = word
                            0 /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                     (s2n_handshake_fragments_gcc13_O2 ct F
                                       (word 0)
                                       (s2n_handshake_chunks_gcc13_O2 mx xl
                                         (LENGTH xl) 0))))) /\
                   read (memory :> bytes(sa,sl)) s =
                   s2n_record_state_gcc13_O2 nxt sv
                    (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                      (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0)) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s = cv1
                     /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__handshake__io__alloced))) s =
                   word_or iofl (word 4) /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (c = word(pc + data_s2n_null_cipher)
                          ==> aeadv m' actx = aeadv mst actx)) \/
                   read X0 s = word 0xffffffff /\
                   (read (memory :> bytes(io,iol)) s = st /\
                    inp(read (memory :> bytes(io,iol)) s) = inp st /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__handshake__io__alloced))) s =
                    word_or iofl (word 4) /\
                    (heap_repr h s /\
                     read (memory :> bytes64(word_add conn (word
                       s2n_connection__out))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add tlsb (word
                       tls_s2n_errno))) s = word S2N_ERR_NULL \/
                     (heap_repr h s /\
                      read (memory :> bytes64(word_add conn (word
                        s2n_connection__out))) s =
                      word 0 /\
                      (read (memory :> bytes32(word_add tlsb (word
                        tls_s2n_errno))) s = word S2N_ERR_NULL \/
                       read (memory :> bytes32(word_add tlsb (word
                         tls_s2n_errno))) s = word
                         S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL \/
                       read (memory :> bytes32(word_add tlsb (word
                         tls_s2n_errno))) s = word S2N_ERR_SAFETY)) \/
                     (heap_repr h1 s /\ live h1 = live h /\
                      read (memory :> bytes64(word_add conn (word
                        s2n_connection__out))) s =
                      word 0 /\
                      read (memory :> bytes32(word_add tlsb (word
                        tls_s2n_errno))) s = word S2N_ERR_ALLOC) \/
                     (heap_repr h1 s /\ ~(ob = word 0) /\
                      live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr
                        htype) (live h) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__out))) s = ob /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__blob__size))) s =
                               word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__blob__allocated))) s =
                               word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                      bit 0 (read (memory :> bytes8(word_add conn
                             (word s2n_connection__out__blob__growable))) s) /\
                      read (memory :> bytes8(word_add conn
                             (word s2n_connection__out__alloced))) s = word 3
                               /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__read_cursor))) s = word
                               0 /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__out__write_cursor))) s =
                               word 0 /\
                      read (memory :> bytes32(word_add tlsb (word
                        tls_s2n_errno))) s = word S2N_ERR_RECORD_LIMIT)) \/
                    (heap_repr h1 s /\ ~(ob = word 0) /\
                     live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                       (live h) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__out))) s = ob /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__blob__size))) s =
                              word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__blob__allocated))) s =
                              word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                     bit 0 (read (memory :> bytes8(word_add conn
                            (word s2n_connection__out__blob__growable))) s) /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__out__alloced))) s = word 3 /\
                     read (memory :> bytes32 blocked) s = word 2 /\
                     read (memory :> bytes(word_add conn (word 4),1748)) s =
                       cv1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__io__read_cursor)))
                              s =
                     word(val irc + MIN (LENGTH xl) mx) /\
                     read (memory :> bytes32(word_add tlsb (word
                       tls_s2n_errno))) s =
                     (if read (memory :> bytes32 eloc) s = word 11
                      then word S2N_ERR_IO_BLOCKED else word S2N_ERR_IO) /\
                     read (memory :> bytes32 conn) s =
                     (if read (memory :> bytes32 eloc) s = word 32
                      then word_or cfl (word 64) else cfl) /\
                     (fair ==> ~(read (memory :> bytes32 eloc) s = word 11)) /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__handshake__io__alloced))) s =
                     word_or iofl (word 4) /\
                     LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx) xl)) <=
                     s2n_iow_bufsize_gcc13_O2 mfl ovr htype /\
                     (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                           aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                           (c = word(pc + data_s2n_null_cipher)
                            ==> aeadv m' actx = aeadv mst actx)) /\
                     ?m. m < LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx)
                       xl)) /\
                         outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st) (SUB_LIST(0,m) (rcd sv ct
                           (SUB_LIST(0,MIN (LENGTH xl) mx) xl))) /\
                         read (memory :> bytelist(ob,LENGTH(rcd sv ct
                           (SUB_LIST(0,MIN (LENGTH xl) mx) xl)))) s =
                         rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx) xl) /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__out__read_cursor))) s =
                                  word m /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__out__write_cursor))) s =
                         word(LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx)
                           xl))) /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__out__high_water_mark))) s
                                  =
                         word(LENGTH(rcd sv ct (SUB_LIST(0,MIN (LENGTH xl) mx)
                           xl))) /\
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__wire_bytes_out))) s =
                         word_add wbo (word m) /\
                         read (memory :> bytes8(word_add conn
                                (word s2n_connection__reader_warning_out))) s
                                  = word 0) \/
                    (mx < LENGTH xl /\
                     heap_repr h1 s /\ ~(ob = word 0) /\
                     live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                       (live h) /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__out))) s = ob /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__blob__size))) s =
                              word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__out__blob__allocated))) s =
                              word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype) /\
                     bit 0 (read (memory :> bytes8(word_add conn
                            (word s2n_connection__out__blob__growable))) s) /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__out__alloced))) s = word 3 /\
                     inp(read (memory :> bytes(io,iol)) s) = inp st /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__handshake__io__alloced))) s =
                     word_or iofl (word 4) /\
                     ?m. outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st)
                          (SUB_LIST(0,m)
                            (s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2 ct F (word 0)
                               (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
                                 0)))))))))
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
                                       (word s2n_connection__out),40);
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
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () =
  if frees
   S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   <> []
  then failwith "S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_..._STMT: frees";;

let S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  =
  assume_spec
   S2N_IOW_HANDSHAKE_MESSAGE_SEND_ALLOC_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
