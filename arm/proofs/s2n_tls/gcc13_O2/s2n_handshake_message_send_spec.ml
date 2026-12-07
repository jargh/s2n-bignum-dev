(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, ct, blocked) in the image sends the      *)
(* handshake message buffered in the stuffer handshake.io of the struct      *)
(* s2n_connection at conn: its unread bytes xl (len = iwc - irc bytes at     *)
(* iodata + irc, between its read cursor irc and its write cursor iwc), as   *)
(* records of the content type ct (the low byte of w1), or handed to QUIC.   *)
(* If conn is NULL, the error S2N_ERR_NULL is reported and the result is -1. *)
(* If len is 0, the result is 0 and nothing else happens. Otherwise:         *)
(*                                                                           *)
(*  - if s2n_connection_is_quic_enabled(conn) (q: bit 2 of the 32-bit word   *)
(*    of flags cfl of the connection, or bit 1 of the byte fflags of its     *)
(*    configuration cfg if that is not NULL), the message is moved to the    *)
(*    output stuffer out by s2n_quic_write_handshake_message(conn) and       *)
(*    s2n_flush(conn, blocked) sends it;                                     *)
(*  - otherwise s2n_stuffer_raw_read(&handshake.io, len) gives a pointer to  *)
(*    the message (NULL is the error S2N_ERR_NULL), which is put in a        *)
(*    struct iovec with the length len, and s2n_stuffer_rewind_read puts     *)
(*    the read cursor back; then, from the offset 0 while bytes are left,    *)
(*    s2n_record_writev(conn, ct, &iov, 1, offset, len - offset) writes the  *)
(*    next record into out (at most mx bytes of payload, see                 *)
(*    s2n_record_write_spec.ml, whose contract                               *)
(*    s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_writev is a   *)
(*    hypothesis here), s2n_stuffer_skip_read(&handshake.io, k) consumes     *)
(*    its k bytes, and s2n_flush(conn, blocked) sends out (see               *)
(*    s2n_flush_spec.ml: first the bytes p pending in out, and after the     *)
(*    first record a pending warning alert w).                               *)
(*                                                                           *)
(* Any failure of a callee gives the result -1. The records are those of the *)
(* fragments s2n_handshake_fragments_gcc13_O2 ct q w (chunks) below, the     *)
(* chunks of xl that the loop writes being s2n_handshake_chunks_gcc13_O2 mx  *)
(* xl (LENGTH xl) 0, and s2n_records_gcc13_O2 of s2n_flush_spec.ml giving    *)
(* their bytes from the state sv of the record layer (sa,sl). On success,    *)
(* the output of the send callback (outp of its state, as in                 *)
(* s2n_connection_send_stuffer_spec.ml) has p and then the message (for      *)
(* QUIC) or its records appended, the cursors of out are 0, the read cursor  *)
(* of handshake.io is iwc and *blocked is 0 (S2N_NOT_BLOCKED), the view cv1  *)
(* of the connection is as before and AWS-LC's region has changed as the     *)
(* contracts of the record writer allow (aead_frame: only the context actx   *)
(* of the key); on failure some prefix of those bytes has been sent.         *)
(*                                                                           *)
(* The statement assumes that out has a buffer (odata not NULL: neither      *)
(* s2n_record_writev, as its contract states it, nor this statement covers   *)
(* the allocation of one), that blocked is not NULL, that the stuffers are   *)
(* valid and their data do not wrap around, that the regions (the stack, the *)
(* TLS block, the connection, the buffer of out, the message, the crypto     *)
(* parameters of the record layer and AWS-LC's region, the region of the     *)
(* callback, errno and *blocked) are separate and outside the regions that   *)
(* the allocator owns, and that, for a full out buffer, out is not growable  *)
(* (as s2n_quic_write_handshake_message needs). For the records it takes     *)
(* what s2n_record_write_spec.ml does: TLS 1.3 with kernel TLS off (bit 17   *)
(* of cfl clear), the contract s2n_record_write_writev_contract2_gcc13_O2 of *)
(* s2n_record_writev for the content type ct and, for the alert that         *)
(* s2n_flush may write after the first record, for TLS_ALERT, an AEAD        *)
(* context in AWS-LC's state mst for an AEAD cipher, and room in out: the    *)
(* first record, of the first MIN(len,mx) bytes of the message, fits after   *)
(* the pending bytes of out (a later record finds out empty, as s2n_flush    *)
(* empties it), and an alert fits (24 bytes). The content type is not        *)
(* change_cipher_spec (20), the record of which uses the initial crypto      *)
(* parameters ip, not those of the writing side that the alert uses. The     *)
(* allocator is as in s2n_quic_write_handshake_message_spec.ml, which        *)
(* allocates nothing here. It uses 96 bytes of stack for its frame and below *)
(* it 4272 bytes for its callees, or sk + 224 for                            *)
(* s2n_quic_write_handshake_message.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_write_handshake_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewind_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_message_send"; "s2n_handshake_message_send_loop1";
   "s2n_handshake_message_send_loop1_exit1";
   "s2n_handshake_message_send_loop1_exit2"; "s2n_record_writev";
   "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__client"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__blob__allocated";
   "s2n_connection__out__blob__growable";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__out__high_water_mark"; "s2n_connection__out__alloced";
   "s2n_connection__reader_warning_out";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection__wire_bytes_out"; "libs2n_data"; "libs2n_data_size";
   "got_malloc"; "got_free"; "got_memset"; "got_memmove";
   "got_errno_location"; "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "data_initialized"; "S2N_ERR_NULL"; "s2n_connection__mode";
   "s2n_connection__initial"; "s2n_connection__server";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__server_protocol_version";
   "s2n_config__send_buffer_size_override"; "s2n_config_size";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size";
   "s2n_record_algorithm_size"; "s2n_cipher_size"; "TLS_ALERT"];;

(* ------------------------------------------------------------------------- *)
(* The chunks of the bytes x from the offset wr that the loop writes as      *)
(* records of at most mx bytes (f bounds their number), and the fragments of *)
(* the records sent: the first chunk, the alert that s2n_flush writes after  *)
(* it (none if q or w = 0), then the other chunks.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_handshake_chunks_gcc13_O2 = new_recursive_definition num_RECURSION
 `(s2n_handshake_chunks_gcc13_O2 (mx:num) (x:byte list) 0 wr = []) /\
  (s2n_handshake_chunks_gcc13_O2 mx x (SUC f) wr =
     if LENGTH x <= wr then []
     else CONS (SUB_LIST(wr,MIN (LENGTH x - wr) mx) x)
               (s2n_handshake_chunks_gcc13_O2 mx x f
                 (wr + MIN (LENGTH x - wr) mx)))`;;

let s2n_handshake_fragments_gcc13_O2 = define
 `(s2n_handshake_fragments_gcc13_O2 (ct:byte) (q:bool) (w:byte) [] = []) /\
  (s2n_handshake_fragments_gcc13_O2 ct q w (CONS c cs) =
     CONS (ct,c)
      (APPEND (s2n_flush_alerts_gcc13_O2 q w) (MAP (\d. ct,d) cs)))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ct blocked cfl cfg fflags w sendf ctx cv1 odata osize oalloc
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
      aeadv blkv cipv ko SEAL conn ct cfg ovr mfl htype mode spv ip cp spp cpar
      cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k cv1 mx rcd nxt
      sa sl /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k
      cv1 mx rcd nxt sa sl /\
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
      ==> ~(blocked = word 0) /\ ~(odata = word 0) /\ ~(ct = word 20) /\
          ~bit 17 cfl /\
          (~(c = word(pc + data_s2n_null_cipher))
           ==> aeadv mst actx = SOME(a,k)) /\
          (~(w = word 0)
           ==> 24 <= val osize /\ val odata + 5 < 2 EXP 64) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          val irc <= val iwc /\ val iodata + val iwc <= 2 EXP 64 /\
          (~(iwc = irc)
           ==> val owc + MIN (val(word_sub iwc irc)) mx +
               (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <=
               val osize) /\
          (val osize < val owc + val(word_sub iwc irc) ==> ~bit 1 ofl) /\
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
                      (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                       then xl
                       else s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_handshake_fragments_gcc13_O2 ct F w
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
                                       (s2n_handshake_fragments_gcc13_O2 ct F
                                         w (s2n_handshake_chunks_gcc13_O2 mx
                                             xl (LENGTH xl) 0))))) /\
                   read (memory :> bytes(sa,sl)) s =
                   (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                    then sv
                    else s2n_record_state_gcc13_O2 nxt sv
                          (s2n_handshake_fragments_gcc13_O2 ct F w
                            (s2n_handshake_chunks_gcc13_O2 mx xl
                              (LENGTH xl) 0))) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (~(c = word(pc + data_s2n_null_cipher))
                          ==> aeadv m' actx = SOME(a,k))) \/
                   read X0 s = word 0xffffffff /\
                   ?m. outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                             then xl
                             else s2n_records_gcc13_O2 rcd nxt sv
                                   (s2n_handshake_fragments_gcc13_O2 ct F w
                                     (s2n_handshake_chunks_gcc13_O2 mx xl
                                       (LENGTH xl) 0))))))))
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

let S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
