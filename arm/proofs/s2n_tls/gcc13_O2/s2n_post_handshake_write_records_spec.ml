(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_post_handshake_write_records(conn, blocked) in the image sends the    *)
(* post-handshake message that is in the stuffer handshake.io of the struct  *)
(* s2n_connection at conn (a KeyUpdate or a NewSessionTicket, written there  *)
(* by the caller) and empties that stuffer; conn, blocked and the            *)
(* configuration cfg of the connection are not NULL, which the statement     *)
(* assumes (the code reads the cursors of handshake.io without a test, and   *)
(* the callees read the configuration). With the cursors irc (read, at io +  *)
(* 24) and iwc (write, at io + 28) of handshake.io:                          *)
(*                                                                           *)
(*  - if the stuffer has no unread byte (iwc = irc) nothing is sent: the     *)
(*    pending bytes of the output stuffer out, the pending warning alert and *)
(*    the record layer are as before (s2n_handshake_message_send, called     *)
(*    with the empty message, returns 0 and writes only its frame);          *)
(*  - otherwise, s2n_flush(conn, blocked) first sends the bytes p pending in *)
(*    out and the pending warning alert w (as in s2n_flush_spec.ml), and     *)
(*    then s2n_handshake_message_send(conn, TLS_HANDSHAKE, blocked) sends    *)
(*    the unread bytes xl of handshake.io (as in s2n_handshake_message_send_ *)
(*    spec.ml: as handshake records of the chunks of at most mx bytes, or    *)
(*    unchanged for QUIC), each record flushed; a failure of either gives    *)
(*    the result -1 (a prefix of the bytes has then been sent);              *)
(*  - after that, s2n_stuffer_wipe(&handshake.io) overwrites the ihwm bytes  *)
(*    of the buffer of handshake.io (up to its high water mark) with the     *)
(*    wipe pattern, sets its cursors and its high water mark to 0 and clears *)
(*    its tainted flag, and the result is 0.                                 *)
(*                                                                           *)
(* The bytes sent are those of s2n_phwr_fragments_gcc13_O2 below: the alert  *)
(* that s2n_flush writes (none if QUIC is enabled or w is 0) and then the    *)
(* chunks of the message as handshake records, whose bytes and whose effect  *)
(* on the record layer (sa,sl) are given by s2n_records_gcc13_O2 and         *)
(* s2n_record_state_gcc13_O2 of s2n_flush_spec.ml; for QUIC the bytes are    *)
(* those of the message and the record layer is as before. On success the   *)
(* output of the send callback (outp of its state) has p and those bytes     *)
(* appended, out is empty, the view cv1 of the connection (bytes 4 to out)   *)
(* is as before, *blocked is 0 and AWS-LC's region has changed as the        *)
(* contracts of the record writer allow (aead_frame: only the AEAD context   *)
(* of the key).                                                              *)
(*                                                                           *)
(* The statement assumes what those two statements do: TLS 1.3 with kernel   *)
(* TLS off, the contract s2n_record_write_writev_contract2_gcc13_O2 of       *)
(* s2n_record_writev for the content types TLS_HANDSHAKE and TLS_ALERT, an   *)
(* AEAD context in AWS-LC's state mst for an AEAD cipher, room in the empty  *)
(* out for the message (its length len is at most the size of out) and for   *)
(* its first record (MIN len mx plus 5 or 22 bytes) and for an alert (24     *)
(* bytes), the allocator of s2n_handshake_message_send                       *)
(* (allocator_model with the contracts of malloc and free, whose regions are *)
(* apart from everything that is written), valid stuffers (handshake.io has  *)
(* its cursors below its high water mark and a buffer that is not NULL, so   *)
(* that s2n_stuffer_wipe finds no error) and separate regions. The frame is  *)
(* the union of those of the three callees. It uses 48 bytes of stack for    *)
(* its frame, and below it sk + 4368 for its callees.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_post_handshake_write_records"; "s2n_flush";
   "s2n_handshake_message_send"; "s2n_stuffer_wipe"; "s2n_record_writev";
   "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__client"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__blob__allocated";
   "s2n_connection__out__blob__growable";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__out__high_water_mark"; "s2n_connection__out__alloced";
   "s2n_connection__reader_warning_out";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced";
   "s2n_connection__wire_bytes_out"; "libs2n_data"; "libs2n_data_size";
   "got_malloc"; "got_free"; "got_memset"; "got_memmove";
   "got_errno_location"; "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "data_initialized"; "s2n_connection__mode"; "s2n_connection__initial";
   "s2n_connection__server"; "s2n_connection__actual_protocol_version";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__server_protocol_version";
   "s2n_config__send_buffer_size_override"; "s2n_config_size";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size";
   "s2n_record_algorithm_size"; "s2n_cipher_size"; "TLS_ALERT";
   "TLS_HANDSHAKE"];;

(* ------------------------------------------------------------------------- *)
(* The fragments (content type, data) that the function writes when the      *)
(* message xl is sent after the warning alert w (none for QUIC q or w = 0):  *)
(* the alert of s2n_flush and then the chunks of xl (at most mx bytes each)  *)
(* as handshake records.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_phwr_fragments_gcc13_O2 = new_definition
 `s2n_phwr_fragments_gcc13_O2 (q:bool) (w:byte) (mx:num) (xl:byte list) =
    APPEND (s2n_flush_alerts_gcc13_O2 q w)
           (MAP (\d. (word TLS_HANDSHAKE:byte),d)
                (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags w sendf ctx cv1 odata osize oalloc og orc owc
   ohwm ofl p wbo iodata irc iwc ihwm iofl xl mx rcd nxt sa sl sv io iol st
   outp intr h cont ovr mfl htype mode spv ip cp spp cpar cs ra c flg cty fiv
   riv tag ivp ivb keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga errf eloc mmf
   msf slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4416 <= val stackpointer /\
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
      mode spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx
      encf a k cv1 mx rcd nxt sa sl /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k
      cv1 mx rcd nxt sa sl /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word(sk + 4416)),sk + 4416;
       tlsb,libs2n_tls_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 4416)),sk + 4416))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ~(conn = word 0) /\ ~(blocked = word 0) /\ ~(odata = word 0) /\
     ~(cfg = word 0) /\ ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv mst actx = SOME(a,k)) /\
     (~(w = word 0) ==> 24 <= val osize /\ val odata + 5 < 2 EXP 64) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val irc <= val iwc /\ val iwc <= val ihwm /\
     val iodata + val ihwm <= 2 EXP 64 /\
     ~(iodata = word 0) /\
     (~(iwc = irc)
      ==> val(word_sub iwc irc) <= val osize /\
          MIN (val(word_sub iwc irc)) mx +
          (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <=
          val osize) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word(sk + 4416)),sk + 4416;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       odata,val osize; cpar,s2n_crypto_parameters_size; io,iol;
       eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
       ra,s2n_record_algorithm_size; c,s2n_cipher_size;
       iodata,val ihwm] /\
     ALLPAIRS nonoverlapping
      [conn,s2n_connection_size; odata,val osize;
       cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
       ka,kl; iodata,val ihwm]
      (CONS (word 0,1)
       (CONS (word pc,libs2n_size)
        (CONS (word(pc + libs2n_data),libs2n_data_size)
         (CONS (ea,el) regions)))) /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      (CONS (word 0,1)
       (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
     ALL (nonoverlapping (cfg,s2n_config_size))
      (CONS (word_sub stackpointer (word(sk + 4416)),sk + 4416)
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
                  (CONS (iodata,val ihwm) regions)))))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_post_handshake_write_records) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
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
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               ihwm /\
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
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if iwc = irc then
                  read X0 s = word 0 /\
                  read (memory :> bytes(io,iol)) s = st /\
                  read (memory :> bytes(word_add conn (word 4),1748)) s =
                  cv1 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__io__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__io__write_cursor))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__io__high_water_mark)))
                       s = word 0 /\
                  ~bit 2 (read (memory :> bytes8(word_add conn
                    (word s2n_connection__handshake__io__alloced))) s) /\
                  read (memory :> bytelist(iodata,val ihwm)) s =
                  REPLICATE (val ihwm) (word 0x77)
                else
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (if bit 2 cfl \/ bit 1 fflags
                       then xl
                       else s2n_records_gcc13_O2 rcd nxt sv
                             (s2n_phwr_fragments_gcc13_O2 F w mx xl))) /\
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
                          LENGTH(if bit 2 cfl \/ bit 1 fflags
                                 then xl
                                 else s2n_records_gcc13_O2 rcd nxt sv
                                       (s2n_phwr_fragments_gcc13_O2 F w mx
                                         xl)))) /\
                   read (memory :> bytes(sa,sl)) s =
                   (if bit 2 cfl \/ bit 1 fflags
                    then sv
                    else s2n_record_state_gcc13_O2 nxt sv
                          (s2n_phwr_fragments_gcc13_O2 F w mx xl)) /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   read (memory :> bytes32(word_add conn
                     (word s2n_connection__handshake__io__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                     (word s2n_connection__handshake__io__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                     (word s2n_connection__handshake__io__high_water_mark)))
                        s = word 0 /\
                   ~bit 2 (read (memory :> bytes8(word_add conn
                     (word s2n_connection__handshake__io__alloced))) s) /\
                   read (memory :> bytelist(iodata,val ihwm)) s =
                   REPLICATE (val ihwm) (word 0x77) /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (~(c = word(pc + data_s2n_null_cipher))
                          ==> aeadv m' actx = SOME(a,k))) \/
                   read X0 s = word 0xffffffff /\
                   ?m. outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (if bit 2 cfl \/ bit 1 fflags
                             then xl
                             else s2n_records_gcc13_O2 rcd nxt sv
                                   (s2n_phwr_fragments_gcc13_O2 F w mx
                                     xl)))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sk + 4416)),sk + 4416);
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
                                      13);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__wire_bytes_out),8);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(odata,val osize);
                      memory :> bytes(iodata,val ihwm);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
