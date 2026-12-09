(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, TLS_HANDSHAKE, blocked) in the image for *)
(* a connection whose output stuffer out HAS a buffer, as in                 *)
(* s2n_handshake_message_send_ob_spec.ml (read its header), with the high    *)
(* water mark of out: the statement of s2n_handshake_message_send_ccs_hwm_   *)
(* spec.ml for the content type TLS_HANDSHAKE (read its header for the       *)
(* reason: the invariant of the stuffer out and the wipe of out need the     *)
(* high water mark after the call). The changes of the committed statement   *)
(* are the three of that file and two more:                                  *)
(*                                                                           *)
(*  - the contract of s2n_record_writev is                                   *)
(*     s2n_record_write_writev_contract3_gcc13_O2 of                         *)
(*     s2n_record_write_hwm_spec.ml (the contract with the high water mark   *)
(*     of out on success);                                                   *)
(*  - the antecedent has the high water mark of out at most its size;        *)
(*  - on success the high water mark of out is                               *)
(*     s2n_message_hwm_gcc13_O2 q rcd nxt sv ct mx xl (val owc) (val ohwm)   *)
(*     (the definition of s2n_handshake_message_send_ccs_hwm_spec.ml, with   *)
(*     q the QUIC condition of the statement and ct = TLS_HANDSHAKE), and at *)
(*     most the size of the buffer;                                          *)
(*  - when the flush of the first record fails (the outcome that the         *)
(*     driver reports as a blocked write) the high water mark of out is the  *)
(*     larger of the old one and the end of the first record, at most the    *)
(*     size of the buffer: the flush leaves it as it is, and the invariant   *)
(*     of the stuffer, which the driver needs for the blocked write,         *)
(*     says read cursor <= write cursor <= high water mark <= size;          *)
(*  - on success and in that outcome the flags byte of the stuffer           *)
(*     handshake.io (alloced, growable, tainted) is the old byte iofl with   *)
(*     the bit 2 (tainted) set, word_or iofl (word 4): the reads of the      *)
(*     message set only that bit, and the invariant of the stuffer and of    *)
(*     its blob after the call need the bits 0 and 1;                        *)
(* The other outcomes are those of the committed statement. Unlike the       *)
(* change_cipher_spec record, the records of this content type are written   *)
(* under the parameters of the client or of the server, with the null        *)
(* cipher or an AEAD cipher.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ccs_hwm_spec.ml";;

let () = ignore(layout "TLS_HANDSHAKE");;

let S2N_HANDSHAKE_MESSAGE_SEND_OB_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
     s2n_record_write_writev_contract3_gcc13_O2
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
          val ohwm <= val osize /\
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
                          (word s2n_connection__out__high_water_mark))) s =
                   word(s2n_message_hwm_gcc13_O2
                         (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                         rcd nxt sv (word TLS_HANDSHAKE) mx xl
                         (val owc) (val ohwm)) /\
                   s2n_message_hwm_gcc13_O2
                    (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags)
                    rcd nxt sv (word TLS_HANDSHAKE) mx xl
                    (val owc) (val ohwm) <= val osize /\
                   read (memory :> bytes8 (word_add conn
                          (word s2n_connection__handshake__io__alloced))) s =
                   word_or iofl (word 4) /\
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
                           (SUB_LIST(0,MIN (LENGTH xl) mx) xl))) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__out__high_water_mark))) s =
                         word(MAX (val ohwm)
                               (val owc + LENGTH (rcd sv (word TLS_HANDSHAKE)
                                 (SUB_LIST(0,MIN (LENGTH xl) mx) xl)))) /\
                         MAX (val ohwm)
                             (val owc + LENGTH (rcd sv (word TLS_HANDSHAKE)
                               (SUB_LIST(0,MIN (LENGTH xl) mx) xl))) <=
                         val osize /\
                         read (memory :> bytes8 (word_add conn
                           (word s2n_connection__handshake__io__alloced))) s =
                         word_or iofl (word 4)) \/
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
   S2N_HANDSHAKE_MESSAGE_SEND_OB_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_HANDSHAKE_MESSAGE_SEND_OB_HWM_..._STMT: free variables";;

let S2N_HANDSHAKE_MESSAGE_SEND_OB_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_MESSAGE_SEND_OB_HWM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
