(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The parts of the proof of the heap-aware statement of                     *)
(* s2n_read_full_record (s2n_read_full_record_heap_spec.ml): the statements, *)
(* assumed here and proved in their own files, of                            *)
(*                                                                           *)
(* S2N_RFV_TAIL (s2n_read_full_record_tailvb_proof.ml): the tail of the      *)
(* function from the test for SSL 2.0 on (the test of the trial decryption   *)
(* of early data, s2n_record_parse, and the stop before the error blinding), *)
(* as in the statement of the codes file                                     *)
(* (s2n_read_full_record_codes_proof.ml) with the byte of the flag           *)
(* record_version_recorded (at conn + 3586) in the precondition and more     *)
(* clauses in the postcondition: the bits 1 to 7 of that byte are kept (the  *)
(* parse only sets bit 0), the stuffer in is the view (pd, len) with its     *)
(* flags byte 0 or 4, the region of AWS-LC is framed (s2n_hmac_frame or      *)
(* aead_frame), the pointers client and server are kept in every outcome,    *)
(* and the code at the stop for the error blinding is not ignored by it. It  *)
(* is proved with the variants of the record parse                           *)
(* (s2n_record_parse_vb_spec.ml).                                            *)
(*                                                                           *)
(* S2N_RFH_BODY2 (s2n_read_full_record_body2_proof.ml): the fragment: the    *)
(* rewind of the bytes of in in buffer_in, the receive (the heap variant of  *)
(* s2n_recv_buffer_in with the window cbw), the view of the fragment         *)
(* (s2n_recv_in_init) and the tail, for the allocator of the statement of    *)
(* the heap file, with its compaction of buffer_in and the window variable   *)
(* sw.                                                                       *)
(*                                                                           *)
(* S2N_RFH_HDR2 (s2n_read_full_record_hdr2_proof.ml): the header: the test   *)
(* for SSL 2.0, s2n_record_header_parse (the variant with the version byte,  *)
(* s2n_record_header_parse_vb_spec.ml), the rejection of the header (the     *)
(* stop at s2n_read_full_record + 514280 for the error blinding) and the     *)
(* fragment (S2N_RFH_BODY2).                                                 *)
(*                                                                           *)
(* The statements are those of the proofs of the heap file: the variable     *)
(* stackpointer is the bottom of the stack region of the function (the stack *)
(* pointer of the entry minus 4624) and the window variable sw has skh + cbw *)
(* = sw + 256. The names S2N_RFK_ are copies of definitions of the statement *)
(* of the codes file.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_heap_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_vb_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions of the statement of the codes file that the statements use    *)
(* ------------------------------------------------------------------------- *)



(* ------------------------------------------------------------------------- *)
(* s2n_record_parse with its failures merged and its success stated with the *)
(* plaintext pt (s2n_read_full_record_open_gcc13_O2): the result is -1, or 0 *)
(* with in holding pt from its start, the sequence number incremented,       *)
(* in_status 1 and the tainted flag of in set.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_PARSE_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes64(word_add (conn:int64)
             (word s2n_connection__client))) s = (cp:int64) /\
      read (memory :> bytes64(word_add conn
             (word s2n_connection__server))) s = (spp:int64) /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__header_in__read_cursor))) s = word 0 /\
      ((read X0 s = word 0xffffffff /\
        ~s2n_rfc_blocked_type
          (read (memory :> bytes32(word_add (tlsb:int64)
                                    (word tls_s2n_errno))) s)) \/
       ?pt m'.
         read X0 s = word 0 /\
         s2n_read_full_record_open_gcc13_O2 pc (c:int64) (t:byte) (v:int16)
          (len:int16) (ct:byte list) (ivb:byte list) (seq:byte list) (a:num)
          (k:byte list) (actx:int64) (ictx:int64) (octx:int64)
          (aeadv:num->int64->(num#byte list)option)
          (blkv:num->int64->num option) (cipv:num->int64->C option)
          (ko:num->K)
          (OPEN:num->byte list->byte list->byte list->byte list->
                (byte list)option)
          (mdr:num->int64->num->byte list->bool) (m:num) m' pt /\
         read (memory :> bytes(ka:int64,kl:num)) s = m' /\
         (c = word(pc + data_s2n_null_cipher)
          ==> s2n_hmac_keyed_gcc13_O2 pc (mds:num->int64) mdr
                (H:num->byte list->byte list) m' (mac:int64) ictx
                (ikctx:int64) octx (okctx:int64) 0 (mkey:byte list) s) /\
         tls_num seq + 1 < 2 EXP 64 /\
         read (memory :> bytelist(seqp:int64,8)) s =
         tls_uint 8 (tls_num seq + 1) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in__read_cursor))) s = word 0 /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in__write_cursor))) s =
         word(LENGTH pt) /\
         read (memory :> bytelist(idata:int64,LENGTH pt)) s = pt /\
         LENGTH pt <= val len /\
         read (memory :> bytes8(word_add conn
                (word s2n_connection__in__tainted))) s =
         word_or (ifl:byte) (word 4) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in_status))) s = word 1)`;;

let S2N_RFK_TAIL_STMT =
 `!conn rt ssl2 cfl t v len est apv eds mode sm htype mn hs12 sm12 hc ip
   cp spp p cs ra c flg ivp mac seqp key ivb seq actx decf ictx ikctx octx
   okctx mkey mds (H:num->byte list->byte list) HL a k pd ct isv fz pc
   stackpointer tga mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx octx
                    okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\ ~(pd = word 0) /\ val pd + val(len:int16) <= 2 EXP 64 /\
     (~(est = word 0)
      ==> 20 <= val t /\ val t <= 23 /\
          s2n_record_version_gcc13_O2 v =
          (if val apv <= 33 then apv else word 33)) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513888) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read X22 s =
               word_add (word_sub stackpointer (word 96)) (word 88) /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes8 rt) s = t /\
               read (memory :> bytes32 conn) s = cfl /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = pd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s =
               word_zx len /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s =
               word_zx len /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__tainted))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytelist(pd,val len)) s = ct /\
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
               read (memory :> bytes64 p) s = cs /\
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
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. (read PC s = x30v /\ read SP s = stackpointer /\
                read X29 s = x29v /\ read X30 s = x30v /\
                read X19 s = x19v /\ read X20 s = x20v /\
                read X21 s = x21v /\ read X22 s = x22v /\
                (read X0 s = word 0xffffffff /\
                 (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                  mode = word S2N_SERVER /\
                  ~(s2n_conn_message_type_gcc13_O2 sm hs12
                     (val htype) (val mn) = APPLICATION_DATA)) /\
                 read (memory :> bytes32
                        (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT \/
                 ?pt am'.
                  s2n_read_full_record_open_gcc13_O2 pc c t v len ct ivb seq
                   a k actx ictx octx aeadv blkv cipv ko OPEN mdr am am' pt /\
                  read (memory :> bytes(ka,kl)) s = am' /\
                  (c = word(pc + data_s2n_null_cipher)
                   ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am' mac ictx
                         ikctx octx okctx 0 mkey s) /\
                  tls_num seq + 1 < 2 EXP 64 /\
                  read (memory :> bytelist(seqp,8)) s =
                  tls_uint 8 (tls_num seq + 1) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in_status))) s = word 1 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__header_in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__tainted))) s = word 4 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__client))) s = cp /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__server))) s = spp /\
                  (if apv = word S2N_TLS13 /\
                      t = word TLS_APPLICATION_DATA then
                     (if 16401 < LENGTH pt then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                      else if tls_unpad 0 (REVERSE pt) = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_STUFFER_OUT_OF_DATA
                      else
                        ?cn ty np.
                          tls_unpad 0 (REVERSE pt) = SOME(cn,ty,np) /\
                          (if 2 EXP 14 < LENGTH cn then
                             read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                           else
                             read X0 s = word 0 /\
                             read (memory :> bytes8 rt) s = ty /\
                             read (memory :> bytes32(word_add conn
                               (word s2n_connection__in__read_cursor))) s =
                             word 0 /\
                             read (memory :> bytes32(word_add conn
                               (word s2n_connection__in__write_cursor))) s =
                             word(LENGTH cn) /\
                             read (memory :> bytelist(pd,LENGTH cn)) s = cn))
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes8 rt) s = t /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__in__read_cursor))) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__in__write_cursor))) s =
                     word(LENGTH pt) /\
                     read (memory :> bytelist(pd,LENGTH pt)) s = pt))) \/
               (read PC s = word(pc + 514296) /\
                ~(eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                  mode = word S2N_SERVER /\
                  ~(s2n_conn_message_type_gcc13_O2 sm hs12
                     (val htype) (val mn) = APPLICATION_DATA)) /\
                read SP s = word_sub stackpointer (word 96) /\
                read X22 s =
                word_add (word_sub stackpointer (word 96)) (word 88) /\
                read (memory :> bytes64(word_sub stackpointer (word 96))) s =
                x29v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 8))) s =
                x30v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 16))) s =
                x19v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 24))) s =
                x20v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 32))) s =
                x21v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 40))) s =
                x22v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 88))) s =
                conn /\
                ~s2n_rfc_blocked_type
                  (read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__tainted),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(pd,val len);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(rt,1)])`;;

(* ------------------------------------------------------------------------- *)
(* The fragment (at 513788, after the store of the record type, with the     *)
(* length len of the fragment in X2 and at stackpointer - 18): as in has no  *)
(* bytes left to read, s2n_stuffer_rewind_read(buffer_in, 0),                *)
(* s2n_recv_buffer_in(conn, len) (with m bytes received) and                 *)
(* s2n_recv_in_init(conn, min(bytes in buffer_in, len), len) make in the     *)
(* view of the fragment at the read cursor brc of buffer_in; then the tail   *)
(* if they are all there. ubb is the list of the unread bytes of buffer_in.  *)
(* The postcondition of the tail is that of S2N_RFC_TAIL for the view and    *)
(* its bytes (tailq below).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFK_TAIL_POST =
  let _,bod = strip_forall S2N_RFK_TAIL_STMT in
  let _,ens = dest_imp bod in
  el 2 (snd(strip_comb ens));;

let s2n_rfk_instpost post subs q stmt =
  let vs,bod = strip_forall stmt in
  let post' = vsubst subs post in
  let bod' = vsubst [post',q] bod in
  list_mk_forall(vs,rand(concl(DEPTH_CONV BETA_CONV bod')));;
(* ------------------------------------------------------------------------- *)
(* The tail with the version byte and the clauses of the callers             *)
(* ------------------------------------------------------------------------- *)

(* The tail of the function with the clause about the version bytes: the    *)
(* statement of S2N_RFC_TAIL with the byte rvb at conn + 3586 in the        *)
(* precondition and the postcondition conjunct that its bits 1 to 7 are      *)
(* those of rvb (the tail may set bit 0 only: the record parse does, the     *)
(* path of the trial decryption leaves the byte),                            *)
(* from the corollary of the variant s2n_record_parse_vb of the record      *)
(* parse (S2N_RFV_PARSE: the corollary S2N_RFC_PARSE with the clause).      *)

let S2N_RFV_PARSE_POST =
  let sv,bd = dest_abs S2N_RFK_PARSE_POST in
  mk_abs(sv,mk_conj(bd,s2n_rpv_extra sv));;

let S2N_RFV_PARSE_STMT =
  let vs,bod =
    strip_forall S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_RFV_PARSE_POST;
                             el 3 args]) in
  list_mk_forall(vs,mk_imp(hyp,ens'));;

let () = if frees S2N_RFV_PARSE_STMT <> [] then failwith "S2N_RFV_PARSE_STMT";;


let S2N_RFV_TAIL_STMT =
  let vs,bod = strip_forall S2N_RFK_TAIL_STMT in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  let s0,preb = dest_abs(el 1 args) and s1,postb = dest_abs(el 2 args) in
  let rvb = `rvb:byte` in
  let pre' = mk_abs(s0,mk_conj(preb,vsubst [s0,`s:armstate`]
   `read (memory :> bytes8(word_add (conn:int64) (word 3586))) s =
    (rvb:byte)`)) in
  let post' = mk_abs(s1,mk_conj(postb,vsubst [s1,`s:armstate`]
   `(!i. 1 <= i /\ i < 8
         ==> (bit i (read (memory :> bytes8(word_add (conn:int64)
                                              (word 3586))) s) <=>
              bit i (rvb:byte))) /\
    read (memory :> bytes64(word_add conn
          (word s2n_connection__in))) s = (pd:int64) /\
    read (memory :> bytes32(word_add conn
          (word s2n_connection__in__blob__size))) s = word_zx(len:int16) /\
    (read PC s = word(pc + 514296) /\
     read SP s = word_sub stackpointer (word 96)
     ==> ~s2n_blinding_ignored_gcc13_O2
           (read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s)) /\
    read (memory :> bytes64(word_add conn
          (word s2n_connection__client))) s = (cp:int64) /\
    read (memory :> bytes64(word_add conn
          (word s2n_connection__server))) s = (spp:int64) /\
    (read (memory :> bytes8(word_add conn
            (word s2n_connection__in__alloced))) s = word 0 \/
     read (memory :> bytes8(word_add conn
            (word s2n_connection__in__alloced))) s = word 4) /\
    (?am'. read (memory :> bytes(ka:int64,kl:num)) s = am' /\
           ((c:int64) = word(pc + data_s2n_null_cipher)
            ==> s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
                 (ko:num->K) (am:num) [(ictx:int64); (octx:int64)] am') /\
           (~(c = word(pc + data_s2n_null_cipher))
            ==> aead_frame (aeadv:num->int64->(num#byte list)option)
                 (blkv:num->int64->num option) (cipv:num->int64->C option)
                 ko am {(actx:int64)} {} {} am'))`)) in
  list_mk_forall(vs @ [rvb],
    mk_imp(hyp,list_mk_comb(c,[el 0 args; pre'; post'; el 3 args])));;

let () = if frees S2N_RFV_TAIL_STMT <> [] then failwith "S2N_RFV_TAIL_STMT";;
(* ------------------------------------------------------------------------- *)
(* The fragment (BODY2), with the tail post of the clauses of the callers    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFH_BODY2_STMT0 =
 `!conn rt ssl2 cfl t v len bd bsz ball bg brc bwc bhwm bfl ubb ir iw ifl
   idata isize iall ucnt recvf ctx wb rcl est apv eds mode sm htype mn hs12
   sm12 hc ip cp spp p cs ra c flg ivp mac seqp key ivb seq actx decf ictx
   ikctx octx okctx mkey mds (H:num->byte list->byte list) HL a k isv fz st
   pc stackpointer tga errf eloc mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   cvb
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev io iol inp intr x29v x30v x19v x20v x21v x22v outp fair
   regions align (heap_repr:H->armstate->bool) live alloc free h cont pb h1
   fm ff skh sw cbw.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev skh regions heap_repr live alloc /\
     free_contract ff ea el ev skh regions heap_repr live free /\
     alloc h 16384 = (pb,h1) /\
     256 <= cbw /\ skh + cbw = sw + 256 /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf cbw pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx octx
                    okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bd = word 0) /\ MEM (bd,val ball) (live h) /\ val bsz <= val ball /\
     val bd + val bsz < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsz /\
     val(len:int16) <= val bsz /\
     val ir <= val iw /\ val iw - val ir <= val brc /\
     (val iw - val ir = 0 \/ val iw - val ir < val len) /\
     (bit 0 ifl ==> idata = word 0 /\ isize = word 0 /\ iall = word 0) /\
     (~(val isize = 0) ==> contained (idata,val isize) (bd,val ball)) /\
     ucnt = (val bwc - val brc) + (val iw - val ir) /\
     (~(est = word 0)
      ==> 20 <= val t /\ val t <= 23 /\
          s2n_record_version_gcc13_O2 v =
          (if val apv <= 33 then apv else word 33)) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1;
       ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     ALLPAIRS nonoverlapping
      [word 0:int64,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      regions /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      regions /\
     nonoverlapping (word_sub stackpointer (word(sw + 4624)),sw + 4624)
      (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513788) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read X22 s =
               word_add (word_sub stackpointer (word 96)) (word 88) /\
               read X2 s = word_zx len /\
               read (memory :> bytes16(word_add
                      (word_sub stackpointer (word 96)) (word 78))) s =
               len /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes8 rt) s = t /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsz /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__allocated))) s =
               ball /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__blob__growable))) s =
               bg /\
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
               read (memory :> bytelist(word_add bd
                      (word(val brc - (val iw - val ir))),ucnt)) s = ubb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ir /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = iw /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__allocated))) s =
               iall /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__high_water_mark))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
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
               read (memory :> bytes64 p) s = cs /\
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
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am /\
               read (memory :> bytes8(word_add conn (word 3586))) s =
               word_or cvb (word 1) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. heap_repr h s /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsz /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__allocated))) s =
               ball /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__blob__growable))) s =
               bg /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\b. ~(b = (bd,val ball))) (live h)) /\
               ?m off hF. m <= LENGTH(inp st) /\
                   inp(read (memory :> bytes(io,iol)) s) =
                   SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                   outp(read (memory :> bytes(io,iol)) s) = outp st /\
                   (val bsz < (val brc - (val iw - val ir)) + val len
                    ==> off = 0) /\
                   (~(val bsz < (val brc - (val iw - val ir)) + val len)
                    ==> off = val brc - (val iw - val ir)) /\
                   (if ucnt + m < val len then
                      read PC s = x30v /\ read SP s = stackpointer /\
                      read X29 s = x29v /\ read X30 s = x30v /\
                      read X19 s = x19v /\ read X20 s = x20v /\
                      read X21 s = x21v /\ read X22 s = x22v /\
                      read X0 s = word 0xffffffff /\
                      read (memory :> bytes8 rt) s = t /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__in))) s =
                      word_add bd (word off) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__blob__size))) s =
                      word_zx len /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__read_cursor))) s =
                      word 0 /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__write_cursor))) s =
                      word(ucnt + m) /\
                      read (memory :> bytelist(word_add bd (word off),
                                               ucnt + m)) s =
                      APPEND ubb (SUB_LIST(0,m) (inp st)) /\
                      off + (ucnt + m) <= val bsz /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__read_cursor))) s =
                      word(off + (ucnt + m)) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__write_cursor))) s =
                      word(off + (ucnt + m)) /\
                      ((read (memory :> bytes32(word_add conn
                          (word s2n_connection__read_closed))) s = word 1 /\
                        read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_CLOSED \/
                        read (memory :> bytes32(word_add conn
                          (word s2n_connection__read_closed))) s = rcl /\
                        (read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s =
                         word S2N_ERR_IO_BLOCKED \/
                         read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s = word S2N_ERR_IO)) /\
                       (fair /\
                        read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
                        ==> inp(read (memory :> bytes(io,iol)) s) = []) /\
                       (read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
                        ==> read (memory :> bytes32 eloc) s = word 11)) /\
                       read (memory :> bytes64(word_add conn
                         (word s2n_connection__client))) s = cp /\
                       read (memory :> bytes64(word_add conn
                         (word s2n_connection__server))) s = spp /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__in_status))) s = isv /\
                       read (memory :> bytelist(seqp,8)) s = seq /\
                       read (memory :> bytes(mac,432)) s = fz /\
                       read (memory :> bytes(ka,kl)) s = am /\
                       read (memory :> bytes64(word_add conn
                         (word s2n_connection__wire_bytes_in))) s =
                       word_add wb (word m) /\
                       val bhwm <= hF /\ off + (ucnt + m) <= hF /\
                       hF <= val bsz /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__buffer_in__high_water_mark)))
                            s = word hF /\
                       read (memory :> bytes8(word_add conn
                         (word s2n_connection__buffer_in__alloced))) s =
                       word_or bfl (word 4) /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__blob__allocated))) s =
                       word 0 /\
                       read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s = word 0 /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__read_cursor))) s =
                       word 0 /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__write_cursor))) s =
                       word 5 /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__high_water_mark)))
                            s = word 5 /\
                       read (memory :> bytelist(word_add conn
                         (word s2n_connection__header_in_data),5)) s =
                       CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__high_water_mark))) s =
                       word(ucnt + m) /\
                       ~bit 0 (read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__blob__growable))) s)
                    else
                      (~bit 21 cfl /\ ~(m = 0)
                       ==> ucnt + m = val len) /\
                      val bhwm <= hF /\ off + (ucnt + m) <= hF /\
                      hF <= val bsz /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__read_cursor))) s =
                      word(off + val len) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__write_cursor))) s =
                      word(off + (ucnt + m)) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__high_water_mark))) s =
                      word hF /\
                      read (memory :> bytes8(word_add conn
                        (word s2n_connection__buffer_in__alloced))) s =
                      word_or bfl (word 4) /\
                      read (memory :> bytelist(word_add bd
                             (word(off + val len)),
                             (ucnt + m) - val len)) s =
                      SUB_LIST(val len,(ucnt + m) - val len)
                       (APPEND ubb (inp st)) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_in))) s =
                      word_add wb (word m) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__read_closed))) s = rcl /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__in))) s =
                      word_add bd (word off) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__blob__size))) s =
                      word_zx len /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__blob__allocated))) s =
                      word 0 /\
                      ~bit 0 (read (memory :> bytes8(word_add conn
                        (word s2n_connection__in__blob__growable))) s) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__high_water_mark))) s =
                      word_zx len /\
                      (read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s = word 0 \/
                       read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__alloced))) s = word 4) /\
                      (?am'. read (memory :> bytes(ka,kl)) s = am' /\
                             (c = word(pc + data_s2n_null_cipher)
                              ==> s2n_hmac_frame mdr ko am [ictx; octx] am') /\
                             (~(c = word(pc + data_s2n_null_cipher))
                              ==> aead_frame aeadv blkv cipv ko am {actx}
                                   {} {} am')) /\
                      tailq off s) /\
                   (!i. 1 <= i /\ i < 8
                        ==> (bit i (read (memory :> bytes8(word_add conn
                                    (word 3586))) s) <=> bit i cvb)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sw + 4624)),sw + 4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__buffer_in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__wire_bytes_in),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* the tail post with the failing code at the stop 514296 not ignored by    *)
(* the blinding, and the pointers client and server kept in every outcome   *)
(* (the early data check and the parse leave them as they were)              *)
let S2N_RFH_TAIL_POST_NI =
  let sv,bd = dest_abs S2N_RFK_TAIL_POST in
  mk_abs(sv,mk_conj(bd,vsubst [sv,`s:armstate`]
   `(read PC s = word(pc + 514296) /\
     read SP s = word_sub stackpointer (word 96)
     ==> ~s2n_blinding_ignored_gcc13_O2
           (read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s)) /\
    read (memory :> bytes64(word_add (conn:int64)
                           (word s2n_connection__client))) s = (cp:int64) /\
    read (memory :> bytes64(word_add (conn:int64)
                           (word s2n_connection__server))) s = (spp:int64)`));;

let () = if S2N_RFH_TAIL_POST_NI = S2N_RFK_TAIL_POST
         then failwith "S2N_RFH_TAIL_POST_NI";;

let S2N_RFH_BODY2_STMT =
  let off = `off:num` in
  let pd' = `word_add (bd:int64) (word off)`
  and ct' = `SUB_LIST(0,val(len:int16))
               (APPEND (ubb:byte list) ((inp:num->byte list) st))` in
  let post' = mk_abs(off,vsubst [pd',`pd:int64`; ct',`ct:byte list`]
                                S2N_RFH_TAIL_POST_NI) in
  let vs,bod = strip_forall S2N_RFH_BODY2_STMT0 in
  let bod' = vsubst [post',`tailq:num->armstate->bool`] bod in
  list_mk_forall(vs,rand(concl(DEPTH_CONV BETA_CONV bod')));;

let () = if frees S2N_RFH_BODY2_STMT <> [] then failwith "BODY2_STMT";;

let S2N_RFH_BODY2_POST =
  let _,bod = strip_forall S2N_RFH_BODY2_STMT in
  let _,ens = dest_imp bod in
  el 2 (snd(strip_comb ens));;



(* ------------------------------------------------------------------------- *)
(* The header (HDR2): the post of BODY2 is its continuation                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFH_HDR2_STMT0 =
 `!conn rt ssl2 cfl t v len est apv idata isize ihwm iall bd bsz ball bg brc
   bwc bhwm bfl ubb ir iw ifl ucnt recvf ctx wb rcl eds mode sm htype mn
   hs12 sm12 hc ip cp spp p cs ra c flg ivp mac seqp key ivb seq actx decf
   ictx ikctx octx okctx mkey mds (H:num->byte list->byte list) HL a k isv
   fz st pc stackpointer tga errf eloc mmf msf mdf szf fnf xff cpf duf opf
   sk ka kl cvb
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev io iol inp intr x29v x30v x19v x20v x21v x22v outp fair
   regions align (heap_repr:H->armstate->bool) live alloc free h cont pb h1
   fm ff skh sw cbw.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev skh regions heap_repr live alloc /\
     free_contract ff ea el ev skh regions heap_repr live free /\
     alloc h 16384 = (pb,h1) /\
     256 <= cbw /\ skh + cbw = sw + 256 /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf cbw pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx
                    octx okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bd = word 0) /\ MEM (bd,val ball) (live h) /\ val bsz <= val ball /\
     val bd + val bsz < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsz /\
     val(len:int16) <= val bsz /\
     val ir <= val iw /\ val iw - val ir <= val brc /\
     (val iw - val ir = 0 \/ val iw - val ir < val len) /\
     (bit 0 ifl ==> idata = word 0 /\ isize = word 0 /\ iall = word 0) /\
     (~(val isize = 0) ==> contained (idata,val isize) (bd,val ball)) /\
     ucnt = (val bwc - val brc) + (val iw - val ir) /\ ~bit 7 t /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1;
       ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     ALLPAIRS nonoverlapping
      [word 0:int64,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       word_sub stackpointer (word(sw + 4624)),sw + 4624;
       tlsb,libs2n_tls_size; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      regions /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      regions /\
     nonoverlapping (word_sub stackpointer (word(sw + 4624)),sw + 4624)
      (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513704) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__high_water_mark))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__high_water_mark))) s =
               ihwm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__allocated))) s =
               iall /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsz /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__allocated))) s =
               ball /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__blob__growable))) s =
               bg /\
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
               read (memory :> bytelist(word_add bd
                      (word(val brc - (val iw - val ir))),ucnt)) s = ubb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ir /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = iw /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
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
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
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
               read (memory :> bytes64 p) s = cs /\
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
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am /\
               read (memory :> bytes8(word_add conn (word 3586))) s = cvb /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. if ~(est = word 0) /\ ~(20 <= val t /\ val t <= 23) \/
                  ~(est = word 0) /\
                  ~(s2n_record_version_gcc13_O2 v =
                    (if val apv <= 33 then apv else word 33))
               then
                 read PC s = word(pc + 514280) /\
                 read SP s = word_sub stackpointer (word 96) /\
                 read (memory :> bytes64(word_sub stackpointer (word 96))) s =
                 x29v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 8))) s =
                 x30v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 16))) s =
                 x19v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 24))) s =
                 x20v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 32))) s =
                 x21v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 40))) s =
                 x22v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 88))) s =
                 conn /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__in))) s = idata /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__blob__size))) s = isize /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__high_water_mark))) s =
                 ihwm /\
                 read (memory :> bytes(io,iol)) s = st /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__client))) s = cp /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__server))) s = spp /\
                 read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE /\
                 read (memory :> bytes8(word_add conn
                        (word s2n_connection__buffer_in__alloced))) s =
                 bfl /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__blob__allocated))) s =
                 iall /\
                 read (memory :> bytes8(word_add conn
                        (word s2n_connection__in__alloced))) s = ifl /\
                 read (memory :> bytes(ka,kl)) s = am /\
                 heap_repr h s /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__buffer_in))) s = bd /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__blob__size))) s =
                 bsz /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__blob__allocated)))
                      s = ball /\
                 read (memory :> bytes8(word_add conn
                        (word s2n_connection__buffer_in__blob__growable)))
                      s = bg /\
                 ALL (\blk. read (memory :> bytes blk) s = cont blk)
                     (FILTER (\b. ~(b = (bd,val ball))) (live h)) /\
                 (!i. 1 <= i /\ i < 8
                      ==> (bit i (read (memory :> bytes8(word_add conn
                                  (word 3586))) s) <=> bit i cvb))
               else bodyq s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sw + 4624)),sw + 4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__buffer_in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__wire_bytes_in),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_RFH_HDR2_STMT =
  s2n_rfk_instpost S2N_RFH_BODY2_POST [] `bodyq:armstate->bool`
   S2N_RFH_HDR2_STMT0;;

let () = if frees S2N_RFH_HDR2_STMT <> [] then failwith "HDR2_STMT";;

(* ------------------------------------------------------------------------- *)
(* The assumed theorems                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RFV_TAIL = assume_spec S2N_RFV_TAIL_STMT;;
let S2N_RFH_BODY2 = assume_spec S2N_RFH_BODY2_STMT;;
let S2N_RFH_HDR2 = assume_spec S2N_RFH_HDR2_STMT;;
