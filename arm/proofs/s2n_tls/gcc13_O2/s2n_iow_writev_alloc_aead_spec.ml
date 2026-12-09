(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_iow_writev_contract3_aead_gcc13_O2 of s2n_record_writev  *)
(* for a connection whose output stuffer has no buffer yet: the contract     *)
(* s2n_iow_writev_contract3_gcc13_O2 of s2n_iow_writev_alloc_spec.ml (which  *)
(* keeps its text, as the proofs that use it carry it) with one more clause  *)
(* in the AWS-LC part of its success outcome: the AEAD context of the key is *)
(* as before, aeadv m' actx = aeadv m actx (the null cipher, the only one    *)
(* of this contract, does not call AWS-LC: the theorem of that file has the  *)
(* region as it was, read (memory :> bytes(ka,kl)) s = m). The invariant of  *)
(* the connection needs the state of the AEAD context of the initial         *)
(* parameters after the plain records, and the contract2 or contract3 of     *)
(* the committed files do not give it (the same clause is in the contract3   *)
(* of s2n_record_write_hwm_spec.ml). The discharge lemma is in               *)
(* s2n_iow_writev_alloc_aead_proof.ml. Every parameter and the other parts   *)
(* are those of s2n_iow_writev_contract3_gcc13_O2.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_spec.ml";;

let s2n_iow_writev_contract3_aead_gcc13_O2 = new_definition
 `s2n_iow_writev_contract3_aead_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (mmf:int64) (msf:int64) (slf:int64)
    (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (regions:(int64#num)list) (align:num) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (fm:int64) (ff:int64) (sk:num)
    (conn:int64) (ct:byte) (cfg:int64) (ovr:int32) (mfl:int16)
    (htype:int32) (mode:int32) (spv:byte) (ip:int64) (cp:int64) (spp:int64)
    (p:int64) (cs:int64) (ra:int64) (c:int64) (flg:int32) (cty:int32)
    (fiv:byte) (riv:byte) (tag:byte) (ivp:int64) (ivb:byte list)
    (keyp:int64) (actx:int64) (encf:int64) (a:num) (k:byte list)
    (cv1:num) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) <=>
  s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
    aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
    flg cty fiv riv tag ivp ivb keyp encf a k mx rcd nxt sa sl /\
  s2n_record_write_writev_fields2_gcc13_O2 p sa ivp keyp /\
  !iov idata x offs len cfl ohwm sv m h cont ob h1 returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     alloc h (s2n_iow_bufsize_gcc13_O2 mfl ovr htype) = (ob,h1) /\
     c = word(pc + data_s2n_null_cipher) /\ ~(ct = word 23) /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ~(conn = word 0) /\ ~(iov = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val idata + LENGTH x <= 2 EXP 64 /\
     (offs < LENGTH x ==> ~(idata = word 0)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; word_sub stackpointer (word(sk + 4096)),sk + 4096;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
       p,s2n_crypto_parameters_size; iov,16; idata,LENGTH x]
      regions /\
     ALLPAIRS nonoverlapping
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size]
      (CONS (word 0,1) (CONS (word pc,libs2n_size) (CONS (ea,el) regions))) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 4096)),sk + 4096))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word(sk + 4096)),sk + 4096;
            tlsb,libs2n_tls_size; conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; iov,16; idata,LENGTH x] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; iov,16; idata,LENGTH x]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = iov /\ read W3 s = word 1 /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes64 iov) s = idata /\
               read (memory :> bytes64(word_add iov (word 8))) s =
               word(LENGTH x) /\
               read (memory :> bytelist(idata,LENGTH x)) s = x /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes32(word_add cfg
                      (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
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
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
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
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes(sa,sl)) s = sv /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (read X0 s = word 0xffffffff /\
                (heap_repr h s /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__out))) s = word 0 /\
                 (read (memory :> bytes32(word_add tlsb
                         (word tls_s2n_errno))) s = word S2N_ERR_NULL \/
                  read (memory :> bytes32(word_add tlsb
                         (word tls_s2n_errno))) s =
                  word S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL \/
                  read (memory :> bytes32(word_add tlsb
                         (word tls_s2n_errno))) s = word S2N_ERR_SAFETY) \/
                 heap_repr h1 s /\ live h1 = live h /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__out))) s = word 0 /\
                 read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s = word S2N_ERR_ALLOC \/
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
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__out__read_cursor))) s =
                 word 0 /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__out__write_cursor))) s =
                 word 0 /\
                 read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s =
                 word S2N_ERR_RECORD_LIMIT) \/
                read X0 s = word(MIN len mx) /\
                ~(ob = word 0) /\ heap_repr h1 s /\
                live h1 = CONS (ob,s2n_iow_bufsize_gcc13_O2 mfl ovr htype)
                               (live h) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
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
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__read_cursor))) s =
                word 0 /\
                LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)) <=
                s2n_iow_bufsize_gcc13_O2 mfl ovr htype /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__high_water_mark))) s =
                word(LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytelist(ob,
                       LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) s =
                rcd sv ct (SUB_LIST(offs,MIN len mx) x) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(offs,MIN len mx) x) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                      aeadv m' actx = aeadv m actx)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sk + 4096)),sk + 4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__out),40);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
