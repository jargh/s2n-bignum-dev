(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_writev(conn, ct, iov, 1, offs, len) for a connection whose     *)
(* output stuffer out has NO BUFFER yet (data pointer NULL, the state of     *)
(* every connection until its first record is written: the traces of the     *)
(* drivers show it at the first send of every handshake), for the null       *)
(* cipher (the cipher of the first record: the ServerHello or the            *)
(* HelloRetryRequest, or a change_cipher_spec or an alert, is protected only *)
(* by the initial parameters). The statement                                 *)
(* S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT of               *)
(* s2n_record_writev_spec.ml assumes that out has a buffer with room, and    *)
(* says nothing about that first record.                                     *)
(*                                                                           *)
(* What the code does (our build): the same first steps as for a buffer      *)
(* (the checks of the content type, of the pending bytes of out, of the      *)
(* configuration and of the fragment length, which fail before out is        *)
(* touched), and then, because the data pointer of out is NULL, it asks      *)
(* s2n_record_max_write_size for the largest record size mws of the maximum  *)
(* payload of a record (the payload plus 261 bytes of header and expansion   *)
(* of TLS 1.3, or plus 1029 bytes if the handshake type has not been         *)
(* negotiated or the version is older) and calls                             *)
(* s2n_stuffer_growable_alloc(&out, n) with n the larger of that and the     *)
(* send buffer size override of the configuration (s2n_iow_bufsize below):   *)
(* the allocator is asked once for n bytes, alloc h n = (ob,h1). If it       *)
(* fails (ob = 0) the error S2N_ERR_ALLOC is reported, out is the empty      *)
(* stuffer with the flags byte 0 and the result is -1. Otherwise out is the  *)
(* growable stuffer of the new block (ob,n) (size and allocated n, the       *)
(* flags byte 3, the cursors 0), and the function goes on exactly as for a   *)
(* buffer of n bytes with the cursors 0 (a record that fits always: n is at  *)
(* least the payload plus the expansion): the record is built in a           *)
(* temporary stuffer over the free part of out and the write cursor of out   *)
(* advances past it. The only failure left is that of the sequence number    *)
(* (S2N_ERR_RECORD_LIMIT), with out allocated and its cursors 0. Nothing in  *)
(* the function ever makes out grow: a record that does not fit is the       *)
(* error S2N_ERR_RECORD_STUFFER_SIZE (not reachable here).                   *)
(*                                                                           *)
(* The allocator is that of the drivers (regions, align, heap_repr, live,    *)
(* alloc, free and the contracts of alloc_contract.ml, as in                 *)
(* s2n_stuffer_growable_alloc_spec.ml, which this statement uses at the      *)
(* allocation); conn, the crypto parameters p, the iovec and its data are    *)
(* stated apart from the regions as in the committed heap-aware statements   *)
(* (the driver uses the in-block forms of alloc_inblock.ml).                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_growable_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_writev"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__blob__allocated";
   "s2n_connection__out__blob__growable"; "s2n_connection__out__alloced";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__out__high_water_mark"; "s2n_connection__client";
   "got_malloc"; "got_free"; "got_memset"; "got_memmove";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "S2N_ERR_ALLOC"; "S2N_ERR_RECORD_STUFFER_SIZE"];;

(* ------------------------------------------------------------------------- *)
(* The size n of the buffer that the function asks the allocator for: the    *)
(* larger of the send buffer size override of the configuration (unsigned,   *)
(* 32 bits) and the largest record size for the maximum payload of a record, *)
(* s2n_record_max_write_size of the payload (payload + 261 or + 1029).       *)
(* ------------------------------------------------------------------------- *)

let s2n_iow_bufsize_gcc13_O2 = new_definition
 `s2n_iow_bufsize_gcc13_O2 (mfl:int16) (ovr:int32) (htype:int32) =
    MAX (val ovr) (s2n_record_writev_payload_gcc13_O2 mfl ovr htype +
                   s2n_record_max_write_extra_gcc13_O2 htype (word 34))`;;

(* ------------------------------------------------------------------------- *)
(* The errors that the function reports before it looks at out: a NULL      *)
(* configuration, a zero maximum fragment length and a send buffer size      *)
(* override that is not above the expansion (the content type 23 with the   *)
(* null cipher and bytes pending in out, the two other early errors of the   *)
(* committed statement, are excluded by the hypotheses of the statement).    *)
(* ------------------------------------------------------------------------- *)

let s2n_iow_early_gcc13_O2 = new_definition
 `s2n_iow_early_gcc13_O2 (cfg:int64) (mfl:int16) (ovr:int32) (htype:int32) <=>
    cfg = word 0 \/ mfl = word 0 \/
    ~(ovr = word 0) /\
    val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34)`;;

(* ------------------------------------------------------------------------- *)
(* The buffer always has room for the largest record of the null cipher or   *)
(* of an AEAD cipher (5 or 22 bytes more than the payload) unless one of the *)
(* early errors happens; it is a 32-bit number; and for the default maximum  *)
(* fragment length 8087 and no override it is the 8348 bytes (TLS 1.3) or    *)
(* 9116 bytes (otherwise) that the dumps of the drivers show.                *)
(* ------------------------------------------------------------------------- *)

let S2N_IOW_BUFSIZE_ROOM = prove
 (`!mfl ovr htype len.
     ~(mfl = word 0) /\
     ~(~(ovr = word 0) /\
       val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34))
     ==> MIN len (s2n_record_writev_payload_gcc13_O2 mfl ovr htype) + 22 <=
         s2n_iow_bufsize_gcc13_O2 mfl ovr htype`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_iow_bufsize_gcc13_O2; s2n_record_writev_payload_gcc13_O2;
              s2n_record_max_write_payload_gcc13_O2;
              s2n_record_max_write_extra_gcc13_O2] THEN
  ASM_CASES_TAC `ovr:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0] THEN
  MP_TAC(ISPEC `mfl:int16` VAL_BOUND) THEN
  MP_TAC(ISPEC `ovr:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; ARITH_RULE `2 EXP 16 = 65536`;
              ARITH_RULE `2 EXP 32 = 4294967296`] THEN
  ARITH_TAC);;

let S2N_IOW_BUFSIZE_BOUND = prove
 (`!mfl ovr htype. s2n_iow_bufsize_gcc13_O2 mfl ovr htype < 2 EXP 32`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_iow_bufsize_gcc13_O2; s2n_record_writev_payload_gcc13_O2;
              s2n_record_max_write_payload_gcc13_O2;
              s2n_record_max_write_extra_gcc13_O2] THEN
  MP_TAC(ISPEC `mfl:int16` VAL_BOUND) THEN
  MP_TAC(ISPEC `ovr:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; ARITH_RULE `2 EXP 16 = 65536`;
              ARITH_RULE `2 EXP 32 = 4294967296`] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_IOW_BUFSIZE_DUMPS = prove
 (`!htype.
     (bit 0 htype
      ==> s2n_iow_bufsize_gcc13_O2 (word 8087) (word 0) htype = 8348) /\
     (~bit 0 htype
      ==> s2n_iow_bufsize_gcc13_O2 (word 8087) (word 0) htype = 9116)`,
  GEN_TAC THEN
  REWRITE_TAC[s2n_iow_bufsize_gcc13_O2; s2n_record_writev_payload_gcc13_O2;
              s2n_record_max_write_payload_gcc13_O2;
              s2n_record_max_write_extra_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD_0; VAL_WORD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ARITH_RULE `MAX 0 n = n`] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[DIMINDEX_16; ARITH] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  TRY(REWRITE_TAC[MIN] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The statement. The null cipher only (c is s2n_null_cipher, which every    *)
(* first record of a connection uses: its parameters are the initial ones);  *)
(* the extension to the AEAD ciphers (a buffer that was released after       *)
(* keys were installed) is the committed statement with the same             *)
(* allocation, and would delete the hypothesis c = s2n_null_cipher.          *)
(* ------------------------------------------------------------------------- *)

let S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ct iov idata x offs len cfl cfg ovr mfl htype mode spv ip cp spp p
   ohwm cs ra c flg seqp seq ivb actx a k m ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   h cont ob h1 regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff msf mmf sk pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev /\
     alloc h (s2n_iow_bufsize_gcc13_O2 mfl ovr htype) = (ob,h1) /\
     c = word(pc + data_s2n_null_cipher) /\ ~bit 2 flg /\
     ~(ct = word 23) /\ ~bit 17 cfl /\
     s2n_record_writev_params_gcc13_O2 ct mode ip cp spp = p /\
     s2n_record_writev_own_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     ~(conn = word 0) /\ ~(cp = word 0) /\ ~(spp = word 0) /\
     ~(p = word 0) /\ ~(cs = word 0) /\ ~(ra = word 0) /\ ~(iov = word 0) /\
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
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; iov,16; idata,LENGTH x]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_writev) /\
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
               read (memory :> bytelist(seqp,8)) s = seq /\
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
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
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
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if s2n_iow_early_gcc13_O2 cfg mfl ovr htype then
                  heap_repr h s /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__out))) s = word 0 /\
                  s2n_record_writev_result_gcc13_O2 conn tlsb ct T cfl cfg mfl
                   ovr htype
                   (MIN len (s2n_record_writev_payload_gcc13_O2 mfl ovr htype))
                   ip cp spp spv (word 0) (word 0) (word 0) (word 0) ohwm x
                   offs seqp seq ivb actx a k m aeadv blkv cipv ko SEAL ka kl
                   (read X0 s) (read memory s)
                else if ob = word 0 then
                  heap_repr h1 s /\ live h1 = live h /\
                  s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_ALLOC
                   ct ip cp spp (word 0) (word 0) (read X0 s)
                   (read memory s) /\
                  read (memory :> bytelist(seqp,8)) s = seq /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__out))) s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__blob__size))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__out__alloced))) s = word 0
                else
                  heap_repr h1 s /\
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
                  s2n_record_writev_result_gcc13_O2 conn tlsb ct T cfl cfg mfl
                   ovr htype
                   (MIN len (s2n_record_writev_payload_gcc13_O2 mfl ovr htype))
                   ip cp spp spv ob
                   (word(s2n_iow_bufsize_gcc13_O2 mfl ovr htype))
                   (word 0) (word 0) (word 0) x offs seqp seq ivb actx a k m
                   aeadv blkv cipv ko SEAL ka kl (read X0 s) (read memory s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer
                                       (word(sk + 4096)),sk + 4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__out),40);
                      memory :> bytes(seqp,8);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let () =
  if frees S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_IOW_WRITEV_ALLOC_..._STMT: free variables";;

let S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* THE CONTRACT of s2n_record_writev for the callers (the shape of           *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_write_spec.ml,   *)
(* whose context ctx2 and fields2 it takes unchanged), for a connection      *)
(* whose out has no buffer, the null cipher and a content type other than   *)
(* application_data: the allocator is asked once for                         *)
(* s2n_iow_bufsize_gcc13_O2 mfl ovr htype bytes, alloc h that = (ob,h1), and *)
(* the call is one of three kinds: it fails before the allocation (-1, out   *)
(* still empty, the allocator in the state h), or the allocation fails (-1,  *)
(* out empty, state h1 with the live blocks of h), or out has the new block  *)
(* (ob,n) with the cursors 0 and the call fails (the sequence number) or     *)
(* succeeds (the result is MIN len mx, the record rcd sv ct d of the data d  *)
(* is at ob, the write cursor and the high water mark are its length, the    *)
(* sequence number state is nxt sv ct d, the view of the connection cv1 is   *)
(* restored). The blocks of live h keep their contents in every case, and    *)
(* the frame has the owned regions. The error codes of the failures are      *)
(* stated (s2n_errno): S2N_ERR_NULL, S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL or    *)
(* S2N_ERR_SAFETY before the allocation, S2N_ERR_ALLOC if it fails, and      *)
(* S2N_ERR_RECORD_LIMIT for the sequence number. The discharge lemma         *)
(* S2N_IOW_WRITEV_CONTRACT3_DISCHARGED of s2n_contracts_discharged_iow.ml    *)
(* derives the contract from the theorem above (as S2N_RECORD_WRITEV_        *)
(* CONTRACT2_DISCHARGED of s2n_contracts_discharged_writev.ml does for the   *)
(* committed contract), with the context ctx2 as its only hypothesis.        *)
(* ------------------------------------------------------------------------- *)

let s2n_iow_writev_contract3_gcc13_O2 = new_definition
 `s2n_iow_writev_contract3_gcc13_O2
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
                      aead_frame aeadv blkv cipv ko m {actx} {} {} m')))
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
