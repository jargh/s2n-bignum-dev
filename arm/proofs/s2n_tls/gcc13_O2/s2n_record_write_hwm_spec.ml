(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_record_write_writev_contract3_gcc13_O2 of                *)
(* s2n_record_writev: the contract                                           *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_write_spec.ml    *)
(* (which keeps its text, as the proofs that use it carry it) with the high  *)
(* water mark of out: the new ghost ohwm, the high water mark of out at the  *)
(* call (a fact of the precondition, at the same offset in the connection as *)
(* the cursors), and on success the clause that the theorem of               *)
(* s2n_record_writev (s2n_record_writev_spec.ml) has, hwm' = MAX ohwm (owc + *)
(* LENGTH of the record). Contract2 has it on no path (the frame has the 8   *)
(* bytes of the write cursor and the high water mark, so that it can only    *)
(* say that the mark is unchanged when it fails); a caller that must know    *)
(* the mark after a successful call (the invariant of out: read cursor <=    *)
(* write cursor <= high water mark <= size, with s2n_stuffer_wipe            *)
(* overwriting hwm bytes) needs this clause. The ghost ohwm comes right      *)
(* after owc in the quantifier of the contract; every other parameter is     *)
(* that of contract2. The AWS-LC part of the success clause has a second     *)
(* clause: for the null cipher, the context of the key is as before          *)
(* (c = word(pc + data_s2n_null_cipher) ==> aeadv m' actx = aeadv m actx):   *)
(* the function does not call AWS-LC for it (the theorem has the region as   *)
(* it was), and the invariant of the connection needs the state of the AEAD  *)
(* context of the initial parameters after the plain records.                *)
(*                                                                           *)
(* s2n_records_hwm_gcc13_O2 rcd nxt sv w h l is the high water mark of out   *)
(* after the records of the fragments l (content type and data, as in        *)
(* s2n_records_gcc13_O2 of s2n_flush_spec.ml) have been written one after    *)
(* the other, each flushed (so that the next one is written at the write     *)
(* cursor 0) before the next: the first is written at the write cursor w and *)
(* the mark is h before it, the mark after a record is the larger of the     *)
(* mark before and the write cursor plus the length of the record (the       *)
(* clause of the contract), and sv is the sequence number of the record      *)
(* layer as in s2n_records_gcc13_O2.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;

let () = ignore(layout "s2n_connection__out__high_water_mark");;

let s2n_records_hwm_gcc13_O2 = define
 `(s2n_records_hwm_gcc13_O2 (rcd:num->byte->byte list->byte list)
    (nxt:num->byte->byte list->num) sv (w:num) (h:num) [] = h) /\
  (s2n_records_hwm_gcc13_O2 rcd nxt sv w h (CONS (t,d) fs) =
   s2n_records_hwm_gcc13_O2 rcd nxt (nxt sv t d) 0
     (MAX h (w + LENGTH(rcd sv t d))) fs)`;;

let s2n_record_write_writev_contract3_gcc13_O2 = new_definition
 `s2n_record_write_writev_contract3_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (mmf:int64) (slf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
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
  !iov idata x offs len cfl odata osize orc owc ohwm sv m returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ~(conn = word 0) /\ ~(iov = word 0) /\ ~(odata = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val idata + LENGTH x <= 2 EXP 64 /\
     (offs < LENGTH x ==> ~(idata = word 0)) /\
     val owc + MIN len mx +
     (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <= val osize /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val odata + val owc + 5 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x; odata,val osize] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 4096),4096; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; iov,16;
          idata,LENGTH x; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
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
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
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
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word(MIN len mx) /\
                read (memory :> bytes(word_add conn (word 4),1748)) s =
                cv1 /\
                val owc + LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)) <=
                val osize /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__write_cursor))) s =
                word(val owc +
                     LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x))) /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__out__high_water_mark))) s =
                word(MAX (val ohwm)
                         (val owc +
                          LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) /\
                read (memory :> bytelist(word_add odata (word(val owc)),
                       LENGTH(rcd sv ct (SUB_LIST(offs,MIN len mx) x)))) s =
                rcd sv ct (SUB_LIST(offs,MIN len mx) x) /\
                read (memory :> bytes(sa,sl)) s =
                nxt sv ct (SUB_LIST(offs,MIN len mx) x) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                      (~(c = word(pc + data_s2n_null_cipher))
                       ==> aeadv m' actx = SOME(a,k)) /\
                      (c = word(pc + data_s2n_null_cipher)
                       ==> aeadv m' actx = aeadv m actx))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)])`;;
