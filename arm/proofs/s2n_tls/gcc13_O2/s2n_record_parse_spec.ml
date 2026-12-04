(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_parse(conn) in the image removes the protection of the record *)
(* whose header is in the stuffer header_in of the struct s2n_connection at  *)
(* conn and whose body is in its stuffer in, here for the TLS 1.3 records    *)
(* protected with an AEAD cipher (s2n_record_parse_aead_spec.ml) and for the *)
(* records read with the null cipher (s2n_record_parse_stream_spec.ml). With *)
(* apv the actual protocol version of the connection (34 for TLS 1.3) and    *)
(* mode its mode (1 for a client), the function:                             *)
(*                                                                           *)
(*  - parses the header of header_in with s2n_record_header_parse into a     *)
(*    local struct s2n_record_header (the content type t, the version v and  *)
(*    the length len of the record); the statement assumes that this         *)
(*    succeeds, as it has for the same header in the caller                  *)
(*    s2n_read_full_record;                                                  *)
(*  - chooses the crypto parameters p (s2n_record_parse_params_gcc13_O2      *)
(*    below): for a TLS 1.3 record of type 20 or 21 (change_cipher_spec or   *)
(*    alert) before the handshake is complete (s2n_handshake_is_complete;    *)
(*    hc below), the initial parameters ip of the connection (it then sets   *)
(*    the pointers client and server of the connection to ip, and puts their *)
(*    old values back after a second call of s2n_handshake_is_complete);     *)
(*    otherwise the server's parameters spp for a client and the client's    *)
(*    parameters cp for a server. Of p it uses the fields of the peer        *)
(*    (s2n_record_parse_peer_gcc13_O2: server_ for a client and client_ for  *)
(*    a server): the implicit IV at ivp, the MAC state at mac, the sequence  *)
(*    number at seqp and the session key at key, and the cipher suite cs of  *)
(*    p, with its record algorithm ra and the cipher c of ra;                *)
(*  - if c is s2n_null_cipher, reports S2N_ERR_DECRYPT for a record of type  *)
(*    application_data (23), and otherwise calls s2n_record_parse_stream     *)
(*    (through the type of s2n_null_cipher, 0 for a stream cipher);          *)
(*  - otherwise, for TLS 1.3, reports S2N_ERR_BAD_MESSAGE for a record whose *)
(*    type is not application_data (RFC 8446, 5.2: the outer type of a       *)
(*    protected record is application_data), and dispatches on the type of  *)
(*    c: 2 (AEAD) calls s2n_record_parse_aead (the types 1, CBC, and 3,      *)
(*    composite, which are used for TLS 1.2 only, and stream ciphers other   *)
(*    than the null cipher are excluded by the statement);                   *)
(*  - returns 0 if the callee succeeded and -1 otherwise.                    *)
(*                                                                           *)
(* The outcome is s2n_record_parse_result_gcc13_O2 below, for the result r   *)
(* and the contents M of the memory at the return: the errors, or the        *)
(* outcomes of the callees (s2n_record_parse_stream_result_gcc13_O2 and      *)
(* s2n_record_parse_aead_result_gcc13_O2: after a successful parse, the read *)
(* cursor of in is 0, in holds the plaintext from its start, the sequence    *)
(* number is incremented and in_status is 1). The read cursor of header_in   *)
(* is 0 at the return, and the pointers client and server of the connection *)
(* have their values from the call.                                          *)
(*                                                                           *)
(* The statement assumes the conditions of the callees' theorems: for the    *)
(* null cipher those of s2n_record_parse_stream (the null MAC, a version     *)
(* other than SSLv3, the contracts of AWS-LC's digest functions), and        *)
(* otherwise those of s2n_record_parse_aead (a cipher of type 2 with the     *)
(* TLS 1.3 nonce, bit 2 of the flags of ra, the contract of its decrypt      *)
(* function, and an AEAD context of the session key that holds an algorithm, *)
(* a not 0); that the header parses; that the handshake state of the         *)
(* connection is in the tables (as s2n_handshake_is_complete_spec.ml         *)
(* assumes); the relocated slots of s2n_null_cipher, of s2n_evp_hash and     *)
(* of the GOT; the invariants of a valid stuffer for in, with its read       *)
(* cursor 0 and the record's body ct in its first len bytes; and that the    *)
(* regions are disjoint (the parameters p are not NULL). It uses 128 bytes   *)
(* of stack for its frame and 4400 more for its callees.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_stream_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_parse"; "s2n_record_header_parse";
   "s2n_handshake_is_complete"; "s2n_record_parse_stream";
   "s2n_record_parse_aead"; "s2n_stream_cipher_null_endecrypt";
   "data_s2n_null_cipher"; "got_s2n_null_cipher"; "got_EVP_AEAD_CTX_open";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__initial"; "s2n_connection__mode";
   "s2n_connection__header_in"; "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__client_hello__legacy_record_version";
   "s2n_connection__client_hello__record_version_recorded";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_crypto_parameters_size";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_crypto_parameters__server_record_mac";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_crypto_parameters__client_key"; "s2n_crypto_parameters__server_key";
   "s2n_cipher__type"; "s2n_cipher__io__stream__decrypt";
   "s2n_cipher__io__aead__fixed_iv_size"; "s2n_cipher__io__aead__decrypt";
   "s2n_record_algorithm__flags"; "S2N_ERR_DECRYPT"; "S2N_ERR_BAD_MESSAGE"];;

(* ------------------------------------------------------------------------- *)
(* The crypto parameters that the function uses (for the protocol version    *)
(* apv, the content type t, whether the handshake is complete, hc, the mode, *)
(* and the initial, client and server parameters), and the address of the   *)
(* field of the peer in them (the offsets cl of the client's and sv of the   *)
(* server's field).                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_record_parse_params_gcc13_O2 = new_definition
 `s2n_record_parse_params_gcc13_O2 (apv:byte) (t:byte) (hc:bool)
    (mode:int32) (ip:int64) (cp:int64) (spp:int64) =
    if apv = word 34 /\ (t = word 20 \/ t = word 21) /\ ~hc then ip
    else if mode = word 1 then spp else cp`;;

let s2n_record_parse_peer_gcc13_O2 = new_definition
 `s2n_record_parse_peer_gcc13_O2 (mode:int32) (p:int64) (cl:num) (sv:num) =
    word_add p (word(if mode = word 1 then sv else cl)):int64`;;

(* ------------------------------------------------------------------------- *)
(* The outcome for the result r (the 64-bit x0) and the contents M of the    *)
(* memory when the function returns.                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_record_parse_result_gcc13_O2 = new_definition
 `s2n_record_parse_result_gcc13_O2
    (pc:num) (conn:int64) (tlsb:int64) (apv:byte) (t:byte) (v:int16)
    (len:int16) (c:int64) (seqp:int64) (mac:int64) (idata:int64)
    (iwc:int32) (ifl:byte) (isv:int32) (ivb:byte list) (seq:byte list)
    (ct:byte list) (ictx:int64) (ikctx:int64) (octx:int64) (okctx:int64)
    (mkey:byte list) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
    (a:num) (k:byte list) (actx:int64)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option)
    (m:num) (ka:int64) (kl:num) (r:int64) (M:int64->byte) <=>
    if c = word(pc + data_s2n_null_cipher) then
      if t = word 23 then
        r = word 0xffffffff /\
        read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
        word S2N_ERR_DECRYPT
      else
        s2n_record_parse_stream_result_gcc13_O2 pc conn tlsb seqp idata iwc
          ifl isv seq len ct mac ictx ikctx octx okctx mkey mds mdr H ko m
          ka kl r M
    else if apv = word 34 /\ ~(t = word 23) then
      r = word 0xffffffff /\
      read (bytes32(word_add tlsb (word tls_s2n_errno))) M =
      word S2N_ERR_BAD_MESSAGE
    else
      s2n_record_parse_aead_result_gcc13_O2 conn tlsb seqp idata iwc ifl isv
        ivb seq t v len ct a k m actx aeadv blkv cipv ko OPEN ka kl r M`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn hdata hsize hrc hwc t v len est apv rvr lrv hfl sm htype mn hs12
   sm12 hc mode ip cp spp p cs ra c flg ivp mac seqp key idata isize iwc
   ifl isv ivb seq ct ictx ikctx octx okctx mkey mds
   (H:num->byte list->byte list) HL decf actx a k pc returnaddress
   stackpointer tga mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   m tlsb ea el ev.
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
          bit 2 flg /\ ~bit 0 flg /\ aeadv m actx = SOME(a,k) /\ ~(a = 0)) /\
     val hrc + 5 <= val hwc /\ val hwc <= val hsize /\
     val hdata + val hsize <= 2 EXP 64 /\ ~(hdata = word 0) /\
     (~(est = word 0)
      ==> 20 <= val t /\ val t <= 23 /\
          s2n_record_version_gcc13_O2 v =
          (if val apv <= 33 then apv else word 33)) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 hfl <=> hc) /\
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
     ~(idata = word 0) /\ val len <= val iwc /\ val iwc <= val isize /\
     val idata + val isize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4528),4528))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; conn,s2n_connection_size;
          idata,val isize; hdata,val hsize; p,s2n_crypto_parameters_size;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size; idata,val isize;
          hdata,val hsize; p,s2n_crypto_parameters_size;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; idata,val isize; p,s2n_crypto_parameters_size;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (hdata,val hsize))
         [word_add conn (word s2n_connection__header_in),40;
          word_add conn
           (word s2n_connection__client_hello__legacy_record_version),2] /\
     ALL (nonoverlapping (idata,val isize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; p,s2n_crypto_parameters_size;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_parse) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s = hdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               hsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               hrc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               hwc /\
               read (memory :> bytelist(word_add hdata (word(val hrc)),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__record_version_recorded)))
                    s = rvr /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__legacy_record_version)))
                    s = lrv /\
               read (memory :> bytes32 conn) s = hfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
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
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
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
               (c = word(pc + data_s2n_null_cipher)
                ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx octx
                      okctx 0 mkey s) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = iwc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__tainted))) s = ifl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytelist(idata,val len)) s = ct /\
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
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               s2n_record_parse_result_gcc13_O2 pc conn tlsb apv t v len c seqp
                mac idata iwc ifl isv ivb seq ct ictx ikctx octx okctx mkey
                mds mdr H a k actx aeadv blkv cipv ko OPEN m ka kl
                (read X0 s) (read memory s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4528),4528);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__tainted),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl)])`;;

let S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
