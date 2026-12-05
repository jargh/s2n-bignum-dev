(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_writev(conn, ct, iov, 1, offs, len) in the image writes one    *)
(* record of the content type ct (the low byte of w1) for the struct         *)
(* s2n_connection at conn into its output stuffer out, here for TLS 1.3     *)
(* (RFC 8446, 5.1 to 5.3) with kTLS off: a plaintext record with the null    *)
(* cipher (before the traffic keys are set, and for change_cipher_spec) or a *)
(* record protected with an AEAD cipher. The data are the bytes x of one     *)
(* struct iovec at iov (base idata, 64-bit length LENGTH x) from the offset  *)
(* offs; at most len of them are written. The statement covers:              *)
(*                                                                           *)
(*  - kTLS off for sending (bit 17 of the 32-bit word of flags cfl of the    *)
(*    connection, ktls_send_enabled, clear; the code otherwise tail-calls    *)
(*    s2n_ktls_record_writev), the actual protocol version 34 (TLS 1.3) and  *)
(*    an iovec count of 1;                                                   *)
(*  - the crypto parameters p: the initial ones ip of the connection for     *)
(*    change_cipher_spec (ct = 20; the function then sets the pointers       *)
(*    client and server of the connection to ip, and puts back their values *)
(*    cp and spp before it returns successfully, but not on its error        *)
(*    paths), otherwise cp for a client (the 32-bit mode is 1) and spp for a *)
(*    server; of p the fields of the writing side (client_ for a client,     *)
(*    server_ for a server: the session key at keyp, the implicit IV ivb at  *)
(*    ivp and the 8-byte sequence number seq at seqp, in network byte        *)
(*    order); the cipher suite cs of p, its record algorithm ra, with no MAC *)
(*    (S2N_HMAC_NONE) and the 32-bit flags flg, and the cipher c of ra;      *)
(*  - c either s2n_null_cipher (a stream cipher whose encrypt function is    *)
(*    s2n_stream_cipher_null_endecrypt, with bit 2 of flg clear; always the  *)
(*    case for change_cipher_spec), or an AEAD cipher with the TLS 1.3       *)
(*    nonce (bit 2 of flg set, bit 0 clear), fixed_iv_size 12, record_iv_    *)
(*    size 0 and tag_size 16, as the TLS 1.3 ciphers of the image have,      *)
(*    whose session key holds the AEAD context actx with the algorithm a     *)
(*    (not 0) and the key k (aeadv of crypto_aead_contracts.ml). CBC and     *)
(*    composite ciphers, MACs and the protocol versions below TLS 1.3 are    *)
(*    excluded.                                                              *)
(*                                                                           *)
(* With the largest payload mx of a record (s2n_record_max_write_payload_    *)
(* size), the kk = MIN len mx bytes d = SUB_LIST(offs,kk) x are written as   *)
(* the record s2n_record_writev_record_gcc13_O2 below, at the write cursor   *)
(* owc of out (in its buffer odata of osize bytes):                          *)
(*                                                                           *)
(*  - with the null cipher, the TLSPlaintext tls_record (ct, v, d) of        *)
(*    common/tls13.ml, its legacy_record_version v being 0x0301 for a        *)
(*    handshake record while the server protocol version of the connection  *)
(*    is still unknown (0), and 0x0303 otherwise;                            *)
(*  - with an AEAD cipher, the TLSCiphertext tls_record (23, 0x0303, e),     *)
(*    whose encrypted_record e is SEAL a k n ad (tls_inner_plaintext (d, ct, *)
(*    0)): the TLSInnerPlaintext of d with the type ct and no padding, the   *)
(*    per-record nonce n = tls_record_nonce ivb (tls_num seq) of             *)
(*    s2n_record_parse_aead_spec.ml (5.3: the sequence number padded to the  *)
(*    left to 12 bytes, XORed with the IV), and the additional data ad the   *)
(*    record header [23; 3; 3] and the 2-byte length kk + 17 of e (5.2).     *)
(*                                                                           *)
(* The function then makes seq the 8 bytes of tls_num seq + 1, advances the  *)
(* write cursor of out past the record and returns kk. The encryption is     *)
(* called through the pointer of the cipher, so the statement is generic in  *)
(* it: s2n_record_writev_encrypt_contract_gcc13_O2 below is the contract of  *)
(* an encrypt function of an AEAD cipher in place (in and out the same       *)
(* blob), for the primitive SEAL of crypto_aead_contracts.ml, which          *)
(* s2n_record_writev_proof.ml derives from the theorems of                   *)
(* s2n_aead_cipher_aes_gcm_encrypt and s2n_aead_chacha20_poly1305_encrypt.   *)
(* The errors (the result -1, with the error code in s2n_errno), in the      *)
(* order of the code, are given by s2n_record_writev_result_gcc13_O2: an     *)
(* application_data record with the null cipher (S2N_ERR_ENCRYPT), bytes     *)
(* pending in out when multirecord_send (bit 14 of cfl) is clear             *)
(* (S2N_ERR_RECORD_STUFFER_NEEDS_DRAINING), the errors of                    *)
(* s2n_record_max_write_payload_size (a NULL configuration, S2N_ERR_NULL; a  *)
(* zero maximum fragment length, S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL; a send   *)
(* buffer size override that is not 0 and not above the overhead,            *)
(* S2N_ERR_SAFETY), the last sequence number 2^64 - 1 (S2N_ERR_RECORD_LIMIT) *)
(* and a failure of the encryption (S2N_ERR_ENCRYPT). A record that does not *)
(* fit in out and a NULL base of the iovec with bytes from offs are excluded *)
(* by the assumptions below. On all errors the cursors of out are unchanged; *)
(* on the last two seq is incremented all the same (to 0 at the record       *)
(* limit), and after the encryption AWS-LC's region has changed as its       *)
(* contract allows.                                                          *)
(*                                                                           *)
(* The statement assumes that the pointers that the code reads without a     *)
(* test are not NULL, that out has a buffer (odata not NULL: the allocation  *)
(* of one is not covered) and holds a valid stuffer whose 5 bytes after the  *)
(* write cursor end below the top of memory (for a record of no data in the  *)
(* last bytes of the address space, s2n_stuffer_raw_write would return a     *)
(* NULL pointer), that the iovec does not end before offs + len, and that    *)
(* the regions are separate (the static cipher suite, record algorithm and   *)
(* cipher are disjoint from the writable regions, but not from the library's *)
(* data, which contains them). It uses 528 bytes of stack for its frame and  *)
(* 3568 more for its callees (the encrypt function may use 3568). The fields *)
(* of struct s2n_cipher that no other file installs are installed here (from *)
(* gen_offsets.py with the structure added).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_payload_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_aead_aad_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_writev_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_slice_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_increment_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewrite_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_endecrypt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The encrypt functions of struct s2n_cipher, which neither offsets.ml nor  *)
(* the spec files of the read side have.                                     *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cipher__io__stream__encrypt",16;
  "s2n_cipher__io__stream__encrypt_size",8;
  "s2n_cipher__io__aead__encrypt",24;
  "s2n_cipher__io__aead__encrypt_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_writev"; "s2n_stream_cipher_null_endecrypt";
   "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__mode"; "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version"; "s2n_connection__initial";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__out"; "s2n_connection__out__blob__size";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__out__high_water_mark"; "s2n_connection__out__alloced";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_config_size"; "s2n_config__send_buffer_size_override";
   "s2n_crypto_parameters_size"; "s2n_crypto_parameters__client_key";
   "s2n_crypto_parameters__server_key";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_session_key__evp_aead_ctx";
   "s2n_cipher_suite_size"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm_size"; "s2n_record_algorithm__hmac_alg";
   "s2n_record_algorithm__flags"; "s2n_cipher_size";
   "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "data_s2n_null_cipher"; "got_s2n_null_cipher";
   "data_s2n_unknown_protocol_version"; "got_s2n_unknown_protocol_version";
   "got_EVP_AEAD_CTX_seal"; "got_memmove"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_ENCRYPT"; "S2N_ERR_RECORD_STUFFER_NEEDS_DRAINING"; "S2N_ERR_NULL";
   "S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL"; "S2N_ERR_SAFETY";
   "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_RECORD_LIMIT";
   "S2N_ERR_RECORD_STUFFER_SIZE"];;

let () = assert (layout "s2n_crypto_parameters__cipher_suite" = 0 &&
                 layout "s2n_record_algorithm__cipher" = 0 &&
                 layout "s2n_cipher__type" = 0 &&
                 layout "s2n_session_key__evp_aead_ctx" = 8 &&
                 layout "s2n_connection__out__blob__size" =
                 layout "s2n_connection__out" + 8 &&
                 layout "s2n_connection__out__read_cursor" =
                 layout "s2n_connection__out" + 24 &&
                 layout "s2n_connection__out__write_cursor" =
                 layout "s2n_connection__out" + 28 &&
                 layout "s2n_connection__out__high_water_mark" =
                 layout "s2n_connection__out" + 32 &&
                 layout "s2n_connection__out__alloced" =
                 layout "s2n_connection__out" + 36 &&
                 layout "s2n_connection__server" =
                 layout "s2n_connection__client" + 8);;

(* ------------------------------------------------------------------------- *)
(* The contract of the encrypt function at f of an AEAD cipher, for the      *)
(* primitive SEAL and the decoders of crypto_aead_contracts.ml: called as    *)
(* f(key, iv, aad, in, in) for the struct s2n_session_key at key, with the   *)
(* AEAD context actx (at offset 8) holding the algorithm a (not 0) and the   *)
(* key k, and the structs s2n_blob at iv (the 12 bytes ivb at ivdata), aad   *)
(* (the aadsize bytes adb at aaddata) and in (isize bytes at idata, at least *)
(* 16, of which the first isize - 16 are the plaintext pt and the last 16    *)
(* the room for the tag), it returns 0 with the isize bytes at idata SEAL a  *)
(* k ivb adb pt (in place), or -1 with S2N_ERR_ENCRYPT in s2n_errno; in both *)
(* cases actx is still a context and the other objects of AWS-LC are         *)
(* unchanged. It uses at most n bytes of stack and may change the bytes of   *)
(* in, AWS-LC's region (ka,kl) and s2n-tls's thread-local variables. It may  *)
(* rely on the slot of EVP_AEAD_CTX_seal in the GOT (at slf), as the AEAD    *)
(* ciphers of the image do.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_record_writev_encrypt_contract_gcc13_O2 = new_definition
 `s2n_record_writev_encrypt_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (slf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list) <=>
  !key iv aad inb actx ivdata aaddata aadsize idata isize a k ivb adb pt m
   returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(key = word 0) /\ ~(iv = word 0) /\ ~(aad = word 0) /\
     ~(inb = word 0) /\
     16 <= val isize /\ aeadv m actx = SOME(a,k) /\ ~(a = 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; key,16; iv,24; aad,24;
          inb,24; ivdata,12; aaddata,val aadsize; idata,val isize] /\
     ALL (nonoverlapping (idata,val isize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; key,16; iv,24; aad,24;
          inb,24; ivdata,12; aaddata,val aadsize] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key,16; iv,24; aad,24; inb,24; ivdata,12;
          aaddata,val aadsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; key,16; iv,24; aad,24; inb,24; ivdata,12;
          aaddata,val aadsize]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [key; iv; aad; inb; inb] s /\
               read (memory :> bytes64(word_add key (word 8))) s = actx /\
               read (memory :> bytes64 iv) s = ivdata /\
               read (memory :> bytes32(word_add iv (word 8))) s = word 12 /\
               read (memory :> bytes64 aad) s = aaddata /\
               read (memory :> bytes32(word_add aad (word 8))) s = aadsize /\
               read (memory :> bytes64 inb) s = idata /\
               read (memory :> bytes32(word_add inb (word 8))) s = isize /\
               read (memory :> bytelist(ivdata,12)) s = ivb /\
               read (memory :> bytelist(aaddata,val aadsize)) s = adb /\
               read (memory :> bytelist(idata,val isize - 16)) s = pt /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    ~(aeadv m' actx = NONE) /\
                    aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                    (read X0 s = word 0 /\ aeadv m' actx = SOME(a,k) /\
                     LENGTH(SEAL a k ivb adb pt) = val isize /\
                     read (memory :> bytelist(idata,val isize)) s =
                     SEAL a k ivb adb pt \/
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_ENCRYPT))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The crypto parameters that the function uses (for the content type ct,    *)
(* the mode and the initial, client and server parameters) and the address  *)
(* of a field of the writing side in them (the offsets cl of the client's    *)
(* field and sv of the server's).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_record_writev_params_gcc13_O2 = new_definition
 `s2n_record_writev_params_gcc13_O2 (ct:byte) (mode:int32) (ip:int64)
    (cp:int64) (spp:int64) =
    if ct = word 20 then ip else if mode = word 1 then cp else spp`;;

let s2n_record_writev_own_gcc13_O2 = new_definition
 `s2n_record_writev_own_gcc13_O2 (mode:int32) (p:int64) (cl:num) (sv:num) =
    word_add p (word(if mode = word 1 then cl else sv)):int64`;;

(* ------------------------------------------------------------------------- *)
(* The largest payload of a TLS 1.3 record (s2n_record_max_write_payload_    *)
(* size for the actual protocol version 34), the legacy_record_version of a  *)
(* plaintext record, the additional data of a protected record whose         *)
(* encrypted_record has n bytes (its header, RFC 8446, 5.2), and the bytes   *)
(* of the record of the data d with the content type ct.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_record_writev_payload_gcc13_O2 = new_definition
 `s2n_record_writev_payload_gcc13_O2 (mfl:int16) (ovr:int32) (htype:int32) =
    s2n_record_max_write_payload_gcc13_O2 mfl ovr
     (s2n_record_max_write_extra_gcc13_O2 htype (word 34))`;;

let s2n_record_writev_version_gcc13_O2 = new_definition
 `s2n_record_writev_version_gcc13_O2 (spv:byte) (ct:byte) =
    if spv = word 0 /\ ct = word 22 then word 0x301 else word 0x303:int16`;;

let s2n_record_writev_aad_gcc13_O2 = new_definition
 `s2n_record_writev_aad_gcc13_O2 (n:num) =
    CONS (word 23:byte) (APPEND (tls_u16 (word 0x303)) (tls_u16 (word n)))`;;

let s2n_record_writev_record_gcc13_O2 = new_definition
 `s2n_record_writev_record_gcc13_O2 (null:bool)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (a:num) (k:byte list) (ivb:byte list) (seq:byte list) (spv:byte)
    (ct:byte) (d:byte list) =
    if null then tls_record (ct,s2n_record_writev_version_gcc13_O2 spv ct,d)
    else tls_record (word 23,word 0x303,
                     SEAL a k (tls_record_nonce ivb (tls_num seq))
                      (s2n_record_writev_aad_gcc13_O2 (LENGTH d + 17))
                      (tls_inner_plaintext (d,ct,0)))`;;

(* ------------------------------------------------------------------------- *)
(* The outcome for the result r (the 64-bit x0) and the contents M of the    *)
(* memory when the function returns: an error e with the cursors of out kept *)
(* (and the pointers client and server set to ip for change_cipher_spec),    *)
(* or the record rb of kk bytes of data written at the write cursor.         *)
(* ------------------------------------------------------------------------- *)

let s2n_record_writev_failed_gcc13_O2 = new_definition
 `s2n_record_writev_failed_gcc13_O2 (conn:int64) (tlsb:int64) (e:num)
    (ct:byte) (ip:int64) (cp:int64) (spp:int64) (owc:int32) (ohwm:int32)
    (r:int64) (M:int64->byte) <=>
    r = word 0xffffffff /\
    read (bytes32(word_add tlsb (word tls_s2n_errno))) M = word e /\
    read (bytes32(word_add conn (word s2n_connection__out__write_cursor))) M =
    owc /\
    read (bytes32(word_add conn
           (word s2n_connection__out__high_water_mark))) M = ohwm /\
    read (bytes64(word_add conn (word s2n_connection__client))) M =
    (if ct = word 20 then ip else cp) /\
    read (bytes64(word_add conn (word s2n_connection__server))) M =
    (if ct = word 20 then ip else spp)`;;

let s2n_record_writev_written_gcc13_O2 = new_definition
 `s2n_record_writev_written_gcc13_O2 (conn:int64) (cp:int64) (spp:int64)
    (odata:int64) (osize:int32) (owc:int32) (ohwm:int32) (kk:num)
    (rb:byte list) (r:int64) (M:int64->byte) <=>
    r = word kk /\
    val owc + LENGTH rb <= val osize /\
    read (bytes32(word_add conn (word s2n_connection__out__write_cursor))) M =
    word(val owc + LENGTH rb) /\
    read (bytes32(word_add conn
           (word s2n_connection__out__high_water_mark))) M =
    word(MAX (val ohwm) (val owc + LENGTH rb)) /\
    read (bytelist(word_add odata (word(val owc)),LENGTH rb)) M = rb /\
    read (bytes64(word_add conn (word s2n_connection__client))) M = cp /\
    read (bytes64(word_add conn (word s2n_connection__server))) M = spp`;;

let s2n_record_writev_result_gcc13_O2 = new_definition
 `s2n_record_writev_result_gcc13_O2 (conn:int64) (tlsb:int64) (ct:byte)
    (null:bool) (cfl:int32) (cfg:int64) (mfl:int16) (ovr:int32)
    (htype:int32) (kk:num) (ip:int64) (cp:int64) (spp:int64) (spv:byte)
    (odata:int64) (osize:int32) (orc:int32) (owc:int32) (ohwm:int32)
    (x:byte list) (offs:num) (seqp:int64) (seq:byte list)
    (ivb:byte list) (actx:int64) (a:num) (k:byte list) (m:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (ka:int64) (kl:num) (r:int64) (M:int64->byte) <=>
    if ~(ct = word 20) /\ null /\ ct = word 23 then
      s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_ENCRYPT ct ip cp
        spp owc ohwm r M /\
      read (bytelist(seqp,8)) M = seq /\ read (bytes(ka,kl)) M = m
    else if ~bit 14 cfl /\ ~(orc = owc) then
      s2n_record_writev_failed_gcc13_O2 conn tlsb
        S2N_ERR_RECORD_STUFFER_NEEDS_DRAINING ct ip cp spp owc ohwm r M /\
      read (bytelist(seqp,8)) M = seq /\ read (bytes(ka,kl)) M = m
    else if cfg = word 0 then
      s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_NULL ct ip cp spp
        owc ohwm r M /\
      read (bytelist(seqp,8)) M = seq /\ read (bytes(ka,kl)) M = m
    else if mfl = word 0 then
      s2n_record_writev_failed_gcc13_O2 conn tlsb
        S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL ct ip cp spp owc ohwm r M /\
      read (bytelist(seqp,8)) M = seq /\ read (bytes(ka,kl)) M = m
    else if ~(ovr = word 0) /\
            val ovr <= s2n_record_max_write_extra_gcc13_O2 htype (word 34) then
      s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_SAFETY ct ip cp spp
        owc ohwm r M /\
      read (bytelist(seqp,8)) M = seq /\ read (bytes(ka,kl)) M = m
    else if ~(tls_num seq + 1 < 2 EXP 64) then
      s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_RECORD_LIMIT ct ip
        cp spp owc ohwm r M /\
      read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
      read (bytes(ka,kl)) M = m
    else
      read (bytelist(seqp,8)) M = tls_uint 8 (tls_num seq + 1) /\
      (if null then
         read (bytes(ka,kl)) M = m /\
         s2n_record_writev_written_gcc13_O2 conn cp spp odata osize owc ohwm
           kk (s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv ct
                (SUB_LIST(offs,kk) x)) r M
       else
         ?m'. read (bytes(ka,kl)) M = m' /\
              ~(aeadv m' actx = NONE) /\
              aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
              (s2n_record_writev_failed_gcc13_O2 conn tlsb S2N_ERR_ENCRYPT ct
                 ip cp spp owc ohwm r M \/
               aeadv m' actx = SOME(a,k) /\
               LENGTH(SEAL a k (tls_record_nonce ivb (tls_num seq))
                       (s2n_record_writev_aad_gcc13_O2 (kk + 17))
                       (tls_inner_plaintext (SUB_LIST(offs,kk) x,ct,0))) =
               kk + 17 /\
               s2n_record_writev_written_gcc13_O2 conn cp spp odata osize owc
                 ohwm kk
                 (s2n_record_writev_record_gcc13_O2 null SEAL a k ivb seq spv
                   ct (SUB_LIST(offs,kk) x)) r M))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ct iov idata x offs len cfl cfg ovr mfl htype mode spv ip cp spp p
   odata osize orc owc ohwm ofl cs ra c flg seqp seq ivp ivb keyp actx encf
   a k m pc returnaddress stackpointer tga mmf slf ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_writev_encrypt_contract_gcc13_O2 encf 3568 pc tga slf
            tlsb ea el ev ka kl aeadv blkv cipv ko SEAL /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv m actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher) ==> ~bit 2 flg) /\
     (ct = word 20 ==> c = word(pc + data_s2n_null_cipher)) /\
     ~bit 17 cfl /\
     s2n_record_writev_params_gcc13_O2 ct mode ip cp spp = p /\
     s2n_record_writev_own_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_writev_own_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_writev_own_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = keyp /\
     ~(conn = word 0) /\ ~(cp = word 0) /\ ~(spp = word 0) /\
     ~(p = word 0) /\ ~(cs = word 0) /\ ~(ra = word 0) /\
     ~(iov = word 0) /\ ~(odata = word 0) /\
     offs + len <= LENGTH x /\ LENGTH x < 2 EXP 32 /\
     val idata + LENGTH x <= 2 EXP 64 /\
     (offs < LENGTH x ==> ~(idata = word 0)) /\
     val owc +
     MIN len (s2n_record_writev_payload_gcc13_O2 mfl ovr htype) +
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
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__out__alloced))) s = ofl /\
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
                           (word s2n_cipher__io__aead__encrypt))) s = encf /\
                    read (memory :> bytelist(ivp,12)) s = ivb /\
                    read (memory :> bytes64(word_add keyp
                           (word s2n_session_key__evp_aead_ctx))) s = actx) /\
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
               s2n_record_writev_result_gcc13_O2 conn tlsb ct
                (c = word(pc + data_s2n_null_cipher)) cfl cfg mfl ovr htype
                (MIN len (s2n_record_writev_payload_gcc13_O2 mfl ovr htype))
                ip cp spp spv odata osize orc owc ohwm x offs seqp seq
                ivb actx a k m aeadv blkv cipv ko SEAL ka kl
                (read X0 s) (read memory s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(seqp,8);
                      memory :> bytes(ka,kl)])`;;

let S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
