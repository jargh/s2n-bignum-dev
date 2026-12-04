(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_parse_aead(cipher_suite, conn, header, implicit_iv, mac,       *)
(* sequence_number, session_key) in the image removes the protection of a    *)
(* record with an AEAD cipher, here for TLS 1.3 (RFC 8446, 5.2 and 5.3),     *)
(* for the cipher suite at cs, the struct s2n_connection at conn, the struct *)
(* s2n_record_header at h (see s2n_tls13_aead_aad_init_spec.ml: the content  *)
(* type t, the version v and the length len of the record), the implicit IV  *)
(* ivb (the 12 bytes at ivp), the 8-byte sequence number seq at seqp (in     *)
(* network byte order) and the struct s2n_session_key at key, whose AEAD     *)
(* context actx (at offset 8) has an algorithm a (not 0) and the key k (the  *)
(* decoder aeadv of crypto_aead_contracts.ml). The record's body ct, its len *)
(* bytes, is at the start of the blob (data idata, size isize) of the        *)
(* stuffer in of the connection, with read cursor 0 and write cursor iwc.    *)
(* The record algorithm ra of the suite (at s2n_cipher_suite__record_alg)    *)
(* has the cipher c and the 32-bit flags flg; c has the decrypt function     *)
(* decf (at s2n_cipher__io__aead__decrypt).                                  *)
(*                                                                           *)
(* The statement covers the record algorithms of TLS 1.3: flg has the bit 2  *)
(* (the TLS 1.3 nonce, so the additional data has 5 bytes and is written by  *)
(* s2n_tls13_aead_aad_init; the 13 bytes of TLS 1.2 and s2n_aead_aad_init    *)
(* are excluded) and not the bit 0 (the explicit nonce of TLS 1.2), and c    *)
(* has fixed_iv_size 12, record_iv_size 0 and tag_size 16, as the three TLS  *)
(* 1.3 ciphers of the image do. The function:                                *)
(*                                                                           *)
(*  - makes the blob of the additional data (5 bytes in its frame), takes    *)
(*    the len bytes of in with s2n_stuffer_raw_read (its read cursor becomes *)
(*    len and its tainted flag, bit 2 of the byte at                         *)
(*    s2n_connection__in__tainted, is set) as the blob en, and builds the    *)
(*    nonce in a stuffer on a 16-byte buffer of its frame: 4 zero bytes and  *)
(*    the 8 bytes of seq (s2n_stuffer_write_bytes), then the first           *)
(*    fixed_iv_size = 12 bytes XORed with those of the implicit IV;          *)
(*  - if len is below record_iv_size + tag_size = 16, the error              *)
(*    S2N_ERR_SAFETY is reported and the result is -1;                       *)
(*  - s2n_tls13_aead_aad_init(h, ...) writes the additional data             *)
(*    CONS t (APPEND (tls_u16 v) (tls_u16 len)) (it fails with               *)
(*    S2N_ERR_BAD_MESSAGE unless t is 23 and v is 0x0303, and with           *)
(*    S2N_ERR_RECORD_LIMIT for a len above 2^14 + 256; the result is then    *)
(*    -1);                                                                   *)
(*  - decf(key, iv, aad, en, en) decrypts in place; its contract (below) is  *)
(*    a hypothesis: on success the len - 16 bytes at idata are the plaintext *)
(*    pt with OPEN a k nonce aad ct = SOME pt, and otherwise it reports      *)
(*    S2N_ERR_DECRYPT or S2N_ERR_ENCRYPT (the result is then -1);            *)
(*  - s2n_increment_sequence_number then makes seq the 8 bytes of            *)
(*    tls_num seq + 1 modulo 2^64; if it wraps around (seq was 2^64 - 1),    *)
(*    the error S2N_ERR_RECORD_LIMIT is reported and the result is -1;       *)
(*  - otherwise the read cursor of in becomes 0 again (s2n_stuffer_reread,   *)
(*    and s2n_stuffer_skip_read of record_iv_size = 0 bytes for a protocol   *)
(*    version above TLS 1.1), the bytes of in from len - 16 to iwc (the tag  *)
(*    and anything after the record) are removed with s2n_stuffer_wipe_n     *)
(*    (overwritten with 0x77; the write cursor becomes len - 16, by          *)
(*    s2n_sub_overflow of the bytes in the stuffer and the length of the     *)
(*    plaintext), the 32-bit in_status of the connection becomes 1 and the   *)
(*    result is 0.                                                           *)
(*                                                                           *)
(* So after a successful parse, in holds exactly the plaintext pt (read      *)
(* cursor 0, write cursor LENGTH pt = len - 16), the sequence number is      *)
(* incremented, in_status is 1, and of the connection only these fields and  *)
(* the tainted flag of in have changed. On the error paths before the        *)
(* decryption AWS-LC's region is unchanged, and on all error paths before    *)
(* the increment the sequence number and in_status are unchanged. The        *)
(* outcome is s2n_record_parse_aead_result_gcc13_O2 below, for the result r  *)
(* and the contents M of the memory at the return.                           *)
(*                                                                           *)
(* Relation with RFC 8446: the nonce is tls_record_nonce ivb (tls_num seq)   *)
(* (5.3, defined below: the sequence number in network byte order padded to *)
(* the left with zeros to the length of the IV, XORed with the IV), as       *)
(* S2N_RECORD_PARSE_AEAD_NONCE shows for the 12 bytes that the code builds;  *)
(* the additional data is the record header (5.2, see                        *)
(* s2n_tls13_aead_aad_init_spec.ml); the sequence number is incremented      *)
(* after each record that decrypts, and the record with the last sequence    *)
(* number 2^64 - 1 is rejected instead of being accepted with a wrapped      *)
(* number (5.3: a sequence number must not wrap).                            *)
(*                                                                           *)
(* The decryption is called through the pointer of the cipher, so the        *)
(* statement is generic in it: s2n_record_parse_aead_decrypt_contract_gcc13_ *)
(* O2 below is the contract of a decrypt function of an AEAD cipher with the *)
(* primitive OPEN of crypto_aead_contracts.ml, in place (in and out are the  *)
(* same blob), which s2n_record_parse_aead_proof.ml derives from the         *)
(* theorems of s2n_aead_cipher_aes_gcm_decrypt and                           *)
(* s2n_aead_chacha20_poly1305_decrypt. The statement assumes the invariants  *)
(* of a valid stuffer for in (and a data pointer that is not NULL), that in  *)
(* holds the record (read cursor 0, len <= iwc), and that the regions are    *)
(* disjoint. It uses 304 bytes of stack for its frame and 4096 more for its  *)
(* callees (the decrypt function may use 4096). The fields of struct         *)
(* s2n_record_algorithm and struct s2n_cipher that offsets.ml does not have  *)
(* are installed here (from gen_offsets.py with the structures added).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_aead_aad_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_increment_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sub_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of struct s2n_record_algorithm and struct s2n_cipher that      *)
(* neither offsets.ml nor s2n_tls_record_overhead_spec.ml has.               *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_record_algorithm__flags",12;
  "s2n_record_algorithm__flags_size",4;
  "s2n_cipher__io__aead__fixed_iv_size",8;
  "s2n_cipher__io__aead__fixed_iv_size_size",1;
  "s2n_cipher__io__aead__decrypt",16;
  "s2n_cipher__io__aead__decrypt_size",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_parse_aead"; "s2n_connection_size"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__tainted";
   "s2n_connection__actual_protocol_version"; "s2n_connection__in_status";
   "s2n_cipher_suite_size"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm_size"; "s2n_cipher_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "s2n_session_key__evp_aead_ctx"; "got_EVP_AEAD_CTX_open";
   "got_memmove"; "got_memset"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_SAFETY"; "S2N_ERR_BAD_MESSAGE"; "S2N_ERR_RECORD_LIMIT";
   "S2N_ERR_DECRYPT"; "S2N_ERR_ENCRYPT"];;

let () = assert (layout "s2n_record_algorithm__cipher" = 0 &&
                 layout "s2n_connection__in__tainted" =
                 layout "s2n_connection__in" + 36 &&
                 layout "s2n_connection__in__read_cursor" =
                 layout "s2n_connection__in" + 24 &&
                 layout "s2n_connection__in__write_cursor" =
                 layout "s2n_connection__in" + 28 &&
                 layout "s2n_connection__in__blob__size" =
                 layout "s2n_connection__in" + 8);;

(* ------------------------------------------------------------------------- *)
(* The per-record nonce of RFC 8446, 5.3, for the IV iv (client_write_iv or  *)
(* server_write_iv) and the sequence number sn: sn in network byte order,    *)
(* padded to the left with zeros to the length of iv, XORed with iv.         *)
(* ------------------------------------------------------------------------- *)

let tls_record_nonce = new_definition
 `tls_record_nonce (iv:byte list) (sn:num) =
    MAP2 word_xor (tls_uint (LENGTH iv) sn) iv`;;

(* The 12 bytes that the code builds: 4 zero bytes and the 8 bytes of the    *)
(* sequence number (a number below 2^64), XORed with the IV.                 *)

let S2N_RECORD_PARSE_AEAD_NUM_ZEROS = prove
 (`!l n. num_of_bytelist (APPEND l (REPLICATE n (word 0))) =
         num_of_bytelist l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; num_of_bytelist] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; num_of_bytelist; VAL_WORD_0] THEN
  ARITH_TAC);;

let S2N_RECORD_PARSE_AEAD_NONCE = prove
 (`!iv seq.
     LENGTH iv = 12 /\ LENGTH seq = 8
     ==> tls_record_nonce iv (tls_num seq) =
         MAP2 word_xor (APPEND (REPLICATE 4 (word 0)) seq) iv`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tls_record_nonce] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `APPEND (REPLICATE 4 (word 0:byte)) seq` TLS_UINT_TLS_NUM) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[tls_num; REVERSE_APPEND; REVERSE_REPLICATE;
              S2N_RECORD_PARSE_AEAD_NUM_ZEROS]);;

(* ------------------------------------------------------------------------- *)
(* The contract of the decrypt function at f of an AEAD cipher, for the      *)
(* primitive OPEN and the decoders of crypto_aead_contracts.ml: called as    *)
(* f(key, iv, aad, in, in) for the struct s2n_session_key at key, with the   *)
(* AEAD context actx (at offset 8) holding an algorithm a (not 0) and the    *)
(* key k, and the structs s2n_blob at iv (the 12 bytes ivb at ivdata), aad   *)
(* (the aadsize bytes adb at aaddata) and in (the isize bytes ct at idata,   *)
(* at least 16), it returns 0 with OPEN a k ivb adb ct = SOME of the         *)
(* isize - 16 bytes at idata (in place), or -1 with S2N_ERR_DECRYPT or       *)
(* S2N_ERR_ENCRYPT in s2n_errno; in both cases actx is still a context and   *)
(* the other objects of AWS-LC are unchanged. It uses at most n bytes of     *)
(* stack and may change the data of in, AWS-LC's region (ka,kl) and          *)
(* s2n-tls's thread-local variables. It may rely on the slot of              *)
(* EVP_AEAD_CTX_open in the GOT (at opf), as the AEAD ciphers of the image   *)
(* do.                                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_record_parse_aead_decrypt_contract_gcc13_O2 = new_definition
 `s2n_record_parse_aead_decrypt_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (opf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option) <=>
  !key iv aad inb actx ivdata aaddata aadsize idata isize a k ivb adb ct m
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
               read (memory :> bytelist(idata,val isize)) s = ct /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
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
                     OPEN a k ivb adb ct =
                     SOME(read (memory :> bytelist(idata,val isize - 16)) s) \/
                     read X0 s = word 0xffffffff /\
                     (read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                      word S2N_ERR_DECRYPT \/
                      read (memory :> bytes32
                             (word_add tlsb (word tls_s2n_errno))) s =
                      word S2N_ERR_ENCRYPT)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The outcome of the function, for the result r (the 64-bit x0) and the     *)
(* contents M of the memory when it returns (so that the callers can carry   *)
(* it as a fact about M): the cases of the header above, then the result of  *)
(* the decryption and of the increment of the sequence number.               *)
(* ------------------------------------------------------------------------- *)

let s2n_record_parse_aead_result_gcc13_O2 = new_definition
 `s2n_record_parse_aead_result_gcc13_O2
    (conn:int64) (tlsb:int64) (seqp:int64) (idata:int64) (iwc:int32)
    (ifl:byte) (isv:int32) (ivb:byte list) (seq:byte list) (t:byte)
    (v:int16) (len:int16) (ct:byte list) (a:num) (k:byte list) (m:num)
    (actx:int64) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option)
    (ka:int64) (kl:num) (r:int64) (M:int64->byte) <=>
    (if val len < 16 then
       r = word 0xffffffff /\
       read (bytes32(word_add tlsb (word tls_s2n_errno)))
            M = word S2N_ERR_SAFETY /\
       read (bytelist(seqp,8)) M = seq /\
       read (bytes32(word_add conn
              (word s2n_connection__in_status))) M = isv /\
       read (bytes(ka,kl)) M = m
     else if ~(t = word 23) \/ ~(v = word 0x303) then
       r = word 0xffffffff /\
       read (bytes32(word_add tlsb (word tls_s2n_errno)))
            M = word S2N_ERR_BAD_MESSAGE /\
       read (bytelist(seqp,8)) M = seq /\
       read (bytes32(word_add conn
              (word s2n_connection__in_status))) M = isv /\
       read (bytes(ka,kl)) M = m
     else if 0x4100 < val len then
       r = word 0xffffffff /\
       read (bytes32(word_add tlsb (word tls_s2n_errno)))
            M = word S2N_ERR_RECORD_LIMIT /\
       read (bytelist(seqp,8)) M = seq /\
       read (bytes32(word_add conn
              (word s2n_connection__in_status))) M = isv /\
       read (bytes(ka,kl)) M = m
     else
       ?m'. read (bytes(ka,kl)) M = m' /\
            ~(aeadv m' actx = NONE) /\
            aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
            (r = word 0xffffffff /\
             (read (bytes32
                     (word_add tlsb (word tls_s2n_errno))) M =
              word S2N_ERR_DECRYPT \/
              read (bytes32
                     (word_add tlsb (word tls_s2n_errno))) M =
              word S2N_ERR_ENCRYPT) /\
             read (bytelist(seqp,8)) M = seq /\
             read (bytes32(word_add conn
                    (word s2n_connection__in_status))) M = isv \/
             aeadv m' actx = SOME(a,k) /\
             OPEN a k (tls_record_nonce ivb (tls_num seq))
                  (CONS t (APPEND (tls_u16 v) (tls_u16 len))) ct =
             SOME(read (bytelist(idata,val len - 16))
                       M) /\
             read (bytelist(seqp,8)) M =
             tls_uint 8 (tls_num seq + 1) /\
             (if tls_num seq + 1 < 2 EXP 64 then
                r = word 0 /\
                read (bytes32(word_add conn
                       (word s2n_connection__in__read_cursor))) M =
                word 0 /\
                read (bytes32(word_add conn
                       (word s2n_connection__in__write_cursor))) M =
                word(val len - 16) /\
                read (bytes8(word_add conn
                       (word s2n_connection__in__tainted))) M =
                word_or ifl (word 4) /\
                read (bytelist
                       (word_add idata (word(val len - 16)),
                        val iwc - (val len - 16))) M =
                REPLICATE (val iwc - (val len - 16)) (word 0x77) /\
                read (bytes32(word_add conn
                       (word s2n_connection__in_status))) M =
                word 1
              else
                r = word 0xffffffff /\
                read (bytes32
                       (word_add tlsb (word tls_s2n_errno))) M =
                word S2N_ERR_RECORD_LIMIT /\
                read (bytes32(word_add conn
                       (word s2n_connection__in_status))) M =
                isv)))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!cs conn h ivp mac seqp key ra c flg decf t v len idata isize iwc ifl apv
   isv ivb seq actx a k ct m pc returnaddress stackpointer tga mmf msf opf
   ka kl (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
     bit 2 flg /\ ~bit 0 flg /\
     ~(h = word 0) /\ ~(key = word 0) /\ ~(seqp = word 0) /\
     aeadv m actx = SOME(a,k) /\ ~(a = 0) /\
     ~(idata = word 0) /\ val len <= val iwc /\ val iwc <= val isize /\
     val idata + val isize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4400),4400))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; conn,s2n_connection_size;
          idata,val isize; seqp,8; ivp,12; h,6; key,16;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size; idata,val isize; seqp,8;
          ivp,12; h,6; key,16; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; idata,val isize; seqp,8; ivp,12; h,6; key,16;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (idata,val isize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; seqp,8; ivp,12; h,6; key,16;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (seqp,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; ivp,12; h,6; key,16; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ivp,12; h,6; key,16; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_parse_aead) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [cs; conn; h; ivp; mac; seqp; key] s /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s =
               word 12 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s =
               word 0 /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = word 16 /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__decrypt))) s = decf /\
               read (memory :> bytes8 h) s = t /\
               read (memory :> bytes16(word_add h (word 2))) s = v /\
               read (memory :> bytes16(word_add h (word 4))) s = len /\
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
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytelist(idata,val len)) s = ct /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               s2n_record_parse_aead_result_gcc13_O2 conn tlsb seqp idata iwc
                ifl isv ivb seq t v len ct a k m actx aeadv blkv cipv ko OPEN
                ka kl (read X0 s) (read memory s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4400),4400);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__tainted),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(ka,kl)])`;;

let S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
