(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_set_key(conn, secret_type, mode) in the image      *)
(* installs the traffic key and IV of RFC 8446, 7.3 for the secret of the    *)
(* 32-bit type ty and the mode md (1 for the client, 0 for the server) in    *)
(* the struct s2n_connection at conn:                                        *)
(*                                                                           *)
(*  - if conn or its secure crypto parameters sec (the pointer at            *)
(*    s2n_connection__secure) is NULL the error S2N_ERR_NULL is reported and *)
(*    the result is -1;                                                      *)
(*  - otherwise the record protection of md switches to sec (the pointer at  *)
(*    s2n_connection__client for md 1, s2n_connection__server otherwise      *)
(*    becomes sec), and with blobs in the frame over the implicit IV of md   *)
(*    in sec (s2n_crypto_parameters__client_implicit_iv or __server_...,     *)
(*    12 bytes) and over a zeroed buffer of 48 bytes,                        *)
(*    s2n_tls13_key_schedule_get_keying_material (see its spec file) derives *)
(*    the IV into sec and the key into the buffer; then the cipher ciph of   *)
(*    the connection is read again with s2n_connection_get_secure_cipher (a  *)
(*    NULL cipher is the error S2N_ERR_NULL), and the key is installed in    *)
(*    the session key of md in sec (s2n_crypto_parameters__client_key or     *)
(*    __server_key) by the cipher's set_encryption_key if md is the mode of  *)
(*    the connection (at s2n_connection__mode) and its set_decryption_key    *)
(*    otherwise (the function pointers at s2n_cipher__set_encryption_key and *)
(*    __set_decryption_key of ciph, called through BLR); last, the sequence  *)
(*    number of md in sec is zeroed (s2n_connection_get_sequence_number and  *)
(*    s2n_blob_zero). The result is -1 as soon as a step fails and 0         *)
(*    otherwise.                                                             *)
(*                                                                           *)
(* The callbacks are stated as the hypothesis                                *)
(* s2n_tls13_set_key_cb_contract_gcc13_O2 below, of a fixed form that the    *)
(* set_encryption_key and set_decryption_key functions of the TLS 1.3        *)
(* ciphers (s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13 and the      *)
(* others, see their spec files) are to satisfy: for a session key whose     *)
(* AEAD context actx (the pointer at offset 8) has no algorithm, and a key   *)
(* blob with the ksize bytes kb, ksize the length ksz of the keys of the     *)
(* cipher (its key_material_size kms), the result is 0 with actx holding the *)
(* algorithm calg and the key kb, or -1; only actx changes among the objects *)
(* of AWS-LC. s2n_connection_get_sequence_number is not proved: it is stated *)
(* as the assumed theorem S2N_TKSSK_GET_SEQUENCE_NUMBER_GCC13_O2 below (for  *)
(* the modes 0 and 1 the blob over the 8 bytes of the sequence number of the *)
(* mode in sec).                                                             *)
(*                                                                           *)
(* The objects of AWS-LC are described both by the digest decoders mdr and   *)
(* ko of crypto_contracts.ml and by the AEAD decoders aeadv, blkv, cipv and  *)
(* ko' of crypto_aead_contracts.ml; the statement assumes that they are tied *)
(* together as in a real AWS-LC: what the digest contracts keep (ko)         *)
(* determines the AEAD decoders, and what the AEAD contracts keep (ko')      *)
(* determines the digest relation. So, outside FIPS mode and for the         *)
(* preconditions of s2n_tls13_key_schedule_get_keying_material: on success   *)
(* the 12 bytes of the implicit IV of md are tls_hkdf_expand_label           *)
(* (s2n_hmac_hash_gcc13_O2 H prf) (s2n_hmac_block_gcc13_O2 prf) hl sv        *)
(* (tls_ascii "iv") [] 12, the AEAD context of the session key of md holds   *)
(* calg and the key tls_hkdf_expand_label ... sv (tls_ascii "key") [] kms,   *)
(* and the sequence number of md is 0; on every outcome for non-NULL conn    *)
(* and sec the relations of the digest contexts are kept and the other AEAD  *)
(* objects are unchanged.                                                    *)
(*                                                                           *)
(* The statement assumes the memory read apart from the memory written; the  *)
(* frame is conditional (for NULL conn or sec only the stack and the         *)
(* thread-local block are written). The function uses 192 bytes of stack for *)
(* its frame, and its callees 1664 + sk below it.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_secure_cipher_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_get_keying_material_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_key_schedule_set_key";
   "s2n_tls13_key_schedule_get_keying_material";
   "s2n_connection_get_secure_cipher"; "s2n_connection_get_sequence_number";
   "s2n_blob_init"; "s2n_blob_zero"; "s2n_connection__secure";
   "s2n_connection__client"; "s2n_connection__server"; "s2n_connection__mode";
   "s2n_crypto_parameters__client_key"; "s2n_crypto_parameters__server_key";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_cipher__set_encryption_key"; "s2n_cipher__set_decryption_key";
   "got_EVP_aead_aes_128_gcm_tls13"; "got_EVP_aead_aes_256_gcm_tls13";
   "got_EVP_aead_chacha20_poly1305"; "got_EVP_AEAD_CTX_init";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The contract of a set_encryption_key or set_decryption_key callback at f  *)
(* of a cipher with the AEAD algorithm calg and keys of ksz bytes (see the   *)
(* header).                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_set_key_cb_contract_gcc13_O2 = new_definition
 `s2n_tls13_set_key_cb_contract_gcc13_O2 (f:int64) (calg:num) (ksz:num)
     (pc:num) (tga:int64) (agf5:int64) (agf6:int64) (agf7:int64)
     (itf:int64) (sk:num) (ka:int64) (kl:num)
     (aeadv:num->int64->(num#byte list)option)
     (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->K)
     (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !keyp inb actx kdata ksize kb m stackpointer returnaddress.
      aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
      aligned 16 stackpointer /\
      tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
      ALL (nonoverlapping (ka,kl))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el] /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         tlsb,libs2n_tls_size; ea,el; ka,kl; keyp,16; inb,24] /\
      ALL (nonoverlapping (tlsb,libs2n_tls_size))
        [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
         ea,el; ka,kl] /\
      nonoverlapping (inb,24) (ka,kl) /\
      ALL (nonoverlapping (kdata,val ksize))
        [word_sub stackpointer (word(sk + 32)),sk + 32; ka,kl] /\
      ~(keyp = word 0) /\ ~(inb = word 0) /\ val ksize = ksz /\
      aeadv m actx = SOME(0,[])
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = f /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = keyp /\ read X1 s = inb /\
                read (memory :> bytes64(word_add keyp (word 8))) s = actx /\
                read (memory :> bytes64 inb) s = kdata /\
                read (memory :> bytes32(word_add inb (word 8))) s = ksize /\
                read (memory :> bytelist(kdata,val ksize)) s = kb /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64
                       (word(pc + got_EVP_aead_aes_128_gcm_tls13))) s = agf5 /\
                read (memory :> bytes64
                       (word(pc + got_EVP_aead_aes_256_gcm_tls13))) s = agf6 /\
                read (memory :> bytes64
                       (word(pc + got_EVP_aead_chacha20_poly1305))) s = agf7 /\
                read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_init))) s =
                itf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     aead_frame aeadv blkv cipv ko' m {actx} {} {} m' /\
                     (read X0 s = word 0 /\ aeadv m' actx = SOME(calg,kb) \/
                      read X0 s = word 0xffffffff))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [X18; X30] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                       sk + 32);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_get_sequence_number(conn, mode, seq) (assumed): for conn   *)
(* and seq not NULL and the secure crypto parameters sec of conn not NULL,   *)
(* the blob at seq is set up with s2n_blob_init over the 8 bytes of the      *)
(* sequence number of the mode md in sec (s2n_crypto_parameters__server_     *)
(* sequence_number for md 0, __client_sequence_number for md 1) and the      *)
(* result is that of s2n_blob_init (0); for another mode the error           *)
(* S2N_ERR_SAFETY is reported; for a NULL pointer S2N_ERR_NULL (result -1).  *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSSK_GET_SEQUENCE_NUMBER_GCC13_O2_STMT =
 `!conn md seq sec pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (word_add conn (word s2n_connection__secure),8)
            (word_sub stackpointer (word 32),32)) /\
     (~(seq = word 0)
      ==> ALL (nonoverlapping (seq,24))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word 32),32; tlsb,libs2n_tls_size;
             ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_sequence_number) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = md /\ read X2 s = seq /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ seq = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val md = 0 \/ val md = 1 then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 seq) s =
                  (if val md = 1
                   then word_add sec
                         (word s2n_crypto_parameters__client_sequence_number)
                   else word_add sec
                         (word s2n_crypto_parameters__server_sequence_number))
                  /\
                  read (memory :> bytes32(word_add seq (word 8))) s = word 8 /\
                  read (memory :> bytes32(word_add seq (word 12))) s =
                  word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add seq (word 16))) s)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if conn = word 0 \/ seq = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(seq,24);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TKSSK_GET_SEQUENCE_NUMBER_GCC13_O2 =
  assume_spec S2N_TKSSK_GET_SEQUENCE_NUMBER_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ty md sec cs ra ciph prf kms est slot sv cmode fenc fdec calg actxc
   actxs fips mds (H:num->byte list->byte list) HL m pc returnaddress
   stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf msf agf5 agf6
   agf7 itf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty md slot tga tlsb ea
       el ev /\
     s2n_tls13_set_key_cb_contract_gcc13_O2 fenc calg (val kms) pc tga agf5
       agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea el ev /\
     s2n_tls13_set_key_cb_contract_gcc13_O2 fdec calg (val kms) pc tga agf5
       agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     (val prf = 4 \/ val prf = 5) /\
     HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2 /\
     val ty <= val est /\ val md <= 1 /\ ~bit 0 fips /\
     aeadv m (if val md = 1 then actxc else actxs) = SOME(0,[]) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1856)),sk + 1856))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1856)),sk + 1856;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          (~(sec = word 0)
           ==> ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                 [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  word_sub stackpointer (word(sk + 1856)),sk + 1856;
                  tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
                  conn,s2n_connection_size] /\
               (~(cs = word 0)
                ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                      [word_sub stackpointer (word(sk + 1856)),sk + 1856;
                       tlsb,libs2n_tls_size; ka,kl;
                       word_add conn (word s2n_connection__client),16;
                       word_add sec
                         (word s2n_crypto_parameters__client_implicit_iv),
                       48] /\
                    (~(ra = word 0)
                     ==> ALL (nonoverlapping (ra,s2n_record_algorithm_size))
                           [word_sub stackpointer (word(sk + 1856)),
                            sk + 1856; tlsb,libs2n_tls_size; ka,kl;
                            word_add conn (word s2n_connection__client),16;
                            word_add sec
                              (word s2n_crypto_parameters__client_implicit_iv),
                            48] /\
                         (~(ciph = word 0)
                          ==> ALL (nonoverlapping (ciph,s2n_cipher_size))
                                [word_sub stackpointer (word(sk + 1856)),
                                 sk + 1856; tlsb,libs2n_tls_size; ka,kl;
                                 word_add conn
                                   (word s2n_connection__client),16;
                                 word_add sec (word
                                   s2n_crypto_parameters__client_implicit_iv),
                                 48] /\
                              ALL (nonoverlapping
                                (slot,EL (val prf)
                                        s2n_hmac_digest_sizes_gcc13_O2))
                                [word_sub stackpointer (word(sk + 1856)),
                                 sk + 1856; tlsb,libs2n_tls_size;
                                 word_add conn
                                   (word s2n_connection__client),16;
                                 word_add sec (word
                                   s2n_crypto_parameters__client_implicit_iv),
                                 48])))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_key_schedule_set_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = ty /\ read W2 s = md /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes32(word_add conn
                       (word s2n_connection__secrets__extract_secret_type)))
                         s = est /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = cmode /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                         cs /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__client_key + 8)))) s =
                         actxc /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__server_key + 8)))) s =
                         actxs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__record_alg))) s =
                              ra /\
                              read (memory :> bytes32(word_add cs
                                     (word s2n_cipher_suite__prf_alg))) s =
                              prf /\
                              (~(ra = word 0)
                               ==> read (memory :> bytes64(word_add ra
                                          (word s2n_record_algorithm__cipher)))
                                        s = ciph /\
                                   (~(ciph = word 0)
                                    ==> read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__key_material_size)))
                                             s = kms /\
                                        read (memory :> bytes64(word_add ciph
                                          (word
                                           s2n_cipher__set_decryption_key)))
                                             s = fdec /\
                                        read (memory :> bytes64(word_add ciph
                                          (word
                                           s2n_cipher__set_encryption_key)))
                                             s = fenc /\
                                        read (memory :> bytelist(slot,
                                          EL (val prf)
                                            s2n_hmac_digest_sizes_gcc13_O2))
                                             s = sv))))) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_key +
                            8))) s = word 3 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_key_data),
                       3)) s = tls_ascii "key" /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv +
                            8))) s = word 2 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv_data),
                       2)) s = tls_ascii "iv" /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_aes_128_gcm_tls13))) s = agf5 /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_aes_256_gcm_tls13))) s = agf6 /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_chacha20_poly1305))) s = agf7 /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_init))) s =
               itf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes64(word_add conn
                         (word(if val md = 1 then s2n_connection__client
                               else s2n_connection__server)))) s = sec /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        (!q a bs. ~(q = word 0) /\ mdr m q a bs
                                  ==> mdr m' q a bs) /\
                        (!p. ~(p = (if val md = 1 then actxc else actxs))
                             ==> aeadv m' p = aeadv m p) /\
                        blkv m' = blkv m /\ cipv m' = cipv m /\
                        (read X0 s = word 0 /\
                         aeadv m' (if val md = 1 then actxc else actxs) =
                         SOME(calg,
                              tls_hkdf_expand_label
                               (s2n_hmac_hash_gcc13_O2 H (val prf))
                               (s2n_hmac_block_gcc13_O2 (val prf))
                               (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                               sv (tls_ascii "key") [] (val kms)) /\
                         read (memory :> bytelist
                           ((if val md = 1
                             then word_add sec (word
                               s2n_crypto_parameters__client_implicit_iv)
                             else word_add sec (word
                               s2n_crypto_parameters__server_implicit_iv)),
                            12)) s =
                         tls_hkdf_expand_label
                           (s2n_hmac_hash_gcc13_O2 H (val prf))
                           (s2n_hmac_block_gcc13_O2 (val prf))
                           (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                           sv (tls_ascii "iv") [] 12 /\
                         read (memory :> bytes64
                           (if val md = 1
                            then word_add sec (word
                              s2n_crypto_parameters__client_sequence_number)
                            else word_add sec (word
                              s2n_crypto_parameters__server_sequence_number)))
                           s = word 0 \/
                         read X0 s = word 0xffffffff))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1856)),
                                      sk + 1856)] ,,
           (if conn = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__client),16);
                            memory :> bytes(word_add sec
                              (word s2n_crypto_parameters__client_implicit_iv),
                              48);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
