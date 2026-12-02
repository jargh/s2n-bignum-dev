(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_derive_exporter_master_secret(conn, output) in the image: the secret  *)
(* exporter_master_secret of the TLS 1.3 key schedule (RFC 8446, 7.1),       *)
(* Derive-Secret(Secret, "exp master", Messages) of the current extract      *)
(* secret, into the struct s2n_blob at out (output), for the struct          *)
(* s2n_connection at conn. It tests conn, the crypto parameters sec (at      *)
(* s2n_connection__secure) and their cipher suite cs for NULL                *)
(* (S2N_ERR_NULL), calls s2n_derive_secret_with_context(conn, 3, label,      *)
(* SERVER_FINISHED, out) (the input secret type 3 is S2N_MASTER_SECRET) with *)
(* the label blob s2n_tls13_label_exporter_master_secret (read through its   *)
(* GOT slot), and, if that returns 0, s2n_call_secret_callbacks(conn, out,   *)
(* S2N_EXPORTER_SECRET); the result is -1 if the first returns non-zero, and *)
(* otherwise that of s2n_call_secret_callbacks if its 32 bits are 0 (so only *)
(* W0 is known to be 0: the upper half of X0 is the callee's), and -1        *)
(* otherwise.                                                                *)
(*                                                                           *)
(* s2n_call_secret_callbacks (which calls the application's secret callback  *)
(* and the key log) is the hypothesis                                        *)
(* s2n_call_secret_callbacks_xcontract_gcc13_O2 of                           *)
(* s2n_call_secret_callbacks_spec.ml (the theorem of that function with its  *)
(* hypotheses about the image, the allocator and the library functions taken *)
(* out; S2N_CALL_SECRET_CALLBACKS_XCONTRACT_GCC13_O2 derives it), with the   *)
(* callbacks of the connection (scb at s2n_connection__secret_cb) and of its *)
(* configuration config (kcb at s2n_config__key_log_cb) stated, when not     *)
(* NULL, by the contracts of that spec and of                                *)
(* s2n_key_log_tls13_secret_spec.ml for any secret and line:                 *)
(* they return, changing only a region (fr,frl) of their own and sk bytes of *)
(* stack. The key log allocates its line, so the statement has the           *)
(* allocator of utils/alloc_contract.ml: the live blocks of h are kept, with *)
(* their contents, and the state of the allocator after the call has the     *)
(* same live blocks.                                                         *)
(*                                                                           *)
(* So, with the statement of s2n_derive_secret_with_context_spec.ml: the     *)
(* error S2N_ERR_SECRET_SCHEDULE_STATE if the extract secret is not that of  *)
(* type 3 or the current message is not SERVER_FINISHED, and otherwise, on   *)
(* success, the size of out is the length hl of the digests of the PRF alg   *)
(* and its hl bytes are tls_derive_secret (s2n_hmac_hash_gcc13_O2 H alg)     *)
(* (s2n_hmac_block_gcc13_O2 alg) hl sb (tls_ascii "exp master") ms for the   *)
(* hl bytes sb of the extract secret and the messages ms whose               *)
(* Transcript-Hash the handshake hashes cache. The statement assumes that    *)
(* conn, sec and cs are not NULL, the other assumptions of                   *)
(* s2n_derive_secret_with_context (with the label in the writable data of    *)
(* the library, s2n_tls13_label_gcc13_O2), that the region of the callbacks  *)
(* is apart from the image, the stack, AWS-LC's region and out, that what    *)
(* the code writes is apart from the owned regions, and that the fields that *)
(* s2n_call_secret_callbacks reads are apart from what is written before.    *)
(* The function uses 32 bytes of stack for its frame, and its callees 1712 + *)
(* sk below it.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_with_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_call_secret_callbacks_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_derive_exporter_master_secret";
   "s2n_connection__secret_cb"; "s2n_connection__secret_cb_context";
   "s2n_connection__config"; "s2n_connection__client_hello__random";
   "s2n_config__key_log_cb"; "s2n_config__key_log_ctx";
   "data_s2n_in_unit_test_value";
   "s2n_derive_secret_with_context"; "s2n_call_secret_callbacks";
   "got_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_exporter_master_secret_data";
   "SERVER_FINISHED"; "S2N_EXPORTER_SECRET";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out sec cs alg est hs sb ms odata osize olen sm htype mn hs12 fips
   mds (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga
   nwf fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   qflags scb sctx config fflags u kcb kctx cr h cont regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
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
     allocator_model regions align heap_repr live alloc free /\
     s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align heap_repr
       live alloc free fm ff sk tga msf mmf tlsb ea el ev fr frl /\
     (~(scb = word 0)
      ==> !t b. s2n_secret_cb_contract_gcc13_O2 scb sk pc ea el ev fr frl
                  t b) /\
     (~(kcb = word 0)
      ==> !l. s2n_key_log_cb_contract_gcc13_O2 kcb sk pc ea el ev fr frl l) /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen /\
     ~bit 0 fips /\ val htype < 256 /\ val mn < 32 /\
     ~(conn = word 0) /\ ~(sec = word 0) /\ ~(cs = word 0) /\
     ~(out = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1744)),sk + 1744))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          word_add hs (word s2n_handshake_hashes__transcript_hash_digest),48;
          out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping
           (word_add hs (word s2n_handshake_hashes__transcript_hash_digest),
            48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (fr,frl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; word_sub stackpointer (word(sk + 1744)),sk + 1744;
          tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 1744)),sk + 1744;
       fr,frl; ka,kl; out,12; odata,olen]
      regions /\
     ALL (nonoverlapping (conn,1))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__config),8))
         (APPEND regions
          [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; fr,frl]) /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__secret_cb),16))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping
           (word_add conn (word s2n_connection__client_hello__random),32))
         (APPEND regions
          [word 0,1; tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen;
           fr,frl]) /\
     (~(config = word 0)
      ==> ALL (nonoverlapping (config,1))
           [word_sub stackpointer (word(sk + 1744)),sk + 1744;
            tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
          ALL (nonoverlapping
                (word_add config (word s2n_config__key_log_cb),16))
           (APPEND regions
            [word_sub stackpointer (word(sk + 1744)),sk + 1744;
             tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; fr,frl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_derive_exporter_master_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               read (memory :> bytelist(word_add hs
                      (word s2n_handshake_hashes__transcript_hash_digest),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
               tls_transcript_hash (s2n_hmac_hash_gcc13_O2 H (val alg)) ms /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_exporter_master_secret
                 data_s2n_tls13_label_exporter_master_secret
                 data_s2n_tls13_label_exporter_master_secret_data
                 "exp master" s /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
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
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               read (memory :> bytes8 conn) s = qflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb))) s = scb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secret_cb_context))) s = sctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__client_hello__random),32)) s =
               cr /\
               (~(config = word 0)
                ==> read (memory :> bytes8 config) s = fflags /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_cb))) s = kcb /\
                    read (memory :> bytes64(word_add config
                           (word s2n_config__key_log_ctx))) s = kctx) /\
               read (memory :> bytes8(word(pc + data_s2n_in_unit_test_value)))
                    s = u /\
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
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (?h'. heap_repr h' s /\ live h' = live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if est = word 3 /\
                   s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                     (val mn) = SERVER_FINISHED
                then
                  read W0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                    (tls_ascii "exp master") ms \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1744)),
                                      sk + 1744);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(fr,frl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
