(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* A strengthening of the theorem of s2n_tls13_server_finished_send_spec.ml: *)
(* the same statement with two more conjuncts in the postcondition of the    *)
(* success case, that the invariant of the handshake needs and the committed *)
(* statement leaves out although the function determines them:               *)
(*                                                                           *)
(*  - the high water mark of the stuffer handshake.io (the frame of the      *)
(*    statement has the 8 bytes of the write cursor and the mark) is the     *)
(*    maximum of the old mark and the new write cursor, as in                *)
(*    s2n_stuffer_write_spec.ml;                                             *)
(*  - the hash workspace of the handshake hashes (24 bytes of its state are  *)
(*    in the frame) is a hash state of the algorithm of the PRF, with its    *)
(*    context tctx, not ready for input and with no bytes: what              *)
(*    s2n_hash_digest leaves (s2n_hash_digest_spec.ml), after the copy of    *)
(*    the transcript hash into it (s2n_handshake_copy_hash_state_spec.ml).   *)
(*                                                                           *)
(* The statement is assumed here: its proof is that of the committed         *)
(* statement with these two facts carried from the callees to the end (the   *)
(* strengthening of s2n_tls13_calculate_finished_mac_spec.ml with the state  *)
(* of its hash state is needed too).                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_copy_hash_state_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_calculate_finished_mac_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_server_finished_send"; "s2n_tls13_keys_from_conn";
   "s2n_tls13_keys_free"; "s2n_handshake_copy_hash_state";
   "s2n_tls13_calculate_finished_mac"; "s2n_stuffer_write"; "s2n_blob_init";
   "s2n_connection__actual_protocol_version"; "s2n_connection__secure";
   "s2n_connection__handshake__hashes"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__server_finished";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_handshake_hashes_size"; "s2n_handshake_hashes__hash_workspace";
   "s2n_hash_state__digest__high_level__evp__ctx"; "plt_memset";
   "got_memset"; "S2N_ERR_SAFETY"; "S2N_ERR_NULL"];;

let S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual sec cs prf hs fctx ready bs tctx fb bdata bsize wc hwm fl fips
   mds (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga
   msf nwf fcf dif mdf duf szf fnf xff cpf mmf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     (val prf = 4 \/ val prf = 5) /\
     HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(hs = word 0) /\
     ~(tctx = word 0) /\ mdr m tctx 0 [] /\ ~(tctx = fctx) /\
     val wc <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     (val bsize < val wc + EL (val prf) s2n_hmac_digest_sizes_gcc13_O2
      ==> ~bit 1 fl) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1248)),sk + 1248))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 1248)),sk + 1248;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping
           (word_add sec (word s2n_crypto_parameters__cipher_suite),8))
         [word_sub stackpointer (word(sk + 1248)),sk + 1248;
          tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [word_sub stackpointer (word(sk + 1248)),sk + 1248;
          tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 1248)),sk + 1248;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 1248)),sk + 1248;
          tlsb,libs2n_tls_size; ea,el; ka,kl; conn,s2n_connection_size;
          hs,s2n_handshake_hashes_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_server_finished_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               actual /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = prf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytes64(word_add hs
                      (word(s2n_handshake_hashes__hash_workspace +
                            s2n_hash_state__digest__high_level__evp__ctx))))
                    s = tctx /\
               s2n_hash_state_gcc13_O2 pc mds mdr m
                 (word_add hs (word(56 * (val prf - 1)))) fctx (val prf)
                 ready bs s /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__handshake__server_finished),
                      EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)) s = fb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word(s2n_connection__handshake__io + 8)))) s = bsize /\
               read (memory :> bytes32(word_add conn
                      (word(s2n_connection__handshake__io + 28)))) s = wc /\
               read (memory :> bytes32(word_add conn
                      (word(s2n_connection__handshake__io + 32)))) s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__io + 36)))) s = fl /\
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
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if ~(actual = word 34) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (!q a bs. ~(q = word 0) /\ ~(q = tctx) /\
                                 mdr m q a bs
                                 ==> mdr m' q a bs) /\
                       ko m' = ko m /\
                       (read X0 s = word 0 /\ mdr m' tctx 0 [] /\
                        read (memory :> bytes32(word_add conn
                               (word(s2n_connection__handshake__io + 28)))) s =
                        word_add wc (word(EL (val prf)
                                            s2n_hmac_digest_sizes_gcc13_O2)) /\
                        read (memory :> bytes32(word_add conn
                               (word(s2n_connection__handshake__io + 32)))) s =
                        word(MAX (val hwm)
                               (val wc + EL (val prf)
                                           s2n_hmac_digest_sizes_gcc13_O2)) /\
                        s2n_hash_state_gcc13_O2 pc mds mdr m'
                          (word_add hs
                            (word s2n_handshake_hashes__hash_workspace))
                          tctx (val prf) F [] s /\
                        read (memory :> bytelist
                               (word_add bdata (word(val wc)),
                                EL (val prf) s2n_hmac_digest_sizes_gcc13_O2))
                             s =
                        tls_finished
                         (tls_hmac (s2n_hmac_hash_gcc13_O2 H (val prf))
                            (s2n_hmac_block_gcc13_O2 (val prf)) fb
                            (H (val prf) bs)) \/
                        read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1248)),
                                      sk + 1248)] ,,
           (if ~(actual = word 34)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add hs
                              (word s2n_handshake_hashes__hash_workspace),24);
                            memory :> bytes(word_add conn
                              (word(s2n_connection__handshake__io + 28)),8);
                            memory :> bytes(word_add bdata (word(val wc)),
                              EL (val prf) s2n_hmac_digest_sizes_gcc13_O2);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
