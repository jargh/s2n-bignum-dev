(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* A strengthening of the theorem of                                         *)
(* s2n_tls13_calculate_finished_mac_spec.ml with the state of the hash state *)
(* st: the same statement, with one more conjunct in the postcondition: if   *)
(* the result is 0 the struct s2n_hash_state at st is, with its context ctx, *)
(* a hash state of the algorithm halg with no bytes and not ready for input  *)
(* (s2n_hash_state_gcc13_O2), which is what s2n_hash_digest leaves           *)
(* (s2n_hash_digest_spec.ml: "on success the flag is_ready_for_input is      *)
(* cleared, the number of bytes absorbed becomes 0"); the function does not  *)
(* touch the struct after the digest (the frame of the committed statement   *)
(* has the 12 bytes at st + 12, the flag and the count, and the context).    *)
(* The antecedent has one more fact for it, that the output buffer is apart  *)
(* from the struct (st,56): the call of s2n_hkdf_extract writes the buffer.  *)
(* The committed statement leaves the contents of those bytes open, so that  *)
(* the invariant of the handshake hashes (the workspace holds a state with   *)
(* no bytes) cannot be restored from it. The statement is assumed here;      *)
(* its proof is s2n_tls13_calculate_finished_mac_ws_proof.ml.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_extract_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_calculate_finished_mac"; "s2n_blob_init"; "s2n_hash_digest";
   "s2n_hkdf_extract"; "data_s2n_fips_mode_enabled"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "s2n_hash__init"; "s2n_hash__update";
   "s2n_hash__digest"; "s2n_hash__copy"; "got_memmove"; "S2N_ERR_SAFETY"];;

let S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!keys fk st fv alg kz ictx ikctx octx okctx fdata fsize fb ctx halg ready
   bs vdata vsize fips mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga dif mdf duf szf fnf xff cpf mmf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     ~(halg = 0) /\ halg <= 6 /\
     HL halg = EL halg s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(fk = word 0) /\ ~(st = word 0) /\ ~(fv = word 0) /\
     ~(ctx = ictx) /\ ~(ctx = ikctx) /\ ~(ctx = octx) /\ ~(ctx = okctx) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 496)),sk + 496))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (keys,592))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (st,56))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592] /\
     ALL (nonoverlapping (fk,12))
       [word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ka,kl; keys,592; st,56;
        word_add fv (word 8),4] /\
     ALL (nonoverlapping (fdata,val fsize))
       [word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ka,kl; keys,592; st,56;
        word_add fv (word 8),4; word 0,1] /\
     ALL (nonoverlapping (fv,12))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; st,56] /\
     ALL (nonoverlapping (vdata,val vsize))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 496)),sk + 496;
        tlsb,libs2n_tls_size; ea,el; ka,kl; keys,592; fv,12; st,56;
        word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_calculate_finished_mac) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = keys /\ read X1 s = fk /\ read X2 s = st /\
               read X3 s = fv /\
               read (memory :> bytes32 keys) s = alg /\
               read (memory :> bytes8(word_add keys (word 8))) s = kz /\
               s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add keys (word 160))
                 ictx ikctx octx okctx s /\
               read (memory :> bytes64 fk) s = fdata /\
               read (memory :> bytes32(word_add fk (word 8))) s = fsize /\
               read (memory :> bytelist(fdata,val fsize)) s = fb /\
               s2n_hash_state_gcc13_O2 pc mds mdr m st ctx halg ready bs s /\
               read (memory :> bytes64 fv) s = vdata /\
               read (memory :> bytes32(word_add fv (word 8))) s = vsize /\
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
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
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
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     mdr m' ctx 0 [] /\
                     s2n_hmac_ctxs_gcc13_O2 pc mdr m'
                       (word_add keys (word 160)) ictx ikctx octx okctx s /\
                     s2n_hmac_frame mdr ko m [ctx; ictx; ikctx; octx; okctx]
                       m' /\
                     (read X0 s = word 0
                      ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx halg F
                            [] s)) /\
               (if 48 < val kz then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add fv (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (vdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_hmac (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg)) fb (H halg bs) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 496)),
                                      sk + 496);
                      memory :> bytes(word_add st (word 12),12);
                      memory :> bytes(word_add fv (word 8),4);
                      memory :> bytes(vdata,val vsize);
                      memory :> bytes(word_add keys (word 160),432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
    S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
