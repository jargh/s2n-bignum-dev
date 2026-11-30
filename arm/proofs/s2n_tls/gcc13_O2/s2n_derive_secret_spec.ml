(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_derive_secret(hmac_alg, secret, label, context, output) in the image: *)
(* HKDF-Expand-Label(Secret, Label, Context, Hash.length) of RFC 8446, 7.1,  *)
(* which is Derive-Secret(Secret, Label, Messages) when the context is the   *)
(* Transcript-Hash of the messages, with an HMAC state of its own, for the   *)
(* 32-bit HMAC algorithm alg and the structs s2n_blob at secret, label,      *)
(* context and out (output), with the ssize bytes sb at sdata, the lsize     *)
(* bytes lb at ldata, the csize bytes cb at cdata and a buffer of olen bytes *)
(* at odata (the data of out; its old size is not read). It zeroes an HMAC   *)
(* state of 432 bytes in its frame (memset) and sets it up with              *)
(* s2n_hmac_new; it takes the length hl of the digests of alg with           *)
(* s2n_hmac_digest_size (0 if that fails) as the size of out, calls          *)
(* s2n_hkdf_expand_label(hmac, alg, secret, label, context, out), frees the  *)
(* state with s2n_hmac_free on every path (ignoring its result), and returns *)
(* 0 if s2n_hmac_new and s2n_hkdf_expand_label succeeded and -1 otherwise.   *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_hkdf_expand_label):     *)
(* the result is -1 for an algorithm above 8 or 0, or a label of more than   *)
(* 249 bytes, or a label and a context of more than 504 bytes together; on   *)
(* success the size of out is hl and its hl bytes are tls_hkdf_expand_label  *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) hl sb lb cb  *)
(* hl of common/tls13_hkdf.ml; and in every case every relation of a context *)
(* of AWS-LC that held before still holds (the contexts of the HMAC state    *)
(* are new, and freed at the end). The function does not compare hl with the *)
(* buffer of out: the statement assumes that the buffer has hl bytes (olen   *)
(* at least hl for an algorithm up to 8), as its callers' buffers of         *)
(* S2N_TLS13_SECRET_MAX_LEN (48) bytes have for the PRFs of TLS 1.3.         *)
(*                                                                           *)
(* As s2n_extract_secret_spec.ml does for s2n_hkdf_extract, this file takes  *)
(* as a hypothesis (an assumed theorem, S2N_DERIVE_SECRET_HKDF_GCC13_O2) the *)
(* statement of s2n_hkdf_expand_label_spec.ml with the postcondition, for    *)
(* non-NULL pointers, that the four hash states of the HMAC state still have *)
(* the implementation s2n_evp_hash and their contexts, each still a context  *)
(* of AWS-LC, and that only those contexts changed, which s2n_hmac_free      *)
(* needs on the failure paths: it holds of the code, but the committed       *)
(* statements of the HMAC functions do not keep it when they fail.           *)
(*                                                                           *)
(* The statement assumes that the blobs are not NULL (the callers' are in    *)
(* their frames, the connection or the image) and the memory read apart from *)
(* the memory written. The function uses 512 bytes of stack for its frame,   *)
(* and its callees 1072 + sk below it.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_derive_secret"; "s2n_hmac_new"; "s2n_hmac_digest_size_fn";
   "s2n_hkdf_expand_label"; "s2n_hmac_free"; "got_memset";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free"];;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_hkdf_expand_label with what the HMAC state keeps     *)
(* (see the header), from that of s2n_hkdf_expand_label_spec.ml.             *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_SECRET_HKDF_GCC13_O2_STMT =
  let vs,body = strip_forall
    S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let a,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let p = el 1 args and q = el 2 args and c = el 3 args in
  let sv,qb = dest_abs q in
  let extra =
   `~(label:int64 = word 0) /\ ~(context:int64 = word 0) /\
    ~(out:int64 = word 0) /\ ~(st:int64 = word 0) /\
    ~(secret:int64 = word 0)
    ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
             s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
               (ko:num->K) m [ictx; ikctx; octx; okctx] m' /\
             s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s` in
  list_mk_forall(vs,mk_imp(a,
    list_mk_comb(ensc,[el 0 args; p; mk_abs(sv,mk_conj(qb,extra)); c])));;

let S2N_DERIVE_SECRET_HKDF_GCC13_O2 =
  assume_spec S2N_DERIVE_SECRET_HKDF_GCC13_O2_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg secret label context out sdata ssize sb ldata lsize lb cdata csize
   cb odata osize olen fips mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf
   msf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea
   el ev.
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
     ~(val alg = 7) /\ ~(val alg = 8) /\
     (~(val alg = 0) /\ val alg <= 6
      ==> HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2) /\
     (val alg <= 8 ==> EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen) /\
     ~bit 0 fips /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1584)),sk + 1584))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(secret = word 0) /\ ~(label = word 0) /\ ~(context = word 0) /\
     ~(out = word 0) /\
     ALL (nonoverlapping (out,12))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen] /\
     ALL (nonoverlapping (label,12))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; word_add out (word 8),4] /\
     ALL (nonoverlapping (context,12))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; word_add out (word 8),4] /\
     ALL (nonoverlapping (secret,12))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; odata,olen; word_add out (word 8),4] /\
     ALL (nonoverlapping (ldata,val lsize))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; word_add out (word 8),4; word 0,1] /\
     ALL (nonoverlapping (cdata,val csize))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; word_add out (word 8),4; word 0,1] /\
     ALL (nonoverlapping (sdata,val ssize))
       [word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ka,kl; odata,olen; word_add out (word 8),4;
        word 0,1] /\
     ALL (nonoverlapping (odata,olen))
       [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
        word_sub stackpointer (word(sk + 1584)),sk + 1584;
        tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_derive_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\ read X1 s = secret /\ read X2 s = label /\
               read X3 s = context /\ read X4 s = out /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64 secret) s = sdata /\
               read (memory :> bytes32(word_add secret (word 8))) s = ssize /\
               read (memory :> bytelist(sdata,val ssize)) s = sb /\
               read (memory :> bytes64 label) s = ldata /\
               read (memory :> bytes32(word_add label (word 8))) s = lsize /\
               read (memory :> bytelist(ldata,val lsize)) s = lb /\
               read (memory :> bytes64 context) s = cdata /\
               read (memory :> bytes32(word_add context (word 8))) s =
               csize /\
               read (memory :> bytelist(cdata,val csize)) s = cb /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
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
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (8 < val alg \/ val alg = 0 \/ 249 < val lsize \/
                504 < val lsize + val csize
                ==> read X0 s = word 0xffffffff) /\
               (read X0 s = word 0 /\
                read (memory :> bytes32(word_add out (word 8))) s =
                word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                read (memory :> bytelist
                       (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                  (s2n_hmac_block_gcc13_O2 (val alg))
                  (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb lb cb
                  (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1584)),
                                      sk + 1584);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
