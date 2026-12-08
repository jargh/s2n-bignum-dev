(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract of the call of s2n_map_lookup (s2n_fcm_lookup_regs_contract_ *)
(* gcc13_O2 of s2n_find_cert_matches_regs_spec.ml) for the decoder that is   *)
(* the pair of ko and kv, (\m. (ko m,kv m)): the statements of              *)
(* s2n_process_client_hello_gen_spec.ml and s2n_client_hello_recv_gen_spec.ml*)
(* take the committed contract at that decoder, so that the lookup keeps the *)
(* decoder ko of the receive callbacks and the decoder kv of the key objects *)
(* of AWS-LC (the digest functions that the lookup calls create and free    *)
(* digest contexts and do not touch the key objects), and the committed     *)
(* theorems of s2n_find_cert_matches and s2n_conn_find_name_matching_certs, *)
(* which are generic in the decoder, give both in their posts.              *)
(*  - S2N_FCM_LOOKUP_REGS_PAIR_OF_OLD: the committed contract for a decoder  *)
(*    mo that determines ko and kv (the first clause of s2n_lib_ties for the *)
(*    digest group) gives the contract for the pair (ko,kv);                *)
(*  - S2N_FCM_LOOKUP_REGS_PAIR_CONTRACT: the real s2n_map_lookup meets it,   *)
(*    from the contracts of the digest functions of AWS-LC (stated for the   *)
(*    decoder mo of the digest group, as s2n_lib_digest of toplevel_env.ml   *)
(*    has them) and the tie.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_fcm_regs.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

let S2N_FCM_LOOKUP_REGS_PAIR_OF_OLD = prove
 (`!pc n tga mcf nwf dif mdf duf szf fnf xff fcf mds
    (H:num->byte list->byte list) ka kl
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (ko:num->Q)
    (kv:num->int64->kex_obj option) tlsb ea el ev.
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc n tga mcf nwf dif mdf duf szf
      fnf xff fcf mds H ka kl mdr mo tlsb ea el ev /\
     (!m1 m2. mo m1 = mo m2 ==> ko m1 = ko m2 /\ kv m1 = kv m2)
     ==> s2n_fcm_lookup_regs_contract_gcc13_O2 pc n tga mcf nwf dif mdf duf
          szf fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fcm_lookup_regs_contract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC_ALL o
    check (fun th -> can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "ensures"))
                         (concl th)) o
    REWRITE_RULE[s2n_fcm_lookup_regs_contract_gcc13_O2]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (rand(rator(concl th))) THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
  GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[evp_md_ctx_frame] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`m':num`; `m:num`] th) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC) THEN
  ASM_MESON_TAC[]);;

let S2N_FCM_LOOKUP_REGS_PAIR_CONTRACT = prove
 (`!pc tga mcf nwf dif mdf duf szf fnf xff fcf mds
    (H:num->byte list->byte list) HL sk ka kl
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (ko:num->Q)
    (kv:num->int64->kex_obj option) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr mo /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr mo mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr mo /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr mo H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr mo H HL /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr mo /\
     HL 4 = 32 /\
     (!m1 m2. mo m1 = mo m2 ==> ko m1 = ko m2 /\ kv m1 = kv m2)
     ==> s2n_fcm_lookup_regs_contract_gcc13_O2 pc (sk + 352) tga mcf nwf
          dif mdf duf szf fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m))
          tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_FCM_LOOKUP_REGS_PAIR_OF_OLD THEN
  EXISTS_TAC `mo:num->K` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_FCM_LOOKUP_REGS_CONTRACT_GCC13_O2 THEN
  EXISTS_TAC `HL:num->num` THEN ASM_REWRITE_TAC[]);;
