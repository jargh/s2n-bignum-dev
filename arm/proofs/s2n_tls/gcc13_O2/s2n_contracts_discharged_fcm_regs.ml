(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemma: the contract s2n_fcm_lookup_regs_contract_gcc13_O2 of              *)
(* s2n_find_cert_matches_regs_spec.ml holds of the real s2n_map_lookup, from *)
(* the theorem of s2n_map_lookup_regs_spec.ml (the map given by its pieces): *)
(* the immutable flag of the map as a ghost, the hypotheses of the theorem   *)
(* about the library taken out, the guards "map not NULL" of its apartness   *)
(* facts discharged by the representation of the map (which says that it is  *)
(* not NULL), and its outcomes merged (the two errors at the start give -1). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_FCM_LOOKUP_REGS_CONTRACT_GCC13_O2 = prove
 (`!pc tga mcf nwf dif mdf duf szf fnf xff fcf mds
    (H:num->byte list->byte list) HL sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     HL 4 = 32
     ==> s2n_fcm_lookup_regs_contract_gcc13_O2 pc (sk + 352) tga mcf nwf dif
          mdf duf szf fnf xff fcf mds H ka kl mdr ko tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fcm_lookup_regs_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`map:int64`; `key:int64`; `value:int64`;
    `found:int64`; `kd:int64`; `ks:int32`; `kb:byte list`; `cap:num`;
    `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mvr:int64#num->num`; `mfound:byte list->bool`;
    `mdata:byte list->int64`; `mval:byte list->byte list`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(map:int64 = word 0)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr` THEN
    REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN MESON_TAC[];
    ALL_TAC] THEN
  GHOST_INTRO_TAC `imm:int32`
   `read (memory :> bytes32(word_add map (word 8)))` THEN
  MP_TAC(SPECL [`map:int64`; `key:int64`; `value:int64`; `found:int64`;
    `kd:int64`; `ks:int32`; `kb:byte list`; `imm:int32`; `cap:num`;
    `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mvr:int64#num->num`; `mfound:byte list->bool`;
    `mdata:byte list->int64`; `mval:byte list->byte list`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mcf:int64`; `nwf:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `fcf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSUMED_REFL];
    MAP_EVERY X_GEN_TAC [`s0:armstate`; `s:armstate`] THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
    REPEAT COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;
