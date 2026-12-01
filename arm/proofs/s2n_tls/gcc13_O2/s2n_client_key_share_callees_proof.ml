(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The corrected contracts of s2n_client_key_share_callees_spec.ml from the  *)
(* theorems of the callees: for the reading of the point, the theorem of     *)
(* s2n_ecc_evp_read_params_point with its cases merged; for the others, the  *)
(* theorems with the stack that the callee uses as n.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* The cases of the theorem of s2n_ecc_evp_read_params_point, merged into    *)
(* success and -1; the flags byte of the stuffer is a ghost                  *)

let S2N_KS_READ_POINT_CONTRACT_GCC13_O2 = prove
 (`!pc tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb)
     ==> s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_ks_read_point_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `point:int64`;
    `data:int64`; `rc:int32`; `wc:int32`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `fl:byte`
   `read (memory :> bytes8(word_add stuffer (word 36)))` THEN
  MP_TAC(SPECL [`stuffer:int64`; `n:int32`; `point:int64`; `data:int64`;
    `rc:int32`; `wc:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  THEN ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  MAP_EVERY ASM_CASES_TAC
   [`stuffer:int64 = word 0`; `point:int64 = word 0`; `bit 31 (n:int32)`;
    `val(wc:int32) < val(rc:int32) + val(n:int32)`; `data:int64 = word 0`;
    `word_add data (word(val(rc:int32))):int64 = word 0`] THEN
  ASM_REWRITE_TAC[GSYM NOT_LT] THEN SIMP_TAC[]);;

(* The other contracts: the theorems, with the hypotheses about the library *)
(* functions taken out                                                       *)

(* (with the variables of the theorem that only its hypotheses have, such   *)
(* as the allocator's align, alloc and free, as the witnesses of the same    *)
(* names)                                                                    *)

let S2N_KS_CALLEE_TAC defth th =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[defth] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
  REPEAT(W(fun (asl,w) ->
    if is_exists w then EXISTS_TAC(fst(dest_exists w)) else NO_TAC)) THEN
  ASM_REWRITE_TAC[];;

let S2N_KS_PARSE_POINT_CONTRACT_GCC13_O2 = prove
 (`!pc tga pnf stf s1f cnf pif scf pgf cff sk ka kl
    (kv:num->int64->kex_obj option) (ko:num->K) pt tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_pkey_new_contract pnf ea el ev sk ka kl kv ko /\
     evp_pkey_set_type_contract stf ea el ev sk ka kl kv ko /\
     evp_pkey_set1_tls_encodedpoint_contract s1f ea el ev sk ka kl kv ko pt /\
     evp_pkey_ctx_new_id_contract cnf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract pif ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract scf ea el ev sk ka kl
      kv ko /\
     evp_pkey_paramgen_contract pgf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko
     ==> s2n_ks_parse_point_contract_gcc13_O2 pc (sk + 48) tga pnf stf s1f
          cnf pif scf pgf cff tlsb ea el ev ka kl kv ko pt`,
  S2N_KS_CALLEE_TAC s2n_ks_parse_point_contract_gcc13_O2
   S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_KS_PARAMS_FREE_CONTRACT_GCC13_O2 = prove
 (`!pc pff sk ka kl (kv:num->int64->kex_obj option) (ko:num->K) ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko
     ==> s2n_ks_params_free_contract_gcc13_O2 pc (sk + 32) pff ea el ev ka kl
          kv ko`,
  S2N_KS_CALLEE_TAC s2n_ks_params_free_contract_gcc13_O2
   S2N_ECC_EVP_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_KS_KEM_RECV_CONTRACT_GCC13_O2 = prove
 (`!pc regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
    tga msf mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev
     ==> s2n_ks_kem_recv_contract_gcc13_O2 pc (sk + 224) regions heap_repr
          live alloc fm ff tga msf mmf tlsb ea el ev`,
  S2N_KS_CALLEE_TAC s2n_ks_kem_recv_contract_gcc13_O2
   S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_KS_KEM_FREE_CONTRACT_GCC13_O2 = prove
 (`!pc regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga
    msf pff ka kl (kv:num->int64->kex_obj option) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko
     ==> s2n_ks_kem_free_contract_gcc13_O2 pc (sk + 112) regions heap_repr
          live ff tga msf pff tlsb ea el ev ka kl kv ko`,
  S2N_KS_CALLEE_TAC s2n_ks_kem_free_contract_gcc13_O2
   S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
