(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_find_cert_matches_spec.ml: the call of        *)
(* s2n_map_lookup through its contract (the hypothesis of the theorem, used *)
(* as the statement of the callee), for a name in the map and not, each with *)
(* the two outcomes of the contract (the lookup succeeds or fails), and the  *)
(* copy of the 32 bytes of the value as four 64-bit words.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_FIND_CERT_MATCHES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_find_cert_matches"];;

(* 32 bytes in memory as four 64-bit words                                   *)

let S2N_FCM_READ_BYTES32 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,32)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
     2 EXP 128 * val(read (memory :> bytes64 (word_add a (word 16))) s) +
     2 EXP 192 * val(read (memory :> bytes64 (word_add a (word 24))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `32 = 8 + 24`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `24 = 8 + 16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `16 = 8 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_FIND_CERT_MATCHES_GCC13_O2_EXEC in
  (* The steps up to the return of s2n_map_lookup, both outcomes *)
  let call_tac =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--11) THEN
    REMOVE_THEN "lookup" (fun th ->
      S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
       [`dnsname:int64`; `kd:int64`; `ks:int32`; `kb:byte list`;
        `word_add (word_sub stackpointer (word 64)) (word 40):int64`;
        `word_add (word_sub stackpointer (word 64)) (word 39):int64`;
        `read X30 s`; `read SP s`] 12 THEN
      LABEL_TAC "lookup" th)
  (* A failed lookup: the result is -1 *)
  and fail_tac =
    ARM_STEPS_TAC ex (13--18) THEN S2N_FINAL_TAC THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`map:int64`; `dnsname:int64`; `matches:int64`;
    `mexists:int64`; `kd:int64`; `ks:int32`; `kb:byte list`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `ha:int64`; `hl:num`; `ma:int64`;
    `ml:num`; `mv:num`; `mfound:byte list->bool`;
    `mdata:byte list->int64`; `mval:byte list->byte list`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mlc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    LABEL_TAC "lookup"
      (REWRITE_RULE[s2n_fcm_map_lookup_contract_gcc13_O2] mlc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `(mfound:byte list->bool) kb` THEN ASM_REWRITE_TAC[] THENL
   [(* The name is in the map *)
    FIRST_ASSUM(MP_TAC o SPEC `kb:byte list` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `mval:byte list->byte list`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    call_tac THENL
     [(* The copy of the value, as four words *)
      ABBREV_TAC `vd = (mdata:byte list->int64) kb` THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(mval:byte list->byte list) kb`))
      THEN
      ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; S2N_FCM_READ_BYTES32] THEN
      DISCH_TAC THEN
      MAP_EVERY (fun (k,n) ->
        ABBREV_TAC (mk_eq(mk_var(n,`:int64`),
          subst [mk_small_numeral k,`k:num`]
           `read (memory :> bytes64 (word_add (vd:int64) (word k))) s12`)))
       [8,"w1"; 16,"w2"; 24,"w3"] THEN
      ABBREV_TAC `w0 = read (memory :> bytes64 (vd:int64)) s12` THEN
      ARM_STEPS_TAC ex (13--29) THEN S2N_FINAL_TAC THEN
      CONV_TAC WORD_RULE;
      fail_tac];
    (* The name is not in the map *)
    call_tac THENL
     [ARM_STEPS_TAC ex (13--18) THEN S2N_FINAL_TAC THEN
      CONV_TAC WORD_RULE;
      fail_tac]]);;
