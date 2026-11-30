(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_key_share_send_check_pq_spec.ml: the   *)
(* paths are split on the conditions of the postcondition (in the order of   *)
(* the code) before the simulation, which S2N_RUN_TAC does, with the         *)
(* postcondition of s2n_connection_get_kem_preferences resolved in its       *)
(* handler (as in s2n_server_key_share_send_check_ecdhe_proof.ml). The       *)
(* quantified facts about the KEM preferences, which the simulation drops,   *)
(* are kept as the predicate s2n_kss_pq_prefs_gcc13_O2 of the state at s0,   *)
(* and rebuilt at the call of s2n_kem_preferences_includes_tls13_kem_group   *)
(* from the frame so far (S2N_KSS_PQ_PREFS_PRESERVED, as                     *)
(* S2N_ELS_DATA_PRESERVED in s2n_extension_list_send_proof.ml).              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_pq_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_key_share_send_check_pq"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The facts about the KEM preferences at prefs, as a predicate of the       *)
(* state, and their preservation by a frame that writes only the stack and   *)
(* the thread-local block.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_kss_pq_prefs_gcc13_O2 = new_definition
 `s2n_kss_pq_prefs_gcc13_O2 (prefs:int64) (cnt:byte) (groups:int64)
     (g:num->int64) (ids:num->int16) (s:armstate) <=>
    read (memory :> bytes8(word_add prefs
           (word s2n_kem_preferences__tls13_kem_group_count))) s = cnt /\
    read (memory :> bytes64(word_add prefs
           (word s2n_kem_preferences__tls13_kem_groups))) s = groups /\
    (!j. j < val cnt
         ==> read (memory :> bytes64(word_add groups (word(8 * j)))) s =
             g j /\
             read (memory :> bytes16(word_add (g j)
                    (word s2n_kem_group__iana_id))) s = ids j)`;;

let s2n_kss_pq_frame_gcc13_O2 = new_definition
 `s2n_kss_pq_frame_gcc13_O2 (stackpointer:int64) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_KSS_PQ_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_KSS_PQ_PREFS_PRESERVED = prove
 (`!prefs cnt groups g ids stackpointer tlsb.
     ALL (nonoverlapping (prefs,32))
         [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
     (!j. j < val(cnt:byte)
          ==> ALL (nonoverlapping (word_add groups (word(8 * j)),8))
               [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping
                    (word_add (g j) (word s2n_kem_group__iana_id),2))
               [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_kss_pq_prefs_gcc13_O2 prefs cnt groups g ids s /\
           s2n_kss_pq_frame_gcc13_O2 stackpointer tlsb s s'
           ==> s2n_kss_pq_prefs_gcc13_O2 prefs cnt groups g ids s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_kss_pq_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_kss_pq_prefs_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_KSS_PQ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_KSS_PQ_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (g:num->int64) j` THEN
    S2N_KSS_PQ_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The address of the output of s2n_connection_get_kem_preferences, 8 bytes  *)
(* below the stack pointer at entry, is not NULL; val-forms of the facts     *)
(* that pointers are not NULL; the conditional postcondition of a callee     *)
(* resolved by the assumptions.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KSS_PQ_NZ = prove
 (`!sp:int64. nonoverlapping (word_sub sp (word 64),64) (word 0,1)
              ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (word_sub sp (word 48)) (word 40):int64,1)
                   (word 0,1)`
  MP_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_KSS_PQ_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KSS_PQ_RESOLVE_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* The preferences at the current state, from those at s0 and the frame so   *)
(* far, unfolded for the call                                                *)

let S2N_KSS_PQ_PREFS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let tm = list_mk_comb(`s2n_kss_pq_prefs_gcc13_O2 prefs cnt groups g ids`,
                          [s]) in
    SUBGOAL_THEN tm MP_TAC THENL
     [MP_TAC(SPECL [`prefs:int64`; `cnt:byte`; `groups:int64`;
                    `g:num->int64`; `ids:num->int16`; `stackpointer:int64`;
                    `tlsb:int64`] S2N_KSS_PQ_PREFS_PRESERVED) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(fun th ->
          if is_forall(concl th) &&
             can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "nonoverlapping")) (concl th)
          then ACCEPT_TAC(REWRITE_RULE[ALL] th) else NO_TAC);
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_kss_pq_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      REWRITE_TAC[s2n_kss_pq_prefs_gcc13_O2] THEN STRIP_TAC]);;

(* The 16-bit argument iana of the call, the low half of W1 after the load   *)
(* (as in s2n_ecc_evp_compute_shared_secret_from_params_proof.ml)            *)

let S2N_KSS_PQ_SUBWORD_ZX = prove
 (`(!x:int16. word_subword (word_zx (word_zx (word_zx x:int32):int64):int32)
                           (0,16) = x) /\
   (!x:int16. word_subword (word_zx (word_zx x:int64):int32) (0,16) = x) /\
   (!x:int16. word_subword (word_zx x:int32) (0,16) = x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_KSS_PQ_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_KSS_PQ_ZX16 = prove
 (`(!x:int16. word_zx(word_zx x:int32):int64 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int64):int32 = word_zx x)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC S2N_KSS_PQ_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_KSS_PQ_W1_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read (W1 :> bottom_16) s = iana`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[S2N_KSS_PQ_SUBWORD_ZX; WORD_ZX_ZX; DIMINDEX_16;
                      DIMINDEX_32; DIMINDEX_64; ARITH] THEN
      TRY(CONV_TAC WORD_BLAST) THEN NO_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and pq = sim S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and kp = sim
   S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and inc = sim
   S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_pq_is_enabled",
    (fun k -> pq [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_kem_preferences",
    (fun k -> kp [`conn:int64`; `read X1 s`; `config:int64`;
                  `override:int64`; `cpolicy:int64`; `prefs:int64`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
              S2N_KSS_PQ_RESOLVE_TAC);
    layout "s2n_kem_preferences_includes_tls13_kem_group",
    (fun k -> S2N_KSS_PQ_PREFS_TAC THEN S2N_KSS_PQ_W1_TAC THEN
              inc [`prefs:int64`; `iana:int16`; `cnt:byte`; `groups:int64`;
                   `g:num->int64`; `ids:num->int16`; `pc:num`;
                   `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let fold =
    W(fun (asl,w) ->
      if exists (fun (_,th) -> concl th = `~(prefs:int64 = word 0)`) asl
      then
        SUBGOAL_THEN `s2n_kss_pq_prefs_gcc13_O2 prefs cnt groups g ids s0`
         ASSUME_TAC THENL
         [REWRITE_TAC[s2n_kss_pq_prefs_gcc13_O2] THEN ASM_REWRITE_TAC[];
          ALL_TAC]
      else ALL_TAC) in
  let path =
    STRIP_TAC THEN S2N_KSS_PQ_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN fold THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    TRY(S2N_PC_TAC[WORD_SUB_EQ_0; VAL_EQ_0; WORD_ZX_ZX_32_64;
                   S2N_KSS_PQ_ZX16] THEN run) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `skg:int64`; `skem:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `prefs:int64`; `cnt:byte`;
    `groups:int64`; `g:num->int64`; `ids:num->int16`; `iana:int16`;
    `kgkem:int64`; `ckg:int64`; `ckem:int64`; `pklen:int16`;
    `cpkdata:int64`; `cpksz:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let stk,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC(MATCH_MP S2N_KSS_PQ_NZ (CONJUNCT1 stk)) THEN
    MP_TAC(CONJ stk rest)) THEN
  let keys =
    split `ckg:int64 = skg` THENL
     [split `ckem:int64 = kgkem` THENL
       [split `cpksz:int32 = word_zx(pklen:int16)` THENL
         [split `cpkdata:int64 = word 0` THENL [path; path]; path];
        path];
      path] in
  split `conn:int64 = word 0` THENL
   [path;
    split `skg:int64 = word 0` THENL
     [path;
      split `skem:int64 = word 0` THENL
       [path;
        split `config:int64 = word 0` THENL
         [path;
          split `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
           [path;
            ABBREV_TAC
             `pol:int64 = if override = word 0 then cpolicy else override` THEN
            split `prefs:int64 = word 0` THENL
             [path;
              split `?j. j < val(cnt:byte) /\ (ids:num->int16) j = iana`
              THENL [keys; path]]]]]]]);;
