(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_alpn_should_send_spec.ml: the call of  *)
(* s2n_connection_get_protocol_preferences with the pointer to a local in    *)
(* the frame, and the loads of the size and the data pointer of the blob     *)
(* that it gives. The paths are split by osize and config (the result of the *)
(* call), and by the size and data pointer of the blob, before the           *)
(* simulation, so that the branches resolve.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_alpn_should_send"];;

let S2N_CAS_GPP =
  S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* An address of a region apart from the address 0 is not 0, as the callee   *)
(* needs for the pointer to the local in the frame.                          *)

let S2N_CAS_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let gp = sim S2N_CAS_GPP in
  (* After the call, the size of the blob is loaded from the address blob  *)
  (* + 8, which the simulation writes as word_add (word_add p k) 8: state  *)
  (* the field at that address for the blob of the configuration or of the *)
  (* connection.                                                           *)
  let fixc k =
    let s = mk_var("s"^string_of_int k,`:armstate`) in
    SUBGOAL_THEN
     (subst [s,`s0:armstate`]
       `read (memory :> bytes32
          (word_add (word_add config (word 56)) (word 8))) s0 = bsz`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_add (word_add (a:int64) (word 56)) (word 8) =
         word_add a (word 64)`] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC]
  and fixo k =
    let s = mk_var("s"^string_of_int k,`:armstate`) in
    SUBGOAL_THEN
     (subst [s,`s0:armstate`]
       `read (memory :> bytes32
          (word_add (word_add conn (word 4040)) (word 8))) s0 = osize`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_add (word_add (a:int64) (word 4040)) (word 8) =
         word_add a (word 4048)`] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_protocol_preferences",
    (fun k -> gp [`conn:int64`; `read X1 s`; `osize:int32`; `config:int64`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
              TRY(fixc k) THEN TRY(fixo k))]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  (* The implications of the precondition whose conditions the case facts  *)
  (* decide become facts, before the simulation (the guarded memory facts   *)
  (* would be lost at the call).                                            *)
  let appl =
    ASSUM_LIST(fun ths ->
      let cases = filter (fun th -> let c = concl th in
                            is_eq c || is_neg c) ths in
      MAP_EVERY (fun th ->
        if is_imp(concl th) then
          let th' = REWRITE_RULE cases th in
          if is_imp(concl th') then ALL_TAC
          else MAP_EVERY ASSUME_TAC (CONJUNCTS th')
        else ALL_TAC) ths) in
  let path =
    vals THEN appl THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 3 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_RULE `word_sub (x:int64) (word 0) = x`; VAL_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `osize:int32`; `config:int64`;
    `bdata:int64`; `bsz:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 32)) (word 24):int64 = word 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add (word_sub stackpointer (word 32)) (word 24):int64 =
      word_add (word_sub stackpointer (word 48)) (word 40)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CAS_NONZERO THEN EXISTS_TAC `48` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  split `osize:int32 = word 0` THENL
   [split `config:int64 = word 0` THENL
     [path;
      split `bsz:int32 = word 0` THENL
       [path; split `bdata:int64 = word 0` THEN path]];
    split `bdata:int64 = word 0` THEN path]);;
