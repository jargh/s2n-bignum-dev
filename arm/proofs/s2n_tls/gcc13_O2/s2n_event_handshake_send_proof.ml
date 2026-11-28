(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_event_handshake_send_spec.ml: the three error *)
(* reports (conn, the configuration or event NULL, the last one branching    *)
(* into the second), the paths that return at once (a NULL subscriber or     *)
(* callback, or the start time 2^63), and the call of the callback through   *)
(* its contract (labelled "callback"), followed by the store of the start    *)
(* time.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_event_handshake_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The call of a callback through the contract labelled name, from the       *)
(* current state at its entry, as S2N_EXTENSION_SEND_CALLBACK_TAC of         *)
(* s2n_extension_send_proof.ml.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_CALLBACK_TAC name ilist0 =
  W(fun (asl,w) ->
    let n = match rand w with
        Var(sn,_) -> int_of_string(String.sub sn 1 (String.length sn - 1)) + 1
      | _ -> failwith "S2N_EHS_CALLBACK_TAC" in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`)
    and ex = S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_EXEC in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    REMOVE_THEN name (fun th ->
      MP_TAC(SPECL ilist th) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      TRY(ANTS_TAC THENL
       [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
        ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
        NONOVERLAPPING_TAC;
        ALL_TAC]) THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
      LABEL_TAC name th));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let init =
    STRIP_TAC THEN vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let start_branch = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN run in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `event:int64`; `config:int64`;
    `sub:int64`; `cb:int64`; `start:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `fr:int64`;
    `frl:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `config:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `event:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `sub:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `cb:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `start = word 0x8000000000000000:int64` THENL
   [init THEN start_branch THEN finish;
    DISCH_THEN(fun th ->
      let callback,rest = CONJ_PAIR th in
      LABEL_TAC "callback"
       (REWRITE_RULE[s2n_event_handshake_send_callback_contract_gcc13_O2]
         callback) THEN
      MP_TAC rest) THEN
    init THEN start_branch THEN
    S2N_EHS_CALLBACK_TAC "callback"
     [`conn:int64`; `sub:int64`; `event:int64`; `read X30 s`;
      `read SP s`] THEN
    run THEN finish]);;
