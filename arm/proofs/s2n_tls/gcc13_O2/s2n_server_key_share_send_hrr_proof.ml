(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_key_share_send_hrr_spec.ml: the NULL   *)
(* tests (not taken), the test that exactly one group is set (passed), the   *)
(* call of s2n_is_hello_retry_message (true), and for the curve or the kem   *)
(* group the load of its identifier and the call of                          *)
(* s2n_stuffer_write_uint16.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hrr_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KSSH_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_key_share_send"];;

(* The 16-bit identifier u in W1 at the call of s2n_stuffer_write_uint16    *)

let S2N_KSSH_U16_TAC u k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:int16`]
                 `read (W1 :> bottom_16) s = u`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

let S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KSSH_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let run u = S2N_RUN_TAC (ex,
   [layout "s2n_is_hello_retry_message",
    sim S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`];
    layout "s2n_stuffer_write_uint16",
    (fun k -> S2N_KSSH_U16_TAC u k THEN
      sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
       [`out:int64`; u; `bdata:int64`; `bsize:int32`; `wc:int32`;
        `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `curve:int64`;
    `kg:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `ciana:int16`; `kgiana:int16`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32) /\
                ~(val bsize < val wc + 2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(wc:int32) + 2 <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  let finish =
    S2N_FINAL_TAC THEN REWRITE_TAC[tls_key_share_hello_retry_request] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let vals l =
    MAP_EVERY (fun p ->
      SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`)))
      ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]) l in
  let pcs =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = pct)) THEN
      ASM_REWRITE_TAC[WORD_SUB_0] THEN
      CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
      REWRITE_TAC[] THEN DISCH_TAC) in
  ASM_CASES_TAC `curve:int64 = word 0` THENL
   [(* The kem group *)
    SUBGOAL_THEN `~(kg:int64 = word 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(curve:int64 = word 0 <=> kg:int64 = word 0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(kg:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    vals [`conn:int64`; `out:int64`; `kg:int64`] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run `kgiana:int16` THEN pcs THEN run `kgiana:int16` THEN finish;
    (* The curve *)
    SUBGOAL_THEN `kg:int64 = word 0` ASSUME_TAC THENL
     [UNDISCH_TAC `~(curve:int64 = word 0 <=> kg:int64 = word 0)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(curve:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    vals [`conn:int64`; `out:int64`; `curve:int64`] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run `ciana:int16` THEN pcs THEN run `ciana:int16` THEN finish]);;
