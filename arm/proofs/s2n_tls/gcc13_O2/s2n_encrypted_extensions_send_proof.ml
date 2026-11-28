(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_encrypted_extensions_send_spec.ml: for the   *)
(* function, the error report for a NULL connection, the comparison of the   *)
(* actual protocol version with 33 (CMP and B.LS) and the error report for   *)
(* TLS 1.2 or below, or the call of s2n_extension_list_send through its      *)
(* contract (both of its cases, split before the call) and the sign of its   *)
(* result; for the lemma of the callbacks, the cases of the index of the     *)
(* list, each a contract that the theorem of the callback gives.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_encrypted_extensions_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_encrypted_extensions_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version zero-extended through the registers, the  *)
(* condition HI after CMP w0, #33 for it, and an aligned stack pointer.      *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 64 = val x /\
                val(x:byte) MOD 2 EXP 32 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_EES_HI33 = prove
 (`!av:byte.
     (&(val(word_zx av:int32)) - &33:int =
      &(val(word_sub (word_zx av:int32) (word 33))) /\
      ~(val(word_sub (word_zx av:int32) (word 33)) = 0)) <=>
     33 < val av`,
  GEN_TAC THEN
  MP_TAC(GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `av:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(av:byte) MOD 2 EXP 32 = val av`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

let S2N_EES_ALIGNED = prove
 (`!sp:int64. aligned 16 sp ==> aligned 16 (word_sub sp (word 16))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALIGNED_WORD_SUB THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path: the call of the list through its contract (with *)
(* the id of the list in W0), the error reports, and the comparison of the   *)
(* version.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_LIST_CALL_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W0 s = word 4`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_CALL_TAC "list" S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC
   [`bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `read X30 s`; `read SP s`] k;;

let S2N_EES_RUN_TAC =
  let ex = S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_extension_list_send", S2N_EES_LIST_CALL_TAC]);;

let S2N_EES_PATH_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_EES_RUN_TAC THEN
  TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_EES_ZX8; S2N_EES_HI33;
                 GSYM NOT_LE] THEN S2N_EES_RUN_TAC) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `av:byte`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `es:tls_exts`; `err:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let lc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "list" (REWRITE_RULE[s2n_ees_list_contract_gcc13_O2] lc) THEN
    STRIP_ASSUME_TAC rest) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_EES_ALIGNED) THEN
  (* A NULL connection *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_EES_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* TLS 1.2 or below *)
  ASM_CASES_TAC `val(av:byte) <= 33` THEN ASM_REWRITE_TAC[] THENL
   [S2N_EES_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `33 < val(av:byte)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The two cases of the list *)
  ASM_CASES_TAC
   `val(bsize:int32) < val(wc:int32) + LENGTH(tls_encrypted_extensions es)`
  THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      rand(concl th) = `~bit 1 (fl:byte)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_EES_PATH_TAC;
    S2N_EES_PATH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lemma of the callbacks of the five types: the cases of the index,     *)
(* each one a contract that the theorem of its callback gives (those of ALPN *)
(* and QUIC under the assumptions of the lemma).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_CALLBACKS_GCC13_O2 = prove
 (S2N_EES_CALLBACKS_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    match CONJUNCTS th with
      [a1;a2;a3;a4;q1;q2;q3] ->
        let alpn = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                              `msf:int64`; `tlsb:int64`; `ea:int64`;
                              `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                              `slf:int64`]
                       S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                      (end_itlist CONJ [a1;a2;a3;a4])
        and qss = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                             `msf:int64`; `tlsb:int64`; `ea:int64`;
                             `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                             `fflags:byte`]
            S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                     q1
        and qs = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`;
                            `msf:int64`; `tlsb:int64`; `ea:int64`;
                            `el:num`; `ev:num`; `conn:int64`; `cc:num`;
                            `qv:byte list`]
            S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                    (end_itlist CONJ [a3;q2;q3]) in
        let ths =
          List.concat (map (CONJUNCTS o SPEC_ALL)
           [S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_NAME_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            alpn; qss; qs;
            S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;
            S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT])
        in
        CONV_TAC EXPAND_CASES_CONV THEN
        REWRITE_TAC[s2n_ees_should_send_gcc13_O2; s2n_ees_send_gcc13_O2;
                    s2n_ees_b_gcc13_O2; s2n_ees_d_gcc13_O2] THEN
        CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
        REPEAT CONJ_TAC THEN FIRST(map MATCH_ACCEPT_TAC ths)
    | _ -> failwith "S2N_EES_CALLBACKS_GCC13_O2"));;
