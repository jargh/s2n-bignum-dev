(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_signature_algorithms_recv_spec.ml: the *)
(* three moves of the arguments and the tail call of                         *)
(* s2n_recv_supported_sig_scheme_list, simulated with its statement after    *)
(* the address of the list has been substituted.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_signature_algorithms_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_signature_algorithms_recv"];;

let S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_EXEC in
  let rl = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `list:int64`; `stuffer:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
    `lv:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
  rl [`stuffer:int64`;
      `word_add conn
        (word s2n_connection__handshake_params__peer_sig_scheme_list):int64`;
      `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
      `lv:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
      `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 5 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
