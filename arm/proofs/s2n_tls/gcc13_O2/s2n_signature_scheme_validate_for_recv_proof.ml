(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_signature_scheme_validate_for_recv_spec.ml:   *)
(* the paths by scheme, conn, the configuration (so that the facts of the    *)
(* callee are not conditional), the result of                                *)
(* s2n_signature_scheme_validate_for_send (split before the call, in the     *)
(* form that the case of the configuration gives it), and the tests of the   *)
(* versions, the hash and the signature algorithm, with S2N_RUN_TAC through  *)
(* the call and the error reports.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_signature_scheme_validate_for_recv"; "plt_tls_get_addr"];;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_SSVR_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* The zero extensions of a byte, and the condition HI after CMP with #33    *)

let S2N_SSVR_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SSVR_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SSVR_ZX8_64_32 = prove
 (`!b:byte. word_zx(word_zx b:int64):int32 = word_zx b`,
  GEN_TAC THEN MATCH_MP_TAC S2N_SSVR_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SSVR_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_signature_scheme_validate_for_send",
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`conn:int64`; `scheme:int64`; `v:byte`; `minv:byte`; `maxv:byte`;
      `cflags:byte`; `config:int64`; `fflags:byte`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`]]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SSVR_ZX8_64_32; S2N_SSVR_HI33;
               NOCARRY_WORD_SUB; S2N_SSVR_ZX8; LE_0] THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; NOT_LT] in
  let path =
    STRIP_TAC THEN S2N_SSVR_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN REPEAT_N 8 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) THEN NO_TAC in
  let split t =
    ASM_CASES_TAC t THEN
    ASM_REWRITE_TAC[s2n_sig_scheme_recv_ok_gcc13_O2;
                    ARITH_RULE `33 < n <=> ~(n <= 33)`] in
  (* The result of s2n_signature_scheme_validate_for_send, as it is in the  *)
  (* goal after the case of the configuration                               *)
  let send_split =
    W(fun (asl,w) ->
      let t = find_term (fun t -> is_comb t &&
        (match strip_comb t with
           Const("s2n_sig_scheme_send_ok_gcc13_O2",_),[_;_;_;_] -> true
         | _ -> false)) w in
      split t) in
  let checks =
    (split `val(maxv:byte) = 0` THENL
      [ALL_TAC;
       split `val(v:byte) <= val(maxv:byte)` THENL [ALL_TAC; path]]) THEN
    (split `val(v:byte) = 0` THENL [path; ALL_TAC]) THEN
    (split `val(v:byte) <= 33` THENL [path; ALL_TAC]) THEN
    (split `hash:int32 = word 2` THENL [path; ALL_TAC]) THEN
    split `alg:int32 = word 1` THEN path in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `scheme:int64`; `v:byte`; `minv:byte`;
    `maxv:byte`; `hash:int32`; `alg:int32`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `scheme:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `config:int64 = word 0` THEN
  (send_split THENL [checks; path]));;
