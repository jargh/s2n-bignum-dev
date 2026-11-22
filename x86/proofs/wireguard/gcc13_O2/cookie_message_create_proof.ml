(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of cookie_message_create_spec.ml, as for AArch64:    *)
(* the stores of the type and the index, wait_for_random_bytes and           *)
(* get_random_bytes for the nonce (named nonce), make_cookie into the local  *)
(* cookie on the stack (at stackpointer + 4280) and                          *)
(* xchacha20poly1305_encrypt from it: one path.                              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/cookie_message_create_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_COOKIE_MESSAGE_CREATE_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_cookie_message_create";
    layout_range "plt_wait_for_random_bytes";
    layout_range "plt_get_random_bytes"];;

let CM_EXEC = WIREGUARD_COOKIE_MESSAGE_CREATE_GCC13_O2_EXEC;;

let CM_COOKIE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CM_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_MAKE_COOKIE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let CM_XAEAD_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CM_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_XCHACHA20POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let cm_pl = `wg_mac sec' (wg_cookie_data proto a4 a6 port)`;;

(* ------------------------------------------------------------------------- *)
(* The setup, the nonce and the cookie (step 31).                            *)
(* ------------------------------------------------------------------------- *)

let CM_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`dst:int64`; `skb:int64`; `ridx:int32`; `checker:int64`; `len:int32`;
    `data:int64`; `m1:byte list`; `ck:byte list`; `proto:int16`;
    `th:int16`; `nh:int16`; `head:int64`; `sec:byte list`; `bd:int64`;
    `a4:byte list`; `a6:byte list`; `port:byte list`; `pob:int64`;
    `phb:int64`; `mset:int64`; `mcpy:int64`; `dwr:int64`; `uwr:int64`;
    `drd:int64`; `urd:int64`; `ktc:int64`; `grb:int64`; `wfrb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4336 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  ABBREV_TAC
   `zpa = wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb` THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`get_random_bytes_contract grb ea el ev`,"get_random_bytes";
    `wait_for_random_bytes_contract wfrb ea el ev`,"wait_for_random_bytes"]
  THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`)] THEN
  ENSURES_INIT_TAC "s0";;

(* The address of the mac1 of the packet, 32 bytes before the end of its len *)
(* bytes, as LEA computes it from the 32-bit length.                         *)

let CM_MAC1_ADDR = prove
 (`!data:int64 len:int32.
     32 <= val len
     ==> word_add data (word(val(word_zx len:int64) + 18446744073709551584)) =
         word_add data (word(val len - 32))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WG_VAL_ZX32] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(len:int32) + 18446744073709551584 =
                (val len - 32) + 18446744073709551616`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_ADD_0]);;

let CM_NONCE_TAC =
  WG_STEPS_TAC CM_EXEC (1--18) THEN WG_PLT_TAC CM_EXEC 18 THEN
  WG_CALL_TAC "wait_for_random_bytes" CM_EXEC
   [`read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 20 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CM_MAC1_ADDR
    (ASSUME `32 <= val(len:int32)`)]) THEN
  WG_STEPS_TAC CM_EXEC (21--23) THEN WG_PLT_TAC CM_EXEC 23 THEN
  WG_CALL_TAC "get_random_bytes" CM_EXEC
   [`read RDI s`; `read RSI s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 25 THEN
  WG_NAME_BYTES_TAC `word_add dst (word 8):int64` `24` `nonce:byte list`
    `s25:x86state`;;

let CM_MAKE_COOKIE_TAC =
  WG_STEPS_TAC CM_EXEC (26--30) THEN
  CM_COOKIE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `proto:int16`; `th:int16`;
    `nh:int16`; `head:int64`; `sec:byte list`; `bd:int64`; `a4:byte list`;
    `a6:byte list`; `port:byte list`; `mset:int64`; `mcpy:int64`;
    `dwr:int64`; `uwr:int64`; `drd:int64`; `urd:int64`; `ktc:int64`;
    `grb:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 31;;

(* ------------------------------------------------------------------------- *)
(* The encryption (step 40), with the key pushed as the seventh argument,    *)
(* and the return.                                                           *)
(* ------------------------------------------------------------------------- *)

let CM_ENCRYPT_TAC =
  WG_STEPS_TAC CM_EXEC (32--39) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 16:int64)`) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,cm_pl),`16`))
  ASSUME_TAC THENL
   [REWRITE_TAC[wg_mac; LENGTH_BLAKE2S] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add dst (word 32):int64 = word_add stackpointer (word 4280) \/
    nonoverlapping (word_add dst (word 32):int64,16 + 16)
                   (word_add stackpointer (word 4280),16)` ASSUME_TAC THENL
   [DISJ2_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  CM_XAEAD_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
    `read R9 s`; `word_add checker (word 32):int64`; `ck:byte list`;
    `nonce:byte list`; cm_pl; `m1:byte list`; `pob:int64`; `phb:int64`;
    `mset:int64`; `ea:int64`; `el:num`; `ev:num`; `mcpy:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 40 THEN
  WG_STEPS_TAC CM_EXEC (41--47) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`nonce:byte list`; `sec':byte list`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `wg_xaead`)) (concl th)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC
                   DEPTH_CONV VAL_WORD_NUMERAL_CONV THENC
                   DEPTH_CONV NUM_ADD_CONV) th
    else th) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_MESSAGE_CREATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_COOKIE_MESSAGE_CREATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CM_SETUP_TAC THEN CM_NONCE_TAC THEN CM_MAKE_COOKIE_TAC THEN CM_ENCRYPT_TAC);;
