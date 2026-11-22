(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_handshake_init_spec.ml, as for AArch64: the *)
(* zeroing (stores and REP STOSQ, with MEMSET_PREP_TAC, MEMSET_STEP_TAC and  *)
(* MEMSET_DONE_TAC), __init_rwsem through the PLT with its contract, the     *)
(* stores, the two paths as the preshared key is NULL or not, and the tail   *)
(* call of wg_noise_precompute_static_static, simulated with its theorem.    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_handshake_init_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_HANDSHAKE_INIT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_handshake_init"; layout_range "plt_init_rwsem"];;

let NHI_EXEC = WIREGUARD_NOISE_HANDSHAKE_INIT_GCC13_O2_EXEC;;

let NHI_PS_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,NHI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_NOISE_PRECOMPUTE_STATIC_STATIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The offsets in the handshake of the 64-bit words that stay zero.          *)

let nhi_zero_words =
  [8; 16; 40; 56; 64; 72; 80; 120; 128; 136; 144; 184; 192; 200; 208;
   216; 224; 232; 240; 248; 256; 264; 272; 280; 288];;

(* The tail call of wg_noise_precompute_static_static (simulated at step k,  *)
(* with the remote static key as 32 bytes) and a field of the handshake that *)
(* is zero or 32 bytes from their words.                                     *)

let NHI_TAIL_TAC k =
  SUBGOAL_THEN
   (vsubst [mk_var("s"^string_of_int (k-1),`:x86state`),`s:x86state`]
      `read (memory :> bytes(word_add peer (word 328),32)) s =
       num_of_bytelist rpub`)
  ASSUME_TAC THENL [WG_BYTES32_OF_WORDS_TAC[]; ALL_TAC] THEN
  NHI_PS_TAC
   [`read RDI s`; `sid:int64`; `hid:bool`; `spriv:byte list`;
    `rpub:byte list`; `cfn:int64`; `dwr:int64`; `uwr:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] k THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The addresses of the fields of the handshake at peer + 240 as peer plus  *)
(* a numeral (WG_ADDR_CONV would also reduce the 2 EXP 64 of the             *)
(* nonoverlapping assumptions, which NONOVERLAPPING_TAC needs as it is).     *)

let NHI_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let NHI_FIELD_TAC : tactic =
  W(fun (asl,w) -> if rand w = `0` then WG_ZERO_BYTES_TAC
                   else WG_BYTES32_OF_WORDS_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_NOISE_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`hs:int64`; `sid:int64`; `pub:int64`; `psk:int64`; `peer:int64`;
    `hid:bool`; `spriv:byte list`; `rpub:byte list`; `pskb:byte list`;
    `irw:int64`; `cfn:int64`; `dwr:int64`; `uwr:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4144 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`init_rwsem_contract irw ea el ev`,"init_rwsem"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`)] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `hs = word_add peer (word 240):int64`
    then ASSUME_TAC(EQ_MP (SYM(SPEC (concl th) wg_abbrev)) th)
    else failwith "") THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_BYTES32_WORDS_TAC `pub:int64` `s0:x86state` THEN

  (*** The zeroing of the handshake at hs ***)

  WG_STEPS_TAC NHI_EXEC (1--21) THEN
  MEMSET_PREP_TAC THEN MEMSET_STEP_TAC NHI_EXEC 22 THEN
  MEMSET_DONE_TAC `hs:int64` 336 "s22" THEN

  (*** From here, the handshake at peer + 240 (an equation that has   ***)
  (*** been hidden from the simulation, which would rewrite with it,  ***)
  (*** as wg_abbrev of it, until the zeroing has been put together    ***)
  (*** for hs)                                                        ***)

  FIRST_X_ASSUM(fun th ->
    if concl th = `wg_abbrev(hs = word_add peer (word 240):int64)`
    then SUBST_ALL_TAC(REWRITE_RULE[wg_abbrev] th) else failwith "") THEN
  RULE_ASSUM_TAC(CONV_RULE NHI_ADDR_CONV) THEN CONV_TAC NHI_ADDR_CONV THEN
  MEMSET_ZERO_WORDS64_TAC `word_add peer (word 240):int64` 336
    nhi_zero_words `s22:x86state` THEN
  MP_TAC(ISPECL [`word_add peer (word 240):int64`; `336`; `0`; `28`; `4`;
                 `s22:x86state`] WG_READ_BYTES_OF_NUM) THEN
  ASM_REWRITE_TAC[DIV_0; MOD_0; WG_READ_BYTES_VAL; VAL_EQ_0] THEN
  CONV_TAC(ONCE_DEPTH_CONV WG_ADDR_CONV) THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** __init_rwsem and the stores ***)

  WG_STEPS_TAC NHI_EXEC (23--24) THEN WG_PLT_TAC NHI_EXEC 24 THEN
  WG_CALL_TAC "init_rwsem" NHI_EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 26 THEN
  WG_STEPS_TAC NHI_EXEC (27--38) THEN

  (*** The two paths, as the preshared key is NULL or not ***)

  ASM_CASES_TAC `psk:int64 = word 0` THENL
   [WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `psk:int64 = word 0`] THEN
    WG_STEPS_TAC NHI_EXEC (39--47) THEN NHI_TAIL_TAC 48;
    WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `~(psk:int64 = word 0)`] THEN
    WG_IMP_ASSUM_REWRITE_TAC[ASSUME `~(psk:int64 = word 0)`] THEN
    WG_BYTES32_WORDS_TAC `psk:int64` `s38:x86state` THEN
    WG_STEPS_TAC NHI_EXEC (39--55) THEN NHI_TAIL_TAC 56] THEN
  REPEAT CONJ_TAC THEN NHI_FIELD_TAC);;
