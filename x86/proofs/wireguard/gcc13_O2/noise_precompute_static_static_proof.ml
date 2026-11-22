(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_precompute_static_static_spec.ml, as for    *)
(* AArch64: down_write through the PLT with its contract, the cases of       *)
(* has_identity and of a zero result of curve25519_fn (simulated with its    *)
(* theorem), and the tail call of up_write through the PLT, whose contract   *)
(* returns to the caller.                                                    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_precompute_static_static_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_PRECOMPUTE_STATIC_STATIC_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_precompute_static_static";
    layout_range "plt_down_write"; layout_range "plt_up_write"];;

let PS_EXEC = WIREGUARD_NOISE_PRECOMPUTE_STATIC_STATIC_GCC13_O2_EXEC;;

let PS_DH_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,PS_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The tail call of up_write (the jump to its PLT stub at step k), which     *)
(* returns to the caller.                                                    *)

let PS_UP_WRITE_TAC k =
  WG_PLT_TAC PS_EXEC k THEN
  WG_CALL_TAC "up_write" PS_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   (k+2) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[wg_zero32; NUM_OF_BYTELIST_REPLICATE_0];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_PRECOMPUTE_STATIC_STATIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_PRECOMPUTE_STATIC_STATIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`peer:int64`; `sid:int64`; `hid:bool`; `spriv:byte list`;
    `rpub:byte list`; `cfn:int64`; `dwr:int64`; `uwr:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4128 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC PS_EXEC (1--7) THEN WG_PLT_TAC PS_EXEC 7 THEN
  WG_CALL_TAC "down_write" PS_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   9 THEN
  WG_STEPS_TAC PS_EXEC (10--12) THEN
  ASM_CASES_TAC `hid:bool` THENL
   [WG_RIP_REWRITE_TAC [ASSUME `hid:bool`] THEN
    WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                    REWRITE_CONV[]) THEN
    WG_STEPS_TAC PS_EXEC (13--17) THEN
    PS_DH_TAC
     [`read RDI s`; `read RSI s`; `read RDX s`; `spriv:byte list`;
      `rpub:byte list`; `cfn:int64`; `ea:int64`; `el:num`; `ev:num`;
      `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
     18 THEN
    ABBREV_TAC `r = read RAX s18` THEN
    WG_STEPS_TAC PS_EXEC (19--20) THEN
    WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
    FIRST_ASSUM(fun th ->
      if (try lhand(concl th) = `word_zx (r:int64):byte`
          with Failure _ -> false)
      then WG_RIP_REWRITE_TAC[th] else failwith "") THEN
    ASM_CASES_TAC `wg_dh spriv rpub = wg_zero32` THENL
     [WG_RIP_REWRITE_TAC[ASSUME `wg_dh spriv rpub = wg_zero32`] THEN
      WG_STEPS_TAC PS_EXEC (21--29) THEN PS_UP_WRITE_TAC 29 THEN
      WG_ZERO_BYTES_TAC;
      WG_RIP_REWRITE_TAC[ASSUME `~(wg_dh spriv rpub = wg_zero32)`;
                         WORD_REDUCE_CONV `word 1:byte = word 0`] THEN
      WG_STEPS_TAC PS_EXEC (21--25) THEN PS_UP_WRITE_TAC 25];
    WG_RIP_REWRITE_TAC [ASSUME `~hid`] THEN
    WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                    REWRITE_CONV[]) THEN
    WG_STEPS_TAC PS_EXEC (13--22) THEN PS_UP_WRITE_TAC 22 THEN
    WG_ZERO_BYTES_TAC]);;
