(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of xchacha20poly1305_decrypt_spec.ml, as for         *)
(* AArch64: the zeroing of the state on the stack (REP STOSQ), then          *)
(* xchacha_init and __chacha20poly1305_decrypt, simulated with their         *)
(* theorems (the result of the latter as the variable r).                    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/xchacha20poly1305_decrypt_spec.ml";;
needs "common/wireguard_kernel.ml";;

let WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "xchacha20poly1305_decrypt"];;

let XD_EXEC = WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_EXEC;;

let XD_INIT_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,XD_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_XCHACHA_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let XD_INNER_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,XD_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CHACHA20POLY1305_DECRYPT_INNER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* The proof. With stackpointer 912 below the entry stack pointer, the state *)
(* is at stackpointer + 800.                                                 *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_XCHACHA20POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`dst:int64`; `src:int64`; `len:int64`; `ad:int64`; `adlen:int64`;
    `nonce:int64`; `key:int64`; `kb:byte list`; `nb:byte list`;
    `ct:byte list`; `adb:byte list`; `pob:int64`; `phb:int64`; `mset:int64`;
    `ea1:int64`; `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`;
    `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 912 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  ABBREV_TAC
   `zpa = wg_zero_page_va (word(pc + data_empty_zero_page)) pob phb` THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The zeroing of the state at stackpointer + 800 and xchacha_init ***)

  WG_STEPS_TAC XD_EXEC (1--18) THEN MEMSET_STEP_TAC XD_EXEC 19 THEN
  WG_STEPS_TAC XD_EXEC (20--21) THEN
  XD_INIT_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `kb:byte list`; `nb:byte list`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 22 THEN

  (*** __chacha20poly1305_decrypt and the return ***)

  WG_STEPS_TAC XD_EXEC (23--29) THEN
  ASSUME_TAC(MATCH_MP LENGTH_XCHACHA20_NONCE
    (ASSUME `LENGTH(nb:byte list) = 24`)) THEN
  ASSUME_TAC(ISPECL [`kb:byte list`; `SUB_LIST(0,16) (nb:byte list)`]
    LENGTH_HCHACHA20) THEN
  SUBGOAL_THEN
   `dst:int64 = src \/
    nonoverlapping (dst,val(len:int64) - 16) (src:int64,val len)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  XD_INNER_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; `read R8 s`;
    `read R9 s`; `hchacha20 kb (SUB_LIST(0,16) nb)`;
    `xchacha20_nonce nb`; `ct:byte list`; `adb:byte list`; `pob:int64`;
    `phb:int64`; `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 30 THEN
  ABBREV_TAC `r = read RAX s30` THEN
  WG_STEPS_TAC XD_EXEC (31--38) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[wg_xaead_decrypt; xchacha20_poly1305_decrypt]);;
