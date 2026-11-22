(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of chacha_block_generic_spec.ml, as for AArch64: the *)
(* copy of the state to the stack (as 64-bit words), chacha_permute          *)
(* simulated with its theorem, the 16 additions of the loop, the increment   *)
(* of the counter and the zeroing of the copy (REP STOSQ).                   *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/chacha_block_generic_spec.ml";;
needs "common/wireguard_kernel.ml";;

let WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "chacha_block_generic"];;

let CHACHA_BLOCK_GENERIC_PERMUTE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The 64-bit words of the state in s, for the copy.                         *)

let CHACHA_BLOCK_GENERIC_JOIN_TAC s =
  MAP_EVERY (fun k ->
    let a = if k = 0 then `st:int64` else
            mk_comb(mk_comb(`word_add:int64->int64->int64`,`st:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(8 * k))) in
    WG_JOIN_TAC (subst [a,`a:int64`; s,`s:x86state`;
                        mk_small_numeral(2 * k + 1),`j:num`;
                        mk_small_numeral(2 * k),`k:num`]
      `read (memory :> bytes64 a) s = word_join ((xs:num->int32) j) (xs k)`))
   (0--7);;

let CHACHA20_ADD_SYM = prove
 (`!(xs:num->int32) i. word_add (chacha20_rounds 10 xs i) (xs i) =
                       word_add (xs i) (chacha20_rounds 10 xs i)`,
  REWRITE_TAC[WORD_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`st:int64`; `out:int64`; `xs:num->int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN

  (*** Copy the state to stackpointer + 88 and permute the copy ***)

  CHACHA_BLOCK_GENERIC_JOIN_TAC `s0:x86state` THEN
  WG_STEPS_TAC EXEC (1--26) THEN
  SUBGOAL_THEN
   `!i. i < 16
        ==> read (memory :> bytes32
                   (word_add stackpointer (word (88 + 4 * i)))) s26 = xs i`
  ASSUME_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CHACHA_BLOCK_GENERIC_PERMUTE_TAC
   [`read RDI s`; `xs:num->int32`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 27 THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall (concl th) &&
    can (find_term ((=) `s27:x86state`)) (concl th))) THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
                     WG_ADDR_CONV)) THEN
  STRIP_TAC THEN

  (*** The additions into the output, the counter, the zeroing of the copy ***)

  WG_STEPS_TAC EXEC (28--128) THEN MEMSET_STEP_TAC EXEC 129 THEN
  WG_STEPS_TAC EXEC (130--134) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[CHACHA20_WORDS_NUM] THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[CHACHA20_ADD_SYM] THEN
    CONV_TAC BYTES_EQ_NUM_OF_WORDLIST_EXPAND_CONV THEN
    REWRITE_TAC[GSYM BYTES32_WBYTES] THEN ASM_REWRITE_TAC[];
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]]);;
