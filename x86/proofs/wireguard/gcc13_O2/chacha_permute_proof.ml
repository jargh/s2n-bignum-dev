(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of chacha_permute_spec.ml, as for AArch64: the loop  *)
(* of 10 double rounds. The body is simulated from the abstract words        *)
(* y = chacha20_rounds i xs; the double round of the spec is evaluated on    *)
(* them explicitly (common/wireguard_tables.ml) and the values agree with    *)
(* those of the code modulo the associativity and commutativity of the       *)
(* additions and xors, once the rotations are written as the simulation      *)
(* normalizes them, to the right. On x86-64, 12 of the words are in 32-bit   *)
(* registers and words 7, 11 and 13 on the stack (word 13 also in EDX at the *)
(* end of the body, from where the code stores it).                          *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/chacha_permute_spec.ml";;
needs "common/wireguard_tables.ml";;

(* The code without the ud2 of the WARN at offset 0x298.                     *)

let WIREGUARD_CHACHA_PERMUTE_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc
  [layout "chacha_permute",layout "chacha_permute" + 0x298;
   layout "chacha_permute" + 0x29a,
   layout "chacha_permute" + layout "chacha_permute_size"];;

(* ------------------------------------------------------------------------- *)
(* One double round on the words y 0, ..., y 15, as 16 explicit equations,   *)
(* and the left rotations by 16, 12, 8 and 7 as right rotations.             *)
(* ------------------------------------------------------------------------- *)

let CHACHA20_DOUBLE_ROUND_THS =
  let eq = REWRITE_CONV[chacha20_double_round] `chacha20_double_round y` in
  let tab = WG_NEST_EVAL CHACHA20_QROUND_STEP "chacha20_qround"
              (rand(concl eq)) in
  map (REWRITE_RULE[GSYM eq] o WG_AGREE_AT tab) (0--15);;

let CHACHA20_ROL_ROR_THS =
  map (fun n ->
    REWRITE_RULE[] (CONV_RULE (ONCE_DEPTH_CONV DIMINDEX_CONV THENC
                               NUM_REDUCE_CONV)
      (ISPECL [`w:int32`; mk_small_numeral n] WORD_ROL_ROR)))
  [16; 12; 8; 7];;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop after i double rounds: word k of the state in   *)
(* its register or stack slot, the round counter (2 * i) and the number of   *)
(* rounds at stackpointer + 4 and + 16, x at stackpointer + 24, the saved    *)
(* registers and the return address; at the end of the body, also word 13   *)
(* in EDX and the condition of the branch back.                              *)
(* ------------------------------------------------------------------------- *)

let chacha_permute_inv =
  let words =
   [`read R15 s`,0; `read RBX s`,1; `read R11 s`,2; `read R10 s`,3;
    `read RAX s`,4; `read RBP s`,5; `read R9 s`,6; `read RDI s`,8;
    `read RSI s`,9; `read R13 s`,10; `read RCX s`,12; `read R14 s`,14;
    `read R12 s`,15] in
  let mwords =
   [`read (memory :> bytes32 (word_add stackpointer (word 8))) s`,7;
    `read (memory :> bytes32 (word_add stackpointer (word 12))) s`,11;
    `read (memory :> bytes32 stackpointer) s`,13] in
  let y k = list_mk_comb(`chacha20_rounds`,
                         [`i:num`; `xs:num->int32`; mk_small_numeral k]) in
  let cs = map (fun (t,k) -> mk_eq(t,mk_comb(`word_zx:int32->int64`,y k)))
               words @
           map (fun (t,k) -> mk_eq(t,y k)) mwords in
  list_mk_abs([`i:num`; `s:x86state`],
    mk_conj(list_mk_conj(
      [`read RSP s = stackpointer`;
       `read (memory :> bytes32 (word_add stackpointer (word 4))) s =
        word(2 * i)`;
       `read (memory :> bytes32 (word_add stackpointer (word 16))) s =
        word 20`;
       `read (memory :> bytes64 (word_add stackpointer (word 24))) s = x`;
       `read (memory :> bytes64 (word_add stackpointer (word 32))) s =
        rbx_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 40))) s =
        rbp_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 48))) s =
        r12_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 56))) s =
        r13_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 64))) s =
        r14_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 72))) s =
        r15_init`;
       `read (memory :> bytes64 (word_add stackpointer (word 80))) s =
        returnaddress`] @ cs),
      mk_conj(mk_eq(`read RDX s`,mk_comb(`word_zx:int32->int64`,y 13)),
              `(read SF s <=> read OF s) /\ ~read ZF s <=> i < 10`)));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_CHACHA_PERMUTE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_CHACHA_PERMUTE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`x:int64`; `xs:num->int32`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  ENSURES_WHILE_PUP_TAC `10` `pc + chacha_permute_loop1`
    `pc + chacha_permute_loop1_back` chacha_permute_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Save registers, load the words; nrounds = 20 passes the test ***)

    ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
    REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    WG_STEPS_TAC EXEC (1--39) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[chacha20_rounds] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** A double round ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC `y = chacha20_rounds i xs` THEN
    ENSURES_INIT_TAC "s0" THEN
    WG_STEPS_TAC EXEC (1--120) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1; chacha20_rounds] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC CHACHA20_DOUBLE_ROUND_THS THEN
    REWRITE_TAC CHACHA20_ROL_ROR_THS THEN
    REWRITE_TAC[WORD_ADD_AC; WG_WORD_XOR_AC] THEN
    UNDISCH_TAC `i < 10` THEN SPEC_TAC(`i:num`,`i:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** The branch back ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    WG_X86_STEPS_TAC EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];

    (*** Store the words, restore the registers and return ***)

    CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN
    WG_STEPS_TAC EXEC (1--33) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0]]);;
