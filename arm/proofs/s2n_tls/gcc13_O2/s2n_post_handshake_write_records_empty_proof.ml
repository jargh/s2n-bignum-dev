(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_post_handshake_write_records_empty_spec.ml:   *)
(* the 61 steps from the entry of s2n_post_handshake_write_records to its    *)
(* return, through the code of s2n_handshake_message_send (the path of an    *)
(* empty message), s2n_stuffer_wipe and s2n_blob_validate (not a NULL        *)
(* stuffer, a high water mark of 0), which are stepped through and not       *)
(* called as theorems. The branches (equal cursors, conn not NULL, the       *)
(* stuffer not NULL, the mark 0) are resolved by the facts of the            *)
(* statement. After the frame of a callee is popped the stack pointer is     *)
(* word_add (word_sub x (word k)) (word k): it is normalized after each step *)
(* (the simulation does not), or the loads of the frame of the caller find   *)
(* no fact. The cursors are the two halves of the 64-bit zero that the wipe  *)
(* stores, and the flags byte is shown by bit-blasting.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_write_records_empty_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_post_handshake_write_records"; "s2n_handshake_message_send";
    "s2n_stuffer_wipe"; "s2n_blob_validate"];;

let S2N_PHWE_EXEC = S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: an address with a nonempty region apart from the address 0 is not *)
(* 0; the stack pointer after a frame is popped.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWE_NONZERO = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping (x,n) (word 0,1) ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; NOT_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[CONG_REFL] THEN
  ARITH_TAC);;

let S2N_PHWE_SP_RESTORE = prove
 (`(!(x:int64) k. word_add (word_sub x (word k)) (word k) = x) /\
   (!(x:int64) k. word_sub (word_add x (word k)) (word k) = x)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The start: the variables and the hypotheses as assumptions, the stuffer   *)
(* (at 1872 bytes in the connection) not at the address 0, the facts ~(val p *)
(* = 0) with which the simulation resolves CBZ, and the preserved registers  *)
(* (those that the three functions save: x19 to x22 and x29).                *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWE_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `irc:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(word_add conn (word 1872):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PHWE_NONZERO THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH] THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_PHWE_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PHWE_START_TAC =
  S2N_PHWE_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The 61 steps, with the stack pointer normalized after each.               *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWE_STEP k =
  ARM_STEPS_TAC S2N_PHWE_EXEC [k] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PHWE_SP_RESTORE]);;

let S2N_PHWE_RUN = EVERY (map S2N_PHWE_STEP (1--61));;

(* ------------------------------------------------------------------------- *)
(* The end of the path: the cursors as the two halves of the 64-bit zero     *)
(* stored, the frame, and the flags byte by bit-blasting.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PHWE_FINAL_TAC =
  W(fun (asl,w) ->
    let l = mk_comb(`read (memory :> bytes64 (word_add conn (word 1896)))`,
                    rand w) in
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      CONV_RULE(BINOP_CONV(BINOP2_CONV
        (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) WORD_REDUCE_CONV)) o
      GEN_REWRITE_RULE I [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
      check (fun th -> is_eq(concl th) && lhand(concl th) = l)))) THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_PHWE_INTRO_TAC THEN S2N_PHWE_START_TAC THEN S2N_PHWE_RUN THEN
  S2N_PHWE_FINAL_TAC);;
