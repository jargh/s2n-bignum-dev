(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_server_nst_send_spec.ml: the paths by   *)
(* the NULL test, the comparison of the version byte with 33, the mode and   *)
(* the flag use_tickets (the low bit of the 32-bit word that the code loads  *)
(* is the bit 0 of the byte of the statement), with S2N_RUN_TAC through the  *)
(* error reports.                                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_nst_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_SERVER_NST_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_server_nst_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the bits of a 32-bit word in memory below 8 are those of its      *)
(* first byte; the byte of the version through X1 and the AND with 0xff; the *)
(* condition HI after a CMP with 33.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_NSTS_BIT = prove
 (`!k (a:int64) s.
     k < 8
     ==> (bit k (read (memory :> bytes32 a) s) <=>
          bit k (read (memory :> bytes8 a) s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 8 ==> k < 16 /\ k < 32`]);;

let S2N_NSTS_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_NSTS_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_SERVER_NST_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let pcall = S2N_PC_TAC [WORD_ZX_ZX_32_64; S2N_NSTS_HI; S2N_NSTS_ZX;
                          VAL_EQ_0] in
  let walk = run THEN pcall THEN run THEN pcall THEN run THEN pcall THEN
             run in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let init =
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let path =
    init THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    walk THEN finish in
  (* The server with tickets off: the first word of the configuration is *)
  (* loaded as 32 bits, whose bit 0 is that of the byte of the statement *)
  let path_off =
    init THEN GHOST_INTRO_TAC `cfw:int32` `read (memory :> bytes32 cfg)` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
    SUBGOAL_THEN `~bit 0 (cfw:int32)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`0`; `cfg:int64`; `s0:armstate`] S2N_NSTS_BIT) THEN
      REWRITE_TAC[ARITH] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    walk THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `blocked:int64`; `ver:byte`;
    `mode:int32`; `cfg:int64`; `tk:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(ver:byte) <= 33` THENL
   [SUBGOAL_THEN `~(33 < val(ver:byte))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN path;
    ALL_TAC] THEN
  SUBGOAL_THEN `33 < val(ver:byte)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[NOT_LE]); ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `mode:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_off; path]);;
