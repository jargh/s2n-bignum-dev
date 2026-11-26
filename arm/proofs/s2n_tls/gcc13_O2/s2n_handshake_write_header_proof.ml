(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_write_header_spec.ml: the error     *)
(* report for unread bytes, and otherwise the calls of                       *)
(* s2n_stuffer_write_uint8 and s2n_stuffer_write_uint24 (with the value 0),  *)
(* with the return of -1 after the first one if it fails, and the sign of    *)
(* the result of the second one.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_write_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_write_header"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_stuffer_write_uint24 for the value 0, the high water *)
(* mark after the two calls, and the first byte and the other three of a     *)
(* list of four bytes in memory.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_WRITE_HEADER_UINT24_0 =
  let th = S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 =
    GEN `stuffer:int64` (SPEC `word 0:int32` (SPEC `stuffer:int64` th)) in
  REWRITE_RULE[VAL_WORD_0; ARITH_RULE `~(2 EXP 24 <= 0)`;
               ARITH_RULE `0 < 2 EXP 24`] th1;;

let S2N_HANDSHAKE_WRITE_HEADER_MAX = prove
 (`!(h:int32) w.
     w + 4 <= 2 EXP 32
     ==> word(MAX (val(word(MAX (val h) (w + 1)):int32)) ((w + 1) + 3)):int32 =
         word(MAX (val h) (w + 4))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX (val(h:int32)) (w + 1)):int32) =
                MAX (val h) (w + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32; MAX] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[MAX] THEN ARITH_TAC]);;

let S2N_HANDSHAKE_WRITE_HEADER_BYTELIST4 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,4)) s =
     CONS (read (memory :> bytes8 a) s)
          (read (memory :> bytelist(word_add a (word 1),3)) s)`,
  REWRITE_TAC[ARITH_RULE `4 = SUC 3`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The type t is the low byte of the ghost x1 of X1. The cases of *)
(* the frame are split first; those of NULL addresses of the bytes are split *)
(* after the calls, from the callees' postconditions, and then the zero      *)
(* values are substituted everywhere (the simulation rewrites the frame of   *)
(* the goal with them).                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and w8 = sim S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and w24 = sim S2N_HANDSHAKE_WRITE_HEADER_UINT24_0 in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let wtac k tm =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC] in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1`
  and init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `t:byte = word_zx(word_zx (x1:int64):int32)`
    SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
      ALL_TAC]
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  (* The path up to the return of s2n_stuffer_write_uint8 *)
  let call8 =
    preserve THEN init THEN ARM_STEPS_TAC ex (1--9) THEN
    wtac 10 `read (W1 :> bottom_16 :> bottom_8) s =
             word_zx(word_zx (x1:int64):int32)` THEN
    w8 [`stuffer:int64`; `word_zx(word_zx (x1:int64):int32):byte`;
        `bdata:int64`; `bsize:int32`; `rc:int32`; `hwm:int32`; `fl:byte`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10
  (* The call of s2n_stuffer_write_uint24, with the contents of the stuffer *)
  (* in the state of the call as its ghost values                          *)
  and call24 =
    ARM_STEPS_TAC ex (11--14) THEN wtac 15 `read W1 s = word 0` THEN
    w24 [`stuffer:int64`;
         `read (memory :> bytes64 (stuffer:int64)) s`;
         `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
         `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
         `read (memory :> bytes32(word_add (stuffer:int64) (word 32))) s`;
         `read (memory :> bytes8(word_add (stuffer:int64) (word 36))) s`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 15
  (* A NULL address of the type: the failure of s2n_stuffer_write_uint8 *)
  and null8 =
    FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                  check (is_cond o concl)) THEN
    ARM_STEPS_TAC ex (11--16) THEN finish
  and nonnull8 =
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[EQF_INTRO(ASSUME
        `~(bdata:int64 = word 0 /\ rc:int32 = word 0)`)] o
      check (is_cond o concl)) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `t:byte`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* Unread bytes: the error report *)
  ASM_CASES_TAC `wc:int32 = rc` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; preserve THEN init THEN run THEN branch THEN run THEN finish] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `wc:int32`)) THEN
  (* The type does not fit *)
  ASM_CASES_TAC `val(bsize:int32) < val(rc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    call8 THEN ARM_STEPS_TAC ex (11--16) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(rc:int32) + 1 <= val(bsize:int32) /\ val rc + 1 < 2 EXP 32 /\
    val(word_add rc (word 1):int32) = val rc + 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; VAL_WORD_1] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(rc:int32) + 4` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The type fits but the length does not *)
    SUBGOAL_THEN
     `~bit 1 (fl:byte) /\ val(bsize:int32) < (val(rc:int32) + 1) + 3`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    call8 THEN
    ASM_CASES_TAC `bdata:int64 = word 0 /\ rc:int32 = word 0` THENL
     [null8; ALL_TAC] THEN
    nonnull8 THEN call24 THEN ARM_STEPS_TAC ex (16--19) THEN finish;
    ALL_TAC] THEN
  (* Both fit *)
  SUBGOAL_THEN `~(val(bsize:int32) < (val(rc:int32) + 1) + 3) /\
                val rc + 4 <= 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  call8 THEN
  ASM_CASES_TAC `bdata:int64 = word 0 /\ rc:int32 = word 0` THENL
   [null8; ALL_TAC] THEN
  nonnull8 THEN call24 THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [(* A NULL data pointer of the blob: the failure of the second call *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                  check (is_cond o concl)) THEN
    ARM_STEPS_TAC ex (16--19) THEN finish;
    ALL_TAC] THEN
  (* The header written *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[EQF_INTRO(ASSUME `~(bdata:int64 = word 0)`)] o
    check (is_cond o concl)) THEN
  ARM_STEPS_TAC ex (16--19) THEN S2N_FINAL_TAC THEN
  REWRITE_TAC[S2N_HANDSHAKE_WRITE_HEADER_BYTELIST4] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_SIMP_TAC[CONS_11; S2N_HANDSHAKE_WRITE_HEADER_MAX] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
