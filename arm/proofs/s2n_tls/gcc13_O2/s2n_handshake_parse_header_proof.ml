(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_parse_header_spec.ml: the error     *)
(* report for fewer than 4 bytes left, and otherwise the calls of            *)
(* s2n_stuffer_read_uint8 and s2n_stuffer_read_uint24, with the return of -1 *)
(* after the first one for a NULL data pointer of the blob.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_parse_header_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_parse_header"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the first byte and the other three of a list of four bytes in     *)
(* memory, and the condition HI after a CMP of a 32-bit value with 3.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_PARSE_HEADER_SPLIT = prove
 (`!(a:int64) t l s.
     read (memory :> bytelist(a,4)) s = CONS t l
     ==> read (memory :> bytes8 a) s = t /\
         read (memory :> bytelist(word_add a (word 1),3)) s = l`,
  REWRITE_TAC[ARITH_RULE `4 = SUC 3`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; CONS_11; BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_HANDSHAKE_PARSE_HEADER_HI3 = prove
 (`!a:int32.
     (&(val a) - &3:int = &(val(word_sub a (word 3))) /\
      ~(val(word_sub a (word 3)) = 0)) <=> 3 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The four bytes at the read cursor are split into the byte      *)
(* that s2n_stuffer_read_uint8 reads and the three bytes, at the address     *)
(* with the offset val rc + 1 (which NONOVERLAPPING_TAC can bound), that     *)
(* s2n_stuffer_read_uint24 reads. The case of a NULL data pointer of the     *)
(* blob is split after the call of s2n_stuffer_read_uint8.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and r24 = sim S2N_STUFFER_READ_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_HANDSHAKE_PARSE_HEADER_HI3]
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `message_type:int64`;
    `length:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `t:byte`; `n:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0) /\ ~(val(message_type:int64) = 0) /\
                ~(val(length:int64) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HANDSHAKE_PARSE_HEADER_SPLIT o
    check (fun th -> is_eq(concl th) &&
                     rhs(concl th) = `CONS (t:byte) (tls_uint 3 n)`)) THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 4` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than 4 bytes left: the error report *)
    SUBGOAL_THEN `~(3 < val(wc:int32) - val(rc:int32))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `3 < val(wc:int32) - val(rc:int32) /\
    val(word_add rc (word 1):int32) = val rc + 1 /\
    val rc + 1 <= val wc /\
    ~(val wc < val rc + 1) /\ ~(val wc < (val rc + 1) + 3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32; VAL_WORD_1] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add (word_add bdata (word(val(rc:int32)))) (word 1):int64 =
    word_add bdata (word(val rc + 1))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
  (* The call of s2n_stuffer_read_uint8 *)
  ARM_STEPS_TAC ex (1--8) THEN branch THEN ARM_STEPS_TAC ex (9--10) THEN
  r8 [`stuffer:int64`; `message_type:int64`; `bdata:int64`; `bsize:int32`;
      `rc:int32`; `wc:int32`; `t:byte`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] 11 THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(* A NULL data pointer of the blob: the return of -1 *)
    ARM_STEPS_TAC ex (12--16) THEN finish;
    ALL_TAC] THEN
  (* The call of s2n_stuffer_read_uint24 *)
  ARM_STEPS_TAC ex (12--15) THEN
  r24 [`stuffer:int64`; `length:int64`; `bdata:int64`; `bsize:int32`;
       `word_add (rc:int32) (word 1)`; `wc:int32`; `tls_uint 3 n`;
       `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
       `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 16 THEN
  ARM_STEPS_TAC ex (17--21) THEN
  S2N_FINAL_TAC THEN
  ASM_SIMP_TAC[TLS_NUM_TLS_UINT; MOD_LT;
               ARITH_RULE `256 EXP 3 = 2 EXP 24`] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
