(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_basic_ccs_recv_spec.ml: the call of           *)
(* s2n_stuffer_read_uint8 for the stuffer handshake.io of the connection and *)
(* the byte at the top of the frame, for no byte left (its error), and       *)
(* otherwise for the byte read 1 or not (the error report for                *)
(* S2N_ERR_BAD_MESSAGE).                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_basic_ccs_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BASIC_CCS_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_basic_ccs_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the stuffer of a connection that does not wrap around is not      *)
(* NULL; the byte at the top of the 112 bytes below the entry SP             *)
(* (stackpointer + 112) is not at address 0; the byte read zero-extended.    *)
(* ------------------------------------------------------------------------- *)

let S2N_BCCSR_IO_NONZERO = prove
 (`!conn:int64.
     val conn + s2n_connection_size <= 2 EXP 64
     ==> ~(word_add conn (word s2n_connection__handshake__io) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                           DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `c + 4280 <= 18446744073709551616 ==> c + 1872 < 18446744073709551616`]
  THEN ARITH_TAC);;

let S2N_BCCSR_FRAME_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 112))
              ==> ~(word_add sp (word 111) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 112):int64)` THEN
  REWRITE_TAC[WORD_RULE `word_add sp (word 112):int64 =
                         word_add (word_add sp (word 111)) (word 1)`] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_BCCSR_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_BCCSR_ZX8 = prove
 (`(!x:byte. word_zx(word_zx x:int64):int32 = word_zx x) /\
   (!x:byte. word_zx x:int32 = word 1 <=> x = word 1)`,
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC S2N_BCCSR_ZX_ZX THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
                             DIMINDEX_8; DIMINDEX_32] THEN
    MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT;
      ARITH_RULE `x < 256 ==> x < 4294967296`]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_BASIC_CCS_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ru = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run bt = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8",
    (fun k ->
      ru [`word_add conn (word s2n_connection__handshake__io):int64`;
          `word_add stackpointer (word 111):int64`; `bdata:int64`;
          `bsize:int32`; `rc:int32`; `wc:int32`; bt; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)])
  and init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish =
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `b:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              S2N_CCS_TLS_CHANGE_CIPHER_SPEC_BYTE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BCCSR_IO_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BCCSR_FRAME_NONZERO) THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [(* No byte left (the byte at rc, which is not read, may be anywhere) *)
    init THEN
    run `read (memory :> bytes8(word_add bdata (word(val(rc:int32))))) s`
    THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `~(w < r + 1) /\ w <= b ==> ~(b = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(rc:int32) + 1 <= val(bsize:int32)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(val(wc:int32) < val(rc:int32) + 1)`;
      `val(wc:int32) <= val(bsize:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add bdata (word(val(rc:int32))),1)
                   (stackpointer:int64,112)`
  ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  (* The byte 1, or the error report *)
  ASM_CASES_TAC `b:byte = word 1` THEN ASM_REWRITE_TAC[] THEN
  init THEN run `b:byte` THEN
  TRY(S2N_PC_TAC[S2N_BCCSR_ZX8; WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
      run `b:byte`) THEN
  finish);;
