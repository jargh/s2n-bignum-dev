(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_max_fragment_length_send_spec.ml: for each    *)
(* contract, the byte of the code from the bytes of the connection, its      *)
(* load into w1 (with the zero extensions of the byte argument removed), the *)
(* call of s2n_stuffer_write_uint8 (its success when the byte fits, and its  *)
(* error otherwise), and the sign of its result.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_max_fragment_length_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a byte of a region of memory with known contents, the byte        *)
(* argument through w1, and one byte as a list.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_MFLS_READ_BYTES8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_MFLS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_MFLS_ZX_CONV =
  SIMP_CONV[S2N_MFLS_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_MFLS_SUB8 = prove
 (`!m:byte.
     word_subword (word_subword (word_zx m:int32) (0,16):int16) (0,8) = m`,
  CONV_TAC WORD_BLAST);;

let S2N_MFLS_BYTELIST1 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,1)) s = [read (memory :> bytes8 a) s]`,
  REWRITE_TAC[ONE; READ_COMPONENT_COMPOSE; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The proof: the two contracts, each split on whether the byte fits (one    *)
(* case contradicts the precondition of the contract).                       *)
(* ------------------------------------------------------------------------- *)

let S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_EXEC in
  let w8 = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let body =
    SUBGOAL_THEN
     `~(val(conn:int64) = 0) /\ val(wc:int32) <= val(bsize:int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__negotiated_mfl_code:num`; `s0:armstate`]
           S2N_MFLS_READ_BYTES8) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN ARM_STEPS_TAC ex (1--7) THEN
    SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s7 = m` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC S2N_MFLS_ZX_CONV THEN
      REWRITE_TAC[S2N_MFLS_SUB8];
      ALL_TAC] THEN
    w8 [`out:int64`; `m:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
        `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] 8 THEN
    ARM_STEPS_TAC ex (9--11) THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[S2N_MFLS_BYTELIST1] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `m:byte = word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code))`
  THEN
  REWRITE_TAC[s2n_extension_send_send_contract_gcc13_O2;
              s2n_extension_send_send_error_contract_gcc13_O2;
              s2n_mfls_tls_max_fragment_length; LENGTH; GSYM ONE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
  body);;

(* ------------------------------------------------------------------------- *)
(* The extended contracts, for any location of the stuffer: the same proof   *)
(* (the byte of the code is read before the stuffer is written).             *)
(* ------------------------------------------------------------------------- *)

let S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_EXEC in
  let w8 = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let body =
    SUBGOAL_THEN
     `~(val(conn:int64) = 0) /\ val(wc:int32) <= val(bsize:int32)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                  `s2n_connection__negotiated_mfl_code:num`; `s0:armstate`]
           S2N_MFLS_READ_BYTES8) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN ARM_STEPS_TAC ex (1--7) THEN
    SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s7 = m` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                  READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC S2N_MFLS_ZX_CONV THEN
      REWRITE_TAC[S2N_MFLS_SUB8];
      ALL_TAC] THEN
    w8 [`out:int64`; `m:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
        `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] 8 THEN
    ARM_STEPS_TAC ex (9--11) THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[S2N_MFLS_BYTELIST1] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `m:byte = word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code))`
  THEN
  REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2;
              s2n_extension_send_send_error_xcontract_gcc13_O2;
              s2n_mfls_tls_max_fragment_length; LENGTH; GSYM ONE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
  body);;
