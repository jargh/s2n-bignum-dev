(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ccs_send_spec.ml: the call of                 *)
(* s2n_stuffer_write_uint8 for the stuffer handshake.io of the connection    *)
(* and the byte 1, and the sign of its result, for the byte fitting or not.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ccs_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CCS_SEND_GCC13_O2_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_ccs_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: one byte as a byte list; the stuffer of a connection that does    *)
(* not wrap around is not NULL.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CCS_SEND_BYTELIST1 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,1)) s = [read (memory :> bytes8 a) s]`,
  REWRITE_TAC[ONE; READ_COMPONENT_COMPOSE; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT]);;

let S2N_CCS_SEND_IO_NONZERO = prove
 (`!conn:int64.
     val conn + s2n_connection_size <= 2 EXP 64
     ==> ~(word_add conn (word s2n_connection__handshake__io) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                           DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `c + 4280 <= 18446744073709551616 ==> c + 1872 < 18446744073709551616`]
  THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CCS_SEND_GCC13_O2_EXEC in
  let wu = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_stuffer_write_uint8",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN
       (subst [s,`s:armstate`] `read (W1 :> bottom_16 :> bottom_8) s = word 1`)
       ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      wu [`word_add conn (word s2n_connection__handshake__io):int64`;
          `word 1:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
          `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
          `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_ccs_tls_change_cipher_spec; LENGTH; GSYM ONE;
              S2N_CCS_SEND_BYTELIST1; CONS_11] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CCS_SEND_IO_NONZERO) THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(bdata:int64 = word 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `~(b < w + 1) ==> ~(b = 0)`]; ALL_TAC]] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                              READ_ZEROTOP_32]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN CONV_TAC WORD_RULE);;
