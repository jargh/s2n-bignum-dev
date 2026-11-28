(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_hello_retry_message_spec.ml: the NULL      *)
(* test, the call of s2n_handshake_validate (by its theorem, for a handshake *)
(* that is not NULL), and the inlined computation of the message type as in  *)
(* s2n_conn_get_current_message_type_proof.ml: the choice of the table by    *)
(* CSEL, split on the state machine, and the load of the entry (LDRSW of the *)
(* message number), read from the bytes of the table by                      *)
(* TLS13_HANDSHAKES_READ_GCC13_O2 or S2N_IHRM_TLS12_READ; then the           *)
(* comparison with HELLO_RETRY_MSG.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_is_hello_retry_message"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas (those of s2n_conn_get_current_message_type_proof.ml): the sign    *)
(* extension of a small 32-bit value, the address of the entry, an entry of  *)
(* the TLS 1.2 table from its bytes; the bound of the message types and the  *)
(* result of the CMP and CSET.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IHRM_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_IHRM_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_IHRM_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_IHRM_TLS12_READ = prove
 (`!(m:(S,int64->byte)component) s b hs t k.
     read (m :> bytes(b,32768)) s = hs /\ t < 256 /\ k < 32
     ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
         word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES32_WBYTES; s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`; `hs:num`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_IHRM_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_IHRM_RESULT = prove
 (`!e. e < 2 EXP 32
       ==> word_zx (if ~(val(word_sub (word_zx (word_zx (word e:int32):int64))
                                      (word 18):int32) = 0)
                    then word 0 else word 1:int32):int64 =
           (if e = 18 then word 1 else word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `word e:int32 = word 18 <=> e = 18` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;

(* Rewrite the assumption tm = t with ths (and only that assumption).        *)

let S2N_IHRM_ASSUM_RULE_TAC tm ths =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = tm
    then ASSUME_TAC(REWRITE_RULE ths th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL connection, and otherwise the call of                 *)
(* s2n_handshake_validate (with conn + s2n_connection__handshake not NULL)   *)
(* and the two tables.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_EXEC in
  let validate = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_HANDSHAKE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL conn: the result 0 *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The handshake, conn + s2n_connection__handshake, is not NULL *)
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\
                ~(word_add conn (word s2n_connection__handshake):int64 =
                  word 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN
     `(val(conn:int64) + s2n_connection__handshake MOD 2 EXP 64) MOD
      2 EXP 64 = val conn + s2n_connection__handshake`
    SUBST1_TAC THENL
     [CONV_TAC(LAND_CONV(LAND_CONV(RAND_CONV NUM_REDUCE_CONV))) THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--7) THEN
  validate [`word_add conn (word s2n_connection__handshake):int64`;
            `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
            `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 8 THEN
  ARM_STEPS_TAC ex (9--11) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (12--16) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (17--21) THEN
  (* The table by the state machine, and the entry *)
  ASM_CASES_TAC `sm:int32 = word 2` THEN
  FIRST_ASSUM(fun cth ->
    if concl cth = `sm:int32 = word 2` || concl cth = `~(sm:int32 = word 2)`
    then S2N_IHRM_ASSUM_RULE_TAC `read X2 s21`
          [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; cth]
    else NO_TAC) THENL
   [(* TLS 1.3: tls13_handshakes *)
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_tls13_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s21 =
      word(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_IHRM_ADDR; s2n_conn_message_type_gcc13_O2] THEN
      MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    (* TLS 1.2: handshakes *)
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s21 =
      word(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_IHRM_ADDR; s2n_conn_message_type_gcc13_O2] THEN
      MATCH_MP_TAC S2N_IHRM_TLS12_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC]] THEN
  (* The comparison with HELLO_RETRY_MSG and the return *)
  ARM_STEPS_TAC ex (22--26) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IHRM_RESULT THEN
  MATCH_MP_TAC S2N_IHRM_TYPE_BOUND THEN ASM_REWRITE_TAC[]);;
