(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_is_complete_spec.ml: the NULL test, *)
(* then, split on the state machine, the inlined computation of the message  *)
(* type as in s2n_conn_get_current_message_type_proof.ml (the entry read     *)
(* from the bytes of tls13_handshakes or of the TLS 1.2 table), the load of  *)
(* the writer of that type from the table of message types (the address 24   *)
(* times the type plus 2 from the shifted adds, S2N_HIC_SM_ADDR, and the     *)
(* byte by TLS13_STATE_MACHINE_READ_GCC13_O2 or S2N_HIC_TLS12_SM_READ), and  *)
(* the branch on the writer being 'B', split on its value; in tls13_tables   *)
(* the writer is 'B' exactly for APPLICATION_DATA (S2N_HIC_TLS13_WRITER).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_is_complete"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas, the first three as in s2n_conn_get_current_message_type_proof.ml: *)
(* the sign extension of a small 32-bit value, the address of the entry of   *)
(* the table of handshakes, an entry of the TLS 1.2 table from its bytes,    *)
(* the address of the writer of a message type, the writer from the bytes    *)
(* of the TLS 1.2 table of message types, the writers 'B' in                 *)
(* tls13_state_machine, the comparison of the byte with 'B' and the bit      *)
(* extracted by UBFX.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HIC_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_HIC_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_HIC_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_HIC_TLS12_READ = prove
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

let S2N_HIC_SM_ADDR = prove
 (`!b:int64 e.
     e < 2 EXP 32
     ==> word_add
          (word_add b (word_shl (word_add (word_zx (word e:int32))
                                  (word_shl (word_zx (word e:int32)) 1)) 3))
          (word 2) =
         word_add b (word(24 * e + 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word e:int32):int64 = word e` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_HIC_TLS12_SM_READ = prove
 (`!(m:(S,int64->byte)component) s b sm12 i.
     read (m :> bytes(b,504)) s = sm12 /\ i < 21
     ==> read (m :> bytes8(word_add b (word(24 * i + 2)))) s =
         word(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES8_WBYTES;
              s2n_handshake_is_complete_tls12_writer_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `504`;
                 `sm12:num`; `24 * i + 2`; `s:S`]
          (INST_TYPE [`:8`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_HIC_TLS13_WRITER = prove
 (`!e. e < 21 ==> (tls13_sm_writer_gcc13_O2 e = 66 <=> e = APPLICATION_DATA)`,
  CONV_TAC(EXPAND_CASES_CONV THENC TLS13_TABLES_CONV_GCC13_O2));;

let S2N_HIC_BYTE_CMP = prove
 (`!w. w < 256
       ==> (val(word_sub
                 (word_zx (word_zx (word_zx (word w:byte):int32):int64))
                 (word 66):int32) = 0 <=> w = 66)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `w < 256 ==> w < 4294967296 /\ w < 18446744073709551616`]);;

let S2N_HIC_FLAG = prove
 (`!fl:int32. word_subword (word_zx fl:int64) (20,1):int64 =
              if bit 20 fl then word 1 else word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN;
    DIMINDEX_32; DIMINDEX_64; BIT_VAL] THEN
  SUBGOAL_THEN `val(fl:int32) MOD 2 EXP 64 = val fl` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `fl:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM NOT_ODD; ODD_MOD] THEN
  MP_TAC(ARITH_RULE `(val(fl:int32) DIV 1048576) MOD 2 < 2`) THEN
  ARITH_TAC);;

(* The flag Z of the comparison of the byte w with 'B' at the state k, as    *)
(* w = 66, from the bound w < 256 in the assumptions.                        *)

let S2N_HIC_ZF_TAC k =
  let zf = mk_comb(`read ZF`,mk_var("s"^string_of_int k,`:armstate`)) in
  FIRST_ASSUM(fun bth ->
    if concl bth = `w < 256` then
      FIRST_X_ASSUM(fun th ->
        if is_iff(concl th) && lhand(concl th) = zf
        then ASSUME_TAC(REWRITE_RULE[MATCH_MP S2N_HIC_BYTE_CMP bth] th)
        else NO_TAC)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL connection, and otherwise the two state machines,     *)
(* each split on the writer of the current message being 'B'.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_EXEC in
  (* The load of the writer w at the state 19, the branch on w = 66 and the  *)
  (* two returns, for the postcondition stated with w = 66                   *)
  let writer_tac =
    ARM_STEPS_TAC ex (20--21) THEN S2N_HIC_ZF_TAC 21 THEN
    ASM_CASES_TAC `w = 66` THEN ASM_REWRITE_TAC[] THENL
     [ARM_STEPS_TAC ex (22--23) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[];
      ARM_STEPS_TAC ex (22--25) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[S2N_HIC_FLAG]] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `sm:int32`; `htype:int32`;
    `mn:int32`; `hs12:num`; `sm12:num`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL conn: the result 0 *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `sm:int32 = word 2` THEN
  ASM_REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2] THENL
   [(* TLS 1.3: tls13_handshakes and tls13_state_machine *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (6--8) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (9--16) THEN
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_tls13_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s16 =
      word(EL (val mn) (tls13_handshake_row_gcc13_O2 (val htype)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_HIC_ADDR] THEN
      MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(htype:int32)))
      < 21`
    MP_TAC THENL
     [MP_TAC(SPEC `val(htype:int32)` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
      REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
      DISCH_THEN(MP_TAC o SPEC `val(mn:int32)`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `e = EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(htype:int32)))`
    THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex (17--19) THEN
    SUBGOAL_THEN
     `read (memory :> bytes8
       (word_add
         (word_add (word_add (word pc) (word data_tls13_state_machine))
           (word_shl (word_add (word_zx (word e:int32))
                               (word_shl (word_zx (word e:int32)) 1)) 3))
         (word 2))) s19 =
      word(tls13_sm_writer_gcc13_O2 e)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `e < 2 EXP 32` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_HIC_SM_ADDR]] THEN
      MP_TAC(ISPECL
       [`memory`; `s19:armstate`;
        `word_add (word pc) (word data_tls13_state_machine):int64`;
        `pc:num`; `e:num`] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `e:num` TLS13_SM_BOUNDS_GCC13_O2) THEN
    ABBREV_TAC `w = tls13_sm_writer_gcc13_O2 e` THEN STRIP_TAC THEN
    (* APPLICATION_DATA, e = 20, is the writer 'B', w = 66 *)
    MP_TAC(SPEC `e:num` S2N_HIC_TLS13_WRITER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    writer_tac;
    (* TLS 1.2: handshakes and state_machine *)
    SUBGOAL_THEN
     `~(val(word_sub (word_zx (word_zx (sm:int32):int64):int32) (word 2)) =
        0)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (6--9) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (10--16) THEN
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s16 =
      word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_HIC_ADDR] THEN
      MATCH_MP_TAC S2N_HIC_TLS12_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val(htype:int32))
        (val(mn:int32)) < 21`
    MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `x <= 20 ==> x < 21`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `e = s2n_conn_tls12_handshake_entry_gcc13_O2 hs12
                      (val(htype:int32)) (val(mn:int32))` THEN
    DISCH_TAC THEN
    ARM_STEPS_TAC ex (17--19) THEN
    SUBGOAL_THEN
     `read (memory :> bytes8
       (word_add
         (word_add (word_add (word pc) (word data_state_machine))
           (word_shl (word_add (word_zx (word e:int32))
                               (word_shl (word_zx (word e:int32)) 1)) 3))
         (word 2))) s19 =
      word(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `e < 2 EXP 32` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_HIC_SM_ADDR]] THEN
      MATCH_MP_TAC S2N_HIC_TLS12_SM_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e < 256`
    MP_TAC THENL
     [REWRITE_TAC[s2n_handshake_is_complete_tls12_writer_gcc13_O2] THEN
      MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 8 ==> x < 256`) THEN
      REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    ABBREV_TAC
     `w = s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e` THEN
    DISCH_TAC THEN writer_tac]);;
