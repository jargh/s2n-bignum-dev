(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_renegotiation_recv_spec.ml: the call   *)
(* of s2n_handshake_is_renegotiation, the paths of the first handshake (the  *)
(* length byte read by s2n_stuffer_read_uint8, the cursors, the update of    *)
(* the flags) and of a renegotiation (s2n_in_unit_test, the flags and the    *)
(* length of the Finished message of the connection, s2n_stuffer_read_       *)
(* uint8, s2n_stuffer_raw_read and s2n_constant_time_equals), each with the  *)
(* error reports. The paths are split before the simulation, so that the     *)
(* branches after the calls resolve.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_renegotiation_recv"; "plt_tls_get_addr"];;

let S2N_CRR_IR =
  S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRR_UT = S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRR_RU8 = S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRR_RR = S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRR_CT = S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: an address of a region apart from the address 0 is not 0; the     *)
(* address of a field or of data inside a region that does not reach the end *)
(* of the address space is not 0; the bytes as 32-bit words that the code    *)
(* compares and tests; the sum of a cursor and a length.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CRR_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CRR_P_NONZERO = prove
 (`!(p:int64) n k.
     ~(p = word 0) /\ val p + n < 2 EXP 64 /\ k <= n
     ==> ~(word_add p (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val(p:int64) + k) MOD 2 EXP 64 =
                val p + k` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~(p:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC]);;

let S2N_CRR_ZX0 = prove
 (`!x:byte. (word_zx x:int32) = word 0 <=> x = word 0`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `word_zx:int32->byte`) THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; ARITH; WORD_ZX_0];
    SIMP_TAC[WORD_ZX_0]]);;

let S2N_CRR_ZXINJ = prove
 (`!x y:byte. (word_zx x:int32) = word_zx y <=> x = y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `word_zx:int32->byte`) THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; ARITH];
    SIMP_TAC[]]);;

let S2N_CRR_ZXV = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_CRR_ZXEQ = prove
 (`!x y:byte. val(word_sub (word_zx x:int32) (word_zx y)) = 0 <=> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `word_zx:int32->byte`) THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; ARITH];
    SIMP_TAC[]]);;

let S2N_CRR_ADDV1 = prove
 (`!rc:int32.
     val rc + 1 < 2 EXP 32 ==> val(word_add rc (word 1)) = val rc + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* the cursor after the length byte, as a word                             *)

let S2N_CRR_CUR1 = prove
 (`!rc wc:int32.
     val rc + 1 < 2 EXP 32
     ==> (wc = word_add rc (word 1) <=> val wc = val rc + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[S2N_CRR_ADDV1]);;

(* the cursor after the length byte and the vector, as a word              *)

let S2N_CRR_CURSOR = prove
 (`!rc wc:int32 u8:byte.
     val rc + 1 + val u8 < 2 EXP 32
     ==> (wc = word_add (word_add rc (word 1)) (word_zx u8) <=>
          val wc = val rc + 1 + val u8)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_add rc (word 1)) (word_zx(u8:byte):int32) =
                word(val rc + 1 + val u8)` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; WORD_ADD] THEN REWRITE_TAC[WORD_VAL] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `(val(rc:int32) + 1 + val(u8:byte)) MOD 2 EXP 32 =
                val rc + 1 + val u8` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  (* a 32-bit argument register of a call: the fact read Wn s = v at the   *)
  (* state of the call (S2N_SUBROUTINE_SIM_TAC does not derive it)         *)
  let wfact reg v k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(reg,s),v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN NO_TAC;
      ALL_TAC] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_handshake_is_renegotiation",
    (fun k -> sim S2N_CRR_IR [`conn:int64`; `rnb:byte`; `pc:num`;
                              `read X30 s`] k);
    layout "s2n_in_unit_test",
    (fun k -> sim S2N_CRR_UT [`ut:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_uint8",
    (fun k -> sim S2N_CRR_RU8
       [`stuffer:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
        `rc:int32`; `wc:int32`;
        `read (memory :> bytes8(word_add bdata (word(val(rc:int32))))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_stuffer_raw_read",
    (fun k -> wfact `read W1:armstate->int32` `word_zx(u8:byte):int32` k THEN
              sim S2N_CRR_RR
       [`stuffer:int64`; `word_zx(u8:byte):int32`; `bdata:int64`;
        `word_add rc (word 1):int32`; `wc:int32`; `fl:byte`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k);
    layout "s2n_constant_time_equals",
    (fun k -> wfact `read W2:armstate->int32` `word_zx(u8:byte):int32` k THEN
              sim S2N_CRR_CT
       [`word_add bdata (word(val(word_add rc (word 1):int32))):int64`;
        `word_add conn (word 1977):int64`; `word_zx(u8:byte):int32`;
        `la:byte list`; `lb:byte list`; `pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; S2N_CRR_ZX0;
               S2N_CRR_ZXINJ; S2N_CRR_ZXEQ; BIT_WORD_ZX; DIMINDEX_8;
               DIMINDEX_32; DIMINDEX_64; ARITH] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  (* the cursor rc + 1 does not wrap around (a byte is left)               *)
  let small =
    SUBGOAL_THEN `val(rc:int32) + 1 < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `~(val(wc:int32) < val(rc:int32) + 1)` THEN ARITH_TAC;
      ALL_TAC] in
  (* the facts for the call of s2n_stuffer_raw_read (the vector is taken)   *)
  let taken =
    small THEN
    SUBGOAL_THEN `val(word_add rc (word 1):int32) = val(rc:int32) + 1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CRR_ADDV1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_zx(flen:byte):int32) = val(flen:byte)`
    ASSUME_TAC THENL [REWRITE_TAC[S2N_CRR_ZXV]; ALL_TAC] THEN
    (* the test of the callee, with the sum associated as it computes it *)
    SUBGOAL_THEN
     `val(wc:int32) < (val(rc:int32) + 1) + val(flen:byte) <=>
      val wc < val rc + 1 + val flen`
    ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_add rc (word 1):int32) <= val(wc:int32)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(wc:int32) < val(rc:int32) + 1)` THEN ARITH_TAC;
      ALL_TAC] THEN
    (* the data pointer that the callee gives is not NULL, and the length *)
    (* of the comparison is not 0                                          *)
    SUBGOAL_THEN `~(word_add bdata (word(val(rc:int32) + 1)):int64 = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CRR_P_NONZERO THEN EXISTS_TAC `val(bsize:int32)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(wc:int32) < val(rc:int32) + 1)` THEN
      UNDISCH_TAC `val(wc:int32) <= val(bsize:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word_zx(flen:byte):int32 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[S2N_CRR_ZX0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  (* the word equation of the cursors that the code tests after the length *)
  (* byte (the first handshake)                                            *)
  let first_eq =
    SUBGOAL_THEN `wc:int32 = word_add rc (word 1)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`rc:int32`; `wc:int32`] S2N_CRR_CUR1) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        UNDISCH_TAC `val(wc:int32) = val(rc:int32) + 1` THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]
  and first_ne =
    SUBGOAL_THEN `~(wc:int32 = word_add rc (word 1))` ASSUME_TAC THENL
     [MP_TAC(SPECL [`rc:int32`; `wc:int32`] S2N_CRR_CUR1) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        UNDISCH_TAC `~(val(wc:int32) < val(rc:int32) + 1)` THEN
        UNDISCH_TAC `~(val(wc:int32) = val(rc:int32) + 1)` THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] in
  (* the word equation of the cursors that the code tests after the data   *)
  (* the bytes that are compared lie in the data of the stuffer and in the *)
  (* connection (the bound of their number, as <=, for the simulation)       *)
  let taken2 =
    SUBGOAL_THEN `val(rc:int32) + 1 + val(flen:byte) <= val(bsize:int32)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(val(wc:int32) < val(rc:int32) + 1 + val(flen:byte))` THEN
      UNDISCH_TAC `val(wc:int32) <= val(bsize:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(flen:byte) < 256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `flen:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] in
  let cur_eq =
    (* the equation val wc = ... rewrites the test of the callee into this *)
    SUBGOAL_THEN
     `~(val(rc:int32) + 1 + val(flen:byte) <
        (val rc + 1) + val flen)`
    ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `wc:int32 = word_add (word_add rc (word 1)) (word_zx(flen:byte))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`rc:int32`; `wc:int32`; `flen:byte`] S2N_CRR_CURSOR) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        UNDISCH_TAC
         `val(wc:int32) = val(rc:int32) + 1 + val(flen:byte)` THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]
  and cur_ne =
    SUBGOAL_THEN
     `~(wc:int32 = word_add (word_add rc (word 1)) (word_zx(flen:byte)))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`rc:int32`; `wc:int32`; `flen:byte`] S2N_CRR_CURSOR) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        UNDISCH_TAC
         `~(val(wc:int32) < val(rc:int32) + 1 + val(flen:byte))` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] in
  let path extra =
    extra THEN vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 6 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] in
  let p name extra = path extra in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `stuffer:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`; `w:int32`; `rnb:byte`;
    `flen:byte`; `ut:byte`; `u8:byte`; `la:byte list`; `lb:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  (* the pointer to the length byte in the frame is not NULL, and the data *)
  (* of the stuffer fit                                                    *)
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 64)) (word 63):int64 = word 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word_add (word_sub stackpointer (word 64)) (word 63):int64 =
      word_add (word_sub stackpointer (word 144)) (word 143)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CRR_NONZERO THEN EXISTS_TAC `144` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  split `bit 3 (rnb:byte)` THENL
   [(* a renegotiation *)
    split `bit 0 (ut:byte)` THENL
     [split `bit 3 (w:int32)` THENL
       [split `flen:byte = word 0` THENL
         [p "SAFETY" ALL_TAC;
          split `val(wc:int32) < val(rc:int32) + 1` THENL
           [p "OUT_OF_DATA" ALL_TAC;
            split `u8:byte = flen` THENL
             [split `val(wc:int32) < val(rc:int32) + 1 + val(flen:byte)` THENL
               [p "NULL" taken;
                split `la:byte list = lb` THENL
                 [split `val(wc:int32) = val(rc:int32) + 1 + val(flen:byte)`
                  THENL [p "R_OK" (taken THEN taken2 THEN cur_eq);
                         p "EXTRA" (taken THEN taken2 THEN cur_ne)];
                  p "DIFFERENT" (taken THEN taken2)]];
              p "BAD_LENGTH" ALL_TAC]]];
        p "NO_RENEGOTIATION" ALL_TAC];
      p "NOT_IN_UNIT_TEST" ALL_TAC];
    (* the first handshake *)
    split `val(wc:int32) < val(rc:int32) + 1` THENL
     [p "N_OUT_OF_DATA" ALL_TAC;
      split `val(wc:int32) = val(rc:int32) + 1` THENL
       [split `u8:byte = word 0` THENL
         [p "N_OK" (small THEN first_eq);
          p "NON_EMPTY_BYTE" (small THEN first_eq)];
        p "NON_EMPTY_DATA" (small THEN first_ne)]]]);;
