(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_vector_size_spec.ml: the call   *)
(* of s2n_stuffer_reservation_validate and the return of its error, or the   *)
(* size wc - rwc - len (two SUBs) and the call of                            *)
(* s2n_stuffer_write_reservation, with the sign of its result.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_vector_size"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them, and *)
(* the value of the size when the reserved bytes are before the write        *)
(* cursor.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_VECTOR_SIZE_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_STUFFER_WRITE_VECTOR_SIZE_ZX_CONV =
  SIMP_CONV[S2N_STUFFER_WRITE_VECTOR_SIZE_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_STUFFER_WRITE_VECTOR_SIZE_VAL = prove
 (`!(wc:int32) (rwc:int32) (len:byte).
     val rwc + val len <= val wc
     ==> val(word_sub (word_sub wc rwc) (word_zx len):int32) =
         val wc - val rwc - val len`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx (len:byte):int32) = val len` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub wc rwc:int32) = val wc - val rwc` ASSUME_TAC
  THENL [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
         COND_CASES_TAC THEN ASM_ARITH_TAC;
         ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof. The callees are used with the fields in the state of the call  *)
(* as their ghost values. A NULL data pointer of the blob is substituted     *)
(* before the call of s2n_stuffer_write_reservation.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let rv =
    sim S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wr = sim S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and zxconv = S2N_STUFFER_WRITE_VECTOR_SIZE_ZX_CONV in
  let stread = `read (memory :> bytes64 (reservation:int64)) s` in
  let field k =
    subst [stread,`st:int64`; mk_small_numeral k,`k:num`]
     `read (memory :> bytes32(word_add (st:int64) (word k))) s` in
  let rvcall k =
    rv [`reservation:int64`; stread;
        `read (memory :> bytes32 (word_add (reservation:int64) (word 8))) s`;
        `read (memory :> bytes8 (word_add (reservation:int64) (word 12))) s`;
        field 24; field 28; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let usize = `word_sub (word_sub wc rwc) (word_zx (len:byte)):int32` in
  let wrcall k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] (mk_eq(`read W1 s`,usize)))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC zxconv;
      ALL_TAC] THEN
    wr [`reservation:int64`; usize; `st:int64`; `rwc:int32`; `len:byte`;
        `read (memory :> bytes64 (st:int64)) s`;
        `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
        `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_stuffer_reservation_validate", rvcall;
    layout "s2n_stuffer_write_reservation", wrcall])
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0"
  and finish =
    S2N_FINAL_TAC THEN TRY(CONV_TAC zxconv) THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`reservation:int64`; `st:int64`; `rwc:int32`;
    `len:byte`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  (* The errors of s2n_stuffer_reservation_validate *)
  ASM_CASES_TAC `reservation:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `val(wc:int32) < val(rwc:int32) + val(len:byte) \/ val rwc < val(rc:int32)`
  THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  (* The call of s2n_stuffer_write_reservation *)
  SUBGOAL_THEN `val(rwc:int32) + val(len:byte) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(val(wc:int32) < val(rwc:int32) + val(len:byte) \/
                   val rwc < val(rc:int32))` THEN
    UNDISCH_TAC `val(wc:int32) <= val(hwm:int32)` THEN
    UNDISCH_TAC `val(hwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`wc:int32`; `rwc:int32`; `len:byte`]
    S2N_STUFFER_WRITE_VECTOR_SIZE_VAL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC
   `4 < val(len:byte) \/
    2 EXP (8 * val len) <= val(wc:int32) - val(rwc:int32) - val len`
  THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  ASM_CASES_TAC `~(len:byte = word 0) /\ bdata:int64 = word 0` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    preserve THEN run THEN finish;
    ASM_REWRITE_TAC[] THEN preserve THEN run THEN finish]);;
