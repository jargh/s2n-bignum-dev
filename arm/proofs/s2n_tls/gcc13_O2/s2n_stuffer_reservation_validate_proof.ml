(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_reservation_validate_spec.ml: the     *)
(* error reports for a NULL reservation and a NULL stuffer (which joins the  *)
(* code of a later one), the call of s2n_blob_validate (whose error cannot   *)
(* happen), and the three checks of the reserved bytes (ADDS and B.CS, CMP   *)
(* and B.HI, CMP and B.CC), whose error reports share their code.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reservation_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_reservation_validate"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions and a conversion that removes them; the *)
(* value of the length zero-extended; and the conditions of the branches:    *)
(* no carry out of a 32-bit ADDS, and CS after a 32-bit CMP.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESERVATION_VALIDATE_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_STUFFER_RESERVATION_VALIDATE_ZX_CONV =
  SIMP_CONV[S2N_STUFFER_RESERVATION_VALIDATE_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_STUFFER_RESERVATION_VALIDATE_VAL_ZX = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_STUFFER_RESERVATION_VALIDATE_CARRY = prove
 (`!a b:int32.
     (val a + val b = val(word_add a b)) <=> val a + val b < 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD_CASES; DIMINDEX_32] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC);;

let S2N_STUFFER_RESERVATION_VALIDATE_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof. The checks are split before the simulation, in the order of    *)
(* the code; each branch is resolved after the zero extensions are removed.  *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`st:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)])
  and zxpc ths =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct
        then ASSUME_TAC(CONV_RULE(RAND_CONV
               S2N_STUFFER_RESERVATION_VALIDATE_ZX_CONV) th)
        else NO_TAC)) THEN
    S2N_PC_TAC ths
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  let carry =
    zxpc[S2N_STUFFER_RESERVATION_VALIDATE_CARRY; NOT_LT] THEN run
  and hi = zxpc[S2N_WORD_HI_LEMMA] THEN run
  and cc = zxpc[S2N_STUFFER_RESERVATION_VALIDATE_CS; NOT_LE] THEN run in
  MAP_EVERY X_GEN_TAC [`reservation:int64`; `st:int64`; `rwc:int32`;
    `len:byte`; `rc:int32`; `wc:int32`; `pc:num`; `returnaddress:int64`;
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
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL reservation or a NULL stuffer: the error reports *)
  ASM_CASES_TAC `reservation:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(reservation:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `len:byte` S2N_STUFFER_RESERVATION_VALIDATE_VAL_ZX) THEN
  DISCH_TAC THEN
  (* rwc + len overflows *)
  ASM_CASES_TAC `2 EXP 32 <= val(len:byte) + val(rwc:int32)` THENL
   [SUBGOAL_THEN `val(wc:int32) < val(rwc:int32) + val(len:byte)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN preserve THEN run THEN carry THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (word_zx (len:byte):int32) rwc) = val(rwc:int32) + val len`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
    SUBGOAL_THEN `val(len:byte) + val(rwc:int32) = val rwc + val len`
    SUBST1_TAC THENL [ARITH_TAC; MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* rwc + len is more than wc *)
  ASM_CASES_TAC `val(wc:int32) < val(rwc:int32) + val(len:byte)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN run THEN carry THEN hi THEN finish; ALL_TAC] THEN
  (* rwc is less than rc, or the success *)
  ASM_CASES_TAC `val(rwc:int32) < val(rc:int32)` THEN
  ASM_REWRITE_TAC[] THEN
  preserve THEN run THEN carry THEN hi THEN cc THEN finish);;
