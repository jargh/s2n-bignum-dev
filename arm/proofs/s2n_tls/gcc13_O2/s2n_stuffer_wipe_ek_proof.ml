(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_wipe_ek_spec.ml: the proof of the     *)
(* committed theorem (s2n_stuffer_wipe_proof.ml), with the error code        *)
(* carried as a fact of the precondition. The paths that report an error     *)
(* are those of the committed proof. The call of s2n_blob_validate is made   *)
(* by its EK variant, whose clause (result 0, code kept) is turned into a    *)
(* fact right after the call (S2N_SWK_RESOLVE_TAC); the stores of the        *)
(* stuffer and of the frame are in regions that the statement keeps apart    *)
(* from the thread-local block. For a data pointer that is not NULL and a    *)
(* high water mark that is not 0 the proof splits on the separation of the   *)
(* wiped region from the block, the condition of the clause of the           *)
(* statement: when it holds the code survives the memset call, and when it   *)
(* does not the clause holds because its condition is false.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WIPE_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_wipe"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a 32-bit value zero-extended to 64 bits has the same value, and   *)
(* the result of memset as a list of bytes (as in                            *)
(* s2n_stuffer_reserve_proof.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SWK_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_SWK_REPLICATE = prove
 (`!n (a:int64) (b:byte) s.
     (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = b)
     ==> read (memory :> bytelist(a,n)) s = REPLICATE n b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REPLICATE; READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; CONS_11] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0; WORD_ADD_0; READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                READ_ELEMENT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + 1 < SUC n <=> i < n`] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The clause of the EK variant of a callee that succeeded: its            *)
(* postcondition says read X0 s = word 0 ==> (the code is e0), and the       *)
(* result 0 is a fact too: the code as a fact of its own (the implication    *)
(* is not carried by the next step).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SWK_RESOLVE_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_imp c && can (find_term ((=) `e0:int32`)) (rand c)
      then (try ASSUME_TAC(MP th (find (fun t -> concl t = lhand c) ths))
            with Failure _ -> ALL_TAC)
      else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls on the paths, keyed by their entry addresses    *)
(* (memset with its length in the form word_zx hwm, after the zero          *)
(* extensions of the code are removed), and DRIVE_TAC, which alternates      *)
(* S2N_RUN_TAC with S2N_PC_TAC for the branches on the high water mark and  *)
(* the data pointer, up to the return.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SWK_RUN_TAC =
  let ex = S2N_STUFFER_WIPE_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let memset_call k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    ASSUME_TAC(ISPEC `hwm:int32` S2N_SWK_VAL_ZX) THEN
    S2N_CALL_TAC "memset" ex
     [`bdata:int64`; `word 0x77:int64`; `word_zx (hwm:int32):int64`;
      `read X30 s`] (k + 4) THEN
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_SWK_REPLICATE o
      CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV) o
      check (fun th -> is_forall(concl th))) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`; `e0:int32`] k THEN S2N_SWK_RESOLVE_TAC);
    layout "plt_memset", memset_call]);;

let S2N_SWK_DRIVE_TAC =
  let rec loop k =
    if k = 0 then ALL_TAC else
    S2N_SWK_RUN_TAC THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN loop (k - 1)) in
  loop 4;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the cursors as the two halves of the 64-bit zero       *)
(* stored, and the flags byte by bit-blasting.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SWK_FINAL_TAC =
  W(fun (asl,w) ->
    let l = mk_comb(`read (memory :> bytes64 (word_add stuffer (word 24)))`,
                    rand w) in
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      CONV_RULE(BINOP_CONV(BINOP2_CONV
        (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) WORD_REDUCE_CONV)) o
      GEN_REWRITE_RULE I [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
      check (fun th -> is_eq(concl th) && lhand(concl th) = l)))) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; REPLICATE] THEN
  TRY(CONV_TAC WORD_BLAST);;

(* The tactic: the NULL stuffer, then the high water mark and the data      *)
(* pointer, each path simulated from its entry and finished by the final     *)
(* tactic.                                                                   *)

let S2N_SWK_PREP_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_SWK_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `bdata:int64`; `hwm:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest);;

let S2N_SWK_PATH_TAC =
  S2N_SWK_PREP_TAC THEN S2N_SWK_DRIVE_TAC THEN S2N_SWK_FINAL_TAC;;

let S2N_SWK_MAIN_TAC =
  S2N_SWK_INTRO_TAC THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN S2N_SWK_PATH_TAC; ALL_TAC] THEN
  (* Otherwise, by the high water mark and the data pointer; the wipe of a
     region that is not empty is split by the separation from the block
     that the clause of the statement has as a condition *)
  ASM_CASES_TAC `hwm:int32 = word 0` THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(stuffer:int64 = word 0)`)) THENL
   [S2N_SWK_PATH_TAC; S2N_SWK_PATH_TAC; S2N_SWK_PATH_TAC;
    ASM_CASES_TAC
     `nonoverlapping_modulo (2 EXP 64) (val(bdata:int64),val(hwm:int32))
                            (val(tlsb:int64),libs2n_tls_size)` THEN
    S2N_SWK_PATH_TAC];;

let S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SWK_MAIN_TAC);;
