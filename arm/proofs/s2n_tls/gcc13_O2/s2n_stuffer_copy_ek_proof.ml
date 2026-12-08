(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_copy_ek_spec.ml: the proof of the     *)
(* committed theorem (s2n_stuffer_copy_proof.ml: the paths are split before  *)
(* the simulation and each is simulated by S2N_RUN_TAC), with the calls made *)
(* by the EK variants of the callees, and the error code carried (a fact of  *)
(* the precondition) across the calls and the stores of the cursors. The    *)
(* copy of the bytes keeps the code if they are apart from the thread-local  *)
(* block (the case split before the path of the copy); with a NULL data     *)
(* pointer, s2n_ensure_memmove_trace is simulated by MEMMOVE_NULL as in the  *)
(* committed proof (that path reports the error).                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_COPY_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_copy"; "s2n_ensure_memmove_trace"; "plt_tls_get_addr"];;

(* The result -1 is not 0 (the success clause of the variant is vacuous on   *)
(* the error paths)                                                          *)

let S2N_STUFFER_COPY_EK_NEG1 = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The error code after a call whose result is 0: the implication of the     *)
(* postcondition of the EK variant of the callee, resolved by the result     *)
(* (if its antecedent is among the assumptions)                              *)

let S2N_STUFFER_COPY_EK_KEEP_TAC : tactic =
  TRY(FIRST_X_ASSUM(fun th ->
    let a,c = dest_imp(concl th) in
    if not(is_eq c && rand c = `e0:int32`) then failwith "KEEP_TAC" else
    FIRST_ASSUM(fun th2 ->
      if concl th2 = a then ASSUME_TAC(MP th th2) else failwith "KEEP_TAC")));;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a 32-bit value zero-extended to 64 bits has the same value; the   *)
(* offset of the copy in the data, as the code computes it from the advanced *)
(* cursor (as in s2n_stuffer_raw_read_proof.ml); the address of the copy in  *)
(* data that does not wrap around is not NULL (as in                         *)
(* s2n_stuffer_erase_and_read_bytes_proof.ml); and the condition HI of a     *)
(* comparison of 32-bit values, also with a constant 0 (for len 0).          *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_COPY_EK_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_STUFFER_COPY_EK_CURSOR = prove
 (`!c n:int32.
     val c + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n c):int64) (word_zx n) = word(val c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_STUFFER_COPY_EK_HI = prove
 (`!a b:int32.
     (&(val a) - &(val b):int = &(val(word_sub a b)) /\
      ~(val(word_sub a b) = 0)) <=> val b < val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_STUFFER_COPY_EK_NONNULL = prove
 (`!(d:int64) (n:int32) (c:int32).
     ~(d = word 0) /\ val d + val n <= 2 EXP 64 /\ val c < val n
     ==> ~(word_add d (word(val c)) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `c:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(c:int32) MOD 2 EXP 64 = val c /\
                (val(d:int64) + val c) MOD 2 EXP 64 = val d + val c`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_STUFFER_COPY_EK_HI_0 = prove
 (`!y:int32. ~(&0 - &(val y):int = &(val(word_sub (word 0) y)) /\
               ~(val(word_sub (word 0) y) = 0))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word 0:int32`; `y:int32`] S2N_STUFFER_COPY_EK_HI) THEN
  REWRITE_TAC[VAL_WORD_0; LT] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MEMMOVE_NULL: s2n_ensure_memmove_trace with a NULL dst or src, from its   *)
(* code. Its theorem in s2n_ensure_memmove_trace_spec.ml has the range of    *)
(* dst in its frame on every path, which for a NULL data pointer of to       *)
(* would be a range at 0; on these paths it writes only the thread-local     *)
(* block (the error report) and its stack.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_COPY_EK_MEMMOVE_NULL = prove
 (`!dst src pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (dst = word 0 \/ src = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ensure_memmove_trace) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = dst /\ read X1 s = src /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_NULL)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  let ex = S2N_STUFFER_COPY_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let rec drive k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[VAL_EQ_0] THEN drive (k - 1)) in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    drive 3 THEN S2N_FINAL_TAC in
  MAP_EVERY X_GEN_TAC
   [`dst:int64`; `src:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASM_CASES_TAC `dst:int64 = word 0` THENL
   [ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `dst:int64 = word 0`))
    THEN path;
    ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(dst:int64 = word 0)`))
    THEN
    SUBGOAL_THEN `val(src:int64) = 0` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN
      UNDISCH_TAC `dst:int64 = word 0 \/ src:int64 = word 0` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    path]);;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path, with the calls on it keyed by their entry       *)
(* addresses (s2n_blob_validate for the stuffer in X0; s2n_stuffer_reserve_  *)
(* space for to, with len in W1; s2n_ensure_memmove_trace, by MEMMOVE_NULL   *)
(* on the paths with a NULL data pointer, null, and otherwise with its       *)
(* addresses first put in the forms of the statement), and S2N_PC_TAC for    *)
(* the branches, up to the return.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_COPY_EK_DRIVE_TAC null =
  let ex = S2N_STUFFER_COPY_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rs = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and mt = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and mn = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_STUFFER_COPY_EK_MEMMOVE_NULL) in
  let regfact k reg tm =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(reg,s),tm)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64; WORD_ZX_0] THEN
      ASM_SIMP_TAC[S2N_STUFFER_COPY_EK_CURSOR];
      ALL_TAC] in
  let normalize k reg =
    let l = mk_comb(reg,mk_var("s"^string_of_int(k-1),`:armstate`)) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then MP_TAC th THEN
           ASM_SIMP_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; VAL_EQ_0;
                        S2N_STUFFER_COPY_EK_CURSOR] THEN
           DISCH_TAC
      else NO_TAC) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`; `e0:int32`] k THEN S2N_STUFFER_COPY_EK_KEEP_TAC);
    layout "s2n_stuffer_reserve_space",
    (fun k -> regfact k `read W1:armstate->int32` `word_zx (x2:int64):int32`
              THEN
              rs [`to:int64`; `word_zx (x2:int64):int32`; `tsize:int32`;
                  `twc:int32`; `tfl:byte`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`; `e0:int32`] k THEN
              S2N_STUFFER_COPY_EK_KEEP_TAC);
    layout "s2n_ensure_memmove_trace",
    (fun k ->
       if null then
         mn [`read X0 s`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
             `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
       else
         normalize k `read X0:armstate->int64` THEN
         normalize k `read X1:armstate->int64` THEN
         normalize k `read X2:armstate->int64` THEN
         ASSUME_TAC(ISPEC `word_zx (x2:int64):int32`
                          S2N_STUFFER_COPY_EK_VAL_ZX) THEN
         mt [`read X0 s`; `read X1 s`; `read X2 s`; `x:num`; `pc:num`;
             `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] k THEN
         S2N_STUFFER_COPY_EK_KEEP_TAC)]) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_STUFFER_COPY_EK_HI;
                      S2N_STUFFER_COPY_EK_HI_0; BIT_WORD_ZX; DIMINDEX_8;
                      DIMINDEX_32; DIMINDEX_64; ARITH] THEN
           loop (k - 1)) in
  loop 8;;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  (* For len 0, the contents x of the empty range, from the case fact *)
  let x0 =
    FIRST_ASSUM(fun lth ->
      if concl lth = `word_zx (x2:int64):int32 = word 0` then
        FIRST_ASSUM(fun th ->
          if is_eq(concl th) && rand(concl th) = `x:num`
          then ASSUME_TAC(SYM(REWRITE_RULE
                 [lth; VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] th))
          else NO_TAC)
      else NO_TAC) in
  let path_gen null pre =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `len:int32` `x2:int64` THEN
    pre THEN S2N_STUFFER_COPY_EK_DRIVE_TAC null THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ADD_SYM; NOCARRY_WORD_SUB;
                VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[S2N_STUFFER_COPY_EK_NEG1] in
  let path = path_gen false ALL_TAC in
  MAP_EVERY X_GEN_TAC
   [`from:int64`; `to:int64`; `len:int32`; `fdata:int64`; `frc:int32`;
    `fwc:int32`; `x:num`; `tdata:int64`; `tsize:int32`; `twc:int32`;
    `thwm:int32`; `tfl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(from:int64 = word 0)`))
  THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(to:int64 = word 0)`))
  THEN
  (* Too few bytes left in from *)
  ASM_CASES_TAC `val(fwc:int32) < val(frc:int32) + val(len:int32)` THENL
   [SUBGOAL_THEN `val(word_sub (fwc:int32) frc) < val(len:int32)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      UNDISCH_TAC `val(fwc:int32) < val(frc:int32) + val(len:int32)` THEN
      UNDISCH_TAC `val(frc:int32) <= val(fwc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EQT_INTRO(ASSUME
      `val(fwc:int32) < val(frc:int32) + val(len:int32)`)] THEN
    path;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(word_sub (fwc:int32) frc) < val(len:int32)) /\
    val(frc:int32) + val(len:int32) < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    MP_TAC(ISPEC `fwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `~(val(fwc:int32) < val(frc:int32) + val(len:int32))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(val(fwc:int32) < val(frc:int32) + val(len:int32))`]
  THEN
  (* No room in to *)
  ASM_CASES_TAC `val(tsize:int32) < val(twc:int32) + val(len:int32)` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME
      `val(tsize:int32) < val(twc:int32) + val(len:int32)`)] THEN
    path;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(twc:int32) + val(len:int32) < 2 EXP 32`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `tsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `~(val(tsize:int32) < val(twc:int32) + val(len:int32))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME
   `~(val(tsize:int32) < val(twc:int32) + val(len:int32))`] THEN
  (* len 0, a NULL data pointer, or the copy *)
  ASM_CASES_TAC `len:int32 = word 0` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME `len:int32 = word 0`)] THEN
    ASM_CASES_TAC `fdata:int64 = word 0` THEN path_gen false x0;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(len:int32 = word 0)`] THEN
  ASM_CASES_TAC `tdata:int64 = word 0 \/ fdata:int64 = word 0` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME
      `tdata:int64 = word 0 \/ fdata:int64 = word 0`)] THEN
    ASM_CASES_TAC `fdata:int64 = word 0` THENL
     [path_gen true ALL_TAC;
      SUBGOAL_THEN `tdata:int64 = word 0` ASSUME_TAC THENL
       [UNDISCH_TAC `tdata:int64 = word 0 \/ fdata:int64 = word 0` THEN
        ASM_REWRITE_TAC[];
        path_gen true ALL_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  REWRITE_TAC[ASSUME `~(tdata:int64 = word 0)`;
              ASSUME `~(fdata:int64 = word 0)`] THEN
  (* The ranges of the copy, which are not at NULL *)
  SUBGOAL_THEN `val(frc:int32) + val(len:int32) <= val(fwc:int32) /\
                val(twc:int32) + val(len:int32) <= val(tsize:int32)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(val(tsize:int32) < val(twc:int32) + val(len:int32))`;
      `~(val(fwc:int32) < val(frc:int32) + val(len:int32))`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)) &&
    (is_neg(lhand(lhand(concl th)))) &&
    mem (rand(lhand(lhand(concl th))))
     [`fdata:int64 = word 0`; `tdata:int64 = word 0`]))) THEN
  REWRITE_TAC[ASSUME `~(tdata:int64 = word 0)`;
              ASSUME `~(fdata:int64 = word 0)`;
              ASSUME `val(frc:int32) + val(len:int32) <= val(fwc:int32)`;
              ASSUME `val(twc:int32) + val(len:int32) <= val(tsize:int32)`]
  THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add (tdata:int64) (word(val(twc:int32))) = word 0) /\
                ~(word_add (fdata:int64) (word(val(frc:int32))) = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_STUFFER_COPY_EK_NONNULL THENL
     [EXISTS_TAC `tsize:int32`; EXISTS_TAC `fwc:int32`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(len:int32 = word 0)`;
      `~(val(tsize:int32) < val(twc:int32) + val(len:int32))`;
      `~(val(fwc:int32) < val(frc:int32) + val(len:int32))`] THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `nonoverlapping (word_add (tdata:int64) (word(val(twc:int32))),
                    val(len:int32)) (tlsb:int64,libs2n_tls_size)` THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_const t &&
                                fst(dest_const t) = "nonoverlapping"))
           (concl th)
    then REWRITE_RULE[NONOVERLAPPING_CLAUSES] th else th) THEN
  path);;
