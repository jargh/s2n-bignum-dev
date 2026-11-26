(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_mem_malloc_no_mlock_impl_spec.ml: the call of *)
(* malloc through the PLT with the contract of utils/alloc_contract.ml (by   *)
(* the tactics of utils/alloc_call.ml), the store of its result, and either  *)
(* the store of the size or the error report.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_malloc_no_mlock_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_mem_malloc_no_mlock_impl"; "plt_malloc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame of the function has several ranges of memory before the owned   *)
(* regions, while ALLOC_FRAME_IDEMPOT_RULE of utils/alloc_call.ml, which     *)
(* ALLOC_CALL_TAC and ALLOC_FINAL_STATE_TAC use, takes at most one. The      *)
(* version here takes any number of them (and any nesting of the components  *)
(* before them, which the simulation of the error reports leaves) and puts   *)
(* its theorems in the cache of ALLOC_FRAME_IDEMPOT_RULE, so the tactics     *)
(* of alloc_call.ml find them: |- F = R ,, MAYCHANGE (MAP f (CONS r1 ...))   *)
(* and |- F ,, F = F for the frame F of the goal.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_MEM_MALLOC_NO_MLOCK_IMPL_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_MEM_MALLOC_NO_MLOCK_IMPL_FRAME_IDEMPOT_RULE f in ALL_TAC);;

(* A 32-bit value zero-extended to 64 bits has the same value                *)

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and idem = S2N_MEM_MALLOC_NO_MLOCK_IMPL_IDEMPOT_TAC in
  let branch =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read PC s16`)) THEN
    ASM_REWRITE_TAC[VAL_WORD_0; VAL_EQ_0] THEN DISCH_TAC in
  MAP_EVERY X_GEN_TAC
   [`ptr:int64`; `requested:int32`; `allocated:int64`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h':H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `sk:num`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN
    LABEL_TAC "H_MALLOC" (REWRITE_RULE[malloc_contract] mc) THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN ALLOC_INIT_TAC `s0:armstate` THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_WARG_TAC `requested:int32` `x1:int64` THEN
  (* The call of malloc, with the size zero-extended *)
  SUBGOAL_THEN
   `(alloc:H->num->int64#H) h (val(word_zx(word_zx(x1:int64):int32):int64)) =
    p,h'`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_MEM_MALLOC_NO_MLOCK_IMPL_VAL_ZX]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--9) THEN ALLOC_PLT_TAC ex 9 THEN
  idem THEN
  ALLOC_CALL_TAC "H_MALLOC" ex
   [`h:H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   14 THEN
  ALLOC_RESULT_TAC
   `(alloc:H->num->int64#H) h (val(word_zx(x1:int64):int32)) = p,h'` THEN
  ARM_STEPS_TAC ex (15--16) THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN branch THENL
   [(* A NULL result: the error report *)
    S2N_ERROR_REPORT_TAC (ex,cs) 17 THEN ARM_STEPS_TAC ex (45--50) THEN
    idem THEN ALLOC_FINAL_STATE_TAC `s50:armstate` THEN ASM_SIMP_TAC[];
    (* The store of the size *)
    ARM_STEPS_TAC ex (17--22) THEN
    idem THEN ALLOC_FINAL_STATE_TAC `s22:armstate` THEN
    ASM_SIMP_TAC[WORD_ZX_ZX_32_64]]);;
