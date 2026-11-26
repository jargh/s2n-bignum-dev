(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_mem_free_no_mlock_impl_spec.ml: the call of   *)
(* free through the PLT with the contract of utils/alloc_contract.ml (by the *)
(* tactics of utils/alloc_call.ml). The snapshot of the allocator records    *)
(* the blocks that stay live, so it is made by hand rather than with         *)
(* ALLOC_INIT_TAC, which records all the live blocks.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_free_no_mlock_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_mem_free_no_mlock_impl"; "plt_free"];;

(* The live blocks after free h p, and that they are in the owned regions    *)

let S2N_MEM_FREE_NO_MLOCK_IMPL_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h) /\
         ALL (\b. EX (contained b) regions) (live(free h p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (free (h:H) (p:int64)) =
    FILTER (\(q,n). ~(q = p)) (live h)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o REWRITE_RULE[allocator_model]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ALL_FILTER] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
        `ALL (\b. EX (contained b) (regions:(int64#num)list))
             (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L          *)

let S2N_MEM_FREE_NO_MLOCK_IMPL_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    ASSUME_TAC(PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath))
     gl;;

let S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`ptr:int64`; `h:H`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN
    LABEL_TAC "H_FREE" (REWRITE_RULE[free_contract] fc) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The snapshot of the blocks that stay live *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `ptr:int64`]
               S2N_MEM_FREE_NO_MLOCK_IMPL_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  S2N_MEM_FREE_NO_MLOCK_IMPL_SNAPSHOT_TAC `s0:armstate` THEN
  (* The call of free *)
  ARM_STEPS_TAC ex (1--3) THEN ALLOC_PLT_TAC ex 3 THEN
  ALLOC_CALL_TAC "H_FREE" ex
   [`h:H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   8 THEN
  ARM_STEPS_TAC ex (9--11) THEN
  ALLOC_FINAL_STATE_TAC `s11:armstate` THEN ASM_REWRITE_TAC[]);;
