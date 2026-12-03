(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_key_schedule_update_spec.ml: split on   *)
(* the NULL test, on the protocol version (above 33 or not) and on the mode  *)
(* (0 or 1, substituted). The paths up to TLS 1.2 are simulated as usual.    *)
(* For TLS 1.3 the stack pointer is the bottom of the frame (by              *)
(* WORD_FORALL_OFFSET_TAC 32) and the frame of the goal ends with the        *)
(* regions ws of the key schedule, as the frames of utils/alloc_call.ml end  *)
(* with the owned regions: its tactics rebase the frame of the goal at the   *)
(* call (ALLOC_REBASE_TAC) and carry the facts across it                     *)
(* (ALLOC_CALL_UPDATE_TAC). P at the call and Q r at the end come from the   *)
(* frames since the start and since the call, which only change registers    *)
(* and the frame of the function, by the hypotheses that they are kept.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_key_schedule_update"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, the     *)
(* condition HI after a CMP with 33 (as in                                   *)
(* s2n_extension_send_if_tls13_connection_proof.ml), the two modes, the      *)
(* entries of the table are not NULL, and the stack below the frame: its     *)
(* size is at most 2 EXP 64, the frame is apart from the window of the key   *)
(* schedule, and the window and the frame are apart from what the whole      *)
(* stack is apart from.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_TKSU_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_TKSU_MODE_CASES = prove
 (`!x:int32. val x <= 1 ==> x = word 0 \/ x = word 1`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_TKSU_KS_NONZERO = prove
 (`!pc. pc + libs2n_size <= 2 EXP 64
        ==> ~(val(word(pc + s2n_server_key_schedule):int64) = 0) /\
            ~(val(word(pc + s2n_client_key_schedule):int64) = 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `pc + s2n_server_key_schedule < 2 EXP 64 /\
                pc + s2n_client_key_schedule < 2 EXP 64`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN ARITH_TAC);;

let S2N_TKSU_STACK_FACTS = prove
 (`!(sp:int64) n p l (nl:(int64#num)list) (ws:(int64#num)list).
     nonoverlapping (word_sub sp (word n),n + 32) (p,l) /\ ~(l = 0) /\
     ALL (nonoverlapping (word_sub sp (word n),n + 32)) nl /\
     ALL (nonoverlapping (word_sub sp (word n),n + 32)) ws
     ==> n + 32 <= 2 EXP 64 /\
         nonoverlapping (sp,32) (word_sub sp (word n),n) /\
         nonoverlapping (word_sub sp (word n),n) (p,l) /\
         ALL (nonoverlapping (word_sub sp (word n),n)) nl /\
         ALL (nonoverlapping (sp,32)) ws`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `n:num`; `32`] ALLOC_STACK_CONTAINED) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `n + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [ASM_CASES_TAC `n + 32 = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
    MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word n):int64)`;
                   `n + 32`; `val(p:int64)`; `l:num`]
                  NONOVERLAPPING_IMP_SMALL_2) THEN
    ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALLOC_STACK_DISJOINT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub sp (word n):int64,n + 32)` THEN
    ASM_MESON_TAC[NONOVERLAPPING_SYM];
    UNDISCH_TAC `ALL (nonoverlapping (word_sub sp (word n),n + 32))
                     (nl:(int64#num)list)`;
    UNDISCH_TAC `ALL (nonoverlapping (word_sub sp (word n),n + 32))
                     (ws:(int64#num)list)`] THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word n):int64,n + 32)` THEN
  ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Frames that end with the regions ws, for the tactics of                   *)
(* utils/alloc_call.ml: FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE and IDEMPOT_TAC *)
(* are copies of the helpers of s2n_array_init_proof.ml (S2N_AI_), for a     *)
(* frame of the goal that keeps MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI    *)
(* folded; IDEMPOT_TAC puts the theorem F ,, F = F for the frame F of the    *)
(* goal in the cache that ALLOC_REBASE_TAC uses.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_FRAME_SPLIT_CONV =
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

let S2N_TKSU_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_TKSU_FRAME_SPLIT_CONV tm in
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

let S2N_TKSU_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_TKSU_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* KEEP_TAC kth sb sv: J sv from J sb, the frame since sb (which only        *)
(* changes registers and the frame of the function) and the hypothesis kth   *)
(* that J is kept, which KEPT_THM finds for J = P.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_KEPT_PTH = prove
 (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_TKSU_KEEP_TAC kth sb sv =
  let kth2 = SPECL [sb; sv]
    (REWRITE_RULE[s2n_key_schedule_update_kept_gcc13_O2] kth) in
  MP_TAC kth2 THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_TKSU_KEPT_PTH o
                  check (is_frame_between sb sv)) THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add (x:int64) (word 32))
                                      (word 32) = x`;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ETA_AX] THEN
      CONV_TAC S2N_STACK_ADDR_CONV THEN SUBSUMED_MAYCHANGE_TAC];
    DISCH_TAC];;

let S2N_TKSU_KEPT_THM jt asl =
  snd(find (fun (_,th) -> match concl th with
     Comb(Comb(Const("s2n_key_schedule_update_kept_gcc13_O2",_),_),p) ->
       p = jt
   | _ -> false) asl);;

(* ------------------------------------------------------------------------- *)
(* The call of the key schedule, from state k - 1 at its entry to state k    *)
(* after its return (as the calls of ALLOC_CALL_TAC): P at the call, the     *)
(* contract for the return address and the stack pointer of the call, the    *)
(* rebase of the frame of the goal, the facts carried across the call, and   *)
(* the result as word_zx ksr for the abbreviation ksr of x0.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_KS_TAC k =
  let ex = S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_EXEC in
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let is_q th = match concl th with
      Comb(Comb(Var("Q",_),_),s) -> s = sv' | _ -> false in
  W(fun (asl,w) ->
    S2N_TKSU_KEEP_TAC (S2N_TKSU_KEPT_THM `P:armstate->bool` asl)
      `s0:armstate` sv) THEN
  S2N_TKSU_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> match strip_comb(concl th) with
         (Const("s2n_key_schedule_contract_gcc13_O2",_),_) -> true
       | _ -> false) asl) in
    let th1 = REWRITE_RULE[s2n_key_schedule_contract_gcc13_O2] cth in
    let ra = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) = mk_comb(`read X30`, sv)) asl))) in
    let th2 = SPECL [ra; `stackpointer:int64`] th1 in
    let th3 = MP th2 (CONJ (ASSUME `aligned 16 (stackpointer:int64)`)
      (ASSUME `ALL (nonoverlapping (word_sub stackpointer (word n),n))
                   (nl:(int64#num)list)`)) in
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
             SOME_FLAGS; MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
             MODIFIABLE_UPPER_SIMD_REGS] th3)) THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    FAIL_TAC "S2N_TKSU_KS_TAC: precondition";
    ALL_TAC] THEN
  X_GEN_TAC sv' THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  ALLOC_REBASE_TAC sv sv' THEN
  ALLOC_CALL_UPDATE_TAC ex sv sv' THEN
  ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
  DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o check is_q) THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  DISCH_TAC THEN
  ABBREV_TAC(mk_eq(`ksr:int64`,mk_comb(`read X0`,sv')));;

(* ------------------------------------------------------------------------- *)
(* The end of a TLS 1.3 path: Q r at the final state (KEEP_TAC), then the    *)
(* frame from the frame since the call, as ALLOC_FINAL_STATE_TAC does (with  *)
(* no snapshot), and the postcondition with the witness r.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_FINAL13_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let qk = snd(find (fun (_,th) -> is_forall(concl th) &&
         (match snd(dest_forall(concl th)) with
            Comb(Comb(Const("s2n_key_schedule_update_kept_gcc13_O2",_),_),_)
              -> true
          | _ -> false)) asl) in
    let qth = snd(find (fun (_,th) -> match concl th with
         Comb(Comb(Var("Q",_),_),_) -> true | _ -> false) asl) in
    let r = rand(rator(concl qth)) and sb = rand(concl qth) in
    S2N_TKSU_KEEP_TAC (SPEC r qk) sb sv THEN
    S2N_TKSU_IDEMPOT_TAC THEN
    GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    W(fun (asl,w) ->
      let fsv = rand w in
      let f = rator(rator fsv) and sb = rand(rator fsv) in
      let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
      let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
      let t = rator(rator(concl tr_th)) in
      let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                          ALLOC_SUBSUMED_TAC idem_th) in
      CONJ_TAC THENL
       [ALL_TAC;
        ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)])
    THEN REPEAT CONJ_TAC THEN TRY(EXISTS_TAC r) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The paths. INTRO_TAC introduces the rest of the variables and splits the  *)
(* hypotheses; PREP_TAC the preserved registers and the start; the calls are *)
(* s2n_calculate_stacktrace, s2n_connection_get_protocol_version (with the   *)
(* mode md) and the key schedules; END_TAC ends the paths up to TLS 1.2.     *)
(* For TLS 1.3, INTRO13_TAC keeps MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI  *)
(* folded and adds the facts about the stack, the nonzero entries and the    *)
(* address of the second entry as a numeral; PREP13_TAC uses the versions of *)
(* the preserving tactics for frames with regions; RESULT_TAC splits on the  *)
(* result of the key schedule and ends the path.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_TKSU_INTRO_TAC rw =
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC rw THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_TKSU_PREP_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_TKSU_CALLS md =
  let ex = S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and gpv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_connection_get_protocol_version",
   (fun k -> gpv [`conn:int64`; `actual:byte`; md; `cv:byte`; `sv:byte`;
                  `pc:num`; `read X30 s`] k);
   layout "s2n_server_key_schedule", S2N_TKSU_KS_TAC;
   layout "s2n_client_key_schedule", S2N_TKSU_KS_TAC];;

let S2N_TKSU_RUN_TAC md =
  S2N_RUN_TAC
   (S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_EXEC, S2N_TKSU_CALLS md);;

let S2N_TKSU_VERSION_TAC =
  S2N_PC_TAC [WORD_ZX_ZX_32_64; S2N_TKSU_ZX; S2N_TKSU_HI];;

let S2N_TKSU_END_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_TKSU_INTRO13_TAC =
  S2N_TKSU_INTRO_TAC[ALL] THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `n:num`; `word pc:int64`;
                `libs2n_size:num`; `nl:(int64#num)list`;
                `ws:(int64#num)list`] S2N_TKSU_STACK_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; STRIP_TAC] THEN
  MP_TAC(SPEC `pc:num` S2N_TKSU_KS_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV);;

let S2N_TKSU_PREP13_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_TKSU_RESULT_TAC md =
  ASM_CASES_TAC `val(word_zx (ksr:int64):int32) = 0` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[VAL_EQ_0]) THEN
  S2N_PC_TAC [] THEN S2N_TKSU_RUN_TAC md THEN S2N_TKSU_FINAL13_TAC;;

let S2N_TKSU_PATH13_TAC md =
  S2N_TKSU_PREP13_TAC THEN S2N_TKSU_RUN_TAC md THEN S2N_TKSU_VERSION_TAC THEN
  S2N_TKSU_RUN_TAC md THEN S2N_TKSU_RESULT_TAC md;;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let intro =
    S2N_TKSU_INTRO_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
  and md = `mode:int32` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `n:num`; `nl:(int64#num)list`;
    `ws:(int64#num)list`; `P:armstate->bool`; `Q:int32->armstate->bool`;
    `pc:num`; `returnaddress:int64`] THEN
  (* A NULL conn: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [intro THEN S2N_TKSU_PREP_TAC THEN S2N_TKSU_RUN_TAC md THEN
    S2N_TKSU_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)`
  THEN ASM_REWRITE_TAC[] THENL
   [(* TLS 1.3: the key schedule of the mode *)
    WORD_FORALL_OFFSET_TAC 32 THEN REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
    S2N_TKSU_INTRO13_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP S2N_TKSU_MODE_CASES) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WORD_RED_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THENL
     [S2N_TKSU_PATH13_TAC `word 0:int32`;
      S2N_TKSU_PATH13_TAC `word 1:int32`];
    (* Up to TLS 1.2: the result 0 *)
    intro THEN S2N_TKSU_PREP_TAC THEN S2N_TKSU_RUN_TAC md THEN
    S2N_TKSU_VERSION_TAC THEN S2N_TKSU_RUN_TAC md THEN S2N_TKSU_END_TAC]);;
