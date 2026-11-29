(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_array_init_spec.ml. A NULL array is the error *)
(* report; otherwise the code zeroes the struct and stores the element size, *)
(* and calls s2n_array_enlarge with capacity 0, through ENLARGE_EMPTY, the   *)
(* theorem of s2n_array_enlarge_spec.ml for an empty array and capacity 0,   *)
(* whose release path leaves the blob zeroed and the allocator in state h.   *)
(* The zeroed 64-bit words that the stores leave are split into the fields   *)
(* that s2n_array_enlarge reads before the store of the element size         *)
(* overwrites part of one (SPLIT_TAC).                                       *)
(*                                                                           *)
(* The call is made by SUB_TAC, the adaptation in s2n_realloc_proof.ml and   *)
(* s2n_stuffer_resize_proof.ml of the tactics of utils/alloc_call.ml (copied *)
(* here with the prefix S2N_AI_, from s2n_array_enlarge_proof.ml, without    *)
(* the case of writes inside a live block, which this code does not make).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ARRAY_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_array_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_realloc_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,         *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC, SIDE_TAC and     *)
(* SUB_TAC are copies of the helpers of s2n_array_enlarge_proof.ml;          *)
(* FINAL_STATE_TAC is ALLOC_FINAL_STATE_TAC after IDEMPOT_TAC).              *)
(* ------------------------------------------------------------------------- *)

let S2N_AI_FRAME_SPLIT_CONV =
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

let S2N_AI_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_AI_FRAME_SPLIT_CONV tm in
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

let S2N_AI_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_AI_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_AI_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_AI_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;


(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_AI_SNAPSHOT_TAC sv =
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
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_AI_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_AI_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_AI_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_AI_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_AI_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_AI_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_AI_FINAL_STATE_TAC sv =
  S2N_AI_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the live blocks are not at address 0 (FILTER_NONZERO, with        *)
(* MODEL_ARGS the arguments of the model lemmas), an equation of a list of   *)
(* blocks with its blocks not at address 0, the fields in a zeroed 64-bit    *)
(* word, and the theorem of s2n_array_enlarge for an empty array (data,      *)
(* size, allocated, the flags byte and len 0) and capacity 0, with p and h1  *)
(* the result of alloc h 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_AI_MODEL_ARGS h s =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   h; s];;

let S2N_AI_FILTER_NONZERO = prove
 (`!regions align heap_repr live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,m). ~(q = word 0)) (live h) = live h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[FILTER_ALL]);;

let S2N_AI_LIVE_FILTER = prove
 (`!l:(int64#num)list.
     l = FILTER (\(q,m). ~(q = word 0)) l <=> ALL (\(q,m). ~(q = word 0)) l`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ALL_FILTER; GSYM ALL_MEM] THEN MESON_TAC[];
    MESON_TAC[FILTER_ALL]]);;

let S2N_AI_BYTES64_ZERO = prove
 (`!(a:int64) k s.
     read (memory :> bytes64 (word_add a (word k))) s = word 0
     ==> read (memory :> bytes32 (word_add a (word k))) s = word 0 /\
         read (memory :> bytes32 (word_add a (word(k + 4)))) s = word 0 /\
         read (memory :> bytes8 (word_add a (word k))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `word_add (a:int64) (word(k + 4)) =
                word_add (word_add a (word k)) (word 4)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
  SPEC_TAC(`word_add (a:int64) (word k)`,`b:int64`) THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(b:int64,8)) m = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `word(read (bytes(b:int64,8)) m):int64 = word 0` THEN
    MP_TAC(ISPECL [`b:int64`; `8`; `m:int64->byte`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:int64`; `8`; `4`; `m:int64->byte`] READ_BYTES_MOD);
    MP_TAC(ISPECL [`b:int64`; `8`; `4`; `m:int64->byte`] READ_BYTES_DIV);
    MP_TAC(ISPECL [`b:int64`; `8`; `1`; `m:int64->byte`] READ_BYTES_MOD)] THEN
  ASM_REWRITE_TAC[MOD_0; DIV_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let S2N_AI_ENLARGE_EMPTY =
  let th = SPEC_ALL S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`word 0:int32`,`c:int32`; `word 0:int64`,`data:int64`;
                  `word 0:int32`,`size:int32`;
                  `word 0:int32`,`allocated:int32`; `word 0:byte`,`g:byte`;
                  `word 0:int32`,`len:int32`; `0`,`v:num`;
                  `FST((alloc:H->num->int64#H) h 0)`,`p:int64`;
                  `SND((alloc:H->num->int64#H) h 0)`,`h1:H`] th in
  let th2 = REWRITE_RULE[VAL_WORD_0; MULT_CLAUSES; PAIR; BIT_WORD_0;
                         READ_MEMORY_BYTES_TRIVIAL; LE_0; LE_REFL;
                         ARITH_RULE `~(2 EXP 32 <= 0)`; S2N_AI_LIVE_FILTER]
                        th1 in
  GENL [`array:int64`; `es:int32`; `h:H`; `cont:int64#num->num`;
        `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] th2;;

(* ------------------------------------------------------------------------- *)
(* The paths. INTRO_TAC introduces the variables (with stackpointer the      *)
(* bottom of the 224 bytes below the stack pointer, by                       *)
(* WORD_FORALL_OFFSET_TAC) and splits the hypotheses; PREP_TAC gives the     *)
(* facts about the stack, the preserved registers and the ghost x1 of X1;    *)
(* INIT_TAC starts the simulation, with the 32-bit argument es as word_zx    *)
(* x1, the snapshot of the allocator and FILTER_NONZERO for h. SPLIT_TAC     *)
(* gives the fields in the zeroed words at array + 8, + 16 and + 24. The     *)
(* calls are s2n_calculate_stacktrace and s2n_array_enlarge, after which W1  *)
(* and the stored element size are put in the forms that the theorem of      *)
(* s2n_array_enlarge uses (W_TAC gives a fact about W1 from that about X1).  *)
(* ------------------------------------------------------------------------- *)

let S2N_AI_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`array:int64`; `es:int32`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 224 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_AI_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 224):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 224 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AI_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1`;;

let S2N_AI_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `es:int32` `x1:int64` THEN
  S2N_AI_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(SPECL (S2N_AI_MODEL_ARGS `h:H` `s0:armstate`)
               S2N_AI_FILTER_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

let S2N_AI_SPLIT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MAP_EVERY (fun k ->
      let t = vsubst [s,`s:armstate`; mk_small_numeral k,`k:num`]
        `read (memory :> bytes64 (word_add (array:int64) (word k))) s =
         word 0` in
      FIRST_ASSUM(fun th ->
        if concl th = t
        then STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_ADD_CONV)
                               (MATCH_MP S2N_AI_BYTES64_ZERO th))
        else NO_TAC)) [8; 16; 24]);;

let S2N_AI_W_TAC r s v =
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(
      `read:(armstate,int32)component->armstate->int32`,r),s),v))
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0]; ALL_TAC];;

let S2N_AI_CALLS =
  let ex = S2N_ARRAY_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and en = S2N_AI_SUB_TAC (ex, S2N_AI_ENLARGE_EMPTY) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_array_enlarge",
   (fun k ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
      S2N_AI_W_TAC `W1` s `word 0:int32` THEN
      en [`array:int64`; `word_zx (x1:int64):int32`; `h:H`;
          `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
          `regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
          `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)];;

let S2N_AI_RUN_TAC =
  S2N_RUN_TAC (S2N_ARRAY_INIT_GCC13_O2_EXEC, S2N_AI_CALLS);;

let S2N_AI_FINAL_TAC =
  W(fun (asl,w) -> S2N_AI_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ARRAY_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ARRAY_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_AI_INTRO_TAC THEN
  (* A NULL array: the error report *)
  ASM_CASES_TAC `array:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_AI_PREP_TAC THEN S2N_AI_INIT_TAC THEN S2N_AI_RUN_TAC THEN
    S2N_AI_FINAL_TAC;
    ALL_TAC] THEN
  (* The stores and s2n_array_enlarge *)
  REWRITE_TAC[ASSUME `~(array:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(array:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(array:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(array:int64 = word 0)`)) THEN
  S2N_AI_PREP_TAC THEN S2N_AI_INIT_TAC THEN
  ARM_STEPS_TAC S2N_ARRAY_INIT_GCC13_O2_EXEC (1--7) THEN
  S2N_AI_SPLIT_TAC THEN S2N_AI_RUN_TAC THEN S2N_AI_FINAL_TAC);;
