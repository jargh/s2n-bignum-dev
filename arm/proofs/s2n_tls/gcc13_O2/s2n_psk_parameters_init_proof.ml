(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_psk_parameters_init_spec.ml. NULL params is   *)
(* the error report; otherwise the code zeroes the 64 bytes with four        *)
(* 16-byte stores and calls s2n_array_init on psk_list, at params + 8, which *)
(* is not NULL since the struct does not contain address 0 (NONZERO8). The   *)
(* zeroed 16-byte words at params and params + 32 are split into 8-byte ones *)
(* before the call, which overwrites the bytes from 8 to 40 (SPLIT_TAC), and *)
(* the 64 bytes are put together from the pieces at the end (SPLIT64,        *)
(* BYTES_VAL).                                                               *)
(*                                                                           *)
(* The call is made by SUB_TAC, the adaptation in s2n_realloc_proof.ml and   *)
(* s2n_stuffer_resize_proof.ml of the tactics of utils/alloc_call.ml (copied *)
(* here with the prefix S2N_PPI_, as in s2n_array_init_proof.ml).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PSK_PARAMETERS_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_psk_parameters_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_realloc_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,         *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC, SIDE_TAC and     *)
(* SUB_TAC are copies of the helpers of s2n_array_enlarge_proof.ml;          *)
(* FINAL_STATE_TAC is ALLOC_FINAL_STATE_TAC after IDEMPOT_TAC).              *)
(* ------------------------------------------------------------------------- *)

let S2N_PPI_FRAME_SPLIT_CONV =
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

let S2N_PPI_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PPI_FRAME_SPLIT_CONV tm in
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

let S2N_PPI_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PPI_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PPI_STACK_BOUND = prove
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

let S2N_PPI_STACK_NORM_CONV =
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

let S2N_PPI_SNAPSHOT_TAC sv =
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

let S2N_PPI_SIDE_TAC =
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

let S2N_PPI_SUB_TAC (execth,subth) =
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
    S2N_PPI_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PPI_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PPI_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_PPI_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PPI_FINAL_STATE_TAC sv =
  S2N_PPI_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: params + 8 is not 0, the 8-byte words in a zeroed 16-byte word,   *)
(* the bytes of 4, 8 and 16-byte words as numbers, and the 64 bytes of the   *)
(* struct from the pieces that the code and s2n_array_init leave.            *)
(* ------------------------------------------------------------------------- *)

let S2N_PPI_NONZERO8 = prove
 (`!(a:int64). nonoverlapping (a,64) (word 0,1)
               ==> ~(word_add a (word 8) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`8`; `0`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ARITH_TAC);;

let S2N_PPI_BYTES128_ZERO = prove
 (`!(b:int64) s.
     read (memory :> bytes128 b) s = word 0
     ==> read (memory :> bytes64 b) s = word 0 /\
         read (memory :> bytes64 (word_add b (word 8))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes128; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(b:int64,16)) m = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `word(read (bytes(b:int64,16)) m):int128 = word 0` THEN
    MP_TAC(ISPECL [`b:int64`; `16`; `m:int64->byte`] READ_BYTES_BOUND) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:int64`; `16`; `8`; `m:int64->byte`] READ_BYTES_MOD);
    MP_TAC(ISPECL [`b:int64`; `16`; `8`; `m:int64->byte`] READ_BYTES_DIV)]
  THEN ASM_REWRITE_TAC[MOD_0; DIV_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;
let S2N_PPI_BYTES_VAL = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s) /\
     read (memory :> bytes(a,8)) s = val(read (memory :> bytes64 a) s) /\
     read (memory :> bytes(a,16)) s = val(read (memory :> bytes128 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; bytes64; bytes128; asword; through; read;
              READ_COMPONENT_COMPOSE; VAL_WORD] THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH lhand READ_BYTES_BOUND (lhand w))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_PPI_SPLIT64 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,64)) s =
     read (memory :> bytes(a,8)) s +
     2 EXP 64 *
     (read (memory :> bytes(word_add a (word 8),24)) s +
      2 EXP 192 *
      (read (memory :> bytes(word_add a (word 32),4)) s +
       2 EXP 32 *
       (read (memory :> bytes(word_add a (word 36),4)) s +
        2 EXP 32 *
        (read (memory :> bytes(word_add a (word 40),8)) s +
         2 EXP 64 * read (memory :> bytes(word_add a (word 48),16)) s))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN GEN_TAC THEN
  let comb a k n =
    ISPECL [a; mk_small_numeral k; mk_small_numeral n; `m:int64->byte`]
           READ_BYTES_COMBINE in
  MP_TAC(comb `a:int64` 8 56) THEN
  MP_TAC(comb `word_add (a:int64) (word 8)` 24 32) THEN
  MP_TAC(comb `word_add (a:int64) (word 32)` 4 28) THEN
  MP_TAC(comb `word_add (a:int64) (word 36)` 4 24) THEN
  MP_TAC(comb `word_add (a:int64) (word 40)` 8 16) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The paths. INTRO_TAC introduces the variables (with stackpointer the      *)
(* bottom of the 240 bytes below the stack pointer, by                       *)
(* WORD_FORALL_OFFSET_TAC) and splits the hypotheses; PREP_TAC gives the     *)
(* facts about the stack and the preserved registers; INIT_TAC starts the    *)
(* simulation with the snapshot of the allocator. SPLIT_TAC splits the       *)
(* zeroed 16-byte words at params and params + 32. The calls are             *)
(* s2n_calculate_stacktrace and s2n_array_init, with W1 from X1 (W_TAC). At  *)
(* the end NORM_TAC puts the addresses of the fields that s2n_array_init     *)
(* leaves in the form word_add params (word k), and CLOSE_TAC puts the 64    *)
(* bytes together.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PPI_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 240 THEN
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

let S2N_PPI_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 240):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 240 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPI_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29`;;

let S2N_PPI_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PPI_SNAPSHOT_TAC `s0:armstate`;;

let S2N_PPI_SPLIT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MAP_EVERY (fun b ->
      let t = vsubst [s,`s:armstate`; b,`b:int64`]
        `read (memory :> bytes128 b) s = word 0` in
      FIRST_ASSUM(fun th ->
        if concl th = t
        then STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV
                NORMALIZE_RELATIVE_ADDRESS_CONV THENC NUM_REDUCE_CONV)
                               (MATCH_MP S2N_PPI_BYTES128_ZERO th))
        else NO_TAC))
     [`params:int64`; `word_add (params:int64) (word 32)`]);;

let S2N_PPI_W_TAC r s v =
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(
      `read:(armstate,int32)component->armstate->int32`,r),s),v))
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC];;

let S2N_PPI_CALLS =
  let ex = S2N_PSK_PARAMETERS_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ai = S2N_PPI_SUB_TAC
   (ex, S2N_ARRAY_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_array_init",
   (fun k ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      S2N_PPI_W_TAC `W1` s `word 168:int32` THEN
      ai [`word_add (params:int64) (word 8)`; `word 168:int32`; `h:H`;
          `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
          `regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
          `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)];;

let S2N_PPI_RUN_TAC =
  S2N_RUN_TAC (S2N_PSK_PARAMETERS_INIT_GCC13_O2_EXEC, S2N_PPI_CALLS);;

let S2N_PPI_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV
                           THENC DEPTH_CONV NUM_ADD_CONV));;

let S2N_PPI_FINAL_TAC =
  W(fun (asl,w) -> S2N_PPI_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

let S2N_PPI_CLOSE_TAC =
  REWRITE_TAC[S2N_PPI_SPLIT64; S2N_PPI_BYTES_VAL] THEN
  ASM_REWRITE_TAC[VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_PPI_INTRO_TAC THEN
  (* NULL params: the error report *)
  ASM_CASES_TAC `params:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_PPI_PREP_TAC THEN S2N_PPI_INIT_TAC THEN S2N_PPI_RUN_TAC THEN
    S2N_PPI_FINAL_TAC;
    ALL_TAC] THEN
  (* The stores and s2n_array_init *)
  REWRITE_TAC[ASSUME `~(params:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(params:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(params:int64 = word 0)`; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(params:int64 = word 0)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_PPI_NONZERO8 o check (fun th ->
    concl th = `nonoverlapping (params:int64,64) (word 0,1)`)) THEN
  S2N_PPI_PREP_TAC THEN S2N_PPI_INIT_TAC THEN
  ARM_STEPS_TAC S2N_PSK_PARAMETERS_INIT_GCC13_O2_EXEC (1--9) THEN
  S2N_PPI_SPLIT_TAC THEN S2N_PPI_RUN_TAC THEN
  S2N_PPI_NORM_TAC THEN S2N_PPI_FINAL_TAC THEN S2N_PPI_CLOSE_TAC);;
