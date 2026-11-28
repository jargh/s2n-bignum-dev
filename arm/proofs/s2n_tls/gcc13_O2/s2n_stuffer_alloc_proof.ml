(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_alloc_spec.ml: the error report for a *)
(* NULL stuffer, and otherwise the stores of zeros in the stuffer, the call  *)
(* of s2n_alloc by SUB_TAC (the adaptation in s2n_free_proof.ml of the       *)
(* tactics of utils/alloc_call.ml), and, if it succeeds, the call of         *)
(* s2n_stuffer_init with the stuffer's own blob and the store of the flags.  *)
(* The theorem of s2n_stuffer_init_spec.ml asks for the blob to be apart     *)
(* from the stuffer, so the call is simulated with INIT_SELF, a theorem      *)
(* about the code of s2n_stuffer_init for that call, proved here. The paths  *)
(* (n zero, or the callback failing or not) are split before the            *)
(* simulation, so that the postcondition of s2n_alloc is a single case.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_STUFFER_ALLOC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_alloc"; "s2n_stuffer_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_free_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,            *)
(* IDEMPOT_TAC, FINAL_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC,       *)
(* SIDE_TAC and SUB_TAC are copies of the helpers there).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_ALLOC_FRAME_SPLIT_CONV =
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

let S2N_STUFFER_ALLOC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_STUFFER_ALLOC_FRAME_SPLIT_CONV tm in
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

let S2N_STUFFER_ALLOC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_STUFFER_ALLOC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_STUFFER_ALLOC_FINAL_TAC sv =
  S2N_STUFFER_ALLOC_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_STUFFER_ALLOC_STACK_BOUND = prove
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

let S2N_STUFFER_ALLOC_STACK_NORM_CONV =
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

let S2N_STUFFER_ALLOC_SNAPSHOT_TAC sv =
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

let S2N_STUFFER_ALLOC_SIDE_TAC =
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

let S2N_STUFFER_ALLOC_SUB_TAC (execth,subth) =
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
    S2N_STUFFER_ALLOC_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_STUFFER_ALLOC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_STUFFER_ALLOC_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_STUFFER_ALLOC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about bytes: the size and the allocated size of a blob as one      *)
(* 64-bit word and the injectivity of that join, the flags byte of a blob as *)
(* the low byte of a 64-bit word, the fields of a blob whose 24 bytes are   *)
(* 0, and the parts of a 64-bit zero.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_ALLOC_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_STUFFER_ALLOC_JOIN_INJ = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     (word_join a b:int64) = word_join c d <=> c = a /\ d = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `\x:int64. word_subword x (32,32):int32` th) THEN
      MP_TAC(AP_TERM `\x:int64. word_subword x (0,32):int32` th)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[WORD_SUBWORD_JOIN_UPPER; WORD_SUBWORD_JOIN_LOWER] THEN
    CONV_TAC WORD_BLAST;
    MESON_TAC[]]);;

let S2N_STUFFER_ALLOC_BYTES8_64 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_STUFFER_ALLOC_JOIN_0 = prove
 (`!(a:int32) (c:int32). word 0:int64 = word_join a c <=>
                         a = word 0 /\ c = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_STUFFER_ALLOC_BYTES24_0 = prove
 (`!(b:int64) s.
     read (memory :> bytes(b,24)) s = 0
     ==> read (memory :> bytes64 b) s = word 0 /\
         read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN
  REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ; VAL_EQ_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:int64`; `s:armstate`] S2N_STUFFER_ALLOC_BYTES64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s:armstate`]
               S2N_STUFFER_ALLOC_BYTES8_64) THEN
  ASM_REWRITE_TAC[WORD_ZX_0; S2N_STUFFER_ALLOC_JOIN_0] THEN MESON_TAC[]);;

let S2N_STUFFER_ALLOC_ZERO64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 4))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 4))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ONCE_REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  ONCE_REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* INIT_SELF: s2n_stuffer_init(stuffer, stuffer) for a stuffer that is not   *)
(* NULL, with the fields of the blob as ghosts. The blob is copied onto      *)
(* itself (as three 64-bit words, whose values are ghosts here), so its      *)
(* fields stay; the cursors and the high water mark become 0 and the flags   *)
(* alloced, growable and tainted (bits 0, 1 and 2 of fl) are cleared.        *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_ALLOC_INIT_SELF = prove
 (`!stuffer d sz al g fl pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word_sub stackpointer (word 48),48;
       tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = stuffer /\
               read (memory :> bytes64 stuffer) s = d /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = sz /\
               read (memory :> bytes32(word_add stuffer (word 12))) s = al /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64 stuffer) s = d /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = sz /\
               read (memory :> bytes32(word_add stuffer (word 12))) s = al /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes32(word_add stuffer (word 24))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word 0 /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word 0 /\
               read (memory :> bytes8(word_add stuffer (word 36))) s =
               word_and fl (word 0xf8))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(stuffer,40);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`,
  let ex = S2N_STUFFER_ALLOC_GCC13_O2_EXEC in
  let bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* The fields from the 64-bit words of the blob in the state sv *)
  let fields sv =
    MP_TAC(SPECL [`stuffer:int64`; sv] S2N_STUFFER_ALLOC_BYTES64) THEN
    MP_TAC(SPECL [`word_add stuffer (word 16):int64`; sv]
                 S2N_STUFFER_ALLOC_BYTES8_64) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `d:int64`; `sz:int32`; `al:int32`;
    `g:byte`; `fl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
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
    STRIP_ASSUME_TAC rest) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(stuffer:int64 = word 0)`)) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `d1:int64`
   `read (memory :> bytes64 (word_add stuffer (word 8)))` THEN
  GHOST_INTRO_TAC `d2:int64`
   `read (memory :> bytes64 (word_add stuffer (word 16)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  fields `s0:armstate` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o SYM)) THEN
  (* The call of s2n_blob_validate, the copy and the stores *)
  ARM_STEPS_TAC ex (1--8) THEN
  bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THEN
  ARM_STEPS_TAC ex (10--22) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(BINOP_CONV(BINOP2_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) WORD_REDUCE_CONV)) o
    GEN_REWRITE_RULE I [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
    check (fun th -> is_eq(concl th) && lhand(concl th) =
      `read (memory :> bytes64 (word_add stuffer (word 24))) s22`)) THEN
  fields `s22:armstate` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `word_join (al:int32) (sz:int32) = (d1:int64)`
    then DISCH_THEN(MP_TAC o GEN_REWRITE_RULE LAND_CONV [SYM th])
    else NO_TAC) THEN
  REWRITE_TAC[S2N_STUFFER_ALLOC_JOIN_INJ] THEN STRIP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The calls on the paths, as functions of the step after the bl: before     *)
(* s2n_alloc, the cursors, the high water mark and the flags byte from the   *)
(* 64-bit zeros stored; after it, the fields of an empty blob from its 24    *)
(* zero bytes; and s2n_stuffer_init by INIT_SELF, with the fields of the     *)
(* blob in the state of the call (the flags byte of the blob abbreviated,    *)
(* since only its bit 0 may be known).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_ALLOC_ZEROS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let zero a =
    MP_TAC(SPECL [a; s] S2N_STUFFER_ALLOC_ZERO64) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  zero `word_add stuffer (word 24):int64` THEN
  zero `word_add stuffer (word 32):int64`;;

let S2N_STUFFER_ALLOC_ALLOC_CALL =
  let al = S2N_STUFFER_ALLOC_SUB_TAC
   (S2N_STUFFER_ALLOC_GCC13_O2_EXEC,
    S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    let s = mk_var("s"^string_of_int k,`:armstate`) in
    S2N_STUFFER_ALLOC_ZEROS_TAC k THEN
    al [`stuffer:int64`; `n:int32`; `h:H`; `cont:int64#num->num`;
        `p:int64`; `h1:H`; `pc:num`; `read X30 s`; `read SP s`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
          MATCH_MP S2N_STUFFER_ALLOC_BYTES24_0 o
          check (fun th -> concl th = vsubst [s,`s:armstate`]
            `read (memory :> bytes(stuffer:int64,24)) s = 0`)));;

let S2N_STUFFER_ALLOC_INIT_CALL =
  let si = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_STUFFER_ALLOC_GCC13_O2_EXEC,
    S2N_STUFFER_ALLOC_INIT_SELF) in
  fun k ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    ABBREV_TAC(mk_eq(`g16:byte`,vsubst [s,`s:armstate`]
      `read (memory :> bytes8(word_add stuffer (word 16))) s`)) THEN
    si [`stuffer:int64`; `read (memory :> bytes64 stuffer) s`;
        `read (memory :> bytes32(word_add stuffer (word 8))) s`;
        `read (memory :> bytes32(word_add stuffer (word 12))) s`;
        `g16:byte`; `read (memory :> bytes8(word_add stuffer (word 36))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_ALLOC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_alloc", S2N_STUFFER_ALLOC_ALLOC_CALL;
    layout "s2n_stuffer_init", S2N_STUFFER_ALLOC_INIT_CALL]) in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 208 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_STUFFER_ALLOC_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_STUFFER_ALLOC_SNAPSHOT_TAC `s0:armstate` in
  let final =
    W(fun (asl,w) -> S2N_STUFFER_ALLOC_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST in
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `n:int32`; `h:H`; `cont:int64#num->num`; `p:int64`;
    `h1:H`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 208 THEN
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
    let msc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN ASSUME_TAC mmc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    prep THEN run THEN final;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(stuffer:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(stuffer:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The call of s2n_alloc, for n zero or the callback failing or not *)
  ASM_CASES_TAC `n:int32 = word 0` THENL
   [prep THEN run THEN final;
    ASM_CASES_TAC `p:int64 = word 0` THEN prep THEN run THEN final]);;
