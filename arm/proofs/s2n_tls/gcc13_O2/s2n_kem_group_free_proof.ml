(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_kem_group_free_spec.ml: the NULL case, the    *)
(* three calls of s2n_free_or_wipe, each through S2N_KGF_FOW (the corollary  *)
(* S2N_KF_FOW of s2n_kem_free_proof.ml, copied: a blob that                  *)
(* s2n_blob_freeable covers, given by the number of its 24 bytes, with the   *)
(* empty case merged), so that the paths do not split, and the call of       *)
(* s2n_ecc_evp_params_free with the stack address in the form of the frame.  *)
(* The heap tactics are those of s2n_client_hello_free_raw_message_proof.ml  *)
(* (FRAME_SPLIT_CONV to LIVE_FREE are copies of the helpers there).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_KEM_GROUP_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kem_group_free"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_client_hello_free_raw_message_proof.ml.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KGF_FRAME_SPLIT_CONV =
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

let S2N_KGF_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_KGF_FRAME_SPLIT_CONV tm in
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

let S2N_KGF_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_KGF_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_KGF_FINAL_TAC sv =
  S2N_KGF_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_KGF_STACK_BOUND = prove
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

let S2N_KGF_STACK_NORM_CONV =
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

let S2N_KGF_SNAPSHOT_TAC sv =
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

let S2N_KGF_SIDE_TAC =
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

let S2N_KGF_SUB_TAC (execth,subth) =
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
    S2N_KGF_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_KGF_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_KGF_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_KGF_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* ------------------------------------------------------------------------- *)
(* The live blocks after free h p and that they are in the owned regions (as *)
(* in s2n_free_without_wipe_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KGF_LIVE_FREE = prove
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

(* ------------------------------------------------------------------------- *)
(* Lemmas: the fields of a blob from the number of its 24 bytes, the         *)
(* contents of all live blocks from those of a list of them (with the        *)
(* contents mb of the others), FILTER and ALL, and the blob addresses not    *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KGF_BLOB_FIELDS = prove
 (`!(a:int64) v s.
     read (memory :> bytes(a,24)) s = v
     ==> read (memory :> bytes64 a) s = s2n_blobv_data v /\
         read (memory :> bytes32(word_add a (word 8))) s = s2n_blobv_size v /\
         read (memory :> bytes32(word_add a (word 12))) s =
         s2n_blobv_alloc v /\
         read (memory :> bytes8(word_add a (word 16))) s = s2n_blobv_flags v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 96 = 2 EXP (8 * 12) /\
                          2 EXP 128 = 2 EXP (8 * 16) /\
                          2 EXP 32 = 2 EXP (8 * 4) /\
                          2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KGF_CONT_EXTEND = prove
 (`!s mb (cont:int64#num->num) bl l.
     (\x. read (memory :> bytes x) s) = mb /\
     ALL (\b. read (memory :> bytes b) s = cont b) bl
     ==> ALL (\b. read (memory :> bytes b) s =
                  (if MEM b bl then cont b else mb b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_abs(lhand(concl th))
    then REWRITE_TAC[GSYM th] else NO_TAC));;

let S2N_KGF_CONT_RESTRICT = prove
 (`!s (cont:int64#num->num) f bl l.
     (!x. MEM x bl ==> MEM x l) /\
     ALL (\b. read (memory :> bytes b) s =
              (if MEM b bl then cont b else f b)) l
     ==> ALL (\b. read (memory :> bytes b) s = cont b) bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_SIMP_TAC[]);;

let S2N_KGF_ALL_FILTER_MONO = prove
 (`!(P:A->bool) Q l l'. ALL P l /\ l' = FILTER Q l ==> ALL P l'`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_KGF_ALL_SUBLIST = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_KGF_FILTER_FILTER = prove
 (`!(P:A->bool) Q l. FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(Q:A->bool) h` THEN ASM_REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_REWRITE_TAC[]);;

let S2N_KGF_FREEABLE_FILTER = prove
 (`!l v p. s2n_blob_freeable l v /\
           (s2n_blobv_data v = word 0 \/ ~(s2n_blobv_data v = p))
           ==> s2n_blob_freeable (FILTER (\(q,n). ~(q = p)) l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_KGF_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The frame of an empty region                                              *)

let S2N_KGF_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_KGF_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_KGF_ASSIGNS_BYTES_0; SEQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* S2N_KGF_FOW: s2n_free_or_wipe for a blob, given by the number v of its 24 *)
(* bytes at b, that s2n_blob_freeable covers: the blob is kept if it is      *)
(* empty and becomes 0 otherwise, the allocator goes to the state with the   *)
(* blob's block freed (h if it is empty), and the blocks in bl, live blocks  *)
(* other than the blob's, keep their contents. The proof calls the theorem   *)
(* of s2n_free_or_wipe with the contents cc of all live blocks: those of bl  *)
(* from cont, and the others from a ghost mb of the contents at the start.   *)
(* ------------------------------------------------------------------------- *)

let S2N_KGF_FOW_EMPTY =
  GEN `b:int64`
   (REWRITE_RULE[VAL_WORD_0; S2N_KGF_MAYCHANGE_BYTES_0;
                 READ_MEMORY_BYTES_TRIVIAL]
     (SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
            S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_KGF_FOW_STMT =
 `!b v bl h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\ s2n_blob_freeable (live h) v /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (b,24)) regions /\
     ALL (nonoverlapping (b,24))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_or_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes(b,24)) s = v /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s =
               (if s2n_blobv_data v = word 0 then v else 0) /\
               heap_repr (if s2n_blobv_data v = word 0 then h
                          else free h (s2n_blobv_data v)) s /\
               live (if s2n_blobv_data v = word 0 then h
                     else free h (s2n_blobv_data v)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* The setup at the start: the fields, the contents cc of all live blocks    *)
(* and the snapshot of the allocator                                         *)

let S2N_KGF_FOW_PREP_TAC =
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_KGF_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) = `read (memory :> bytes(b,24)) s0`)) THEN
  ABBREV_TAC `cc = \x:int64#num. if MEM x bl then (cont:int64#num->num) x
                                 else (mb:int64#num->num) x` THEN
  SUBGOAL_THEN `ALL (\x. read (memory :> bytes x) s0 = (cc:int64#num->num) x)
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN BETA_TAC THEN MATCH_MP_TAC S2N_KGF_CONT_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_KGF_SNAPSHOT_TAC `s0:armstate`;;

let S2N_KGF_FOW_REST =
  [`pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

(* The contents of bl at the end, from those of cc for the live blocks l     *)

let S2N_KGF_FOW_BL_TAC l =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
           Comb(Comb(Const("read",_),_),_)),Comb(Var("cc",_),_)))),_) -> true
    | _ -> false)) THEN
  EXPAND_TAC "cc" THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_KGF_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC [`mb:int64#num->num`; l] THEN
  ASM_REWRITE_TAC[];;

let S2N_KGF_FOW = prove
 (S2N_KGF_FOW_STMT,
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `v:num`; `bl:(int64#num)list`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; C_ARGUMENTS] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN
  ASM_REWRITE_TAC[] THEN S2N_KGF_FOW_PREP_TAC THENL
   [(* An empty blob: nothing is freed *)
    S2N_KGF_SUB_TAC (S2N_KEM_GROUP_FREE_GCC13_O2_EXEC, S2N_KGF_FOW_EMPTY)
     ([`b:int64`; `s2n_blobv_flags v`; `h:H`; `cc:int64#num->num`; `h:H`] @
      S2N_KGF_FOW_REST) 1 THEN
    S2N_KGF_FINAL_TAC `s1:armstate` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
      FIRST_ASSUM(fun th ->
        if aconv (concl th)
           `ALL (\(p:int64,n:num). ~(p = word 0))
                ((live:H->(int64#num)list) h)`
        then ACCEPT_TAC th else NO_TAC);
      S2N_KGF_FOW_BL_TAC `(live:H->(int64#num)list) h` THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* A blob with a block: it is zeroed and freed *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `s2n_blobv_data v`]
               S2N_KGF_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ALL (\x. read (memory :> bytes x) s0 = (cc:int64#num->num) x)
        ((live:H->(int64#num)list) ((free:H->int64->H) h (s2n_blobv_data v)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KGF_ALL_FILTER_MONO THEN
    EXISTS_TAC `\(q:int64,n:num). ~(q = s2n_blobv_data v)` THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_KGF_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_KGF_SUB_TAC (S2N_KEM_GROUP_FREE_GCC13_O2_EXEC,
    S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   ([`b:int64`; `s2n_blobv_data v`; `s2n_blobv_size v`; `s2n_blobv_alloc v`;
     `s2n_blobv_flags v`; `h:H`; `cc:int64#num->num`;
     `(free:H->int64->H) h (s2n_blobv_data v)`] @
    S2N_KGF_FOW_REST) 1 THEN
  S2N_KGF_FINAL_TAC `s1:armstate` THEN ASM_REWRITE_TAC[] THEN
  S2N_KGF_FOW_BL_TAC
   `(live:H->(int64#num)list) ((free:H->int64->H) h (s2n_blobv_data v))` THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       rhs(concl th) = `(live:H->(int64#num)list)
                         ((free:H->int64->H) h (s2n_blobv_data v))`
    then REWRITE_TAC[SYM th] else NO_TAC) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[FST]);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_free_or_wipe at the step k: the blob by the address in X0 *)
(* (the private key, the public key, then the shared secret) and the state   *)
(* of the allocator from the snapshot.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KGF_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x0 = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`read X0`,sv)) asl))) in
    let off = dest_small_numeral(rand(rand x0)) in
    let v = assoc off [16,`b1:num`; 40,`b2:num`; 64,`b3:num`] in
    let hh = match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_)
          -> hh
      | _ -> failwith "S2N_KGF_CALL_TAC" in
    S2N_KGF_SUB_TAC (S2N_KEM_GROUP_FREE_GCC13_O2_EXEC, S2N_KGF_FOW)
     ([x0; v; `bl:(int64#num)list`; hh; `cont:int64#num->num`] @
      S2N_KGF_FOW_REST) k);;

(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC)                                     *)

let S2N_KGF_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
       (ASM_REWRITE_TAC[] THEN NO_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_KGF_SIM_TAC: could not discharge the precondition"));;

(* The call of s2n_ecc_evp_params_free at the step k, with its theorem       *)
(* instantiated and its stack region in the form word_sub (word_add sp (word *)
(* c)) (word sk) of the frame                                                *)

let S2N_KGF_ECC_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let value c = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = mk_comb(c,sv)) asl))) in
    let th = CONV_RULE(ONCE_DEPTH_CONV S2N_KGF_STACK_NORM_CONV)
      (SPECL [`word_add params (word 88):int64`; `pkey:int64`; `m:num`;
              `pc:num`; value `read X30`; value `read SP`; `pff:int64`;
              `sk:num`; `ka:int64`; `kl:num`;
              `kv:num->int64->kex_obj option`; `ko:num->K`; `ea:int64`;
              `el:num`; `ev:num`]
             S2N_ECC_EVP_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_KGF_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_KEM_GROUP_FREE_GCC13_O2_EXEC,
      th) [] k);;

(* The live blocks of bl before each call                                    *)

let S2N_KGF_BL_TAC =
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`p1:int64`; `p2:num`] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `bl:(int64#num)list`)) (concl th)
    then MP_TAC(SPEC `(p1:int64,p2:num)` th) else NO_TAC)) THEN
  ASM_REWRITE_TAC[FST] THEN MESON_TAC[];;

let S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KEM_GROUP_FREE_GCC13_O2_EXEC in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 112 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KGF_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl:(int64#num)list)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KGF_ALL_SUBLIST THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_KGF_SNAPSHOT_TAC `s0:armstate` in
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `b1:num`; `b2:num`; `b3:num`; `pkey:int64`;
    `bl:(int64#num)list`; `m:num`; `h:H`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `pff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASM_CASES_TAC `params:int64 = word 0` THENL
   [(* A NULL params: the result 0 *)
    ASM_REWRITE_TAC[] THEN prep THEN
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_KGF_FINAL_TAC `s3:armstate` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(params:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL; MAP; MEM] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),Var("bl",_)) -> true
    | _ -> false)) THEN
  SUBGOAL_THEN `~(val(params:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (params:int64,104) (word 0,1)`
      then ASSUME_TAC(MATCH_MP S2N_KGF_NZ (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k) `104`)))))
      else NO_TAC)) [16; 40; 64] THEN
  (* The blobs in the live blocks after the frees before them, and bl     *)
  SUBGOAL_THEN
   `s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b2)) ((live:H->(int64#num)list) h))
     b1 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
       (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
               ((live:H->(int64#num)list) h)))
     b3`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC S2N_KGF_FREEABLE_FILTER THEN
                         CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. MEM x bl
         ==> MEM x ((live:H->(int64#num)list) h) /\
             ~(FST x = s2n_blobv_data b2)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
                           ((live:H->(int64#num)list) h)) /\
             ~(FST x = s2n_blobv_data b1)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                     (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
                             ((live:H->(int64#num)list) h))) /\
             ~(FST x = s2n_blobv_data b3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_KGF_BL_TAC; ALL_TAC] THEN
  prep THEN
  S2N_RUN_TAC (ex, [layout "s2n_free_or_wipe", S2N_KGF_CALL_TAC;
                    layout "s2n_ecc_evp_params_free", S2N_KGF_ECC_TAC]) THEN
  S2N_KGF_FINAL_TAC `s25:armstate` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [(* The key, from the postcondition of s2n_ecc_evp_params_free *)
    REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN ASM_REWRITE_TAC[];
    (* The state of the allocator after the three frees *)
    W(fun (asl,w) ->
      let hh = find_term (fun t -> match t with
          Comb(Comb(Var("heap_repr",_),hh),Var("s25",_)) -> true
        | _ -> false) (concl(snd(find (fun (_,th) -> match concl th with
            Comb(Comb(Var("heap_repr",_),_),Var("s25",_)) -> true
          | _ -> false) asl))) in
      EXISTS_TAC(rand(rator hh))) THEN
    ASM_REWRITE_TAC[S2N_KGF_FILTER_FILTER] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT]);;
