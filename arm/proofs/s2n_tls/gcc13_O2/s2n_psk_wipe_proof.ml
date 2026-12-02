(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_psk_wipe_spec.ml. For a struct apart from    *)
(* the owned regions, the calls of s2n_free go through S2N_PSKW_FREE, a      *)
(* corollary of the theorem of s2n_free for a blob that s2n_blob_freeable    *)
(* covers (given by the number of its 24 bytes, with the cases of an empty   *)
(* blob and of a blob with a block merged, and with the contents of any list *)
(* of live blocks other than the blob's kept), so that the paths do not      *)
(* split: first the statement of s2n_early_data_config_free (its two calls   *)
(* of s2n_free), which replaces the assumed one, then s2n_psk_wipe (the NULL *)
(* case, and the three calls of s2n_free and the call of                     *)
(* s2n_early_data_config_free), with heap tactics copied from                *)
(* s2n_kem_free_proof.ml. For a struct in a live block, the calls of         *)
(* s2n_free go through S2N_PSKB_FREE (s2n_free for a blob at an offset of a  *)
(* live block, copied from s2n_psk_parameters_wipe_secrets_proof.ml), and    *)
(* the blobs after the first are still those of the original contents of the *)
(* block (S2N_PSKB_CLR_KEEP).                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PSK_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_psk_wipe"; "s2n_early_data_config_free"; "s2n_free_without_wipe";
    "s2n_free"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_client_hello_free_raw_message_proof.ml.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_FRAME_SPLIT_CONV =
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

let S2N_PSKW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PSKW_FRAME_SPLIT_CONV tm in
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

let S2N_PSKW_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PSKW_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PSKW_FINAL_TAC sv =
  S2N_PSKW_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_PSKW_STACK_BOUND = prove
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

let S2N_PSKW_STACK_NORM_CONV =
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

let S2N_PSKW_SNAPSHOT_TAC sv =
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

let S2N_PSKW_SIDE_TAC =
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

let S2N_PSKW_SUB_TAC (execth,subth) =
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
    S2N_PSKW_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PSKW_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PSKW_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_PSKW_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* ------------------------------------------------------------------------- *)
(* The live blocks after free h p and that they are in the owned regions (as *)
(* in s2n_free_without_wipe_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_LIVE_FREE = prove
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

let S2N_PSKW_BLOB_FIELDS = prove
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

let S2N_PSKW_CONT_EXTEND = prove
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

let S2N_PSKW_CONT_RESTRICT = prove
 (`!s (cont:int64#num->num) f bl l.
     (!x. MEM x bl ==> MEM x l) /\
     ALL (\b. read (memory :> bytes b) s =
              (if MEM b bl then cont b else f b)) l
     ==> ALL (\b. read (memory :> bytes b) s = cont b) bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_SIMP_TAC[]);;

let S2N_PSKW_ALL_FILTER_MONO = prove
 (`!(P:A->bool) Q l l'. ALL P l /\ l' = FILTER Q l ==> ALL P l'`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_PSKW_ALL_SUBLIST = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_PSKW_FILTER_FILTER = prove
 (`!(P:A->bool) Q l. FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(Q:A->bool) h` THEN ASM_REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_REWRITE_TAC[]);;

let S2N_PSKW_FREEABLE_FILTER = prove
 (`!l v p. s2n_blob_freeable l v /\
           (s2n_blobv_data v = word 0 \/ ~(s2n_blobv_data v = p))
           ==> s2n_blob_freeable (FILTER (\(q,n). ~(q = p)) l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_PSKW_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The frame of an empty region                                              *)

let S2N_PSKW_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_PSKW_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_PSKW_ASSIGNS_BYTES_0; SEQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* S2N_PSKW_FREE: s2n_free for a blob, given by the number v of its 24 bytes *)
(* at b, that s2n_blob_freeable covers: the blob becomes 0, the allocator    *)
(* goes to the state with the blob's block freed (h if it is empty), and the *)
(* blocks in bl, live blocks other than the blob's, keep their contents (as  *)
(* S2N_KF_FOW of s2n_kem_free_proof.ml for s2n_free_or_wipe).                *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_FREE_EMPTY =
  GEN `b:int64`
   (REWRITE_RULE[]
     (SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
            S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_PSKW_FREE_STMT =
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
               read PC s = word(pc + s2n_free) /\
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
               read (memory :> bytes(b,24)) s = 0 /\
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

let S2N_PSKW_FREE_PREP_TAC =
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_PSKW_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) = `read (memory :> bytes(b,24)) s0`)) THEN
  ABBREV_TAC `cc = \x:int64#num. if MEM x bl then (cont:int64#num->num) x
                                 else (mb:int64#num->num) x` THEN
  SUBGOAL_THEN `ALL (\x. read (memory :> bytes x) s0 = (cc:int64#num->num) x)
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN BETA_TAC THEN MATCH_MP_TAC S2N_PSKW_CONT_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_PSKW_SNAPSHOT_TAC `s0:armstate`;;

let S2N_PSKW_FREE_REST =
  [`pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

let S2N_PSKW_FREE_BL_TAC l =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
           Comb(Comb(Const("read",_),_),_)),Comb(Var("cc",_),_)))),_) -> true
    | _ -> false)) THEN
  EXPAND_TAC "cc" THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_PSKW_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC [`mb:int64#num->num`; l] THEN
  ASM_REWRITE_TAC[];;

let S2N_PSKW_FREE = prove
 (S2N_PSKW_FREE_STMT,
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
  ASM_REWRITE_TAC[] THEN S2N_PSKW_FREE_PREP_TAC THENL
   [(* An empty blob: nothing is freed *)
    S2N_PSKW_SUB_TAC (S2N_PSK_WIPE_GCC13_O2_EXEC, S2N_PSKW_FREE_EMPTY)
     ([`b:int64`; `s2n_blobv_flags v`; `h:H`; `cc:int64#num->num`; `h:H`] @
      S2N_PSKW_FREE_REST) 1 THEN
    S2N_PSKW_FINAL_TAC `s1:armstate` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
      FIRST_ASSUM(fun th ->
        if aconv (concl th)
           `ALL (\(p:int64,n:num). ~(p = word 0))
                ((live:H->(int64#num)list) h)`
        then ACCEPT_TAC th else NO_TAC);
      S2N_PSKW_FREE_BL_TAC `(live:H->(int64#num)list) h` THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* A blob with a block: it is zeroed and freed                             *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `s2n_blobv_data v`]
               S2N_PSKW_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ALL (\x. read (memory :> bytes x) s0 = (cc:int64#num->num) x)
        ((live:H->(int64#num)list) ((free:H->int64->H) h (s2n_blobv_data v)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKW_ALL_FILTER_MONO THEN
    EXISTS_TAC `\(q:int64,n:num). ~(q = s2n_blobv_data v)` THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_PSKW_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_PSKW_SUB_TAC (S2N_PSK_WIPE_GCC13_O2_EXEC,
    S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   ([`b:int64`; `s2n_blobv_data v`; `s2n_blobv_size v`; `s2n_blobv_alloc v`;
     `s2n_blobv_flags v`; `h:H`; `cc:int64#num->num`;
     `(free:H->int64->H) h (s2n_blobv_data v)`] @
    S2N_PSKW_FREE_REST) 1 THEN
  S2N_PSKW_FINAL_TAC `s1:armstate` THEN ASM_REWRITE_TAC[] THEN
  S2N_PSKW_FREE_BL_TAC
   `(live:H->(int64#num)list) ((free:H->int64->H) h (s2n_blobv_data v))` THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       rhs(concl th) = `(live:H->(int64#num)list)
                         ((free:H->int64->H) h (s2n_blobv_data v))`
    then REWRITE_TAC[SYM th] else NO_TAC) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[FST]);;

(* ------------------------------------------------------------------------- *)
(* The set-up of a proof with n bytes of stack: the stack facts, the         *)
(* preserved registers, the initial state and the snapshot of the allocator. *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_PREP_TAC n =
  let al = vsubst [mk_small_numeral n,`n:num`]
                  `aligned 16 (word_add stackpointer (word n):int64)`
  and bound = vsubst [mk_small_numeral n,`n:num`] `sk + n <= 2 EXP 64` in
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC al THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN bound ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKW_STACK_BOUND THEN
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
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKW_ALL_SUBLIST THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_PSKW_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The state of the allocator in the snapshot, and the live blocks of bl     *)
(* before each call.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_SNAP_HEAP asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_) -> hh
  | _ -> failwith "S2N_PSKW_SNAP_HEAP";;

let S2N_PSKW_BL_TAC =
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER; MEM; MAP] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`p1:int64`; `p2:num`] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `bl:(int64#num)list`)) (concl th)
    then MP_TAC(SPEC `(p1:int64,p2:num)` th) else NO_TAC)) THEN
  ASM_REWRITE_TAC[FST] THEN MESON_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_early_data_config_free in the spec file, proved here *)
(* (in place of the assumed one): the two calls of s2n_free through          *)
(* S2N_PSKW_FREE, for the blob by the offset of X0 in the struct.            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_EDCF_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x0 = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`read X0`,sv)) asl))) in
    let off = dest_small_numeral(rand(rand x0)) in
    let v = assoc off [16,`v1:num`; 40,`v2:num`] in
    let hh = S2N_PSKW_SNAP_HEAP asl in
    S2N_PSKW_SUB_TAC (S2N_PSK_WIPE_GCC13_O2_EXEC, S2N_PSKW_FREE)
     ([x0; v; `bl:(int64#num)list`; hh; `cont:int64#num->num`] @
      S2N_PSKW_FREE_REST) k);;

(* The end: the state of the allocator after the frees                       *)

let S2N_PSKW_END_TAC =
  W(fun (asl,w) -> S2N_PSKW_FINAL_TAC (rand w)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_blobs_free_heap; s2n_blob_free_heap]) THEN
  REWRITE_TAC[s2n_blobs_free_heap; s2n_blob_free_heap] THEN
  ASM_REWRITE_TAC[S2N_PSKW_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MEM; MAP] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT;;

let S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PSK_WIPE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`config:int64`; `v1:num`; `v2:num`; `bl:(int64#num)list`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_blobs_distinct; PAIRWISE; MAP; MEM] THEN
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
  SUBGOAL_THEN `~(val(config:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (config:int64,64) (word 0,1)`
      then ASSUME_TAC(MATCH_MP S2N_PSKW_NZ (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k) `64`)))))
      else NO_TAC)) [16; 40] THEN
  SUBGOAL_THEN
   `s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data v1)) ((live:H->(int64#num)list) h))
     v2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKW_FREEABLE_FILTER THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. MEM x bl
         ==> MEM x ((live:H->(int64#num)list) h) /\
             ~(FST x = s2n_blobv_data v1)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                           ((live:H->(int64#num)list) h)) /\
             ~(FST x = s2n_blobv_data v2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_PSKW_BL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x bl ==> MEM x ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_PSKW_PREP_TAC 112 THEN
  S2N_RUN_TAC (ex, [layout "s2n_free", S2N_PSKW_EDCF_CALL_TAC]) THEN
  S2N_PSKW_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The calls: s2n_free for the blob by the offset of X0 in the struct, and   *)
(* s2n_early_data_config_free for the config at 96 (its contract for config  *)
(* psk + 96, with the addresses of its blobs in the form of the struct), the *)
(* state of the allocator from the snapshot.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKW_EDCF_TH =
  let th = SPEC `word_add psk (word 96):int64`
                S2N_PSK_WIPE_EDCF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV) th;;



let S2N_PSKW_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x0 = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`read X0`,sv)) asl))) in
    let off = dest_small_numeral(rand(rand x0)) in
    let v = assoc off [72,`b1:num`; 8,`b2:num`; 32,`b3:num`] in
    let hh = S2N_PSKW_SNAP_HEAP asl in
    S2N_PSKW_SUB_TAC (S2N_PSK_WIPE_GCC13_O2_EXEC, S2N_PSKW_FREE)
     ([x0; v; `bl:(int64#num)list`; hh; `cont:int64#num->num`] @
      S2N_PSKW_FREE_REST) k);;

let S2N_PSKW_EDCF_TAC k =
  W(fun (asl,w) ->
    let hh = S2N_PSKW_SNAP_HEAP asl in
    S2N_PSKW_SUB_TAC (S2N_PSK_WIPE_GCC13_O2_EXEC, S2N_PSKW_EDCF_TH)
     ([`b4:num`; `b5:num`; `bl:(int64#num)list`; hh;
       `cont:int64#num->num`] @ S2N_PSKW_FREE_REST) k);;



(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PSK_WIPE_GCC13_O2_EXEC in
  let prep = S2N_PSKW_PREP_TAC 144 in
  MAP_EVERY X_GEN_TAC
   [`psk:int64`; `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`;
    `bl:(int64#num)list`; `h:H`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              WORD_RULE `word_sub (word_add (x:int64) (word 144)) (word 32) =
                         word_add x (word 112)`] THEN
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
  ASM_CASES_TAC `psk:int64 = word 0` THENL
   [(* A NULL psk: the result 0 *)
    ASM_REWRITE_TAC[] THEN prep THEN
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_PSKW_FINAL_TAC `s3:armstate` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(psk:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL; MAP; MEM] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),Var("bl",_)) -> true
    | _ -> false)) THEN
  SUBGOAL_THEN `~(val(psk:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (psk:int64,168) (word 0,1)`
      then ASSUME_TAC(MATCH_MP S2N_PSKW_NZ (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k) `168`)))))
      else NO_TAC)) [8; 32; 72; 96] THEN
  (* The blobs in the live blocks after the frees before them, and bl        *)
  SUBGOAL_THEN
   `s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b1)) ((live:H->(int64#num)list) h))
     b2 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
       (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
               ((live:H->(int64#num)list) h)))
     b3 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b3))
       (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
         (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                 ((live:H->(int64#num)list) h))))
     b4 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data b3))
       (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
         (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                 ((live:H->(int64#num)list) h))))
     b5`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC S2N_PSKW_FREEABLE_FILTER THEN
                                CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. MEM x bl
         ==> MEM x ((live:H->(int64#num)list) h) /\
             ~(FST x = s2n_blobv_data b1)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                           ((live:H->(int64#num)list) h)) /\
             ~(FST x = s2n_blobv_data b2)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
                     (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                             ((live:H->(int64#num)list) h))) /\
             ~(FST x = s2n_blobv_data b3)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data b3))
                     (FILTER (\(q,n). ~(q = s2n_blobv_data b2))
                       (FILTER (\(q,n). ~(q = s2n_blobv_data b1))
                               ((live:H->(int64#num)list) h)))) /\
             ~MEM (FST x) (MAP s2n_blobv_data [b4; b5]))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_PSKW_BL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_blobs_distinct [b4:num; b5]` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  prep THEN
  S2N_RUN_TAC (ex, [layout "s2n_free", S2N_PSKW_CALL_TAC;
                    layout "s2n_early_data_config_free",
                    S2N_PSKW_EDCF_TAC]) THEN
  S2N_PSKW_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* For a struct in a live block: the helpers of                              *)
(* s2n_psk_parameters_wipe_secrets_proof.ml up to S2N_PW_FREE (s2n_free for  *)
(* a blob at an offset of a live block) and its lemmas S2N_PW_CLEAR_ABOVE    *)
(* and S2N_PW_CLEAR_BELOW, copied with the prefix S2N_PSKB_ (and s2n_pskb_   *)
(* for its definitions). The heap tactics there are adapted from             *)
(* utils/alloc_call.ml as in s2n_free_proof.ml.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_EXEC = S2N_PSK_WIPE_GCC13_O2_EXEC;;

let S2N_PSKB_FRAME_SPLIT_CONV =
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

let S2N_PSKB_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PSKB_FRAME_SPLIT_CONV tm in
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

let S2N_PSKB_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PSKB_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PSKB_STACK_BOUND = prove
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

let S2N_PSKB_STACK_NORM_CONV =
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

let S2N_PSKB_SNAPSHOT_TAC sv =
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

let S2N_PSKB_SIDE_TAC =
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

(* ------------------------------------------------------------------------- *)
(* Frames with stores into a block of the owned regions: a store of a word   *)
(* is a store of its bytes (S2N_PSKB_ASSIGNS_MEMORY_BYTES), so that          *)
(* MAYCHANGE_REGIONS_SUBSUMED applies; S2N_PSKB_SUBSUMED_TAC and             *)
(* S2N_PSKB_REBASE_TAC are ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of        *)
(* utils/alloc_call.ml with that case.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_ASSIGNS_COMPOSE_EQ = prove
 (`!(c:(A,B)component) (d1:(B,C)component) (d2:(B,D)component).
     ASSIGNS d1 = ASSIGNS d2 ==> ASSIGNS (c :> d1) = ASSIGNS (c :> d2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`s:A`; `s':A`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d1:(B,C)component) y (read (c:(A,B)component) s)`]);
    DISCH_THEN(X_CHOOSE_THEN `y:D` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d2:(B,D)component) (y:D) (read (c:(A,B)component) s)`])] THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_PSKB_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_PSKB_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_PSKB_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_PSKB_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_PSKB_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PSKB_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PSKB_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PSKB_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* ------------------------------------------------------------------------- *)
(* Snapshots across stores into a part of a live block. The snapshot         *)
(* alloc_snapshot hr h blocks cont s is kept by a write to a range (a,k)     *)
(* contained in a live block (p,n) of h that does not overlap the blocks of  *)
(* the snapshot (S2N_PSKB_SNAPSHOT_SUBBLOCK); S2N_PSKB_SNAPSHOT_FRAME_TAC is *)
(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml with that case for the    *)
(* block in s2n_pskb_subblock (with MEM (p,n) (live h) and                   *)
(* ALL (nonoverlapping (p,n)) blocks among the assumptions), and             *)
(* S2N_PSKB_SNAPSHOT_UPDATE_TAC, S2N_PSKB_FINAL_STATE_TAC and                *)
(* S2N_PSKB_SUB_TAC are ALLOC_SNAPSHOT_UPDATE_TAC, ALLOC_FINAL_STATE_TAC and *)
(* SUB_TAC with it.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_SNAPSHOT_SUBBLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont p n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM (p,n) (live h) /\ ALL (nonoverlapping (p,n)) blocks
     ==> !a k. contained (a,k) (p,n)
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  (SUBGOAL_THEN `nonoverlapping (x:int64,1) (p,n)` MP_TAC THENL
   [FIRST
     [FIRST_X_ASSUM(MP_TAC o SPEC `(p:int64,n:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          concl th = `ALL (nonoverlapping (x:int64,1))
                          ((live:H->(int64#num)list) h)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (nonoverlapping (p:int64,n:num)) blocks` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MESON_TAC[NONOVERLAPPING_SYM]];
    DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(p:int64,n:num)` THEN ASM_REWRITE_TAC[]]));;

(* contained (word_add ad x,k) (ad,n) from val x + k <= n                    *)

let S2N_PSKB_CONTAINED_OFFSET = prove
 (`!(ad:int64) x k n. val x + k <= n ==> contained (word_add ad x,k) (ad,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add (ad:int64) x) ad = x`]);;

let S2N_PSKB_CONTAINED_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_PSKB_CONTAINED_OFFSET THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  W(fun (asl,w) ->
    let facts = filter (fun th -> let c = concl th in
                          (is_binary "<=" c || is_binary "<" c) &&
                          type_of(lhand c) = `:num` &&
                          not(can (find_term (fun t -> match t with
                                Const(n,_) -> mem n ["read"; "word"]
                              | _ -> false)) c)) (map snd asl) in
    MAP_EVERY MP_TAC facts THEN
    SIMP_TAC[MOD_LT; ARITH_RULE
     `a + 24 <= n /\ n < 2 EXP 32 ==> a < 2 EXP 64 /\ a + 16 < 2 EXP 64`] THEN
    ARITH_TAC);;

let s2n_pskb_subblock = ref (None:term option);;

let S2N_PSKB_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let sub_tac =
      match !s2n_pskb_subblock with
        None -> NO_TAC
      | Some pn ->
         (fun (asl,w as g) ->
           let hh = rand(rator(rator(rator snap)))
           and bl = rand(rator(rator snap))
           and lv = rand(rator(rator(concl model_th))) in
           let memt = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                      pn),mk_comb(lv,hh))
           and dist = mk_comb(mk_comb(`ALL:(int64#num->bool)->
                                           (int64#num)list->bool`,
                                      mk_comb(`nonoverlapping:int64#num->
                                                int64#num->bool`,pn)),bl) in
           let mth = snd(find (fun (_,th) -> aconv (concl th) memt) asl)
           and dth = snd(find (fun (_,th) -> aconv (concl th) dist) asl) in
           let subth = MATCH_MP
             (ISPECL [regions] S2N_PSKB_SNAPSHOT_SUBBLOCK)
             (CONJ model_th (CONJ blocks_th (CONJ mth dth))) in
           (MATCH_MP_TAC subth THEN S2N_PSKB_CONTAINED_TAC) g) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_leaf_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE sub_tac in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_leaf_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_leaf_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_PSKB_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_PSKB_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_PSKB_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_PSKB_FINAL_STATE_TAC sv =
  S2N_PSKB_IDEMPOT_TAC THEN
  S2N_PSKB_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_PSKB_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;
(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_PSKB_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_PSKB_IDEMPOT_TAC THEN
    S2N_PSKB_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PSKB_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PSKB_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_PSKB_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PSKB_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PSKB_SUB_TAC = S2N_PSKB_SUB_HOOK_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The live blocks after free h p and that they are in the owned regions (as *)
(* in s2n_free_without_wipe_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_LIVE_FREE = prove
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
(* The bytes of a live block (ad,an) around the 24 bytes of a blob at offset *)
(* off: split into the three parts, combined again with the blob 0, and the  *)
(* result as s2n_bytes_clear.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_SPLIT = prove
 (`!(ad:int64) an off c s.
     read (memory :> bytes(ad,an)) s = c /\ off + 24 <= an
     ==> read (memory :> bytes(ad,off)) s = c MOD 2 EXP (8 * off) /\
         read (memory :> bytes(word_add ad (word off),24)) s =
         c DIV 2 EXP (8 * off) MOD 2 EXP (8 * 24) /\
         read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24)))
              s = c DIV 2 EXP (8 * (off + 24))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD; READ_BYTES_DIV] THEN
  SUBGOAL_THEN `MIN an off = off /\ MIN (an - off) 24 = 24`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MIN] THEN CONJ_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_PSKB_COMBINE = prove
 (`!(ad:int64) an off x1 x3 s.
     off + 24 <= an /\
     read (memory :> bytes(ad,off)) s = x1 /\
     read (memory :> bytes(word_add ad (word off),24)) s = 0 /\
     read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24))) s =
     x3
     ==> read (memory :> bytes(ad,an)) s = x1 + 2 EXP (8 * (off + 24)) * x3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `an = off + 24 + (an - (off + 24))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC;
              MULT_CLAUSES]);;

let S2N_PSKB_CLEAR = prove
 (`!c off. s2n_bytes_clear c off 24 =
           c MOD 2 EXP (8 * off) +
           2 EXP (8 * (off + 24)) * c DIV 2 EXP (8 * (off + 24))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_bytes_clear] THEN
  ABBREV_TAC `p = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `2 EXP (8 * (off + 24)) = p * 2 EXP (8 * 24)` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD]; ALL_TAC] THEN
  ABBREV_TAC `q = 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`c:num`; `p:num`] DIVISION) THEN
  MP_TAC(SPECL [`c DIV p`; `q:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = c DIV p` THEN ABBREV_TAC `y = x DIV q` THEN
  ABBREV_TAC `r1 = c MOD p` THEN ABBREV_TAC `r2 = x MOD q` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `c:num`
                          then SUBST1_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:num`
                          then SUBST1_TAC th else NO_TAC) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_AC] THEN
  ARITH_TAC);;

let S2N_PSKB_CLEAR_IDEMPOT = prove
 (`!c off. s2n_bytes_clear (s2n_bytes_clear c off 24) off 24 =
           s2n_bytes_clear c off 24`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PSKB_CLEAR] THEN
  ABBREV_TAC `p = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `2 EXP (8 * (off + 24)) = p * 2 EXP 192` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p * 2 EXP 192 = 0) /\ c MOD p < p * 2 EXP 192 /\
    ((p * 2 EXP 192) * c DIV (p * 2 EXP 192)) MOD p = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[MOD_LT_EQ] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `p = p * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC;
      REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[MOD_MULT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`c MOD p`; `(p * 2 EXP 192) * c DIV (p * 2 EXP 192)`;
                `p:num`] (GSYM MOD_ADD_MOD)) THEN
  ASM_SIMP_TAC[MOD_MOD_REFL; ADD_CLAUSES]);;

let S2N_PSKB_BLOCK_END = prove
 (`!(ad:int64) an off c s.
     off + 24 <= an /\
     read (memory :> bytes(ad,off)) s = c MOD 2 EXP (8 * off) /\
     read (memory :> bytes64(word_add ad (word off))) s = word 0 /\
     read (memory :> bytes64(word_add ad (word(off + 8)))) s = word 0 /\
     read (memory :> bytes64(word_add ad (word(off + 16)))) s = word 0 /\
     read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24))) s =
     c DIV 2 EXP (8 * (off + 24))
     ==> read (memory :> bytes(ad,an)) s = s2n_bytes_clear c off 24`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PSKB_CLEAR] THEN
  MATCH_MP_TAC S2N_PSKB_COMBINE THEN ASM_REWRITE_TAC[S2N_READ_BYTES24] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; VAL_WORD_0] THEN
  ARITH_TAC);;

let S2N_PSKB_BLOB_FIELDS = prove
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

let S2N_PSKB_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_PSKB_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_PSKB_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_PSKB_ASSIGNS_BYTES_0; SEQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the live blocks: a block apart from the others, contents     *)
(* over a filtered list, and the blob's block apart from the list.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_PSKB_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ (!x. MEM x l ==> MEM x (live h))
     ==> ALL (nonoverlapping (p,n)) (FILTER (\x. ~(x = (p,n))) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `x:int64#num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`;
                 `(p:int64,n:num)`; `x:int64#num`] S2N_PSKB_PAIRWISE_MEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  DISCH_THEN DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_PSKB_CONT_EXTEND = prove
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

let S2N_PSKB_ALL_INSERT = prove
 (`!s (f:int64#num->num) p y l.
     ALL (\x. read (memory :> bytes x) s = f x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = y
     ==> ALL (\x. read (memory :> bytes x) s = (if x = p then y else f x)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  STRIP_TAC THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let S2N_PSKB_ALL_FINAL = prove
 (`!s (cc:int64#num->num) (ccx:int64#num->num) p (f:int64#num->num) l bl.
     (!x. MEM x bl ==> MEM x l) /\
     (!x. MEM x bl /\ ~(x = p) ==> ccx x = cc x) /\
     ALL (\x. read (memory :> bytes x) s = ccx x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = f p
     ==> ALL (\x. read (memory :> bytes x) s = (if x = p then f x else cc x))
             bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  STRIP_TAC THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_PSKB_ALL_FILTER_SUB = prove
 (`!(P:A->bool) Q l l'.
     ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P (FILTER Q l')`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_PSKB_FWW: s2n_free_without_wipe for a blob that s2n_blob_freeable     *)
(* covers, at the offset off of a live block (ad,an) of the list bl: the     *)
(* blob's block is freed (if it has one), and the blob's 24 bytes in the     *)
(* block become 0; the other blocks of bl keep their contents cc.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The contents of the blocks after a blob at offset off of the block p is   *)
(* zeroed (s2n_pskb_clr), and the state of the allocator after the release   *)
(* of the blob v (s2n_pskb_fr: unchanged for an empty blob).                 *)
(* ------------------------------------------------------------------------- *)

let s2n_pskb_clr = new_definition
 `s2n_pskb_clr (cc:int64#num->num) p off blk =
    if blk = p then s2n_bytes_clear (cc blk) off 24 else cc blk`;;

let s2n_pskb_fr = new_definition
 `s2n_pskb_fr (free:H->int64->H) h v =
    if s2n_blobv_data v = word 0 then h else free h (s2n_blobv_data v)`;;

let S2N_PSKB_FWW_STMT =
 `!b v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     b = word_add ad (word off) /\ off + 24 <= an /\ an < 2 EXP 32 /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 48)),sk + 48]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_without_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes(b,24)) s = v /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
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
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (s2n_pskb_fr free h v) s /\
               live (s2n_pskb_fr free h v) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_pskb_clr cc (ad,an) off blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* A part of a block in the owned regions is in them                         *)

let S2N_PSKB_SUBRANGE_REGIONS = prove
 (`!(ad:int64) an off k regions.
     EX (contained (ad,an)) regions /\ off + k <= an /\ an < 2 EXP 32
     ==> EX (contained (word_add ad (word off),k)) regions`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `EX (contained (ad:int64,an:num)) regions` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int64`; `rn:num`] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `ad:int64` THEN
  EXISTS_TAC `an:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PSKB_CONTAINED_OFFSET THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `off < 2 EXP 64` (fun th -> SIMP_TAC[th; MOD_LT]) THEN
  ASM_ARITH_TAC);;

let S2N_PSKB_STORE_REGIONS_TAC =
  MAP_EVERY (fun k ->
    let offk = if k = 0 then `off:num` else
               mk_binop `(+):num->num->num` `off:num` (mk_small_numeral k) in
    MP_TAC(SPECL [`ad:int64`; `an:num`; offk; `8`;
                  `regions:(int64#num)list`] S2N_PSKB_SUBRANGE_REGIONS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `off + 24 <= an` THEN ARITH_TAC;
      DISCH_TAC]) [0; 8; 16];;

(* The setup of S2N_PSKB_FWW after the case splits: the stack, the preserved *)
(* registers, the initial state, extra facts (pre), the fields of the blob,  *)
(* the block (ad,an) of the blob in three parts, and the snapshot of the     *)
(* other live blocks of the state hh' after the call (with the contents of   *)
(* bl from cc and the others from the ghost mb)                              *)

let S2N_PSKB_FWW_SETUP_TAC (pre:tactic) hh' =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKB_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN pre THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) o
    MATCH_MP S2N_PSKB_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) =
                     `read (memory :> bytes(word_add ad (word off),24)) s0`))
  THEN
  (* The block of the blob, in three parts                                   *)
  SUBGOAL_THEN `read (memory :> bytes(ad,an)) s0 = cc(ad:int64,an:num)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),Var("bl",_)) -> true | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
     `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read (memory :> bytes(ad,an)) s0`
    then STRIP_ASSUME_TAC(MATCH_MP S2N_PSKB_SPLIT
           (CONJ th (ASSUME `off + 24 <= an`)))
    else NO_TAC) THEN
  (* The block in the owned regions, apart from the rest                     *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EX (contained (ad:int64,an:num)) regions` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ad:int64,an:num)) regions` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64) (val(ad:int64),an) (0,1)`
    then ASSUME_TAC(MATCH_MP
           (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PSKB_NZ)
           (CONJ th (MATCH_MP (ARITH_RULE `off + 24 <= an ==> off < an`)
                              (ASSUME `off + 24 <= an`))))
    else NO_TAC) THEN
  (* The snapshot of the other live blocks of hh'                            *)
  ABBREV_TAC `ccx = \x:int64#num. if MEM x bl then (cc:int64#num->num) x
                                  else (mb:int64#num->num) x` THEN
  W(fun (asl,w) ->
    let lst = vsubst [hh',`hh:H`]
      `FILTER (\x. ~(x = (ad:int64,an:num)))
              ((live:H->(int64#num)list) hh)` in
    let liv = vsubst [hh',`hh:H`] `(live:H->(int64#num)list) hh` in
    SUBGOAL_THEN (mk_forall(`x:int64#num`,
        mk_imp(mk_comb(`MEM:int64#num->(int64#num)list->bool`,`x:int64#num`)
                |> fun t -> mk_comb(t,liv),
               `MEM (x:int64#num) ((live:H->(int64#num)list) h)`)))
    ASSUME_TAC THENL
     [FIRST [FIRST_ASSUM ACCEPT_TAC;
             ASM_REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\b. EX (contained b) (regions:(int64#num)list))`,lst))
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PSKB_ALL_FILTER_SUB THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (nonoverlapping (ad:int64,an:num))`,lst))
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PSKB_LIVE_APART THEN
      MAP_EVERY EXISTS_TAC
       [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
        `s0:armstate`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\x. read (memory :> bytes x) s0 =
                        (ccx:int64#num->num) x)`,lst))
    ASSUME_TAC THENL
     [EXPAND_TAC "ccx" THEN BETA_TAC THEN
      MATCH_MP_TAC S2N_PSKB_CONT_EXTEND THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  S2N_PSKB_SNAPSHOT_TAC `s0:armstate`;;

(* !x. MEM x bl ==> MEM x l, for l the live blocks of h or of free h d       *)

let S2N_PSKB_SUBLIST_TAC =
  TRY(FIRST_ASSUM(fun th ->
        if is_eq(concl th) && is_comb(rhs(concl th)) &&
           rator(rhs(concl th)) = `live:H->(int64#num)list`
        then REWRITE_TAC[SYM th] else NO_TAC)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`p1:int64`; `p2:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `bl:(int64#num)list`)) (concl th)
    then MP_TAC(SPEC `(p1:int64,p2:num)` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* Path 3 of S2N_PSKB_FWW: the call of the free callback                     *)

let S2N_PSKB_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

let S2N_PSKB_ALL_INSERT_ABBREV = prove
 (`!s (f:int64#num->num) p y l g.
     (\x. if x = p then y else f x) = g /\
     ALL (\x. read (memory :> bytes x) s = f x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = y
     ==> ALL (\x. read (memory :> bytes x) s = g x) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  BETA_TAC THEN MATCH_MP_TAC S2N_PSKB_ALL_INSERT THEN ASM_REWRITE_TAC[]);;

(* After the initial state: the live blocks after the free, the block of the *)
(* blob among them, and the block of the data                                *)

let S2N_PSKB_FWW_PRE3_TAC =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `s2n_blobv_data v`]
               S2N_PSKB_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `val(s2n_blobv_alloc v)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!x. MEM x ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))
        ==> MEM x (live h)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ad:int64 = s2n_blobv_data v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `bl:(int64#num)list`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[FST] o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (ad:int64,an:num)
        ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) =
         `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. MEM (s2n_blobv_data v,n) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [EXISTS_TAC `val(s2n_blobv_alloc v)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))`));;

(* Before the call (at the state of its entry): the block of the blob from   *)
(* its parts, and the contents cc2 of the live blocks after the free         *)

let S2N_PSKB_FWW_CALLPRE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let t1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) =
               vsubst [sv,`s:armstate`]
                `read (memory :> bytes(ad:int64,off:num)) s`) asl) in
    let c = lhand(rhs(concl t1)) in
    let ab = vsubst [c,`c:num`]
     `cc2 = \x:int64#num. if x = (ad:int64,an:num)
                          then s2n_bytes_clear c off 24
                          else (ccx:int64#num->num) x` in
    MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; c; sv] S2N_PSKB_BLOCK_END)
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC ab) THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let lv = `FILTER (\x:int64#num. ~(x = (ad,an)))
               ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))` in
    let allth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s)),Comb(Var("ccx",_),_)))),l) ->
          s = sv && aconv l lv
      | _ -> false) asl)
    and blkth = snd(find (fun (_,th) -> is_eq(concl th) &&
       lhand(concl th) =
       vsubst [sv,`s:armstate`] `read (memory :> bytes(ad:int64,an:num)) s`)
       asl)
    and abth = snd(find (fun (_,th) -> is_eq(concl th) &&
       rhs(concl th) = `cc2:int64#num->num`) asl) in
    ASSUME_TAC(MATCH_MP S2N_PSKB_ALL_INSERT_ABBREV
                (CONJ abth (CONJ allth blkth)))) THEN
  S2N_PSKB_STORE_REGIONS_TAC;;

(* After the call, at the state with the number k: the block of the blob     *)
(* from the contents cc2, in three parts, and the snapshot of the other live *)
(* blocks                                                                    *)

let S2N_PSKB_FWW_CALLPOST_TAC k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let lv = `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))` in
  W(fun (asl,w) ->
    let allth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s)),Comb(Var("cc2",_),_)))),l) ->
          s = sv && l = lv
      | _ -> false) asl)
    and memth = snd(find (fun (_,th) -> concl th =
       `MEM (ad:int64,an:num)
            ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))`) asl)
    and abth = snd(find (fun (_,th) -> is_eq(concl th) &&
       rhs(concl th) = `cc2:int64#num->num`) asl) in
    let bth = MP (SPEC `(ad:int64,an:num)`
                   (REWRITE_RULE[GSYM ALL_MEM] allth)) memth in
    let bth' = CONV_RULE(RAND_CONV(REWRITE_CONV[SYM abth])) bth in
    let fth = SPEC `\x:int64#num. ~(x = (ad,an))`
                (MATCH_MP S2N_PSKB_ALL_FILTER allth) in
    ASSUME_TAC bth' THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_PSKB_SPLIT
                      (CONJ bth' (ASSUME `off + 24 <= an`))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl allth)) THEN
    ASSUME_TAC fth THEN S2N_PSKB_SNAPSHOT_TAC sv);;

let S2N_PSKB_FWW_RUN_TAC =
  let ex = S2N_PSKB_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and fr = S2N_PSKB_SUB_HOOK_TAC S2N_PSKB_FWW_CALLPRE_TAC
   (ex, S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`word_add ad (word off):int64`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_mem_free_no_mlock_impl",
    (fun k -> fr [`s2n_blobv_data v`; `h:H`; `cc2:int64#num->num`;
                  `pc:num`; `read X30 s`; `read SP s`;
                  `regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
                  `sk:num`; `ea:int64`; `el:num`; `ev:num`] k THEN
              S2N_PSKB_FWW_CALLPOST_TAC k)]);;

(* The end of a path with the contents cname of the other live blocks        *)

let S2N_PSKB_FWW_END_TAC cname sv =
  W(fun (asl,w) ->
    let t1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) =
               vsubst [sv,`s:armstate`]
                `read (memory :> bytes(ad:int64,off:num)) s`) asl) in
    let c = lhand(rhs(concl t1)) in
    MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; c; sv] S2N_PSKB_BLOCK_END)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_PSKB_CLEAR_IDEMPOT] THEN DISCH_TAC]) THEN
  S2N_PSKB_STORE_REGIONS_TAC THEN
  S2N_PSKB_FINAL_STATE_TAC sv THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
      FIRST_ASSUM(fun th ->
        if aconv (concl th)
           `ALL (\(p:int64,n:num). ~(p = word 0))
                ((live:H->(int64#num)list) h)`
        then ACCEPT_TAC th else NO_TAC) THEN NO_TAC) THEN
  W(fun (asl,w) ->
    let lst = match concl(snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
            Comb(Comb(Const("read",_),_),s)),Comb(Var(n,_),_)))),_)
            -> s = sv && n = cname
        | _ -> false) asl)) with Comb(_,l) -> l | _ -> failwith "lst" in
    let l = match lst with Comb(_,l) -> l | _ -> failwith "l" in
    let ccv = mk_var(cname,`:int64#num->num`) in
    MATCH_MP_TAC(ISPECL [sv; `cc:int64#num->num`; ccv;
                         `(ad:int64,an:num)`] S2N_PSKB_ALL_FINAL) THEN
    EXISTS_TAC l THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [S2N_PSKB_SUBLIST_TAC;
      (if cname = "cc2" then EXPAND_TAC "cc2" else ALL_TAC) THEN
      EXPAND_TAC "ccx" THEN SIMP_TAC[]]);;

(* The whole path: S2N_RUN_TAC with the calls of s2n_blob_validate and of    *)
(* the free callback, and the branches resolved by S2N_PC_TAC                *)

let S2N_PSKB_DRIVE_TAC run ths =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl))) in
      if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
      else ALL_TAC) in
  run THEN loop 6;;

let S2N_PSKB_JOIN_0 = prove
 (`word_join (word 0:int32) (word 0:int32):int64 = word 0`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_PSKB_FWW_THS =
  [VAL_EQ_0; VAL_WORD_0; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
   ARITH; WORD_ZX_ZX_32_64; S2N_PSKB_JOIN_0];;

let S2N_PSKB_FWW = prove
 (S2N_PSKB_FWW_STMT,
  let path setup run endt =
    setup THEN
    (fun g -> s2n_pskb_subblock := Some `(ad:int64,an:num)`; ALL_TAC g) THEN
    S2N_PSKB_DRIVE_TAC run S2N_PSKB_FWW_THS THEN
    W(fun (asl,w) -> endt (rand w)) in
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `v:num`; `ad:int64`; `an:num`; `off:num`;
    `bl:(int64#num)list`; `h:H`; `cc:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_pskb_fr; s2n_pskb_clr] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:int64`)) THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `bit 0 (s2n_blobv_flags v)` THENL
     [(* An empty growable blob: its 24 bytes become 0 *)
      path (S2N_PSKB_FWW_SETUP_TAC ALL_TAC `h:H`) S2N_PSKB_FWW_RUN_TAC
           (S2N_PSKB_FWW_END_TAC "ccx");
      (* An empty static blob: the test of its two sizes, then the same      *)
      path (S2N_PSKB_FWW_SETUP_TAC ALL_TAC `h:H` THEN
            MP_TAC(ISPECL [`memory`; `word_add ad (word (off + 8)):int64`;
                           `s0:armstate`]
                   (el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
            REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                        ARITH_RULE `(off + 8) + 4 = off + 12`] THEN
            ASM_REWRITE_TAC[S2N_PSKB_JOIN_0] THEN DISCH_TAC)
           S2N_PSKB_FWW_RUN_TAC (S2N_PSKB_FWW_END_TAC "ccx")];
    (* A blob with memory: the call of the free callback                     *)
    path (S2N_PSKB_FWW_SETUP_TAC S2N_PSKB_FWW_PRE3_TAC
           `(free:H->int64->H) h (s2n_blobv_data v)`)
         S2N_PSKB_FWW_RUN_TAC (S2N_PSKB_FWW_END_TAC "cc2")]);;

(* ------------------------------------------------------------------------- *)
(* S2N_PSKB_FREE: s2n_free for a blob v that s2n_blob_freeable covers, at    *)
(* the offset off of a live block (ad,an) of the list bl (whose contents cc  *)
(* give the blob): s2n_blob_zero zeroes the blob's block (if it has one),    *)
(* and S2N_PSKB_FWW frees it and zeroes the blob's 24 bytes.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_FREE_STMT =
 `!v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + 24 <= an /\ an < 2 EXP 32 /\
     cc(ad,an) DIV 2 EXP (8 * off) MOD 2 EXP 192 = v /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (s2n_pskb_fr free h v) s /\
               live (s2n_pskb_fr free h v) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_pskb_clr cc (ad,an) off blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* s2n_blob_zero for an empty blob, without the empty range in its frame     *)

let S2N_PSKB_BLOB_ZERO_EMPTY =
  let th = SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
                 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GEN `b:int64`
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `MAX 0 0 = 0`;
                 READ_MEMORY_BYTES_TRIVIAL;
                 S2N_PSKB_MAYCHANGE_BYTES_0] th);;

let S2N_PSKB_ALL_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* A live block is apart from the live blocks at other addresses             *)

let S2N_PSKB_LIVE_APART2 = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\
     (!x. MEM x l ==> MEM x (live h) /\ ~(FST x = p))
     ==> ALL (nonoverlapping (p,n)) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FILTER (\x. ~(x = (p:int64,n:num))) l = l` MP_TAC THENL
   [MATCH_MP_TAC FILTER_ALL THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC S2N_PSKB_LIVE_APART THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `h:H`; `s:armstate`] THEN
  ASM_MESON_TAC[]);;

let S2N_PSKB_FREE_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`v:num`; `ad:int64`; `an:num`; `off:num`; `bl:(int64#num)list`; `h:H`;
    `cc:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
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
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. MEM x bl ==> MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC;;

(* The setup after the case split, up to the initial state s0: the block of  *)
(* the blob in the owned regions, apart from the rest, the blob's 24 bytes   *)
(* and fields from the block, extra facts (for a blob with memory), and the  *)
(* snapshot of bl                                                            *)

let S2N_PSKB_FREE_PREP_TAC (extra:tactic) =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 80 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKB_STACK_BOUND THEN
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
   [MATCH_MP_TAC S2N_PSKB_ALL_SUB THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (ad:int64,an:num)) regions` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Var("bl",_)) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ad:int64,an:num)) regions` THEN
  MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; `24`;
                `regions:(int64#num)list`] S2N_PSKB_SUBRANGE_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (word_add (ad:int64) (word off),24)) regions` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64) (val(ad:int64),an) (0,1)`
    then ASSUME_TAC(MATCH_MP
           (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PSKB_NZ)
           (CONJ th (MATCH_MP (ARITH_RULE `off + 24 <= an ==> off < an`)
                              (ASSUME `off + 24 <= an`))))
    else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes(ad,an)) s0 = cc(ad:int64,an:num)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),_),_))),
           Var("bl",_)) -> true
    | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
     `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(ad,an)) s0`
    then MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP S2N_PSKB_SPLIT
           (CONJ th (ASSUME `off + 24 <= an`)))))
    else NO_TAC) THEN
  REWRITE_TAC[ARITH_RULE `8 * 24 = 192`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) o
    MATCH_MP S2N_PSKB_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) =
                     `read (memory :> bytes(word_add ad (word off),24))
                           s0`)) THEN
  extra THEN
  S2N_PSKB_SNAPSHOT_TAC `s0:armstate`;;

let S2N_PSKB_FREE_EXTRA_TAC =
  (* with the data pointer d and the allocated size al of the blob           *)
  SUBGOAL_THEN
   `MAX (val(s2n_blobv_size v)) (val(al:int32)) =
    val(al:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(s2n_blobv_size v) <= val(al:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EX (contained (d:int64,val(al:int32))) regions`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(d:int64,val(al:int32))` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (d:int64,val(al:int32))) regions` THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (d:int64,val(al:int32)))
        (bl:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKB_LIVE_APART2 THEN
    MAP_EVERY EXISTS_TAC
     [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
      `s0:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (ad:int64) (word off),24)
                   (d:int64,val(al:int32))`
  (ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(ad:int64,an:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PSKB_CONTAINED_OFFSET THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `off < 2 EXP 64` (fun th -> SIMP_TAC[th; MOD_LT]) THEN
      MAP_EVERY UNDISCH_TAC [`off + 24 <= an`; `an < 2 EXP 32`] THEN
      ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          concl th =
          `ALL (nonoverlapping (d:int64,val(al:int32)))
               (bl:(int64#num)list)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_PSKB_FREE = prove
 (S2N_PSKB_FREE_STMT,
  let ex = S2N_PSKB_EXEC in
  let bz = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and bz0 = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_PSKB_BLOB_ZERO_EMPTY)
  and fw = S2N_PSKB_SUB_TAC (ex, S2N_PSKB_FWW) in
  let tail =
    ARM_STEPS_TAC ex (7--9) THEN
    fw [`word_add ad (word off):int64`; `v:num`; `ad:int64`; `an:num`;
        `off:num`; `bl:(int64#num)list`; `h:H`; `cc:int64#num->num`;
        `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
        `align:num`; `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--15) THEN
    S2N_PSKB_FINAL_STATE_TAC `s15:armstate` THEN ASM_REWRITE_TAC[] in
  S2N_PSKB_FREE_INTRO_TAC THENL
   [(* An empty blob: s2n_blob_zero zeroes nothing *)
    S2N_PSKB_FREE_PREP_TAC ALL_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),Var("s0",_))),r)
        when mem r [`s2n_blobv_data v`; `s2n_blobv_size v`;
                    `s2n_blobv_alloc v`] ->
        ASSUME_TAC(REWRITE_RULE[ASSUME `s2n_blobv_data v = word 0`;
                                ASSUME `s2n_blobv_size v = word 0`;
                                ASSUME `s2n_blobv_alloc v = word 0`] th)
      | _ -> NO_TAC)) THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz0 [`word_add ad (word off):int64`; `pc:num`; `read X30 s`;
         `read SP s`; `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] 6 THEN
    tail;
    (* A blob with memory: s2n_blob_zero zeroes its block                    *)
    ABBREV_TAC `d = s2n_blobv_data v` THEN
    ABBREV_TAC `al = s2n_blobv_alloc v` THEN
    S2N_PSKB_FREE_PREP_TAC S2N_PSKB_FREE_EXTRA_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz [`word_add ad (word off):int64`; `d:int64`; `s2n_blobv_size v`;
        `al:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 6 THEN
    tail]);;

(* ------------------------------------------------------------------------- *)
(* Bytes outside a zeroed range are kept (S2N_PSKB_CLEAR_BELOW/ABOVE).       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_CLEAR_ABOVE = prove
 (`!x a off. a + 24 <= off
             ==> s2n_bytes_clear x a 24 DIV 2 EXP (8 * off) =
                 x DIV 2 EXP (8 * off)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PSKB_CLEAR] THEN
  ABBREV_TAC `pq = 2 EXP (8 * (a + 24))` THEN
  SUBGOAL_THEN `2 EXP (8 * off) = pq * 2 EXP (8 * (off - (a + 24)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pq" THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `a + 24 <= off` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(pq = 0) /\ x MOD 2 EXP (8 * a) < pq` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pq" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (8 * a)` THEN
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_PSKB_CLEAR_BELOW = prove
 (`!x a off. off + 24 <= a
             ==> s2n_bytes_clear x a 24 DIV 2 EXP (8 * off) MOD 2 EXP 192 =
                 x DIV 2 EXP (8 * off) MOD 2 EXP 192`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PSKB_CLEAR] THEN
  ABBREV_TAC `r = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP (8 * a) = (r * 2 EXP 192) * 2 EXP (8 * (a - (off + 24)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `off + 24 <= a` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP (8 * (a + 24)) =
    r * (2 EXP 192 * 2 EXP (8 * (a - (off + 24))) * 2 EXP 192)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[DIV_MULT_ADD] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MULT_ASSOC; MOD_MULT_ADD] THEN
  ASM_REWRITE_TAC[DIV_MOD] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; MOD_MOD]);;

(* ------------------------------------------------------------------------- *)
(* The statements for a struct in a live block: the calls of s2n_free go     *)
(* through S2N_PSKB_FREE, with the blob value from the contents of the block *)
(* (blobs outside the zeroed ranges are kept: S2N_PSKB_CLR_KEEP), the X0     *)
(* address in the form word_add ad (word off), and the state of the          *)
(* allocator and the contents of bl from the snapshot.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_CLR_KEEP = prove
 (`!cc p a b. a + 24 <= b \/ b + 24 <= a
              ==> s2n_pskb_clr cc p a p DIV 2 EXP (8 * b) MOD 2 EXP 192 =
                  cc p DIV 2 EXP (8 * b) MOD 2 EXP 192`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pskb_clr] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[S2N_PSKB_CLEAR_ABOVE];
    ASM_SIMP_TAC[S2N_PSKB_CLEAR_BELOW]]);;

let S2N_PSKB_CLR2 = prove
 (`!cc p a b blk.
     s2n_pskb_clr (s2n_pskb_clr cc p a) p b blk =
     if blk = p then s2n_bytes_clear (s2n_bytes_clear (cc blk) a 24) b 24
     else cc blk`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pskb_clr] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PSKB_WIPED_PT = prove
 (`!cc p off blk.
     (if blk = p
      then s2n_bytes_clear
            (s2n_bytes_clear
              (s2n_pskb_clr (s2n_pskb_clr (s2n_pskb_clr cc p (off + 72))
                                          p (off + 8)) p (off + 32) blk)
              (off + 112) 24)
            (off + 136) 24
      else s2n_pskb_clr (s2n_pskb_clr (s2n_pskb_clr cc p (off + 72))
                                      p (off + 8)) p (off + 32) blk) =
     (if blk = p then s2n_psk_wiped (cc blk) off else cc blk)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pskb_clr; s2n_psk_wiped] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PSKB_KEEP_CONV =
  let th = SPEC_ALL S2N_PSKB_CLR_KEEP in
  let pat = lhs(rand(concl th)) in
  fun tm ->
    let th' = INSTANTIATE (term_match [] pat tm) th in
    MP th' (ARITH_RULE(lhand(concl th')));;

(* The fact c (ad,an) DIV 2 EXP (8 * k) MOD 2 EXP 192 = v for the contents   *)
(* c of the snapshot, from the abbreviation of v                             *)

let S2N_PSKB_BLOB_FACT_TAC c k v =
  let fact = vsubst [c,`c:int64#num->num`; k,`k:num`; v,`v:num`]
    `(c:int64#num->num) (ad,an) DIV 2 EXP (8 * k) MOD 2 EXP 192 = v` in
  SUBGOAL_THEN fact ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV(REPEATC S2N_PSKB_KEEP_CONV)) THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]);
    ALL_TAC];;

let S2N_PSKB_SNAP asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "S2N_PSKB_SNAP";;

let S2N_PSKB_X0_NORM_TAC sv =
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] o check (fun th ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`read X0`,sv)));;

let S2N_PSKB_CALL_TAC tbl k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PSKB_X0_NORM_TAC sv THEN
  W(fun (asl,w) ->
    let x0 = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`read X0`,sv)) asl))) in
    let offt = rand(rand x0) in
    let v = assoc offt tbl in
    let hh,c = S2N_PSKB_SNAP asl in
    S2N_PSKB_BLOB_FACT_TAC c offt v THEN
    S2N_PSKB_SUB_TAC (S2N_PSKB_EXEC, S2N_PSKB_FREE)
     ([v; `ad:int64`; `an:num`; offt; `bl:(int64#num)list`; hh; c] @
      S2N_PSKW_FREE_REST) k);;

(* The struct at word_add ad (word off) is not NULL                          *)

let S2N_PSKB_NZ_TAC =
  SUBGOAL_THEN `~(word_add ad (word off):int64 = word 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `EX (contained (ad:int64,an)) regions` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          match concl th with
            Comb(Comb(Const("ALL",_),
                      Abs(_,Comb(Comb(Const("EX",_),_),_))),l) ->
              l = `(live:H->(int64#num)list) h`
          | _ -> false)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP EX_CONTAINED_NONOVERLAPPING
        (CONJ th (ASSUME `ALL (nonoverlapping (word 0:int64,1)) regions`))))
    THEN
    DISCH_THEN(MP_TAC o C CONJ (ASSUME `off < an`)) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP S2N_PSKB_NZ);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_add ad (word off):int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* The end: the contents of bl and the state of the allocator                *)

let S2N_PSKB_END_TAC ths =
  W(fun (asl,w) -> S2N_PSKB_FINAL_STATE_TAC (rand w)) THEN
  RULE_ASSUM_TAC BETA_RULE THEN RULE_ASSUM_TAC(REWRITE_RULE ths) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_blobs_free_heap; s2n_blob_free_heap;
                              s2n_pskb_fr]) THEN
  REWRITE_TAC[s2n_blobs_free_heap; s2n_blob_free_heap] THEN
  ASM_REWRITE_TAC[S2N_PSKW_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MEM; MAP] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT;;

(* The set-up of the hypotheses (as for the other statements)                *)

let S2N_PSKB_DISCH_TAC =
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
    ASSUME_TAC msc THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_PSKB_REST_VARS =
  [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

(* ------------------------------------------------------------------------- *)
(* s2n_early_data_config_free for a config in a live block.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PSKB_EXEC in
  MAP_EVERY X_GEN_TAC
   [`ad:int64`; `an:num`; `off:num`; `bl:(int64#num)list`; `h:H`;
    `cc:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC S2N_PSKB_REST_VARS THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_edcf_blobs; s2n_blobs_distinct; PAIRWISE; MAP; MEM] THEN
  ABBREV_TAC `w1 = (cc:int64#num->num)(ad,an) DIV 2 EXP (8 * (off + 16))
                   MOD 2 EXP 192` THEN
  ABBREV_TAC `w2 = (cc:int64#num->num)(ad,an) DIV 2 EXP (8 * (off + 40))
                   MOD 2 EXP 192` THEN
  S2N_PSKB_DISCH_TAC THEN
  (fun g -> s2n_pskb_subblock := None; ALL_TAC g) THEN
  SUBGOAL_THEN `(off + 16) + 24 <= an /\ (off + 40) + 24 <= an /\ off < an`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `off + 64 <= an` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data w1)) ((live:H->(int64#num)list) h))
     w2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PSKW_FREEABLE_FILTER THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. MEM x bl
         ==> MEM x ((live:H->(int64#num)list) h) /\
             ~(FST x = s2n_blobv_data w1)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data w1))
                           ((live:H->(int64#num)list) h)) /\
             ~(FST x = s2n_blobv_data w2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN S2N_PSKW_BL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x bl ==> MEM x ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_PSKW_PREP_TAC 112 THEN S2N_PSKB_NZ_TAC THEN
  S2N_RUN_TAC (ex, [layout "s2n_free",
                    S2N_PSKB_CALL_TAC [`off + 16`,`w1:num`;
                                       `off + 40`,`w2:num`]]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PSKB_CLR2]) THEN
  S2N_PSKB_END_TAC [S2N_PSKB_CLR2]);;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_wipe for a psk in a live block.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSKB_EDCF_TH =
  REWRITE_RULE[s2n_edcf_blobs;
               ARITH_RULE `(off + 96) + 16 = off + 112 /\
                           (off + 96) + 40 = off + 136 /\
                           (off + 96) + 64 = off + 160`]
   (SPECL [`ad:int64`; `an:num`; `off + 96`]
          S2N_PSK_WIPE_EDCF_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The contents of bl after the call, ALL (\b. read ... = E[b]) bl, in the   *)
(* form ALL (\b. read ... = (\b. E[b]) b) bl that S2N_PSKW_SNAPSHOT_TAC      *)
(* takes                                                                     *)

let S2N_PSKB_ETA_RULE th =
  let f = lhand(concl th) in
  let b,bod = dest_abs f in
  let e = rhs bod in
  let eqth = SYM(BETA_CONV(mk_comb(mk_abs(b,e),b))) in
  CONV_RULE(RATOR_CONV(RAND_CONV(ABS_CONV(RAND_CONV(K eqth))))) th;;

let S2N_PSKB_EDCF_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  S2N_PSKB_X0_NORM_TAC sv THEN
  W(fun (asl,w) ->
    let hh,c = S2N_PSKB_SNAP asl in
    S2N_PSKB_BLOB_FACT_TAC c `off + 112` `v4:num` THEN
    S2N_PSKB_BLOB_FACT_TAC c `off + 136` `v5:num` THEN
    S2N_PSKB_SUB_TAC (S2N_PSKB_EXEC, S2N_PSKB_EDCF_TH)
     ([`bl:(int64#num)list`; hh; c] @ S2N_PSKW_FREE_REST) k) THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
           Comb(Comb(Const("read",_),_),s)),_))),Var("bl",_))
        when s = sv' -> ASSUME_TAC(S2N_PSKB_ETA_RULE th)
    | _ -> NO_TAC) THEN
  S2N_PSKW_SNAPSHOT_TAC sv';;

let S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PSKB_EXEC in
  MAP_EVERY X_GEN_TAC
   [`ad:int64`; `an:num`; `off:num`; `bl:(int64#num)list`; `h:H`;
    `cc:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC S2N_PSKB_REST_VARS THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_psk_wipe_blobs; s2n_blobs_distinct; PAIRWISE; MAP;
              MEM] THEN
  MAP_EVERY (fun (v,k) ->
    ABBREV_TAC (mk_eq(v,vsubst [k,`k:num`]
      `(cc:int64#num->num)(ad,an) DIV 2 EXP (8 * (off + k)) MOD 2 EXP 192`)))
   [`v1:num`,`72`; `v2:num`,`8`; `v3:num`,`32`; `v4:num`,`112`;
    `v5:num`,`136`] THEN
  S2N_PSKB_DISCH_TAC THEN
  (fun g -> s2n_pskb_subblock := None; ALL_TAC g) THEN
  SUBGOAL_THEN
   `(off + 72) + 24 <= an /\ (off + 8) + 24 <= an /\
    (off + 32) + 24 <= an /\ off + 160 <= an /\ off < an`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `off + 168 <= an` THEN ARITH_TAC; ALL_TAC] THEN
  (* The blobs in the live blocks after the frees before them, and bl        *)
  SUBGOAL_THEN
   `s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data v1)) ((live:H->(int64#num)list) h))
     v2 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data v2))
       (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
               ((live:H->(int64#num)list) h)))
     v3 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data v3))
       (FILTER (\(q,n). ~(q = s2n_blobv_data v2))
         (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                 ((live:H->(int64#num)list) h))))
     v4 /\
    s2n_blob_freeable
     (FILTER (\(q,n). ~(q = s2n_blobv_data v3))
       (FILTER (\(q,n). ~(q = s2n_blobv_data v2))
         (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                 ((live:H->(int64#num)list) h))))
     v5`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC S2N_PSKW_FREEABLE_FILTER THEN
                                CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. MEM x bl
         ==> MEM x ((live:H->(int64#num)list) h) /\
             ~(FST x = s2n_blobv_data v1)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                           ((live:H->(int64#num)list) h)) /\
             ~(FST x = s2n_blobv_data v2)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data v2))
                     (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                             ((live:H->(int64#num)list) h))) /\
             ~(FST x = s2n_blobv_data v3)) /\
    (!x. MEM x bl
         ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data v3))
                     (FILTER (\(q,n). ~(q = s2n_blobv_data v2))
                       (FILTER (\(q,n). ~(q = s2n_blobv_data v1))
                               ((live:H->(int64#num)list) h)))) /\
             ~MEM (FST x) (MAP s2n_blobv_data [v4; v5]))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_PSKW_BL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_blobs_distinct [v4:num; v5]` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x bl ==> MEM x ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_PSKW_PREP_TAC 144 THEN S2N_PSKB_NZ_TAC THEN
  S2N_RUN_TAC (ex, [layout "s2n_free",
                    S2N_PSKB_CALL_TAC [`off + 72`,`v1:num`;
                                       `off + 8`,`v2:num`;
                                       `off + 32`,`v3:num`];
                    layout "s2n_early_data_config_free",
                    S2N_PSKB_EDCF_TAC]) THEN
  S2N_PSKB_END_TAC [S2N_PSKB_WIPED_PT]);;
