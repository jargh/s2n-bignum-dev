(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_finish_read_spec.ml. The leaves of the proof  *)
(* are the cases of the code, by case splits on the statement: conn NULL     *)
(* (L0, the error report); a version up to TLS 1.2 (the secrets and the key  *)
(* schedule do nothing), with the data pointer of the stuffer handshake.io   *)
(* NULL (NI0, the transcript update fails) or not (NI1, the five calls); a   *)
(* version above TLS 1.2 with the data pointer NULL (VI0), or not, and then  *)
(* by the byte of the receive IO context that advance message may set (T:    *)
(* bit 8 of the flags and the context not NULL; F: otherwise), the type of   *)
(* the secrets of the message (0: none or CLIENT_FINISHED, S0N and S0CF; 1:  *)
(* CLIENT_HELLO, S1E0 S1E1 S1E2; 2: SERVER_HELLO and 3: SERVER_FINISHED, S2L *)
(* S2E2 S2E3 and S3L S3E2 S3E3) and est, the type of the extract secret at   *)
(* the start (L: est < 2, which makes the secrets extract the Handshake      *)
(* Secret through the allocator), as in the proof of                        *)
(* s2n_tls13_secrets_update.                                                 *)
(* In each leaf the code is run through its five calls (S2N_RUN_TAC with a   *)
(* tactic for each callee: the theorems of the callees rewritten for the     *)
(* window of the statement; the secrets through the allocator, with the      *)
(* outcomes split after the facts have been carried across the call and the  *)
(* facts about memory that the later steps do not read dropped), the         *)
(* branches on the results are resolved by the disjunction of the outcomes   *)
(* of the callee, and each end of a path is closed from the facts about the  *)
(* last state (S2N_FR_VEND0_TAC). The pure facts about regions of memory     *)
(* are packed in a single assumption while the simulation steps and unpacked *)
(* at the calls, the conditional facts of the initial state are saved and    *)
(* rebuilt where a call needs them, and the hashes of the transcript are     *)
(* frozen. Generic helpers are copies of those of the proofs of              *)
(* s2n_tls13_secrets_update, s2n_tls13_derive_secret and                     *)
(* s2n_handshake_transcript_update, with the prefix S2N_FR_.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_finish_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_FINISH_READ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_finish_read"; "plt_tls_get_addr"];;

(* the variables of the statement, with the stack pointer shifted so that   *)
(* the window of the statement is (stackpointer - sw, sw + 2080)            *)
let S2N_FR_GEN_TAC =
  let vs0 =
    fst(strip_forall
          S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let n = index `stackpointer:int64` vs0 in
  let before = fst(chop_list n vs0) in
  let after = snd(chop_list (n + 1) vs0) in
  MAP_EVERY X_GEN_TAC before THEN WORD_FORALL_OFFSET_TAC 2080 THEN
  MAP_EVERY X_GEN_TAC (`stackpointer:int64`::after);;

let s2n_fr_t13 =
  `33 < val(s2n_connection_protocol_version_gcc13_O2 actual cmode cv sv)`;;

let rec S2N_FR_FLAT_IMP_CONV tm =
  match tm with
    Comb(Comb(Const("==>",_),a),c) ->
      if is_conj a then (REWR_CONV IMP_CONJ THENC S2N_FR_FLAT_IMP_CONV) tm
      else RAND_CONV S2N_FR_FLAT_IMP_CONV tm
  | _ -> REFL tm;;

let S2N_FR_INTRO_TAC =
  CONV_TAC S2N_FR_FLAT_IMP_CONV THEN REPEAT DISCH_TAC THEN
  W(fun (asl,w) ->
    let contract = find (fun th ->
      match strip_comb(concl th) with
        (Const("tls_get_addr_contract",_),_) -> true | _ -> false)
      (map snd asl) in
    S2N_TLS_CONTRACTS_TAC contract);;

let S2N_FR_FRAME_PRESERVES_TAC (asl,w) =
  ACCEPT_TAC(TAC_PROOF(([],w),ALLOC_FRAME_PRESERVES_TAC)) (asl,w);;

let S2N_FR_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED_FRONT) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_FR_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))));;

let S2N_FR_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED_FRONT) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_FR_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

(* the registers that the function saves: x29, x19, x20 (and the link      *)
(* register and the stack pointer, restored by its epilogue)                *)
let S2N_FR_PREP_TAC =
  S2N_FR_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_FR_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_FR_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_FR_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_FR_PRESERVED_TAC "x20_init" `X20`;;

let S2N_FR_SUB32 = prove
 (`!sp:int64. word_sub (word_add sp (word 2080)) (word 32) =
              word_add sp (word 2048)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

(* The contents of the live blocks after the extraction, ALL (\blk. read ..  *)
(* = (if blk = (ad,n) then wiped else cont blk)) (live h'), as a snapshot:   *)
(* the right side as a function applied to the block.                        *)

let S2N_FR_ETA_TAC sv =
  fun (asl,w as g) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(b,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                Comb(Const("bytes",_),b'))),s)),rhs))),_) ->
          s = sv && b' = b &&
          not(is_comb rhs && rand rhs = b && not(vfree_in b (rator rhs)))
      | _ -> false) asl) in
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(b,Comb(Comb(Const("=",_),lhs),rhs))),l) ->
        let c = mk_abs(b,rhs) in
        let new_tm = mk_comb(mk_comb(
          `ALL:(int64#num->bool)->(int64#num)list->bool`,
                                mk_abs(b,mk_eq(lhs,mk_comb(c,b)))),l) in
        let eth = DEPTH_CONV BETA_CONV new_tm in
        let th' = EQ_MP (SYM eth) th in
        (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
         ASSUME_TAC th') g
    | _ -> failwith "S2N_FR_ETA_TAC";;

(* After the extraction (wiped): the predicate on the state as the facts     *)

let S2N_FR_WIPED_TAC sv =
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_tcss_wiped_gcc13_O2",_),args) when last args = sv ->
        STRIP_ASSUME_TAC (REWRITE_RULE[s2n_tcss_wiped_gcc13_O2] th)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_FRH_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC
    | _ -> failwith "S2N_FRH_CONTAINED_TAC");;

let rec S2N_FRH_EX_CONTAINED_TAC g =
  ((DISJ1_TAC THEN (ALLOC_CONTAINED_TAC ORELSE S2N_FRH_CONTAINED_TAC) THEN
    NO_TAC) ORELSE
   (DISJ2_TAC THEN S2N_FRH_EX_CONTAINED_TAC) ORELSE
   ((ALLOC_CONTAINED_TAC ORELSE S2N_FRH_CONTAINED_TAC) THEN NO_TAC)) g;;

let S2N_FRH_REGIONS_SUBSUMED = prove
 (`!(l1:(int64#num)list) (l2:(int64#num)list).
     ALL (\r. EX (contained r) l2) l1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) l1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) l2)`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `l2:(int64#num)list` THEN
  REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [REWRITE_TAC[MAYCHANGE_REGIONS_ID];
    STRIP_TAC THEN MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_IDEMPOT;
      POP_ASSUM_LIST(fun ths -> MP_TAC(el 1 ths)) THEN
      SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* the frames of the regions of a list are subsumed by that of the list      *)
(* APPEND l1 l2 of the regions of two lists (the frame of the statement has  *)
(* the regions of the allocator and those of the key schedule)               *)

let S2N_FR_MAP_APPEND1 = prove
 (`!(l1:(int64#num)list) l2.
     MAYCHANGE (MAP (\r. memory :> bytes r) l1) subsumed
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_FRH_REGIONS_SUBSUMED THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN ASM_MESON_TAC[CONTAINED_REFL]);;

let S2N_FR_MAP_APPEND2 = prove
 (`!(l1:(int64#num)list) l2.
     MAYCHANGE (MAP (\r. memory :> bytes r) l2) subsumed
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_FRH_REGIONS_SUBSUMED THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN ASM_MESON_TAC[CONTAINED_REFL]);;

(* every region of the list regions lies in a region of a longer list that *)
(* ends with regions                                                        *)

let S2N_FRH_ALL_TAIL_TAC =
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[EX] THEN
  REPEAT DISJ2_TAC THEN REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL];;

let S2N_FRH_ALL_EX_TAC =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[EX] THEN S2N_FRH_EX_CONTAINED_TAC THEN NO_TAC;
         S2N_FRH_ALL_TAIL_TAC];;

(* ASSIGNS of a word-sized memory component subsumed by the frame of a list *)
(* of regions, if some region contains it                                    *)

let S2N_FRH_SUBSUMED_TRANS = prove
 (`!(a:A->B->bool) b c. a subsumed b /\ b subsumed c ==> a subsumed c`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_FRH_BYTES_REGIONS =
  map (fun (w,k) ->
    prove(parse_term
     ("!a:int64 regions. EX (contained (a," ^ string_of_int k ^ ")) regions " ^
      "==> ASSIGNS (memory :> bytes" ^ string_of_int w ^ " a) subsumed " ^
      "MAYCHANGE (MAP (\\r. memory :> bytes r) regions)"),
     REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_FRH_SUBSUMED_TRANS THEN
     EXISTS_TAC(parse_term("ASSIGNS (memory :> bytes(a:int64," ^
                           string_of_int k ^ "))")) THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
       REWRITE_TAC[ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32;
                   ASSIGNS_BYTES64; ASSIGNS_BYTES128; SUBSUMED_REFL];
       MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[]]))
   [8,1; 16,2; 32,4; 64,8; 128,16];;

let S2N_FRH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_FRH_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) ORELSE
    (MATCH_ACCEPT_TAC S2N_FR_MAP_APPEND1 THEN NO_TAC) ORELSE
    (MATCH_ACCEPT_TAC S2N_FR_MAP_APPEND2 THEN NO_TAC) ORELSE
    (MATCH_MP_TAC S2N_FRH_REGIONS_SUBSUMED THEN S2N_FRH_ALL_EX_TAC THEN
     NO_TAC) ORELSE
    (FIRST(map MATCH_MP_TAC
            (MAYCHANGE_REGIONS_SUBSUMED :: S2N_FRH_BYTES_REGIONS)) THEN
     REWRITE_TAC[EX] THEN S2N_FRH_EX_CONTAINED_TAC THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_FRH_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_FRH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_FRH_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_FRH_FRAME_SPLIT_CONV =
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

let S2N_FRH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_FRH_FRAME_SPLIT_CONV tm in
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

let S2N_FRH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_FRH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_FRH_STACK_NORM_CONV =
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

let S2N_FRH_SNAPSHOT_TAC sv =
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

(* A goal p ==> q whose caller assumptions p ==> r are in the unrewritten   *)
(* nonoverlapping form: assume p and the leaves of the r (nested            *)
(* conjunctions split), prove the leaves of q one by one.                    *)

let S2N_FRH_DEEP_CONJUNCTS =
  let rec f th = if is_conj(concl th) then flat(map f (CONJUNCTS th))
                 else [th] in f;;

let S2N_FRH_IMP_FACTS_TAC =
  fun (asl,w as gl) ->
    if not(is_imp w) then failwith "S2N_FRH_IMP_FACTS_TAC" else
    let p = lhand w in
    let pth = ASSUME p in
    let facts = flat(mapfilter (fun (_,th) ->
      let c = concl th in
      if is_imp c && aconv (lhand c) p
      then S2N_FRH_DEEP_CONJUNCTS (MP th pth) else failwith "") asl) in
    (DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     MAP_EVERY ASSUME_TAC facts) gl;;

let S2N_FRH_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  let rec side_tac gl =
    (TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE
      (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
      (REWRITE_TAC[s2n_tdx_secret_gcc13_O2; LE_REFL] THEN NO_TAC) ORELSE
      (CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
       ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
      W(fun (asl,w) ->
        if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
      NONOVERLAPPING_TAC ORELSE
      (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
      (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
      (S2N_FRH_IMP_FACTS_TAC THEN REPEAT CONJ_TAC THEN side_tac) ORELSE
      (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"))) gl in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN side_tac;;

let S2N_FRH_ADDADD = prove
 (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                 word_add x (word(a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

let S2N_FRH_NORM_RULE th =
  REWRITE_RULE[]
   (CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC S2N_VAL_WORD_NUMERAL_CONV ORELSEC
                         NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_EQ_CONV))
     (REWRITE_RULE[S2N_FRH_ADDADD] th));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let s2n_frh_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_frh_value: "^string_of_term l);;

let S2N_FRH_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_FRH_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_FRH_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_FRH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_FRH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_FRH_FINAL_STATE_TAC sv =
  S2N_FRH_IDEMPOT_TAC THEN
  S2N_FRH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_CONTAINED_TAC =
  let skv = `sk:num` in
  let rec off t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b1 <> None && b2 <> None then failwith "off" else
        ((if b1 = None then b2 else b1), c1 + c2, e1 + e2)
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b2 <> None then failwith "off" else (b1, c1 - c2, e1 - e2)
    | Comb(Const("word",_),n) ->
        if is_numeral n then (None, dest_small_numeral n, 0)
        else if n = skv then (None, 0, 1)
        else (match n with
                Comb(Comb(Const("+",_),x),y) when x = skv && is_numeral y ->
                  (None, dest_small_numeral y, 1)
              | _ -> failwith "off")
    | Var(_,_) -> (Some t, 0, 0)
    | _ -> failwith "off" in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let (ba,ca,ea) = off a and (bb,cb,eb) = off b in
        if ba <> bb then failwith "S2N_FR_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_FR_CONTAINED_TAC" else
        let t = if e = 0 then mk_small_numeral c
                else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(`word:num->int64`,t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_FR_CONTAINED_TAC");;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_FR_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_FR_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_FR_SUBSTACK_TAC k k' =
  let mk_region j =
    mk_pair(`word_sub stackpointer (word sk):int64`,
            mk_binop `(+):num->num->num` `sk:num`
                     (mk_small_numeral j)) in
  let big = mk_region k and small = mk_region k' in
  let le =
    ARITH_RULE(mk_binop `(<=):num->num->bool` (rand small) (rand big)) in
  ASSUM_LIST(fun ths ->
    let left th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when a = big ->
          MATCH_MP S2N_FR_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_FR_FLIP (MATCH_MP S2N_FR_SUBREGION
                         (CONJ (S2N_FR_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let rec S2N_FR_CHAIN_TAC (asl,w) =
  match strip_comb w with
    (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) ->
      if a = b then MATCH_ACCEPT_TAC EVP_MD_CTX_FRAME_REFL (asl,w) else
      let th = snd(find (fun (_,th) ->
        match strip_comb(concl th) with
          (Const("evp_md_ctx_frame",_),[_;_;a';p';_]) -> a' = a && p' = p
        | _ -> false) asl) in
      let x = rand(concl th) in
      if x = b then ACCEPT_TAC th (asl,w) else
      (MATCH_MP_TAC EVP_MD_CTX_FRAME_TRANS THEN EXISTS_TAC x THEN
       CONJ_TAC THENL [ACCEPT_TAC th; S2N_FR_CHAIN_TAC]) (asl,w)
  | _ -> failwith "S2N_FR_CHAIN_TAC";;

let S2N_FR_KA2_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    (REWRITE_TAC[UNWIND_THM1] THEN S2N_FR_CHAIN_TAC) ORELSE
    W(fun (asl,w) ->
     let x,body = dest_exists w in
     let c1 = fst(dest_conj body) in
     let s = rand(lhand c1) in
     let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
     let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = ka) asl))) in
     EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN S2N_FR_CHAIN_TAC));;

let S2N_FR_END2_TAC =
  W(fun (asl,w) -> S2N_FRH_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh = match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),h),_),_),_)
          -> h
      | _ -> failwith "S2N_FR_END2_TAC" in
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           CONV_TAC WORD_RULE;
           S2N_FR_KA2_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32; GSYM VAL_EQ_0] THEN NO_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32] THEN
           CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The resolution of a callee's conditional postcondition: the fact (about   *)
(* the last state) that is a conditional, with the numerals evaluated and    *)
(* the assumptions, or a disjunction of outcomes split (COND).               *)

let S2N_FRF_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_FRF_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_FRF_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_FRF_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_0]
     (SPECL [`st:int64`; `40`; mk_small_numeral k; `s:armstate`;
             `s':armstate`] S2N_FRF_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes carried frozen through the simulation: one memory    *)
(* fact of their 496 bytes, and their representation (or, after a failed     *)
(* update, the fact that their contexts are contexts) as a pure fact         *)
(* !s. read (memory :> bytes(hs,496)) s = v ==> P s, as these predicates     *)
(* depend on those bytes only (S2N_FRF_FREEZE_TAC); S2N_FRF_THAW_TAC gives *)
(* the predicates back at the current state.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_FRF_REPR_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k; `40`;
                  `s:armstate`; `s':armstate`] S2N_FRF_SUBREAD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_FRF_STATE_FRAME th]))
   [0; 56; 112; 168; 224; 280; 336; 440]);;

let S2N_FRF_LIVE_FRAME = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s <=>
          s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_live_gcc13_O2;
              s2n_handshake_hash_live_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONJUNCT1(MP (SPECL [`hs:int64`; `496`; mk_small_numeral k;
                                `s:armstate`; `s':armstate`]
                               S2N_FRF_SUBREADS)
                        (ASSUME `read (memory :> bytes(hs,496)) s =
                                 read (memory :> bytes(hs,496)) s'`))) THEN
    CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 32; 56; 88; 112; 144; 168; 200; 224; 256; 280; 312; 336; 368;
    440; 472]);;

let S2N_FRF_REPR_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s0.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                   s`,
  MESON_TAC[S2N_FRF_REPR_FRAME]);;

let S2N_FRF_LIVE_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s0.
     s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s`,
  MESON_TAC[S2N_FRF_LIVE_FRAME]);;

let s2n_frf_freeze_count = ref 0;;

let S2N_FRF_FREEZE_TAC =
  let is_pred sv th =
    match strip_comb(concl th) with
      (Const(n,_),l) ->
        (n = "s2n_handshake_hashes_gcc13_O2" ||
         n = "s2n_handshake_hashes_live_gcc13_O2") && last l = sv
    | _ -> false in
  let rule th =
    match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_gcc13_O2",_),_) ->
        MATCH_MP S2N_FRF_REPR_FROZEN th
    | _ -> MATCH_MP S2N_FRF_LIVE_FROZEN th in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = filter (is_pred sv) (map snd asl) in
    if ths = [] then failwith "S2N_FRF_FREEZE_TAC" else
    let () = s2n_frf_freeze_count := !s2n_frf_freeze_count + 1 in
    let v = mk_var("vh"^string_of_int(!s2n_frf_freeze_count),`:num`) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_pred sv))) THEN
    MAP_EVERY (ASSUME_TAC o rule) ths THEN
    ABBREV_TAC(mk_eq(v,vsubst [sv,`s:armstate`]
                       `read (memory :> bytes(hs,496)) s`)));;

let S2N_FRF_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let l = vsubst [sv,`s:armstate`] `read (memory :> bytes(hs,496)) s` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl) in
    let v = rand(concl mth) in
    let frozen th =
      is_forall(concl th) &&
      (let _,bod = dest_forall(concl th) in
       is_imp bod && is_eq(lhand bod) && rand(lhand bod) = v) in
    MAP_EVERY (fun th -> ASSUME_TAC(MP (SPEC sv th) mth))
     (filter frozen (map snd asl)));;

(* Expansion and collapse of the facts about regions: the statement's facts
   ALL (nonoverlapping X) [..] stay folded among the assumptions; the atoms
   nonoverlapping X Y that the simulation uses are derived from them for the
   steps that need them (every memory fact is checked against all the atoms
   at each store, so few atoms make the stores fast). *)

let s2n_fr_is_atom th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | _ -> false;;

(* Hiding: the pure facts that NONOVERLAPPING_TAC scans at each store (the
   atoms and the numeric facts) are packed into one assumption
   ALL (\x. x) [facts] for the steps that do not need them *)

let s2n_fr_is_numfact th =
  let numty = `:num` in
  let tm = concl th in
  let is_rel t = exists (fun op -> is_binary op t &&
                   (let x,_ = dest_binary op t in type_of x = numty))
                 ["=";"<";"<=";">";">="] in
  (is_rel tm || (is_neg tm && is_rel(rand tm))) &&
  not(can (find_term (fun u -> match u with
        Const(("read"|"write"),_) -> true | _ -> false)) tm);;

let s2n_fr_keepnum th =
  (* the tests of pointers for NULL (not val x = 0) stay *)
  match concl th with
    Comb(Const("~",_),Comb(Comb(Const("=",_),Comb(Const("val",_),_)),n)) ->
      n = `0`
  | Comb(Comb(Const("<",_),m),Comb(Const("val",_),_)) -> m = `33`
  | Comb(Comb(Const("<=",_),Comb(Comb(Const("EL",_),_),_)),n) -> n = `48`
  | _ -> false;;

let s2n_fr_hidden : (term * thm list) list ref = ref [];;

let S2N_FR_UNHIDE_TAC =
  fun (asl,w as g) ->
    let packs = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(x,b)),_) -> b = x && type_of x = `:bool`
      | _ -> false) asl in
    if packs = [] then ALL_TAC g else
    let th = snd(hd packs) in
    let ths = assoc (concl th) !s2n_fr_hidden in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o
                          check (fun t -> concl t = concl th))) THEN
     MAP_EVERY ASSUME_TAC ths) g;;

(* ------------------------------------------------------------------------- *)
(* Packing of the pure facts about regions and numbers while the simulation  *)
(* steps (as S2N_FR_HIDE_TAC of the copy of the helpers of the proof of      *)
(* s2n_tls13_secrets_update), but keeping the atoms for the frame of this    *)
(* function (the stores of its prologue check the facts against them).       *)
(* ------------------------------------------------------------------------- *)

let s2n_frq_keep th =
  s2n_fr_is_atom th &&
  (match concl th with
     Comb(Comb(Const("nonoverlapping",_),_),r) ->
       r = `word_add stackpointer (word 2048):int64,32`
   | _ -> false);;

let s2n_frq_hideable th =
  (s2n_fr_is_atom th && not(s2n_frq_keep th)) ||
  (s2n_fr_is_numfact th && not(s2n_fr_keepnum th));;

let S2N_FRQ_HIDE_TAC =
  fun (asl,w as g) ->
    let hid = filter (fun (_,th) -> s2n_frq_hideable th) asl in
    if hid = [] then ALL_TAC g else
    let seen = ref [] in
    let ths = filter (fun th ->
      if mem (concl th) !seen then false
      else (seen := concl th :: !seen; true)) (map snd hid) in
    let tms = map concl ths in
    let l = mk_list(tms,`:bool`) in
    let all_ty = `ALL:(bool->bool)->bool list->bool` in
    let lt = mk_comb(mk_comb(all_ty,`\x:bool. x`),l) in
    let eth = REWRITE_CONV[ALL] lt in
    let pack = EQ_MP (SYM eth) (end_itlist CONJ ths) in
    s2n_fr_hidden := (concl pack,ths) :: !s2n_fr_hidden;
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check s2n_frq_hideable)) THEN
     ASSUME_TAC pack) g;;

(* the frame of the function: (word_add sp (word 2048),32) is the sub-window *)
(* a = sk + 2048 of length 32 (with sp + 2048 = (sp - sk) + (sk + 2048))     *)

let S2N_FR_OWN = prove
 (`!(x:int64) n (sp:int64) sk.
     sk + 2080 <= 2 EXP 64 /\
     nonoverlapping (x,n) (word_sub sp (word sk),sk + 2080)
     ==> nonoverlapping (x,n) (word_add sp (word 2048),32)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + 2080)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_add sp (word 2048)) (word_sub sp (word sk)):int64 =
      word(sk + 2048)` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(sk + 2048) MOD 2 EXP 64 = sk + 2048` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the offsets of regions of stack as words: the differences of the         *)
(* addresses, with the natural number e that makes them add up               *)

let S2N_FR_WSUB_ID1 = prove
 (`!(sp:int64) a d e.
     a = d + e
     ==> word_sub (word_sub sp (word d)) (word_sub sp (word a)) = word e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word d)) (word_sub sp (word a)):int64 =
                word_sub (word a) (word d)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_FR_WSUB_ID2 = prove
 (`!(sp:int64) sk c m e.
     sk + c = m + e
     ==> word_sub (word_sub (word_add sp (word c)) (word m))
                  (word_sub sp (word sk)) = word e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word_sub (word_add sp (word c)) (word m))
                         (word_sub sp (word sk)):int64 =
                word_sub (word_add (word sk) (word c)) (word m)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word sk) (word c):int64 = word_add (word m) (word e)`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC WORD_RULE);;

(* a window of m bytes ending c bytes above sp (word_sub (word_add sp (word  *)
(* c)) (word m),m): in the window of the statement if c <= 2080 and          *)
(* m <= sk + c (the frame of D: c = 2048, m = 32)                            *)

let S2N_FR_WINDOW = prove
 (`!(x:int64) n (sp:int64) sk c m.
     c <= 2080 /\ m <= sk + c /\ sk + 2080 <= 2 EXP 64 /\
     nonoverlapping (x,n) (word_sub sp (word sk),sk + 2080)
     ==> nonoverlapping (x,n) (word_sub (word_add sp (word c)) (word m),m)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + 2080)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    MP_TAC(SPECL [`sp:int64`; `sk:num`; `c:num`; `m:num`; `(sk + c) - m`]
                 S2N_FR_WSUB_ID2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(SPECL [`(sk + c) - m`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* the atoms nonoverlapping X (window) among the assumptions, with the     *)
(* window of the statement on either side                                   *)

let s2n_fr_main_window = `word_sub stackpointer (word sk):int64,sk + 2080`;;

let S2N_FRW_ATOMS_TAC lemma_of =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let have = map concl ths in
    let bw = s2n_fr_main_window in
    let bound = find (fun th -> concl th = `sk + 2080 <= 2 EXP 64`) ths in
    let new_ths = mapfilter (fun th ->
      let th1 =
        match concl th with
          Comb(Comb(Const("nonoverlapping",_),x),r) when r = bw -> th
        | Comb(Comb(Const("nonoverlapping",_),r),x) when r = bw ->
            EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th
        | _ -> fail() in
      let th' = lemma_of bound th1 in
      if mem (concl th') have then fail() else th') ths in
    MAP_EVERY ASSUME_TAC new_ths);;

let S2N_FRW_OWN_TAC =
  S2N_FRW_ATOMS_TAC (fun bound th -> MATCH_MP S2N_FR_OWN (CONJ bound th));;

(* conditional facts of the initial state: save and recover (copied from *)
(* s2n_extract_handshake_secret_proof.ml)                               *)

let S2N_FRC_READ_FRAME_TAC =
  let leaf_tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
    | Comb(Const("ASSIGNS",_),d) ->
        (CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[ASSIGNS_THM] THEN REPEAT GEN_TAC THEN
         DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
           (CHOOSE_THEN (SUBST1_TAC o SYM))) THEN
         MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
         ORTHOGONAL_COMPONENTS_TAC) g
    | _ -> failwith "S2N_FRC_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let s2n_frc_cond0 = ref ([]:thm list);;

let S2N_FRC_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    s2n_frc_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th
      else if is_eq(concl th) && vfree_in s0 (concl th) &&
              can (find_term ((=) `config:int64`)) (concl th) then th
      else fail()) asl;
    ALL_TAC);;

let s2n_frc_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

(* the atoms about the window of the statement (stackpointer - sk, sk +      *)
(* 2080) give those about the window below the frame (sk + 2048 bytes)       *)
let s2n_fr_own_of asl th =
  let wmain = `(word_sub stackpointer (word sk):int64,sk + 2080)` in
  let bound = snd(find (fun (_,t) -> concl t = `sk + 2080 <= 2 EXP 64`) asl) in
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),b) when b = wmain ->
      MATCH_MP S2N_FR_OWN (CONJ bound th)
  | Comb(Comb(Const("nonoverlapping",_),a),_) when a = wmain ->
      MATCH_MP S2N_FR_OWN (CONJ bound (S2N_FR_FLIP th))
  | _ -> fail();;

(* the stores of the frame of the function, 8 bytes each: sub-regions of     *)
(* the frame (word_add sp (word 2048),32)                                    *)
let S2N_FR_OWN8 = prove
 (`!(x:int64) n sp.
     nonoverlapping (x,n) (word_add sp (word 2048),32)
     ==> nonoverlapping (x,n) (word_add sp (word 2048),8) /\
         nonoverlapping (x,n) (word_add sp (word 2056),8) /\
         nonoverlapping (x,n) (word_add sp (word 2064),8) /\
         nonoverlapping (x,n) (word_add sp (word 2072),8)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  ((ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_add sp (word 2048):int64,32)` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add (sp:int64) (word a))
                                    (word_add sp (word b)) =
                           word_sub (word a) (word b)`] THEN
    CONV_TAC(DEPTH_CONV(WORD_NUM_RED_CONV)) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC]));;

let s2n_fr_own8_of th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),a),b)
      when b = `word_add stackpointer (word 2048):int64,32` ->
        CONJUNCTS(MATCH_MP S2N_FR_OWN8 th)
  | Comb(Comb(Const("nonoverlapping",_),a),b)
      when a = `word_add stackpointer (word 2048):int64,32` ->
        CONJUNCTS(MATCH_MP S2N_FR_OWN8 (S2N_FR_FLIP th))
  | _ -> fail();;

let s2n_fr_wb_of th =
  let wmain = `(word_sub stackpointer (word sk):int64,sk + 2080)` in
  let le = ARITH_RULE `sk + 2048 <= sk + 2080` in
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),b) when b = wmain ->
      S2N_FR_FLIP (MATCH_MP S2N_FR_SUBREGION (CONJ (S2N_FR_FLIP th) le))
  | Comb(Comb(Const("nonoverlapping",_),a),_) when a = wmain ->
      MATCH_MP S2N_FR_SUBREGION (CONJ th le)
  | _ -> fail();;

let rec S2N_FRC_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl @ (flat(map snd !s2n_fr_hidden))) in
    let rths = flat(map CONJUNCTS res) in
    let rths = rths @ mapfilter s2n_fr_wb_of rths @
                     mapfilter (s2n_fr_own_of asl) rths in
    let rths = rths @ flat(mapfilter s2n_fr_own8_of rths) in
    let blks = mapfilter (fun th' ->
      match concl th' with
        Comb(Comb(Const("MEM",_),b),Comb(Var("live",_),_)) ->
          let eth = snd(find (fun (_,t) -> match concl t with
              Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
                   l) -> l = rand(concl th')
            | _ -> false) asl) in
          BETA_RULE(MP (SPEC b (REWRITE_RULE[GSYM ALL_MEM] eth)) th')
      | _ -> fail()) rths in
    let bnons = flat(map (fun eth ->
      let regions = rand(concl eth) in
      mapfilter (fun t ->
        match concl t with
          Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l)
            when l = regions ->
            REWRITE_RULE[NONOVERLAPPING_CLAUSES]
              (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth t))
        | _ -> fail()) (map snd asl @ (flat(map snd !s2n_fr_hidden)))) blks) in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons) @ asl in
    DISCH c (S2N_FRC_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (S2N_FRC_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (S2N_FRC_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if s2n_frc_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (S2N_FRC_KEEP_RULE asl tr_th l2))
  else if s2n_frc_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),S2N_FRC_READ_FRAME_TAC) in
    let th0 = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ th0 tr_th))
  else th;;

let S2N_FRC_RECOVER_FILTER_TAC fil sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(S2N_FRC_KEEP_RULE asl tr_th th))
              (filter fil !s2n_frc_cond0));;

(* The current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition)                                                   *)

let S2N_FR_EXPAND th =
  CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2;
                 WORD_ADD_0]
     th);;

(* facts about alg *)

let S2N_FR_ALG_FACTS_TAC =
  SUBGOAL_THEN `~(8 < val(alg:int32)) /\ ~(val alg = 0) /\ ~(val alg = 6) /\
                EL (val alg) s2n_hmac_hash_algs_gcc13_O2 = val alg /\
                EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
                EL (val alg) s2n_hash_digest_sizes_gcc13_O2 <= 48 /\
                EL (val alg) s2n_hash_digest_sizes_gcc13_O2 =
                EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 /\
                s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list)
                  (val alg) = H (val alg)`
   STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
      check (fun th -> concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
    REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2; s2n_hmac_digest_sizes_gcc13_O2;
                s2n_hash_digest_sizes_gcc13_O2; s2n_hmac_hash_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC];;

(* the transcript hash that the digest leaves at hs + 392, restated as the *)
(* extraction wants it (hmac sizes, the hmac hash function)                 *)

let S2N_FR_RESOLVE_TAC t =
  W(fun (asl,w) ->
    let ths = filter (fun th -> concl th = t || concl th = mk_neg t)
                     (map snd asl) in
    if ths = [] then failwith "S2N_FR_RESOLVE_TAC: no case fact" else
    RULE_ASSUM_TAC(fun th ->
      if is_imp(concl th) then REWRITE_RULE ths th else th));;

(* the variables of the key exchange that the statement defines by
   equations (own, peer, ...) are replaced by their definitions *)

let S2N_FR_OWN_TAC =
  MAP_EVERY (fun v ->
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v))))
   [`own:int64`; `peer:int64`; `pcurve:int64`; `hown:int64`;
    `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`];;

let s2n_fr_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_fr_snapshot";;

(* ------------------------------------------------------------------------- *)
(* The predicates kept by the changes around the call of the key schedule    *)
(* (s2n_key_schedule_update_kept_gcc13_O2 of s2n_tls13_key_schedule_update_  *)
(* spec.ml): reads of a component apart from the frame of the function, and  *)
(* combinations (the version of KEPT_BYTES for any component).               *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_KEPT_READ_TAC =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,A)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `((R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,A)component) s' = read c s)
    ==> ((f:A->bool)(read c s) /\ R s s' ==> f(read c s'))`) THEN
  SPEC_TAC(`s':armstate`,`s':armstate`) THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

let S2N_FR_KEPT_BYTES32 = prove
 (`!sp a (f:int32->bool).
     nonoverlapping (a,4) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytes32 a) s))`,
  S2N_FR_KEPT_READ_TAC);;

let S2N_FR_KEPT_BYTES8 = prove
 (`!sp a (f:byte->bool).
     nonoverlapping (a,1) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytes8 a) s))`,
  S2N_FR_KEPT_READ_TAC);;

let S2N_FR_KEPT_BYTELIST = prove
 (`!sp a n (f:byte list->bool).
     nonoverlapping (a,n) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytelist(a,n)) s))`,
  S2N_FR_KEPT_READ_TAC);;

let S2N_FR_KEPT_BYTES = prove
 (`!sp a l (f:num->bool).
     nonoverlapping (a,l) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytes(a,l)) s))`,
  S2N_FR_KEPT_READ_TAC);;

(* the equality forms *)

let S2N_FR_KEPT_EQ32 = prove
 (`!sp a v. nonoverlapping (a,4) (word_sub sp (word 32),32)
            ==> s2n_key_schedule_update_kept_gcc13_O2 sp
                  (\s. read (memory :> bytes32 a) s = (v:int32))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `a:int64`; `\x:int32. x = v`]
                S2N_FR_KEPT_BYTES32) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[]);;

let S2N_FR_KEPT_EQ8 = prove
 (`!sp a v. nonoverlapping (a,1) (word_sub sp (word 32),32)
            ==> s2n_key_schedule_update_kept_gcc13_O2 sp
                  (\s. read (memory :> bytes8 a) s = (v:byte))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `a:int64`; `\x:byte. x = v`]
                S2N_FR_KEPT_BYTES8) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[]);;

let S2N_FR_KEPT_EQLIST = prove
 (`!sp a n v. nonoverlapping (a,n) (word_sub sp (word 32),32)
              ==> s2n_key_schedule_update_kept_gcc13_O2 sp
                    (\s. read (memory :> bytelist(a,n)) s = (v:byte list))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sp:int64`; `a:int64`; `n:num`; `\x:byte list. x = v`]
                S2N_FR_KEPT_BYTELIST) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[]);;

(* the precondition of the key schedule is kept if the part of the state    *)
(* that the function leaves to its callee is                               *)

let S2N_FR_KS_PRE_EQ = prove
 (`!Ik (PA:num->bool) ka kl H conn alg (stype:int32) sb2 ms1.
     s2n_finish_read_ks_pre_gcc13_O2 Ik PA ka kl H conn alg stype sb2 ms1 =
     (\s. Ik s /\ PA(read (memory :> bytes(ka,kl)) s) /\
          (val stype = 0 \/
           s2n_tsu_secrets_gcc13_O2 H conn alg (val stype) sb2 ms1 s))`,
  REWRITE_TAC[FUN_EQ_THM; s2n_finish_read_ks_pre_gcc13_O2]);;

let S2N_FR_KEPT_AND = prove
 (`!sp (J1:armstate->bool) J2.
     s2n_key_schedule_update_kept_gcc13_O2 sp J1 /\
     s2n_key_schedule_update_kept_gcc13_O2 sp J2
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (\s. J1 s /\ J2 s)`,
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN MESON_TAC[]);;

let S2N_FR_KEPT_OR = prove
 (`!sp (p:bool) (J:armstate->bool).
     s2n_key_schedule_update_kept_gcc13_O2 sp J
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (\s. p \/ J s)`,
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN MESON_TAC[]);;

let S2N_FR_KEPT_IMP = prove
 (`!sp (p:bool) (J:armstate->bool).
     s2n_key_schedule_update_kept_gcc13_O2 sp J
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (\s. p ==> J s)`,
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN MESON_TAC[]);;

let S2N_FR_KS_PRE_KEPT = prove
 (`!sp Ik (PA:num->bool) ka kl H conn alg (stype:int32) sb2 ms1.
     s2n_key_schedule_update_kept_gcc13_O2 sp Ik /\
     nonoverlapping (ka,kl) (word_sub sp (word 32),32) /\
     nonoverlapping (conn,s2n_connection_size) (word_sub sp (word 32),32) /\
     EL alg s2n_hmac_digest_sizes_gcc13_O2 <= 48
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (s2n_finish_read_ks_pre_gcc13_O2 Ik PA ka kl H conn alg stype sb2
              ms1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_FR_KS_PRE_EQ; s2n_tsu_secrets_gcc13_O2] THEN
  let atom_tac =
    FIRST
     [MATCH_MP_TAC S2N_FR_KEPT_EQ32; MATCH_MP_TAC S2N_FR_KEPT_EQ8;
      MATCH_MP_TAC S2N_FR_KEPT_EQLIST] THEN
    NONOVERLAPPING_TAC in
  let rec tac g =
    FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MATCH_MP_TAC S2N_FR_KEPT_AND THEN CONJ_TAC THEN tac;
      MATCH_MP_TAC S2N_FR_KEPT_OR THEN tac;
      MATCH_MP_TAC S2N_FR_KEPT_IMP THEN tac;
      MATCH_MP_TAC S2N_FR_KEPT_BYTES THEN NONOVERLAPPING_TAC;
      atom_tac] g in
  tac);;

(* ------------------------------------------------------------------------- *)
(* The callees that do not change the allocator (the transcript update, the *)
(* wipe, the key schedule, advance message): the snapshot at the call state  *)
(* is carried to the state after the call through the frame of the callee,   *)
(* the hypotheses ALL (\r. ALL (nonoverlapping r) regions) ws and the        *)
(* regions of the callee being apart from the allocator's.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_FRH_NONOV_WS = prove
 (`!(x:int64) (regions:(int64#num)list) (ws:(int64#num)list).
     EX (contained (x,1)) regions /\
     ALL (\r. ALL (nonoverlapping r) regions) ws
     ==> ALL (nonoverlapping (x,1)) ws`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_FRH_SNAPSHOT_MAP = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont ws s s'.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     ALL (\r. ALL (nonoverlapping r) regions) ws /\
     alloc_snapshot heap_repr h blocks cont s /\
     MAYCHANGE (MAP (\r. memory :> bytes r) ws) s s'
     ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:int64`; `1`; `ws:(int64#num)list`; `s:armstate`;
                `s':armstate`]
               (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_FRH_NONOV_WS THEN
     EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]));;

(* The snapshot at the state sv' after a call that keeps the allocator, from *)
(* the snapshot at the state sv before it and the frame of the call (the     *)
(* assumption between sv and sv'), like S2N_FRH_SNAPSHOT_UPDATE_TAC with the *)
(* frame of a call (which may end with MAYCHANGE (MAP .. ws)).               *)

let S2N_FRH_SNAPSHOT_FRAME2_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_FRH_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let map_tac (asl,w as g) =
      let s,bod = dest_forall w in
      let s',bod' = dest_forall bod in
      let hyp = lhand bod' in
      let rr = rand hyp in
      let ws = rand(rand(rator(rator rr))) in
      let model_args = snd(strip_comb(concl model_th)) in
      let snap_args = snd(strip_comb snap) in
      let (h,blocks,cont) = match snap_args with
          [_;h;b;c;_] -> h,b,c | _ -> failwith "map_tac: snapshot" in
      let th = ISPECL (model_args @ [h; blocks; cont; ws; s; s'])
                      S2N_FRH_SNAPSHOT_MAP in
      (MAP_EVERY X_GEN_TAC [s; s'] THEN STRIP_TAC THEN MP_TAC th THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         DISCH_THEN ACCEPT_TAC]) g in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | Comb(Const("MAYCHANGE",_),_) ->
          (* the frame of a callee that keeps the allocator:                 *)
          (* MAYCHANGE (MAP f ws) with ws apart from the allocator's regions *)
          map_tac g
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_FRH_SNAPSHOT_STEP_TAC sv sv' =
  fun (asl,w as gl) ->
    let snap_th = snd(find (fun (_,th) -> is_alloc_snapshot(concl th) &&
                                          rand(concl th) = sv) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv' o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_FRH_SNAPSHOT_FRAME2_TAC) in
    let nth = MP (SPECL [sb; sv'] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* the call of a callee that keeps the allocator: S2N_FRH_SUB_TAC with a     *)
(* hook before the rebasing (the hook gets the states sv and sv'), the       *)
(* snapshot carried to sv' through the frame of the callee, and only the     *)
(* snapshots of states other than sv' dropped                                *)

(* n < 0 is false: for the case stype = 0, where val est < val stype *)
let S2N_FR_LT0 = prove(`!n:num. n < 0 <=> F`, ARITH_TAC);;

(* MAYCHANGE [memory :> bytes r1; ..] as                                     *)
(* MAYCHANGE (MAP (\r. memory :> bytes r) [r1; ..]): the form of the frames  *)
(* that the heap tactics of alloc_call.ml expect, for the callees whose      *)
(* frame does not end with a list of regions                                 *)
let S2N_FR_MAYCHANGE_MAP_CONV tm =
  match tm with
    Comb(Const("MAYCHANGE",_) as mc,l) ->
      let es = (try dest_list l with Failure _ -> failwith "no list") in
      if es = [] then failwith "empty" else
      let ps = map (fun e -> match e with
          Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes",_),p)) -> p
        | _ -> failwith "not bytes") es in
      let lst = mk_list(ps,`:int64#num`) in
      let mp = vsubst [lst,`l:(int64#num)list`]
                 `MAP (\r:int64#num. memory :> bytes r) (l:(int64#num)list)` in
      let rhs = mk_comb(rator tm,mp) in
      let th = (REWRITE_CONV[MAP] THENC DEPTH_CONV BETA_CONV) rhs in
      if rand(concl th) = tm then SYM th
      else failwith "S2N_FR_MAYCHANGE_MAP_CONV"
  | _ -> failwith "S2N_FR_MAYCHANGE_MAP_CONV";;

let s2n_fr_frame_map th =
  try
    let en = find_term (fun t -> match t with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) -> true
      | _ -> false) (concl th) in
    let fr = rand en in
    if can (find_term (fun t -> try fst(dest_const t) = "MAP"
                                with Failure _ -> false)) fr then th else
    CONV_RULE(ONCE_DEPTH_CONV S2N_FR_MAYCHANGE_MAP_CONV) th
  with Failure _ -> th;;

let S2N_FRH_SUB_TAC_K hook (execth,subth) =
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
    let th0 = S2N_FRH_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] (SPECL ilist subth)) in
    S2N_FRH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth; S2N_FR_LT0]) th0 in
      let th1 = REWRITE_RULE[]
        (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                              NUM_EQ_CONV)) th1) in
      MP_TAC(s2n_fr_frame_map(CONV_RULE(ONCE_DEPTH_CONV
        S2N_FRH_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_FRH_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[S2N_FR_LT0] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    hook sv sv' THEN
    TRY(S2N_FRH_SNAPSHOT_STEP_TAC sv sv') THEN
    S2N_FRH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && not(rand(concl th) = sv')))) THEN
    TRY(S2N_FR_WIPED_TAC sv') THEN TRY(S2N_FR_ETA_TAC sv') THEN
    TRY(S2N_FRH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* the variant for the callees that change the allocator and whose outcomes *)
(* split (the secrets): the outcomes stay in one goal while the facts are    *)
(* carried across the call (the expensive step), and the tactic post         *)
(* splits them and builds the snapshot for each                              *)
let S2N_FRH_STRIP_NODISJ : thm_tactic =
  REPEAT_TCL (FIRST_TCL [CONJUNCTS_THEN; CHOOSE_THEN]) ASSUME_TAC;;

let S2N_FRH_SUB_TAC_K2 hook post (execth,subth) =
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
    let th0 = S2N_FRH_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] (SPECL ilist subth)) in
    S2N_FRH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth; S2N_FR_LT0]) th0 in
      let th1 = REWRITE_RULE[]
        (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                              NUM_EQ_CONV)) th1) in
      MP_TAC(s2n_fr_frame_map(CONV_RULE(ONCE_DEPTH_CONV
        S2N_FRH_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_FRH_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[S2N_FR_LT0] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 S2N_FRH_STRIP_NODISJ ASSUME_TAC) THEN
    hook sv sv' THEN
    S2N_FRH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && not(rand(concl th) = sv')))) THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
    post sv sv';;

(* ------------------------------------------------------------------------- *)
(* The facts that the hypotheses give about the state after a call from the  *)
(* state before it and the frames in between: Ik (kept by the first three    *)
(* steps) at the call of secrets_update, from the hypothesis that the        *)
(* frames of the steps keep it (the relation s2n_finish_read_cpre).          *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_has_const n tm =
  can (find_term (fun t -> try fst(dest_const t) = n with Failure _ -> false))
      tm;;

(* the hook of the call of the secrets: Ik at sv' from Ik at s0, the frame  *)
(* of the steps from s0 to the call state sv and the frame of the callee    *)
(* (the assumptions between s0 and sv and between sv and sv'); the case     *)
(* facts (stype, est, the message type) resolve the frame of the hypothesis *)

let S2N_FR_IK_TAC sv sv' : tactic =
  fun (asl,w as gl) ->
    let s0 = `s0:armstate` in
    let k2 = snd(find (fun (_,th) ->
      is_forall(concl th) &&
      s2n_fr_has_const "s2n_finish_read_cpre_gcc13_O2" (concl th)) asl) in
    let ik0 = snd(find (fun (_,th) ->
      match concl th with
        Comb(Var("Ik",_),s) -> s = s0
      | _ -> false) asl) in
    let tr_th = snd(find (is_frame_between s0 sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let k2' = SPECL [s0; sv'] k2 in
    let ant,_ = dest_imp(concl k2') in
    let cpre_app = rand ant in
    let rel = rator(rator cpre_app) in
    let facts = filter (fun th ->
      let c = concl th in
      (is_eq c || is_neg c || is_binary "<" c || is_binary "<=" c) &&
      not(s2n_fr_has_const "read" c))
      (map snd asl) in
    let rth = REWRITE_CONV
      (facts @ [s2n_finish_read_cpre_gcc13_O2; ALLOC_STACK_OFFSET;
                S2N_FR_SUB32; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                WORD_ADD_0]) rel in
    let f = rand(concl rth) in
    let idem_th = S2N_FRH_FRAME_IDEMPOT_RULE f in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [s0; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let cpre_th = EQ_MP (SYM(AP_THM (AP_THM rth s0) sv')) fth in
    ASSUME_TAC (MP k2' (CONJ ik0 cpre_th)) gl;;

(* the hook with the states of the call: Ik, and nothing else *)
let S2N_FR_IK_HOOK sv sv' = S2N_FR_IK_TAC sv sv';;

(* Ik at the state sv' from Ik at s0 and the frame between s0 and sv' (the   *)
(* accumulated frame after a call simulated in line, not through the heap)   *)

let S2N_FR_IK_END_TAC sv' : tactic =
  fun (asl,w as gl) ->
    let s0 = `s0:armstate` in
    let k2 = snd(find (fun (_,th) ->
      is_forall(concl th) &&
      s2n_fr_has_const "s2n_finish_read_cpre_gcc13_O2" (concl th)) asl) in
    let ik0 = snd(find (fun (_,th) ->
      match concl th with
        Comb(Var("Ik",_),s) -> exists (fun (_,t) -> is_frame_between s sv' t)
                                      asl
      | _ -> false) asl) in
    let s0 = rand(concl ik0) in
    let tr_th = snd(find (is_frame_between s0 sv' o snd) asl) in
    let k2' = SPECL [s0; sv'] k2 in
    let ant,_ = dest_imp(concl k2') in
    let cpre_app = rand ant in
    let rel = rator(rator cpre_app) in
    let facts = filter (fun th ->
      let c = concl th in
      (is_eq c || is_neg c || is_binary "<" c || is_binary "<=" c) &&
      not(s2n_fr_has_const "read" c))
      (map snd asl) in
    let rth = REWRITE_CONV
      (facts @ [s2n_finish_read_cpre_gcc13_O2; ALLOC_STACK_OFFSET;
                S2N_FR_SUB32; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                WORD_ADD_0]) rel in
    let f = rand(concl rth) in
    let idem_th = S2N_FRH_FRAME_IDEMPOT_RULE f in
    let t = rator(rator(concl tr_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
    let fth = MP (SPECL [s0; sv'] (REWRITE_RULE[subsumed] (sub t))) tr_th in
    let cpre_th = EQ_MP (SYM(AP_THM (AP_THM rth s0) sv')) fth in
    ASSUME_TAC (MP k2' (CONJ ik0 cpre_th)) gl;;

(* ------------------------------------------------------------------------- *)
(* Facts about AWS-LC's region along the first steps (the transcript update  *)
(* and the secrets), from the decoders: the decoder rest of the objects      *)
(* other than the digest contexts and the key exchange ones is kept, so that *)
(* PA, which depends on it only, is.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_HASHES_REST = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K) m ps m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m ps m'
     ==> kv m' = kv m /\ rest m' = rest m`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2;
              s2n_handshake_hashes_frame_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_FR_PA_KEPT = prove
 (`!(PA:num->bool) (rest:num->K) m m'.
     (!m1 m2. rest m1 = rest m2 ==> (PA m1 <=> PA m2)) /\
     rest m' = rest m /\ PA m
     ==> PA m'`,
  MESON_TAC[]);;

(* the frame of the first and second steps, for the exits and the chain      *)

let S2N_FR_HFRAME_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (kv:num->int64->kex_obj option) (rest:num->K) m (w:int64).
     s2n_tsu_hframe_gcc13_O2 mdr kv rest m w [] m`,
  REWRITE_TAC[s2n_tsu_hframe_gcc13_O2; ALL] THEN MESON_TAC[]);;

(* the region of the decoders rest after the secrets (the frame of the heavy *)
(* call keeps it, as the hashes frame does)                                  *)
let S2N_FR_HFRAME_REST = prove
 (`!(mdr:num->int64->num->byte list->bool) (kv:num->int64->kex_obj option)
    (rest:num->K) m (w:int64) ks m'.
     s2n_tsu_hframe_gcc13_O2 mdr kv rest m w ks m' ==> rest m' = rest m`,
  REWRITE_TAC[s2n_tsu_hframe_gcc13_O2] THEN MESON_TAC[]);;

(* the key exchange objects that the transcript update keeps (kv), for the   *)
(* hypotheses of the secrets that mention the contents of AWS-LC's region    *)
let S2N_FR_FREEABLE_KEPT = prove
 (`!(kv:num->int64->kex_obj option) m m' ks.
     kv m' = kv m /\ s2n_evp_keys_freeable kv m ks
     ==> s2n_evp_keys_freeable kv m' ks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_evp_keys_freeable] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The corollaries of the theorem of s2n_advance_message that the proof of   *)
(* s2n_finish_read uses: the outcomes merged (the result is 0 or -1 and the  *)
(* message number is the next one), and the frame with the thread-local      *)
(* block whatever the outcome, and with the byte of the receive IO context   *)
(* (S2N_FR_E3A, when the byte is written: bit 8 of the flags and the context *)
(* not NULL) or not (S2N_FR_E3B).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_e3_cond = `bit 8 (fl:int32) /\ ~(rctx:int64 = word 0)`;;

let S2N_FR_E3_GEN written =
  let th = SPEC_ALL S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ant,c = dest_imp(concl th) in
  let vs = fst(strip_forall(concl
    S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let ens,[arm_tm;p;q;f] = strip_comb c in
  let q3 = `\s. read PC s = returnaddress /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               word(s2n_advance_message_next_gcc13_O2 sm mode
                     (val(htype:int32)) (val(mn:int32))) /\
               (read X0 s = word 0 \/ read X0 s = word 0xffffffff)` in
  let f3a = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_add conn
                         (word s2n_connection__handshake__message_number),4);
                       memory :> bytes(word_sub stackpointer (word 96),96);
                       memory :> bytes(eloc,4);
                       memory :> bytes(tlsb,libs2n_tls_size);
                       memory :> bytes(word_add rctx (word 4),1)]`
  and f3b = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_add conn
                         (word s2n_connection__handshake__message_number),4);
                       memory :> bytes(word_sub stackpointer (word 96),96);
                       memory :> bytes(eloc,4);
                       memory :> bytes(tlsb,libs2n_tls_size)]` in
  let cc = if written then s2n_fr_e3_cond else mk_neg s2n_fr_e3_cond in
  let f3 = if written then f3a else f3b in
  let goal = list_mk_forall(vs,mk_imp(mk_conj(cc,ant),
                                      list_mk_comb(ens,[arm_tm;p;q3;f3]))) in
  prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      SUBSUMED_MAYCHANGE_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN
      REPEAT COND_CASES_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL
        S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
      ASM_REWRITE_TAC[]]);;

let S2N_FR_E3A = S2N_FR_E3_GEN true;;

let S2N_FR_E3B = S2N_FR_E3_GEN false;;

(* ------------------------------------------------------------------------- *)
(* The theorems of the callees for the window of the statement. The window   *)
(* of the statement relative to the stack pointer sp of a call is            *)
(* (sp - (sk + 2048), sk + 2080) (the own frame of 32 bytes above sp); a     *)
(* callee's region of stack (m <= d bytes at d bytes below sp) lies in it    *)
(* if d <= sk + 2048, so that a fact of the statement about the whole        *)
(* window gives the facts about the regions of the callee. The corollary of  *)
(* a callee's theorem has the hypotheses about its regions of stack stated   *)
(* for the whole window, and the frame (the regions of stack that it         *)
(* writes) as the sk + 2048 bytes below sp, so that the simulation of the    *)
(* call finds the facts in the form of the statement.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_SUBW = prove
 (`!(x:int64) n (sp:int64) sk d m.
     d <= sk + 2048 /\ m <= d /\ sk + 2080 <= 2 EXP 64 /\
     nonoverlapping (x,n) (word_sub sp (word(sk + 2048)),sk + 2080)
     ==> nonoverlapping (x,n) (word_sub sp (word d),m)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word(sk + 2048)):int64,sk + 2080)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    MP_TAC(SPECL [`sp:int64`; `sk + 2048`; `d:num`; `(sk + 2048) - d`]
                 S2N_FR_WSUB_ID1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 2048) - d) MOD 2 EXP 64 = (sk + 2048) - d`
      SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the same for a list of regions apart from the window *)

let S2N_FR_SUBW_ALL = prove
 (`!(l:(int64#num)list) (sp:int64) sk d m.
     d <= sk + 2048 /\ m <= d /\ sk + 2080 <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub sp (word(sk + 2048)),sk + 2080)) l
     ==> ALL (nonoverlapping (word_sub sp (word d),m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int64`; `k:num`; `sp:int64`; `sk:num`; `d:num`; `m:num`]
               S2N_FR_SUBW) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     MESON_TAC[NONOVERLAPPING_SYM]]));;

(* the window (m <= d bytes at d below sp) lies in the window of the         *)
(* statement: for the frames                                                 *)

let S2N_FR_CONT = prove
 (`!(sp:int64) sk d m.
     d <= sk + 2048 /\ m <= d /\ sk + 2080 <= 2 EXP 64
     ==> contained (word_sub sp (word d),m)
                   (word_sub sp (word(sk + 2048)),sk + 2048)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  MP_TAC(SPECL [`sp:int64`; `sk + 2048`; `d:num`; `(sk + 2048) - d`]
               S2N_FR_WSUB_ID1) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((sk + 2048) - d) MOD 2 EXP 64 = (sk + 2048) - d`
    SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The corollary of a callee theorem: its hypotheses about regions of stack  *)
(* are replaced by those for the window of the statement and its frame by    *)
(* one with sk + 2048 bytes below sp. hsub and fsub are the replacements of  *)
(* the regions of stack in the hypotheses and in the frame, evars the        *)
(* variables that the corollary has in addition to those of the theorem      *)
(* (sk, when the callee has none) and ehyps its extra hypotheses.            *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_wm = `(word_sub stackpointer (word(sk + 2048)):int64,sk + 2080)`;;

let s2n_fr_wb = `(word_sub stackpointer (word(sk + 2048)):int64,sk + 2048)`;;

let S2N_FR_COROLLARY_STMT th ant_tr hsub fsub evars ehyps =
  let th0 = SPEC_ALL th in
  let ant,c = dest_imp(concl th0) in
  let vs = fst(strip_forall(concl th)) in
  let ens,args = strip_comb c in
  let arm_tm = el 0 args and p = el 1 args and q = el 2 args
  and f = el 3 args in
  let ant' = subst hsub (ant_tr ant) and f' = subst fsub f in
  let ant'' = list_mk_conj(ehyps @ [ant']) in
  list_mk_forall(vs @ evars,
                 mk_imp(ant'',list_mk_comb(ens,[arm_tm;p;q;f'])));;

(* the regions of stack of a callee, nested as the callee states them        *)
(* (word_sub (word_sub sp (word a)) (word b) for the window below the frame) *)
(* as one offset from sp                                                     *)

let S2N_FR_NEST = prove
 (`!(x:int64) a b. word_sub (word_sub x (word a)) (word b) =
                   word_sub x (word(a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_FR_SUMCONV tm =
  match tm with
    Comb(Comb(Const("+",_),a),Comb(Comb(Const("+",_),s),b))
      when is_numeral a && is_numeral b && s = `sk:num` ->
        ARITH_RULE(mk_eq(tm,mk_binop `(+):num->num->num` s
                              (mk_numeral(dest_numeral a +/ dest_numeral b))))
  | _ -> failwith "S2N_FR_SUMCONV";;

let S2N_FR_NORMWIN_RULE th =
  CONV_RULE(DEPTH_CONV S2N_FR_SUMCONV)
    (REWRITE_RULE[S2N_FR_NEST] th);;

(* an atom of a hypothesis of a callee: the region of stack of the callee    *)
(* on either side, from the fact for the window of the statement             *)

let S2N_FR_WIN_ATOM_TAC =
  let arith =
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        let c = concl th in
        (is_binary "<" c || is_binary "<=" c) &&
        type_of(lhand c) = `:num`))) THEN ARITH_TAC)) in
  let flip_accept =
    FIRST_ASSUM ACCEPT_TAC ORELSE
    (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC) in
  let is_win t =
    match t with
      Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),
           Var("stackpointer",_)),_)),_) -> true
    | _ -> false in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("nonoverlapping",_),a),b) when is_win b ->
        MATCH_MP_TAC S2N_FR_SUBW THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN flip_accept
    | Comb(Comb(Const("nonoverlapping",_),a),b) when is_win a ->
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
        MATCH_MP_TAC S2N_FR_SUBW THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN flip_accept
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),a)),_)
        when is_win a ->
        MATCH_MP_TAC S2N_FR_SUBW_ALL THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN FIRST_ASSUM ACCEPT_TAC
    | _ -> NO_TAC);;

(* the hypotheses of the callee from those of the corollary: the goal is a   *)
(* nest of conjunctions and implications; the leaves are assumptions (up to  *)
(* the orientation of nonoverlapping) or atoms with the regions of stack     *)

let rec S2N_FR_HYPS_TAC g =
  FIRST
   [W(fun (asl,w) -> if is_conj w then CONJ_TAC THEN S2N_FR_HYPS_TAC
                     else NO_TAC);
    W(fun (asl,w) -> if is_imp w
                     then S2N_FRH_IMP_FACTS_TAC THEN S2N_FR_HYPS_TAC
                     else NO_TAC);
    FIRST_ASSUM ACCEPT_TAC;
    (ASM_REWRITE_TAC[] THEN NO_TAC);
    S2N_FR_WIN_ATOM_TAC;
    (FIRST_ASSUM(fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC));
    (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_FR_HYPS_TAC: leaf")] g;;

(* the hypotheses of the callee from those of the corollary by monotonicity: *)
(* the two have the same structure (conjunctions and implications) and the   *)
(* leaves are the same or differ in the region of stack of the callee        *)

let S2N_FR_MONO_AND = TAUT
  `(a ==> c) /\ (b ==> d) ==> (a /\ b ==> c /\ d)`;;

let S2N_FR_MONO_IMP = TAUT
  `(q ==> q') ==> ((p ==> q) ==> (p ==> q'))`;;

let rec S2N_FR_MONO_TAC (asl,w as g) =
  match w with
    Comb(Comb(Const("==>",_),a),c) ->
      (match a,c with
         Comb(Comb(Const("/\\",_),_),_),Comb(Comb(Const("/\\",_),_),_) ->
           (MATCH_MP_TAC S2N_FR_MONO_AND THEN CONJ_TAC THEN
            S2N_FR_MONO_TAC) g
       | Comb(Comb(Const("==>",_),p),_),Comb(Comb(Const("==>",_),p'),_)
           when aconv p p' ->
           (MATCH_MP_TAC S2N_FR_MONO_IMP THEN S2N_FR_MONO_TAC) g
       | _ ->
           if aconv a c then DISCH_THEN ACCEPT_TAC g
           else (DISCH_TAC THEN FIRST [S2N_FR_WIN_ATOM_TAC;
                  (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_FR_MONO_TAC: leaf")]) g)
  | _ -> failwith "S2N_FR_MONO_TAC: not an implication";;

(* the containment of a region of stack of a callee in the window of 2048   *)
(* + sk bytes below sp, for the frames: with symbolic sizes (D's n + 32)     *)

let S2N_FRW_CONTAINED_TAC =
  S2N_FR_CONTAINED_TAC ORELSE
  (MATCH_MP_TAC S2N_FR_CONT THEN REPEAT CONJ_TAC THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       let c = concl th in
       (is_binary "<" c || is_binary "<=" c) &&
       type_of(lhand c) = `:num`))) THEN ARITH_TAC)));;

let S2N_FRW_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_FRW_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_FRW_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_FRW_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* a frame step by step (for the frames whose components the canonical form  *)
(* of ALLOC_FRAME_CANON_CONV cannot absorb: a region of symbolic size        *)
(* n + 32)                                                                   *)

let S2N_FR_BYTES1_SUBSUMED = prove
 (`!(a:int64) m (b:int64) n.
     contained (a,m) (b,n)
     ==> MAYCHANGE [memory :> bytes(a,m)] subsumed
         MAYCHANGE [memory :> bytes(b,n)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`[(a:int64,m:num)]`; `[(b:int64,n:num)]`]
                S2N_FRH_REGIONS_SUBSUMED) THEN
  REWRITE_TAC[MAP; ALL; EX] THEN ASM_REWRITE_TAC[]);;

let rec S2N_FR_STRUCT_TAC (asl,w as g) =
  match w with
    Comb(Comb(Const("subsumed",_),l),r) ->
      (match l,r with
         Comb(Comb(Const(",,",_),_),_),Comb(Comb(Const(",,",_),_),_) ->
           (MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
            S2N_FR_STRUCT_TAC) g
       | _ ->
           if l = r then MATCH_ACCEPT_TAC SUBSUMED_REFL g
           else (MATCH_MP_TAC S2N_FR_BYTES1_SUBSUMED THEN
                 REWRITE_TAC[GSYM contained] THEN S2N_FRW_CONTAINED_TAC) g)
  | _ -> failwith "S2N_FR_STRUCT_TAC";;

(* the frame: the old frame is subsumed by the new one (the regions of       *)
(* stack of the callee in the window below sp)                               *)

let S2N_FR_PAIR = prove
 (`!(sp:int64) sk. sk + 2048 <= 2 EXP 64
     ==> nonoverlapping (word_sub sp (word 80),80)
                        (word_sub sp (word(sk + 2048)),sk + 1968)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub sp (word 80):int64`; `sk + 1968`; `80`]
                ALLOC_STACK_DISJOINT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_FR_NEST; ARITH_RULE `80 + sk + 1968 = sk + 2048`;
              ARITH_RULE `80 + (sk + 1968) = sk + 2048`]);;

(* drop the element w1 from the lists of the hypotheses ALL (nonoverlapping  *)
(* w2) l                                                                     *)

let s2n_fr_drop_pair ant w2 w1 =
  let ts = find_terms (fun t -> match t with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),w)),l) ->
        w = w2 && (try mem w1 (dest_list l) with Failure _ -> false)
    | _ -> false) ant in
  subst (map (fun t ->
    let l = rand t in
    (mk_comb(rator t,mk_list(filter (fun x -> not(x = w1)) (dest_list l),
                             `:int64#num`)),t)) ts) ant;;

let S2N_FR_COROLLARY pairs th hsub fsub evars ehyps =
  let th = S2N_FR_NORMWIN_RULE th in
  let ant_tr ant =
    itlist (fun (w2,w1) a -> s2n_fr_drop_pair a w2 w1) pairs ant in
  let stmt = S2N_FR_COROLLARY_STMT th ant_tr hsub fsub evars ehyps in
  let th0 = SPEC_ALL th in
  let ant,c = dest_imp(concl th0) in
  let f = last(snd(strip_comb c)) in
  let frame_tac =
    if subst fsub f = f then MATCH_ACCEPT_TAC SUBSUMED_REFL
    else REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
         REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
         FIRST [S2N_FRW_SUBSUMED_TAC; S2N_FR_STRUCT_TAC] in
  let ne = length ehyps in
  let rec split n t =
    if n = 0 then [t] else CONJUNCT1 t :: split (n - 1) (CONJUNCT2 t) in
  let hyp_tac a_th =
    let mono = MP_TAC a_th THEN REWRITE_TAC[ALL; ALLPAIRS] THEN
               S2N_FR_MONO_TAC in
    if pairs = [] then mono else
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`] S2N_FR_PAIR) THEN
    (ANTS_TAC THENL
      [ASM_ARITH_TAC;
       DISCH_THEN(fun pth ->
         MP_TAC a_th THEN REWRITE_TAC[EQT_INTRO pth; ALL; ALLPAIRS] THEN
         S2N_FR_MONO_TAC)]) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let ths = split ne th in
      MAP_EVERY ASSUME_TAC (butlast ths) THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f THEN
      CONJ_TAC THENL [frame_tac; ALL_TAC] THEN
      MP_TAC th0 THEN
      (ANTS_TAC THENL [hyp_tac (last ths); DISCH_THEN ACCEPT_TAC])));;

(* ------------------------------------------------------------------------- *)
(* The corollaries of the theorems of the callees for the window of the      *)
(* statement (see q9): the transcript update, the wipe of the stuffer, the   *)
(* secrets, the key schedule, advance message.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_sk_bound = `sk + 2080 <= 2 EXP 64`;;

(* the transcript update: its window of sk + 240 bytes *)
let S2N_FR_A_THM =
  let w = `(word_sub stackpointer (word(sk + 240)):int64,sk + 240)` in
  S2N_FR_COROLLARY []
    S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_fr_wm,w] [s2n_fr_wb,w] [] [s2n_fr_sk_bound];;

(* the wipe: 48 bytes *)
let S2N_FR_B_THM =
  let w = `(word_sub stackpointer (word 48):int64,48)` in
  S2N_FR_COROLLARY []
    S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_fr_wm,w] [s2n_fr_wb,w] [`sk:num`] [s2n_fr_sk_bound];;

(* the secrets: the frame of 80 bytes and the window of sk + 1968 below it *)
let S2N_FR_C_THM =
  let w1 = `(word_sub stackpointer (word(sk + 2048)):int64,sk + 1968)`
  and w2 = `(word_sub stackpointer (word 80):int64,80)` in
  S2N_FR_COROLLARY [w2,w1]
    S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_fr_wm,w1; s2n_fr_wm,w2] [] [] [s2n_fr_sk_bound];;

(* the key schedule: the frame of 32 bytes and the window of n + 32 bytes *)
let S2N_FR_D_THM =
  let w1 = `(word_sub stackpointer (word 32):int64,32)`
  and w2 = `(word_sub stackpointer (word(n + 32)):int64,n + 32)` in
  S2N_FR_COROLLARY []
    S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_fr_wm,w1; s2n_fr_wm,w2] [s2n_fr_wb,w1; s2n_fr_wb,w2]
    [`sk:num`] [s2n_fr_sk_bound; `n <= sk + 2016`];;

(* advance message, with the merged outcomes: 96 bytes *)
let S2N_FR_EA_THM =
  let w = `(word_sub stackpointer (word 96):int64,96)` in
  S2N_FR_COROLLARY [] S2N_FR_E3A
    [s2n_fr_wm,w] [s2n_fr_wb,w] [`sk:num`] [s2n_fr_sk_bound];;

let S2N_FR_EB_THM =
  let w = `(word_sub stackpointer (word 96):int64,96)` in
  S2N_FR_COROLLARY [] S2N_FR_E3B
    [s2n_fr_wm,w] [s2n_fr_wb,w] [`sk:num`] [s2n_fr_sk_bound];;

(* ------------------------------------------------------------------------- *)
(* The arguments of the callees from the variables of the statement (by name *)
(* and type, with overrides).                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_ex = S2N_FINISH_READ_GCC13_O2_EXEC;;

let s2n_frw_vars =
  fst(strip_forall S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let S2N_FRW_ILIST overrides th =
  let vs = fst(strip_forall(concl th)) in
  map (fun v ->
    let n = fst(dest_var v) in
    try assoc n overrides with Failure _ ->
    try find (fun u -> fst(dest_var u) = n && type_of u = type_of v)
             s2n_frw_vars
    with Failure _ -> failwith ("S2N_FRW_ILIST: no value for "^n)) vs;;

(* ------------------------------------------------------------------------- *)
(* The run through the code (S2N_RUN_TAC with the calls of the callees) and  *)
(* the leaves of the proof.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_STACKTRACE_TAC k =
  S2N_CALCULATE_STACKTRACE_TAC s2n_fr_ex [`pc:num`; `read X30 s`] k;;

let S2N_FR_STOP k = failwith "S2N_FR_STOP";;

(* the leaf conn = NULL: the error report, S2N_ERR_NULL and -1 *)
let S2N_FR_RUN_NULL_TAC =
  S2N_RUN_TAC
   (S2N_FINISH_READ_GCC13_O2_EXEC,
    [layout "s2n_calculate_stacktrace", S2N_FR_STACKTRACE_TAC]);;

(* the end of a path without the allocator *)

let S2N_FRH_FINAL_NOSNAP_TAC sv =
  S2N_FRH_IDEMPOT_TAC THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* the leaf conn = NULL, after the run: the postcondition and the frame *)
let S2N_FR_END_NULL_TAC =
  W(fun (asl,w) -> S2N_FRH_FINAL_NOSNAP_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The calls of the callees (the corollaries for the window of the           *)
(* statement) and the resolution of the branches on their results.           *)
(* ------------------------------------------------------------------------- *)

(* the facts about the contents of a region whose length is val x for a     *)
(* variable x (the message of the transcript update, the wiped bytes of the  *)
(* stuffer): as numbers, as the simulation keeps only those (a symbolic      *)
(* length that is not bounded drops the fact about the list)                 *)
let S2N_FR_SYMBYTELIST_TO_BYTES_TAC =
  W(fun (asl,w) ->
    let ths = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),
              Comb(Const("bytelist",_),
                Comb(Comb(Const(",",_),_),Comb(Const("val",_),_))))),_)),_)
          -> true
      | _ -> false) (map snd asl) in
    MAP_EVERY (fun th ->
      FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)) ths);;

(* the fact about the message back as the list, at the current state *)
let S2N_FR_DBACK_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let bl = mk_eq(mk_comb(`read (memory :> bytelist(iodata:int64,
                                                      val(wc:int32)))`,s),
                   `d:byte list`) in
    SUBGOAL_THEN bl ASSUME_TAC THENL
     [REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC]);;

(* the theorems of the callees for the stack pointer of the call, sp + 2048  *)
(* (the frame of the function above it), in the normal form of the windows   *)
let S2N_FR_AR_THM = S2N_FR_REBASE 2048 S2N_FR_A_THM;;

let S2N_FR_BR_THM = S2N_FR_REBASE 2048 S2N_FR_B_THM;;

let S2N_FR_CR_THM = S2N_FR_REBASE 2048 S2N_FR_C_THM;;

let S2N_FR_DR_THM = S2N_FR_REBASE 2048 S2N_FR_D_THM;;

let S2N_FR_EAR_THM = S2N_FR_REBASE 2048 S2N_FR_EA_THM;;

let S2N_FR_EBR_THM = S2N_FR_REBASE 2048 S2N_FR_EB_THM;;

(* a call without the allocator: the atoms unpacked and the hashes thawed    *)
(* before it, the hashes frozen and the atoms packed after it                *)
let S2N_FR_PLAIN tac =
  fun k ->
    TRY S2N_FRF_THAW_TAC THEN S2N_FR_UNHIDE_TAC THEN tac k THEN
    TRY S2N_FRF_FREEZE_TAC THEN S2N_FRQ_HIDE_TAC;;

(* advance message: the frame depends on whether the receive IO context has *)
(* its byte quickack written (bit 8 of the flags and rctx not NULL): split  *)
(* on it, and recover the conditional fact of the initial state about that   *)
(* byte at the call *)
(* the facts about the byte of the receive IO context from the guarded     *)
(* facts of the statement and the case: the callee's precondition needs the *)
(* nonoverlapping atoms                                                     *)
let S2N_FR_RCTX_ATOMS_TAC =
  W(fun (asl,w) ->
    let c = `bit 8 (cfl:int32) /\ ~(rctx:int64 = word 0)` in
    let cth = ASSUME c in
    let imps = filter (fun th -> is_imp(concl th) && lhand(concl th) = c)
                      (map snd asl) in
    let rths = flat(map (fun th -> S2N_FRH_DEEP_CONJUNCTS (MP th cth)) imps) in
    let rths = rths @ mapfilter s2n_fr_wb_of rths @
                      mapfilter (s2n_fr_own_of asl) rths in
    MAP_EVERY ASSUME_TAC rths);;

let S2N_FR_E_CALL_TAC atoms th k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_FRC_RECOVER_FILTER_TAC
    (fun th -> can (find_term ((=) `rctx:int64`)) (concl th)) sv THEN
  atoms THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, th)
   (S2N_FRW_ILIST ["mode",`cmode:int32`; "fl",`cfl:int32`;
                  "sctx",`sioc:int64`;
                  "returnaddress",`read X30 s`] th) k;;

(* the current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition), or m at the start *)
let S2N_FRW_KAV asl =
  try rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),c),_) -> c = `memory :> bytes(ka:int64,kl)`
     | _ -> false)) asl)))
  with Failure _ -> `m:num`;;

let s2n_fr_bss1 =
  `\a. if s2n_conn_hash_updated_gcc13_O2 (rq:num->byte) a
       then APPEND ((bss:num->byte list) a) (d:byte list) else bss a`;;

(* the facts that a leaf for a version up to TLS 1.2 does not need *)
let S2N_FR_DROPK_TAC =
  let is_k th =
    can (find_term (fun t ->
      match t with
        Var(("Ik"|"PA"|"Q"|"nl"|"ws"|"live"|"heap_repr"|"cont"),_) -> true
      | _ -> false)) (concl th) in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check is_k));;

(* the non-NULL facts for the leaves for a version up to TLS 1.2 *)
let S2N_FR_NOTNULL_N_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* when the data pointer of the stuffer is NULL no hash facts are given *)
let S2N_FR_NOTNULL_N0_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* the results 0 and -1 of a callee, as the branches on w0 see them *)
let S2N_FR_RES = prove
 (`word_zx (word 0:int64):int32 = word 0 /\
   word_zx (word 0xffffffff:int64):int32 = word 0xffffffff /\
   ~(bit 31 (word 0:int32)) /\ bit 31 (word 0xffffffff:int32)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* the branch after a call: split the disjunction of the outcomes of the    *)
(* callee on X0 (if any), and resolve the PC with the results               *)
let s2n_fr_x0_disj th =
  let c = concl th in
  is_disj c &&
  (let l,r = dest_disj c in
   let has t = can (find_term ((=) `X0`)) t in has l && has r);;

(* a contradiction from two different values of X0 *)
let S2N_FR_CONTRA_TAC =
  W(fun (asl,w) ->
    let is_x0 th =
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("X0",_)),_)),_)
          -> true
      | _ -> false in
    let eqs = filter is_x0 (map snd asl) in
    let h1,h2 = find (fun (a,b) -> lhand(concl a) = lhand(concl b) &&
                                   not(rand(concl a) = rand(concl b)))
      (allpairs (fun a b -> (a,b)) eqs eqs) in
    let th = CONV_RULE WORD_REDUCE_CONV (TRANS (SYM h1) h2) in
    ACCEPT_TAC (CONTR w th));;

(* the result of a callee given by a conditional (the key schedule: X0 = if *)
(* r = 0 then 0 else -1): split on the condition                            *)
let S2N_FR_X0COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("X0",_)),_)),
           Comb(Comb(Comb(Const("COND",_),c),_),_)) ->
        ASM_CASES_TAC c THENL
         [ASSUME_TAC(REWRITE_RULE[ASSUME c; COND_CLAUSES] th) THEN
          TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun t -> concl t = c)));
          ASSUME_TAC(REWRITE_RULE[ASSUME (mk_neg c); COND_CLAUSES] th)]
    | _ -> NO_TAC);;

(* the comparisons with 0 of the result -1 of a callee (cbnz w0) *)
let S2N_FR_VALM1 = prove
 (`val(word 4294967295:int32) = 4294967295`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_FR_NZM1 = prove(`~(4294967295 = 0)`, ARITH_TAC);;

let S2N_FR_BRANCH_TAC =
  TRY S2N_FR_X0COND_TAC THEN
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
                    check s2n_fr_x0_disj)) THEN
  S2N_PC_TAC [S2N_FR_RES; WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32; WORD_ZX_ZX_32_64; VAL_WORD_0; S2N_FR_VALM1;
              S2N_FR_NZM1];;

let s2n_fr_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

(* run to the return, resolving the branches on the results of the calls    *)
let S2N_FR_RUNALL_TAC run =
  let rec go g =
    (TRY S2N_FR_CONTRA_TAC THEN run THEN
     W(fun (asl,w as g') ->
       if (try is_cond(s2n_fr_pc g') with Failure _ -> false)
       then S2N_FR_BRANCH_TAC THEN
            W(fun g'' ->
              if (try is_cond(s2n_fr_pc g'') with Failure _ -> false)
              then failwith "S2N_FR_RUNALL_TAC: the PC is unresolved"
              else ALL_TAC) THEN go
       else ALL_TAC)) g in
  go;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the postcondition, from the facts about the last state *)
(* ------------------------------------------------------------------------- *)

(* ?m1. read ka s = m1 /\ frame /\ ..: m1 is the contents of the region *)
let S2N_FR_EXISTS_M1_TAC =
  W(fun (asl,w) ->
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    match lhand c1 with
      Comb(Comb(Const("read",_),_),sv) ->
        let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,sv) in
        let mv = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = ka) asl))) in
        EXISTS_TAC mv
    | mv -> EXISTS_TAC mv);;

let S2N_FR_POST_TAC =
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    (DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    (W(fun (asl,w) -> if is_exists w then S2N_FR_EXISTS_M1_TAC
                      else NO_TAC) THEN
     REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            REFL_TAC;
            MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL;
            (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC);
            (DISCH_TAC THEN S2N_FR_CONTRA_TAC)]);
    (DISCH_TAC THEN S2N_FR_CONTRA_TAC);
    (REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_REPLICATE] THEN
     ASM_REWRITE_TAC[] THEN NO_TAC);
    (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);
    (ASM_REWRITE_TAC[] THEN NO_TAC);
    (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE)];;

let S2N_FR_END_N0_TAC =
  TRY S2N_FRF_THAW_TAC THEN
  W(fun (asl,w) -> S2N_FRH_FINAL_NOSNAP_TAC (rand w)) THEN S2N_FR_POST_TAC;;

(* the bounds of the lengths of the hashes' messages, which the initial      *)
(* expansion of the lists of the statement turned into seven facts, as the   *)
(* callee states them (the list)                                             *)
let S2N_FR_FOLD_BSS_TAC =
  SUBGOAL_THEN
   `ALL (\a. LENGTH((bss:num->byte list) a) + val(wc:int32) < 2 EXP 64)
        [1; 2; 3; 4; 5; 6; 7]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the atoms for the region of the message (iodata, val wc) from those for   *)
(* the region of the stuffer's data (iodata, val hwm), wc <= hwm            *)
let S2N_FR_WC_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let le = find (fun th ->
      concl th = `val(wc:int32) <= val(hwm:int32)`) ths in
    let have = map concl ths in
    let new_ths = mapfilter (fun th ->
      let th' =
        match concl th with
          Comb(Comb(Const("nonoverlapping",_),
                    Comb(Comb(Const(",",_),a),n)),_)
            when a = `iodata:int64` && n = `val(hwm:int32)` ->
              MATCH_MP S2N_FR_SUBREGION (CONJ th le)
        | Comb(Comb(Const("nonoverlapping",_),_),
               Comb(Comb(Const(",",_),a),n))
            when a = `iodata:int64` && n = `val(hwm:int32)` ->
              S2N_FR_FLIP (MATCH_MP S2N_FR_SUBREGION
                            (CONJ (S2N_FR_FLIP th) le))
        | _ -> fail() in
      if mem (concl th') have then fail() else th') ths in
    MAP_EVERY ASSUME_TAC new_ths);;

(* ------------------------------------------------------------------------- *)
(* The leaves for a version above TLS 1.2 (the allocator, the key exchange,  *)
(* the callbacks): the head and tail of the leaf, the calls of the secrets   *)
(* and of the key schedule through the heap, and the facts that they leave.  *)
(* ------------------------------------------------------------------------- *)

(* numerals compared in the facts that a case on stype or est makes (2 <= 0, *)
(* val est < 0) are evaluated, and the implications with a false antecedent  *)
(* disappear                                                                 *)
let S2N_FR_RED_CONV =
  ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
  DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC NUM_LE_CONV);;

let S2N_FR_LT1 = prove(`!n:num. n < 1 <=> n = 0`, ARITH_TAC);;

let S2N_FR_RED_TAC =
  CONV_TAC S2N_FR_RED_CONV THEN REWRITE_TAC[S2N_FR_LT0];;

let S2N_FR_NOTNULL_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(sec:int64) = 0) /\
                ~(val(cs:int64) = 0) /\ ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* the common beginning of the leaves: introduction, the structures that    *)
(* the statement defines, the allocator's stack                             *)
(* the equation of the type of the secrets, after the case split on it,     *)
(* has a numeral on the left (0 = s2n_tsu_stype ..): turned round so that    *)
(* the simulation's rewriting does not replace every 0 by the type           *)
let S2N_FR_STYPE_FLIP_TAC =
  TRY(FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),l),
           Comb(Comb(Const("s2n_tsu_stype_gcc13_O2",_),_),_))
        -> ASSUME_TAC(SYM th)
    | _ -> NO_TAC));;

let S2N_FR_V_HEAD_TAC =
  S2N_FR_INTRO_TAC THEN S2N_FR_STYPE_FLIP_TAC THEN S2N_FR_OWN_TAC THEN
  ABBREV_TAC `pol:int64 = if (override:int64) = word 0 then
                          (cpolicy:int64) else override` THEN
  ALLOC_STACK_TAC;;

(* the registers saved by the function, the first state, and the snapshot   *)
(* of the allocator in it                                                    *)
(* the conjunctions about the initial state that the case split on est or   *)
(* stype leaves (a guard that became true): split into their conjuncts      *)
let S2N_FR_SPLIT_S0_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && vfree_in `s0:armstate` (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC));;

let S2N_FR_V_PREP_TAC =
  S2N_FR_PREP_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_FR_SPLIT_S0_TAC THEN
  S2N_FRH_SNAPSHOT_TAC `s0:armstate`;;

(* the atoms of the window below the frame of the function (the window of   *)
(* the callees: 2048 + sk bytes) and of the frame itself                    *)
let S2N_FR_V_ATOMS_TAC =
  S2N_FR_SUBSTACK_TAC 2080 2048 THEN S2N_FRW_OWN_TAC;;

let S2N_FR_V_TAIL_TAC =
  S2N_FR_NOTNULL_TAC THEN
  TRY(CONV_TAC(RAND_CONV S2N_FRH_FRAME_SPLIT_CONV)) THEN
  S2N_FR_ALG_FACTS_TAC THEN S2N_FR_FOLD_BSS_TAC THEN S2N_FR_WC_TAC THEN
  S2N_FR_V_ATOMS_TAC THEN
  S2N_FRQ_HIDE_TAC THEN S2N_FR_V_PREP_TAC THEN
  TRY S2N_FR_SYMBYTELIST_TO_BYTES_TAC THEN
  TRY S2N_FRF_FREEZE_TAC THEN S2N_FRC_SAVE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The calls of the leaves for a version above TLS 1.2: the secrets (through *)
(* the allocator), the key schedule (the contract of the statement) and      *)
(* advance message.                                                          *)
(* ------------------------------------------------------------------------- *)

(* the callee theorems with the numeral sums folded, as the assumptions of  *)
(* the leaves for TLS 1.3 have them (they fold the statement's sums)         *)
(* word_sub (word_add x (word a)) (word b) with numerals a >= b *)
let S2N_FR_NUMSUB_CONV =
  let lemma = prove
   (`!x:int64 c b. word_sub (word_add x (word (c + b))) (word b) =
                   word_add x (word c)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),a))),
           Comb(Const("word",_),b))
        when is_numeral a && is_numeral b && type_of x = `:int64` &&
             dest_numeral a >=/ dest_numeral b ->
        let c = mk_numeral(dest_numeral a -/ dest_numeral b) in
        let th = ISPECL [x; c; b] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "S2N_FR_NUMSUB_CONV";;

let s2n_fr_fold th =
  CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC S2N_FR_NUMSUB_CONV))
           (REWRITE_RULE[ALL; ALLPAIRS] th);;

let S2N_FR_CRX_THM = s2n_fr_fold (S2N_FR_EXPAND S2N_FR_CR_THM);;

let S2N_FR_AV_THM = s2n_fr_fold S2N_FR_AR_THM;;

let S2N_FR_BV_THM = s2n_fr_fold S2N_FR_BR_THM;;

let S2N_FR_EAV_THM = s2n_fr_fold S2N_FR_EAR_THM;;

let S2N_FR_EBV_THM = s2n_fr_fold S2N_FR_EBR_THM;;

let S2N_FR_DV_THM = s2n_fr_fold S2N_FR_DR_THM;;

let S2N_FR_VA_TAC =
  S2N_FR_PLAIN (fun k -> TRY S2N_FR_DBACK_TAC THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, S2N_FR_AV_THM)
   (S2N_FRW_ILIST ["returnaddress",`read X30 s`] S2N_FR_AV_THM) k);;

let S2N_FR_VB_TAC =
  S2N_FR_PLAIN (fun k ->
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, S2N_FR_BV_THM)
   (S2N_FRW_ILIST ["stuffer",`word_add conn (word 1872):int64`;
                  "bdata",`iodata:int64`; "hwm",`hwm:int32`;
                  "fl",`flb:byte`;
                  "returnaddress",`read X30 s`] S2N_FR_BV_THM) k THEN
  TRY S2N_FR_SYMBYTELIST_TO_BYTES_TAC);;

let S2N_FR_ECALL th k =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, th)
   (S2N_FRW_ILIST ["mode",`cmode:int32`; "fl",`cfl:int32`;
                  "sctx",`sioc:int64`;
                  "returnaddress",`read X30 s`] th) k;;

let S2N_FR_VE_TAC k =
  W(fun (asl,w) ->
    if exists (fun (_,th) ->
         concl th = `bit 8 (cfl:int32) /\ ~(rctx:int64 = word 0)`) asl
    then S2N_FR_PLAIN (S2N_FR_ECALL S2N_FR_EAV_THM) k
    else S2N_FR_PLAIN (S2N_FR_ECALL S2N_FR_EBV_THM) k);;

(* the atoms for the region (word_sub (word_add sp (word c)) (word m),m) of  *)
(* the stack of a callee, in the normal form of the callee theorems         *)
let S2N_FR_SWIN_TAC c m =
  W(fun (asl,w) ->
    let le1 = EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_small_numeral c)
                `2080`)) in
    let g = mk_binop `(<=):num->num->bool` m
         (mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral c)) in
    let le2 = (try ARITH_RULE g with Failure _ ->
      TAC_PROOF((asl,g),
        FIRST_ASSUM(fun th -> if concl th = `n <= sk + 2016` then MP_TAC th
                              else NO_TAC) THEN ARITH_TAC)) in
    S2N_FRW_ATOMS_TAC (fun bound th ->
      CONV_RULE(DEPTH_CONV S2N_FR_NUMSUB_CONV)
        (MATCH_MP S2N_FR_WINDOW (CONJ le1 (CONJ le2 (CONJ bound th))))));;

(* the key schedule's hypothesis that the precondition is kept by its frame *)
let S2N_FR_KSKEPT_TAC =
  let th0 = CONV_RULE(DEPTH_CONV S2N_FR_NUMSUB_CONV)
    (ISPECL [`word_add stackpointer (word 2048):int64`;
             `Ik:armstate->bool`; `PA:num->bool`; `ka:int64`; `kl:num`;
             `H:num->byte list->byte list`; `conn:int64`;
             `val(alg:int32)`; `stype:int32`; `sb2:byte list`;
             `ms1:(byte list)list`] S2N_FR_KS_PRE_KEPT) in
  let acc = FIRST_ASSUM ACCEPT_TAC ORELSE
            (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
             FIRST_ASSUM ACCEPT_TAC) in
  MP_TAC th0 THEN
  (ANTS_TAC THENL [REPEAT CONJ_TAC THEN acc; ALL_TAC]) THEN DISCH_TAC;;

(* the secrets when the callee does not use the allocator (its frame has no  *)
(* list of regions): simulated in line, the snapshot rebuilt from the post   *)
let S2N_FR_VC0_TAC =
  S2N_FR_PLAIN (fun k ->
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  S2N_FR_SWIN_TAC 2048 `80` THEN
  S2N_FRH_SNAPSHOT_UPDATE_TAC sv THEN
  S2N_FRC_RECOVER_FILTER_TAC
    (fun th -> not(can (find_term ((=) `rctx:int64`)) (concl th))) sv THEN
  W(fun (asl,w) ->
    let ilist = map (vsubst[sv,`s:armstate`])
      (S2N_FRW_ILIST ["ms",`ms1:(byte list)list`; "bss",s2n_fr_bss1;
                     "m",S2N_FRW_KAV asl;
                     "returnaddress",`read X30 s`] S2N_FR_CRX_THM) in
    let th0 = S2N_FRH_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC]
        (SPECL ilist S2N_FR_CRX_THM)) in
    let is_contract th =
      let bod = snd(strip_forall(concl th)) in
      is_imp bod &&
      (match fst(strip_comb(rand bod)) with
         Const("ensures",_) -> true
       | _ -> false) in
    let th1 = REWRITE_RULE
      (filter (not o is_contract) (map snd asl) @
       [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL; ALL_APPEND;
        MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
        MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; fst s2n_fr_ex;
        S2N_FR_LT0; MAP]) th0 in
    let th1 = REWRITE_RULE[]
      (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                            NUM_EQ_CONV)) th1) in
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex,
      CONV_RULE(ONCE_DEPTH_CONV S2N_FRH_STACK_NORM_CONV) th1) [] k) THEN
  S2N_FR_IK_END_TAC sv' THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && not(rand(concl th) = `s0:armstate`)))));;

(* the secrets that the call of the secrets leaves, unfolded into facts      *)
(* about the state (which the simulation carries)                            *)
let S2N_FR_SECRETS_UNFOLD_TAC sv' =
  TRY(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_tsu_secrets_gcc13_O2",_),args) when last args = sv' ->
        STRIP_ASSUME_TAC(REWRITE_RULE[]
          (CONV_RULE(DEPTH_CONV NUM_EQ_CONV)
             (REWRITE_RULE[s2n_tsu_secrets_gcc13_O2] th)))
    | _ -> NO_TAC));;

(* ~(val stype < val est) when the secrets succeed (the call fails          *)
(* otherwise)                                                                *)
let S2N_FR_ESTLT_TAC =
  TRY(W(fun (asl,w) ->
    let imp = find (fun (_,th) -> match concl th with
        Comb(Comb(Const("==>",_),Comb(Comb(Const("<",_),
             Comb(Const("val",_),Var("stype",_))),Comb(Const("val",_),_))),_)
          -> true
      | _ -> false) asl in
    let p = lhand(concl(snd imp)) in
    SUBGOAL_THEN (mk_neg p) ASSUME_TAC THENL
     [DISCH_TAC THEN
      ASSUME_TAC(MP (snd imp) (ASSUME p)) THEN S2N_FR_CONTRA_TAC;
      ALL_TAC]));;

(* the facts of the statement about the key exchange objects in the contents *)
(* m of AWS-LC's region at the start, for the contents mc at the state sv    *)
(* (after the transcript update): kv mc = kv m, and the objects freeable     *)
let S2N_FR_KVEQ_TAC sv =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let kaeq = find (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),_) ->
          c = `memory :> bytes(ka:int64,kl)` && s = sv
      | _ -> false) ths in
    let mc = rand(concl kaeq) in
    if mc = `m:num` then ALL_TAC else
    let dec = find (fun th -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) ths in
    let edges = mapfilter (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x;_;y]) ->
          (x,y,CONJUNCT1(MATCH_MP S2N_FR_HASHES_REST (CONJ dec th)))
      | _ -> fail()) ths in
    let kvc = `kv:num->int64->kex_obj option` in
    let rec go x =
      if x = mc then REFL (mk_comb(kvc,mc)) else
      let (_,y,th) = find (fun (x',_,_) -> x' = x) edges in
      TRANS (go y) th in
    let kv_th = go `m:num` in
    let fr = try Some(find (fun th ->
      concl th = `s2n_evp_keys_freeable kv m [spkey; cpkey; spk; cpk]`) ths)
      with Failure _ -> None in
    ASSUME_TAC kv_th THEN
    (match fr with
       Some th -> ASSUME_TAC(MATCH_MP S2N_FR_FREEABLE_KEPT (CONJ kv_th th))
     | None -> ALL_TAC));;

(* the variables of the key exchange that the leaves replace by their       *)
(* definitions (S2N_FR_OWN_TAC), for the instance of the callee's theorem    *)
let s2n_fr_own_defs =
  ["own",`if (cmode:int32) = word 1 then (cpkey:int64) else (spkey:int64)`;
   "peer",`if (cmode:int32) = word 1 then (spkey:int64) else (cpkey:int64)`;
   "pcurve",`if (cmode:int32) = word 1 then (cpcurve:int64)
             else (spcurve:int64)`;
   "hown",`if (cmode:int32) = word 1 then (cpk:int64) else (spk:int64)`;
   "qcurve",`if (cmode:int32) = word 1 then (spcurve:int64)
             else (cpcurve:int64)`;
   "hpeer",`if (cmode:int32) = word 1 then (spk:int64) else (cpk:int64)`;
   "piana",`if (cmode:int32) = word 1 then (cpiana:int16) else (spiana:int16)`;
   "qiana",`if (cmode:int32) = word 1 then (spiana:int16)
            else (cpiana:int16)`];;

(* ------------------------------------------------------------------------- *)
(* After the secrets: the facts about the memory at the state of the call    *)
(* that the later steps do not read are dropped, so that the carrying of the *)
(* facts across the call, and across the later calls, has fewer facts to     *)
(* check against the frame: the preconditions of the key schedule and of     *)
(* advance message, and the postcondition, read only a few components.       *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_is_read tm =
  match tm with Comb(Comb(Const("read",_),_),_) -> true | _ -> false;;

let s2n_fr_reads tm =
  mapfilter (fun u -> match u with
               Comb(Comb(Const("read",_),c),s) -> (c,s) | _ -> fail())
            (find_terms s2n_fr_is_read tm);;

(* the address of a component of the memory *)
let s2n_fr_comp_addr c =
  match c with
    Comb(Comb(Const(":>",_),Const("memory",_)),m) ->
      (match m with
         Comb(Const(("bytes"|"bytelist"),_),
              Comb(Comb(Const(",",_),a),_)) -> Some a
       | Comb(Const(_,_),a) -> Some a
       | _ -> None)
  | _ -> None;;

let s2n_fr_is_mem c =
  match c with
    Comb(Comb(Const(":>",_),Const("memory",_)),_) -> true | _ -> false;;

let s2n_fr_keep_addrs =
  setify(mapfilter (fun (c,_) ->
    match s2n_fr_comp_addr c with Some a -> a | None -> fail())
    (flat(map (fun th -> s2n_fr_reads (concl th))
              [S2N_FR_DV_THM; S2N_FR_EAV_THM; S2N_FR_EBV_THM])));;

let S2N_FR_PRUNE_TAC sv : tactic =
  fun (asl,w as gl) ->
    let keep = s2n_fr_keep_addrs @
      mapfilter (fun (c,_) ->
        match s2n_fr_comp_addr c with Some a -> a | None -> fail())
        (s2n_fr_reads w) in
    let keep_comp c =
      not(s2n_fr_is_mem c) ||
      can (find_term ((=) `stackpointer:int64`)) c ||
      (match s2n_fr_comp_addr c with
         Some a -> mem a keep | None -> true) in
    let droppable th =
      let rds = filter (fun (_,s) -> s = sv) (s2n_fr_reads (concl th)) in
      rds <> [] && not(exists (fun (c,_) -> keep_comp c) rds) in
    let tms = map (concl o snd) (filter (droppable o snd) asl) in
    MAP_EVERY (fun t -> FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
                 concl th = t))) tms gl;;

(* the outcomes of the secrets, after the facts have been carried across the *)
(* call: the heap outcomes (the secrets extracted: the key exchange objects  *)
(* wiped, or the heap as it was) and the result, then the facts of each case *)
(* as the allocator's snapshot wants them                                    *)
let S2N_FR_VC_POST_TAC sv sv' =
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    let c = concl th in
    is_disj c &&
    can (find_term (fun t -> try fst(dest_const t) = "s2n_tsu_hframe_gcc13_O2"
                             with Failure _ -> false)) c))) THEN
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
                    check s2n_fr_x0_disj)) THEN
  TRY S2N_FR_CONTRA_TAC THEN
  TRY(S2N_FR_WIPED_TAC sv') THEN TRY(S2N_FR_ETA_TAC sv') THEN
  TRY(S2N_FRH_SNAPSHOT_TAC sv');;

let S2N_FR_VC_TAC =
  S2N_FR_PLAIN (fun k ->
  S2N_FR_SWIN_TAC 2048 `80` THEN
  S2N_FRC_RECOVER_FILTER_TAC
    (fun th -> not(can (find_term ((=) `rctx:int64`)) (concl th)))
    (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
  S2N_FR_KVEQ_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    S2N_FRH_SUB_TAC_K2
     (fun sv sv' -> S2N_FR_PRUNE_TAC sv THEN S2N_FR_IK_HOOK sv sv')
     S2N_FR_VC_POST_TAC (s2n_fr_ex, S2N_FR_CRX_THM)
     (S2N_FRW_ILIST (["ms",`ms1:(byte list)list`; "bss",s2n_fr_bss1;
                     "m",S2N_FRW_KAV asl;
                     "returnaddress",`read X30 s`] @ s2n_fr_own_defs)
        S2N_FR_CRX_THM) k) THEN
  S2N_FR_SECRETS_UNFOLD_TAC (mk_var("s"^string_of_int k,`:armstate`)) THEN
  S2N_FR_ESTLT_TAC);;

(* s2n_tsu_secrets at a state whose facts are the unfolded definition *)
let S2N_FR_SECRETS_FOLD_TAC =
  REWRITE_TAC[s2n_tsu_secrets_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];;

let s2n_fr_kspre =
  `s2n_finish_read_ks_pre_gcc13_O2 Ik PA ka kl H conn (val(alg:int32))
     stype sb2 ms1`;;

(* PA of the contents of AWS-LC's region at the state sv, from PA m and the  *)
(* chain of the frames of the hashes from m to them (the decoder rest is     *)
(* kept by each)                                                             *)
let S2N_FR_PA_TAC sv =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let kaeq = find (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),_) ->
          c = `memory :> bytes(ka:int64,kl)` && s = sv
      | _ -> false) ths in
    let mc = rand(concl kaeq) in
    let dec = find (fun th -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) ths in
    let edges = mapfilter (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x;_;y]) ->
          (x,y,CONJUNCT2(MATCH_MP S2N_FR_HASHES_REST (CONJ dec th)))
      | (Const("s2n_tsu_hframe_gcc13_O2",_),[_;_;_;x;_;_;y]) ->
          (x,y,MATCH_MP S2N_FR_HFRAME_REST th)
      | _ -> fail()) ths in
    let restc = `rest:num->K` in
    let rec go x =
      if x = mc then REFL (mk_comb(restc,mc)) else
      let (_,y,th) = find (fun (x',_,_) -> x' = x) edges in
      TRANS (go y) th in
    let rest_th = go `m:num` in
    let pa_th = find (fun th -> concl th = `(PA:num->bool) m`) ths in
    let rest_all = find (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `PA:num->bool`)) (concl th) &&
      can (find_term ((=) restc)) (concl th)) ths in
    let pa_mc = MATCH_MP S2N_FR_PA_KEPT (CONJ rest_all (CONJ rest_th pa_th)) in
    ASSUME_TAC (EQ_MP (AP_TERM `PA:num->bool` (SYM kaeq)) pa_mc));;

(* the precondition of the key schedule at the state sv: Ik, PA, and the    *)
(* case stype = 0 (the second disjunct is for the other types)               *)
let S2N_FR_KSPRE_TAC sv =
  S2N_FR_IK_END_TAC sv THEN S2N_FR_PA_TAC sv THEN
  SUBGOAL_THEN (mk_comb(s2n_fr_kspre,sv)) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_finish_read_ks_pre_gcc13_O2] THEN
    ((ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
     (REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             (DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
             (DISJ2_TAC THEN S2N_FR_SECRETS_FOLD_TAC THEN NO_TAC);
             (ASM_REWRITE_TAC[] THEN NO_TAC)]));
    ALL_TAC];;

let S2N_FR_VD_TAC =
  S2N_FR_PLAIN (fun k ->
    S2N_FR_SWIN_TAC 2048 `32` THEN S2N_FR_SWIN_TAC 2048 `n + 32` THEN
    S2N_FR_KSKEPT_TAC THEN
    S2N_FR_KSPRE_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
    S2N_FRH_SUB_TAC_K (fun sv sv' -> ALL_TAC) (s2n_fr_ex, S2N_FR_DV_THM)
     (S2N_FRW_ILIST ["mode",`cmode:int32`; "P",s2n_fr_kspre;
                    "returnaddress",`read X30 s`] S2N_FR_DV_THM) k);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths of the leaves for a version above TLS 1.2: Q kept   *)
(* by the frame of the steps after the key schedule, the snapshot of the     *)
(* allocator at the last state, and the postcondition.                       *)
(* ------------------------------------------------------------------------- *)

(* Q r at the state sv from Q r at the state sk of the last call of the key  *)
(* schedule, the frame between sk and sv, and the hypothesis that the frame  *)
(* of the steps keeps Q                                                     *)
let S2N_FR_QEND_TAC sv : tactic =
  fun (asl,w as gl) ->
    let ths = map snd asl in
    let k3 = find (fun th ->
      is_forall(concl th) &&
      (match strip_forall(concl th) with
         ([_;_;_],b) ->
           is_imp b && is_conj(lhand b) &&
           (match strip_comb(lhand(lhand b)) with
              (Var("Q",_),[_;_]) -> true
            | _ -> false)
       | _ -> false)) ths in
    let qs = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Var("Q",_),r),s) when type_of s = `:armstate` -> (r,s,th)
      | _ -> fail()) ths in
    let (r0,sk,qth) = find (fun (_,sk,_) ->
      exists (fun th -> is_frame_between sk sv th) ths) qs in
    let tr_th = find (is_frame_between sk sv) ths in
    let k3' = SPECL [r0; sk; sv] k3 in
    let ant,_ = dest_imp(concl k3') in
    let fpart = rand ant in
    let rel = rator(rator fpart) in
    let rth = REWRITE_CONV
      [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALLOC_STACK_OFFSET;
       S2N_FR_SUB32; WORD_ADD_0] rel in
    let f = rand(concl rth) in
    let idem_th = S2N_FRH_FRAME_IDEMPOT_RULE f in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_FRH_ALLOC_SUBSUMED_TAC idem_th) in
    let fth = MP (SPECL [sk; sv] (REWRITE_RULE[subsumed] sth)) tr_th in
    let fpart_th = EQ_MP (SYM(AP_THM (AP_THM rth sk) sv)) fth in
    ASSUME_TAC (MP k3' (CONJ qth fpart_th)) gl;;

(* ?r. Q r s from a fact Q r0 s *)
let S2N_FR_QEX_TAC =
  W(fun (asl,w) ->
    let x,body = dest_exists w in
    let s = rand body in
    FIRST_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Var("Q",_),r),s') when s' = s ->
          EXISTS_TAC r THEN ACCEPT_TAC th
      | _ -> NO_TAC));;

(* ~(val est < 2 /\ 2 <= val stype) from the facts about stype and est      *)
let S2N_FR_NOHEAVY_TAC =
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  W(fun (asl,w) ->
    let facts = filter (fun th ->
      let c = concl th in
      s2n_fr_is_numfact th &&
      (can (find_term ((=) `val(stype:int32)`)) c ||
       can (find_term ((=) `val(est:int32)`)) c) &&
      not(can (find_term ((=) `val(alg:int32)`)) c)) (map snd asl) in
    MAP_EVERY MP_TAC facts THEN ARITH_TAC);;

(* ?h'. heap_repr h' s /\ live h' = live h from a fact heap_repr hh s       *)
let S2N_FR_HREPR_TAC =
  W(fun (asl,w) ->
    let x,body = dest_exists w in
    let s = rand(fst(dest_conj body)) in
    FIRST_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Var("heap_repr",_),hh),s') when s' = s ->
          EXISTS_TAC hh THEN CONJ_TAC THENL
           [ACCEPT_TAC th;
            REFL_TAC ORELSE FIRST_ASSUM ACCEPT_TAC]
      | _ -> NO_TAC));;

let s2n_fr_noheavy est stype =
  mk_neg(mk_conj(mk_binop `(<):num->num->bool`
                   (mk_comb(`val:int32->num`,est)) `2`,
                 mk_binop `(<=):num->num->bool` `2`
                   (mk_comb(`val:int32->num`,stype))));;

(* the allocator's predicate for the leaves where the type of the secrets   *)
(* and est exclude the extraction of the Handshake Secret (the heap is       *)
(* unchanged)                                                               *)
let S2N_FR_ALLOC0_TAC =
  W(fun (asl,w) ->
    let args = snd(strip_comb w) in
    SUBGOAL_THEN (s2n_fr_noheavy (el 0 args) (el 1 args))
      (fun th -> REWRITE_TAC[s2n_finish_read_alloc_gcc13_O2; th; COND_CLAUSES])
    THENL
     [S2N_FR_NOHEAVY_TAC;
      CONJ_TAC THENL [S2N_FR_HREPR_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

(* the heap predicate at a failure of the secrets, in the same leaves *)
let S2N_FR_HEAP0_TAC =
  W(fun (asl,w) ->
    let args = snd(strip_comb w) in
    SUBGOAL_THEN (s2n_fr_noheavy (el 6 args) (el 7 args))
      (fun th -> REWRITE_TAC[s2n_finish_read_heap_gcc13_O2; th; COND_CLAUSES])
    THENL
     [S2N_FR_NOHEAVY_TAC;
      REPEAT CONJ_TAC THENL
       [W(fun (asl,w) ->
          let x,body = dest_exists w in
          let c1 = fst(dest_conj body) in
          let s = rand(lhand c1) in
          let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
          let mc = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                  lhand(concl th) = ka) asl))) in
          EXISTS_TAC mc THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC ORELSE
            MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL]);
        S2N_FR_HREPR_TAC;
        FIRST_ASSUM ACCEPT_TAC]]);;

(* the heavy case (the Handshake Secret is extracted: est < 2 and the type   *)
(* of the secrets at least 2)                                                *)
let S2N_FR_HEAVY_TAC =
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  W(fun (asl,w) ->
    let facts = filter (fun th ->
      let c = concl th in
      s2n_fr_is_numfact th &&
      (can (find_term ((=) `val(stype:int32)`)) c ||
       can (find_term ((=) `val(est:int32)`)) c) &&
      not(can (find_term ((=) `val(alg:int32)`)) c)) (map snd asl) in
    MAP_EVERY MP_TAC facts THEN ARITH_TAC);;

let s2n_fr_heavy est stype =
  mk_conj(mk_binop `(<):num->num->bool`
            (mk_comb(`val:int32->num`,est)) `2`,
          mk_binop `(<=):num->num->bool` `2`
            (mk_comb(`val:int32->num`,stype)));;

let S2N_FR_WIPED_FOLD_TAC =
  REWRITE_TAC[s2n_tcss_wiped_gcc13_O2] THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* ALL (\blk. read .. = ..) (live h'') from the snapshot of the heap h'' and *)
(* the equation live h'' = live h' (the live blocks are the same)            *)
let S2N_FR_ALLSNAP_TAC =
  W(fun (asl,w) ->
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),_)),Comb(Var("live",_),_))
          -> true
      | _ -> false) (map snd asl) in
    (REWRITE_TAC eqs THEN
     FIRST_ASSUM(fun th ->
       if is_alloc_snapshot(concl th)
       then ACCEPT_TAC(CONJUNCT2(REWRITE_RULE[alloc_snapshot] th))
       else NO_TAC)) THEN NO_TAC);;

let S2N_FR_ALLOC1_TAC =
  W(fun (asl,w) ->
    let args = snd(strip_comb w) in
    SUBGOAL_THEN (s2n_fr_heavy (el 0 args) (el 1 args))
      (fun th -> REWRITE_TAC[s2n_finish_read_alloc_gcc13_O2; th; COND_CLAUSES])
    THENL
     [S2N_FR_HEAVY_TAC;
      W(fun (asl,w) ->
        let x,body = dest_exists w in
        let s = rand(fst(dest_conj body)) in
        FIRST_ASSUM(fun th ->
          match concl th with
            Comb(Comb(Var("heap_repr",_),hh),s') when s' = s ->
              EXISTS_TAC hh THEN REPEAT CONJ_TAC THEN
              FIRST [ACCEPT_TAC th; S2N_FR_WIPED_FOLD_TAC;
                     FIRST_ASSUM ACCEPT_TAC; S2N_FR_ALLSNAP_TAC]
          | _ -> NO_TAC))]);;

let S2N_FR_ALLOC_TAC = S2N_FR_ALLOC0_TAC ORELSE S2N_FR_ALLOC1_TAC;;

(* the heap predicate of the postcondition in the heavy leaves: at the     *)
(* failure of one of the first three steps the allocator either keeps its  *)
(* blocks (the failure came before the wipe of the key exchange objects)   *)
(* or has wiped them as the secrets say                                     *)
let S2N_FR_HEAP1_TAC =
  let leaf = FIRST [FIRST_ASSUM ACCEPT_TAC;
                    MATCH_ACCEPT_TAC S2N_FR_HFRAME_REFL;
                    REFL_TAC;
                    S2N_FR_WIPED_FOLD_TAC;
                    S2N_FR_ALLSNAP_TAC;
                    (ASM_REWRITE_TAC[] THEN NO_TAC)] in
  let wiped = DISJ1_TAC THEN REPEAT CONJ_TAC THEN leaf in
  let unch = DISJ2_TAC THEN REPEAT CONJ_TAC THEN leaf in
  W(fun (asl,w) ->
    let args = snd(strip_comb w) in
    SUBGOAL_THEN (s2n_fr_heavy (el 6 args) (el 7 args))
      (fun th -> REWRITE_TAC[s2n_finish_read_heap_gcc13_O2; th; COND_CLAUSES])
    THENL
     [S2N_FR_HEAVY_TAC;
      W(fun (asl,w) ->
        let x,body = dest_exists w in
        let c1 = fst(dest_conj(snd(dest_exists body))) in
        let s = rand(lhand c1) in
        let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
        let mv = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = ka) asl))) in
        let hv = rand(rator(concl(snd(find (fun (_,th) ->
          match concl th with
            Comb(Comb(Var("heap_repr",_),_),s') -> s' = s
          | _ -> false) asl)))) in
        EXISTS_TAC mv THEN EXISTS_TAC hv THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; wiped; unch])]);;

let S2N_FR_HEAP_TAC = S2N_FR_HEAP0_TAC ORELSE S2N_FR_HEAP1_TAC;;

(* ?m1. frame m ctxs m1 /\ (heap \/ alloc /\ ?r. Q r s): m1 is the result of *)
(* the transcript update                                                     *)
let S2N_FR_VEXISTS_TAC alloc_tac heap_tac =
  W(fun (asl,w) ->
    let fr = find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;mm;ps;_]) ->
           mm = `m:num` && ps = `s2n_handshake_hashes_ctxs_gcc13_O2 ctx`
      | _ -> false) asl in
    let m1 = last(snd(strip_comb(concl(snd fr)))) in
    EXISTS_TAC m1 THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      (DISJ2_TAC THEN CONJ_TAC THENL [alloc_tac; S2N_FR_QEX_TAC]) ORELSE
      (DISJ1_TAC THEN heap_tac)]);;

(* the postcondition at the end of a path of a leaf with the type 0 *)
let rec S2N_FR_VPOST0_TAC g =
  (REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    (DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    (W(fun (asl,w) ->
       if is_exists w
       then S2N_FR_VEXISTS_TAC S2N_FR_ALLOC_TAC S2N_FR_HEAP_TAC
       else NO_TAC));
    (DISCH_TAC THEN S2N_FR_CONTRA_TAC);
    (W(fun (asl,w) -> if is_imp w then DISCH_TAC THEN S2N_FR_VPOST0_TAC
                      else NO_TAC));
    (REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_REPLICATE] THEN
     ASM_REWRITE_TAC[] THEN NO_TAC);
    (REWRITE_TAC[s2n_finish_read_result_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
     S2N_FR_RED_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (REWRITE_TAC[s2n_finish_read_result_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
     S2N_FR_RED_TAC THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            (S2N_FR_SECRETS_FOLD_TAC THEN NO_TAC);
            (ASM_REWRITE_TAC[] THEN NO_TAC)]);
    (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);
    (ASM_REWRITE_TAC[] THEN NO_TAC);
    (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE)]) g;;

let S2N_FR_VEND0_TAC =
  TRY S2N_FR_UNHIDE_TAC THEN
  TRY(W(fun (asl,w) -> S2N_FR_QEND_TAC (rand w))) THEN
  W(fun (asl,w) -> S2N_FRH_FINAL_STATE_TAC (rand w)) THEN
  S2N_FR_VPOST0_TAC;;

(* ------------------------------------------------------------------------- *)
(* The leaves of the proof for a version above TLS 1.2 with a message that   *)
(* is not NULL: by the type of the secrets (and est, the message type).      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The run for the leaves for a version up to TLS 1.2 and for the leaf with  *)
(* a NULL message: the callee theorems folded as the assumptions are (the    *)
(* numeral sums of the statement are folded at the start of the proof).      *)
(* ------------------------------------------------------------------------- *)

let S2N_FR_CRF_THM = s2n_fr_fold S2N_FR_CR_THM;;

(* the secrets for a version up to TLS 1.2: nothing happens *)
let S2N_FR_CNF_TAC =
  S2N_FR_PLAIN (fun k ->
  W(fun (asl,w) ->
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, S2N_FR_CRF_THM)
     (S2N_FRW_ILIST ["ms",`ms1:(byte list)list`; "bss",s2n_fr_bss1;
                    "m",S2N_FRW_KAV asl;
                    "returnaddress",`read X30 s`] S2N_FR_CRF_THM) k));;

(* the key schedule for a version up to TLS 1.2: the precondition and the   *)
(* postcondition are irrelevant, and so are the regions                     *)
let S2N_FR_DNF_TAC =
  S2N_FR_PLAIN (fun k ->
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_fr_ex, S2N_FR_DV_THM)
   (S2N_FRW_ILIST ["mode",`cmode:int32`;
                  "P",`\s:armstate. T`;
                  "Q",`\(r:int32) (s:armstate). T`;
                  "nl",`[]:(int64#num)list`; "ws",`[]:(int64#num)list`;
                  "returnaddress",`read X30 s`] S2N_FR_DV_THM) k);;

(* advance message, split on the byte of the receive IO context *)
let S2N_FR_EF_TAC k =
  ASM_CASES_TAC `bit 8 (cfl:int32) /\ ~(rctx:int64 = word 0)` THENL
   [S2N_FR_PLAIN (S2N_FR_E_CALL_TAC S2N_FR_RCTX_ATOMS_TAC S2N_FR_EAV_THM) k;
    S2N_FR_PLAIN (S2N_FR_E_CALL_TAC ALL_TAC S2N_FR_EBV_THM) k];;

let S2N_FR_RUN_N2_TAC =
  S2N_RUN_TAC
   (S2N_FINISH_READ_GCC13_O2_EXEC,
    [layout "s2n_calculate_stacktrace", S2N_FR_STACKTRACE_TAC;
     layout "s2n_handshake_transcript_update", S2N_FR_VA_TAC;
     layout "s2n_stuffer_wipe", S2N_FR_VB_TAC;
     layout "s2n_tls13_secrets_update", S2N_FR_CNF_TAC;
     layout "s2n_tls13_key_schedule_update", S2N_FR_DNF_TAC;
     layout "s2n_advance_message", S2N_FR_EF_TAC]);;

let S2N_FR_RUN_V0_TAC =
  S2N_RUN_TAC
   (S2N_FINISH_READ_GCC13_O2_EXEC,
    [layout "s2n_calculate_stacktrace", S2N_FR_STACKTRACE_TAC;
     layout "s2n_handshake_transcript_update", S2N_FR_VA_TAC;
     layout "s2n_stuffer_wipe", S2N_FR_VB_TAC;
     layout "s2n_tls13_secrets_update", S2N_FR_VC0_TAC;
     layout "s2n_tls13_key_schedule_update", S2N_FR_VD_TAC;
     layout "s2n_advance_message", S2N_FR_VE_TAC]);;

(* the run with the secrets through the heap *)
let S2N_FR_RUN_V1_TAC =
  S2N_RUN_TAC
   (S2N_FINISH_READ_GCC13_O2_EXEC,
    [layout "s2n_calculate_stacktrace", S2N_FR_STACKTRACE_TAC;
     layout "s2n_handshake_transcript_update", S2N_FR_VA_TAC;
     layout "s2n_stuffer_wipe", S2N_FR_VB_TAC;
     layout "s2n_tls13_secrets_update", S2N_FR_VC_TAC;
     layout "s2n_tls13_key_schedule_update", S2N_FR_VD_TAC;
     layout "s2n_advance_message", S2N_FR_VE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The leaves of the proof and the main tactic.                              *)
(* ------------------------------------------------------------------------- *)

(* conn = NULL: the error report *)
let S2N_FR_L0_TAC =
  S2N_FR_INTRO_TAC THEN S2N_FR_PREP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_FR_RUN_NULL_TAC THEN S2N_FR_END_NULL_TAC;;

(* a version up to TLS 1.2, message at iodata NULL *)
let S2N_FR_NI0_TAC =
  S2N_FR_INTRO_TAC THEN S2N_FR_DROPK_TAC THEN S2N_FR_NOTNULL_N0_TAC THEN
  S2N_FR_SUBSTACK_TAC 2080 2048 THEN S2N_FRW_OWN_TAC THEN
  S2N_FRQ_HIDE_TAC THEN S2N_FR_PREP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_FR_RUNALL_TAC S2N_FR_RUN_N2_TAC THEN S2N_FR_END_N0_TAC;;

(* a version up to TLS 1.2, message not NULL: the five calls *)
let S2N_FR_NI1_TAC =
  S2N_FR_INTRO_TAC THEN S2N_FR_DROPK_TAC THEN S2N_FR_NOTNULL_N_TAC THEN
  S2N_FR_FOLD_BSS_TAC THEN S2N_FR_WC_TAC THEN
  S2N_FR_SUBSTACK_TAC 2080 2048 THEN S2N_FRW_OWN_TAC THEN
  S2N_FRQ_HIDE_TAC THEN S2N_FR_PREP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  TRY S2N_FR_SYMBYTELIST_TO_BYTES_TAC THEN TRY S2N_FRF_FREEZE_TAC THEN
  S2N_FRC_SAVE_TAC THEN
  S2N_FR_RUNALL_TAC S2N_FR_RUN_N2_TAC THEN S2N_FR_END_N0_TAC;;

(* a version above TLS 1.2, message at iodata NULL: the transcript update  *)
(* fails (S2N_ERR_NULL), and the stuffer is not touched                     *)
let S2N_FR_V_SMALL_FRAME_TAC =
  W(fun (asl,w) ->
    let sq = `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
                   (armstate->armstate->bool)` in
    let f = rand w in
    let a,bc = dest_binop sq f in
    let x18,cond = dest_binop sq bc in
    let small = `MAYCHANGE (MAP (\r. memory :> bytes r)
                   [word_sub stackpointer (word sk),sk + 2080;
                    tlsb,36])` in
    let f' = mk_comb(mk_comb(sq,a),mk_comb(mk_comb(sq,x18),small)) in
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f');;

let S2N_FR_V_SUBSUMED_TAC =
  W(fun (asl,w) ->
    S2N_FRH_ALLOC_SUBSUMED_TAC (S2N_FRH_FRAME_IDEMPOT_RULE (rand w)));;

let S2N_FR_V_SUBS_ALL_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP] THENC DEPTH_CONV BETA_CONV)) THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_FR_V_SUBSUMED_TAC;;

let S2N_FR_V_HEAPPOST_TAC =
  REWRITE_TAC[s2n_finish_read_heap_gcc13_O2] THEN COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`m:num`; `h:H`] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    REWRITE_TAC[S2N_FR_HFRAME_REFL] THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL;
      CONJ_TAC THENL
       [EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]]];;

let S2N_FR_V_EXISTS_TAC =
  EXISTS_TAC `m:num` THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL;
    DISJ1_TAC THEN S2N_FR_V_HEAPPOST_TAC];;

let S2N_FR_VI0_POST_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (W(fun (asl,w) -> if is_exists w then S2N_FR_V_EXISTS_TAC
                           else NO_TAC));
         (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);
         (ASM_REWRITE_TAC[] THEN NO_TAC);
         (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE)];;

let S2N_FR_VI0_TAC =
  S2N_FR_V_HEAD_TAC THEN S2N_FR_V_SMALL_FRAME_TAC THEN CONJ_TAC THENL
   [S2N_FR_V_SUBS_ALL_TAC;
    S2N_FR_NOTNULL_TAC THEN
    TRY(CONV_TAC(RAND_CONV S2N_FRH_FRAME_SPLIT_CONV)) THEN
    S2N_FR_ALG_FACTS_TAC THEN S2N_FR_V_ATOMS_TAC THEN S2N_FRQ_HIDE_TAC THEN
    S2N_FR_V_PREP_TAC THEN TRY S2N_FRF_FREEZE_TAC THEN S2N_FRC_SAVE_TAC THEN
    S2N_FR_RUNALL_TAC S2N_FR_RUN_N2_TAC THEN
    W(fun (asl,w) -> TRY S2N_FRF_THAW_TAC THEN
                     S2N_FRH_FINAL_STATE_TAC (rand w)) THEN
    S2N_FR_VI0_POST_TAC];;

(* a version above TLS 1.2, message not NULL: the head and tail of the leaf, *)
(* the run through the five calls, and the end of each path                  *)
let S2N_FR_VLEAF_TAC run =
  S2N_FR_V_HEAD_TAC THEN S2N_FR_V_TAIL_TAC THEN
  S2N_FR_RUNALL_TAC run THEN S2N_FR_VEND0_TAC;;

(* ------------------------------------------------------------------------- *)
(* The case splits of the leaves above TLS 1.2: the byte of the receive IO   *)
(* context, the type of the secrets, est (as in the proof of the secrets).   *)
(* ------------------------------------------------------------------------- *)

let s2n_fr_cf = `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                   (val(mn:int32)) = CLIENT_FINISHED`;;

let S2N_FR_STYPE_LE3 = prove
 (`!m e. s2n_tsu_stype_gcc13_O2 m e <= 3`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

(* the case c holds: rewrite with it; k continues; otherwise k' continues *)
let s2n_fr_split c k k' =
  ASM_CASES_TAC c THENL
   [ASM_REWRITE_TAC[S2N_FR_LT0] THEN S2N_FR_RED_TAC THEN k;
    ASM_REWRITE_TAC[] THEN k'];;

(* est < 2 (the heavy case): est < 3 as well, for the type 3, and est not   *)
(* above the types 2 and 3 (the secrets succeed only if the type is not     *)
(* below est)                                                                *)
let s2n_fr_split_lt2 k k' =
  ASM_CASES_TAC `val(est:int32) < 2` THENL
   [SUBGOAL_THEN `val(est:int32) < 3 /\ ~(2 < val(est:int32)) /\
                  ~(3 < val(est:int32))` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = `val(est:int32) < 2` then MP_TAC th else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[S2N_FR_LT0] THEN S2N_FR_RED_TAC THEN k;
    ASM_REWRITE_TAC[] THEN k'];;

(* an impossible case: the cases of est or stype that remain contradict the *)
(* bounds (the type of the secrets is at most 3, est is at most 3)           *)
let S2N_FR_EST_IMPOSSIBLE_TAC =
  S2N_FR_INTRO_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(est:int32) <= 3` then MP_TAC th else NO_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
    if concl th = t then MP_TAC th else NO_TAC))
   [`~(val(est:int32) < 2)`; `~(val(est:int32) = 2)`;
    `~(val(est:int32) = 3)`] THEN ARITH_TAC;;

let S2N_FR_STYPE_IMPOSSIBLE_TAC =
  S2N_FR_INTRO_TAC THEN
  MP_TAC(SPECL [`s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                   (val(mn:int32))`; `val(eds:int32)`] S2N_FR_STYPE_LE3) THEN
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Const("val",_),Var("stype",_))),
           Comb(Comb(Const("s2n_tsu_stype_gcc13_O2",_),_),_)) -> MP_TAC th
    | _ -> NO_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
    if concl th = t then MP_TAC th else NO_TAC))
   [`~(val(stype:int32) = 0)`; `~(val(stype:int32) = 1)`;
    `~(val(stype:int32) = 2)`; `~(val(stype:int32) = 3)`] THEN ARITH_TAC;;

(* the cases of est for the types 2 and 3 *)
let s2n_fr_ests k_lt2 k_2 k_3 =
  s2n_fr_split_lt2 k_lt2
   (s2n_fr_split `val(est:int32) = 2` k_2
     (s2n_fr_split `val(est:int32) = 3` k_3 S2N_FR_EST_IMPOSSIBLE_TAC));;

(* the cases of est for the type 1 *)
let s2n_fr_est1 k0 k1 k2 =
  s2n_fr_split `val(est:int32) = 0` k0
   (s2n_fr_split `val(est:int32) = 1` k1
     (SUBGOAL_THEN `1 < val(est:int32) /\ ~(val est <= 1) /\
                    ~(val est < 1)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(val(est:int32) = 0)` THEN
        UNDISCH_TAC `~(val(est:int32) = 1)` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[S2N_FR_LT0] THEN S2N_FR_RED_TAC THEN k2));;

(* the leaves by the type of the secrets, with the names of the leaves     *)
(* suffixed by sfx (T: the byte of the receive IO context is written)      *)
let s2n_fr_vdispatch (leaf:string->tactic) sfx =
  let l n = leaf (n^sfx) in
  s2n_fr_split `val(stype:int32) = 0`
   (s2n_fr_split s2n_fr_cf (l "S0CF") (l "S0N"))
   (s2n_fr_split `val(stype:int32) = 1`
     (REWRITE_TAC[S2N_FR_LT1] THEN
      s2n_fr_est1 (l "S1E0") (l "S1E1") (l "S1E2"))
     (s2n_fr_split `val(stype:int32) = 2`
       (s2n_fr_ests (l "S2L") (l "S2E2") (l "S2E3"))
       (s2n_fr_split `val(stype:int32) = 3`
         (s2n_fr_ests (l "S3L") (l "S3E2") (l "S3E3"))
         S2N_FR_STYPE_IMPOSSIBLE_TAC)));;

(* the main tactic, with the tactic of each leaf given by its name *)
let S2N_FR_MAIN_WITH (leaf:string->tactic) =
  S2N_FR_GEN_TAC THEN
  REWRITE_TAC[S2N_FR_SUB32; ALLOC_STACK_OFFSET; WORD_ADD_0; ALLPAIRS; ALL;
              ALL_APPEND; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN leaf "L0";
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC s2n_fr_t13 THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `iodata:int64 = word 0` THENL
       [ASM_REWRITE_TAC[] THEN leaf "VI0";
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `config:int64 = word 0` THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `bit 8 (cfl:int32) /\ ~(rctx:int64 = word 0)` THENL
           [ASM_REWRITE_TAC[] THEN s2n_fr_vdispatch leaf "T";
            ASM_REWRITE_TAC[] THEN s2n_fr_vdispatch leaf "F"]]];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `iodata:int64 = word 0` THENL
       [ASM_REWRITE_TAC[] THEN leaf "NI0";
        ASM_REWRITE_TAC[] THEN leaf "NI1"]]];;

(* the leaves *)
let S2N_FR_LEAF name =
  match name with
    "L0" -> S2N_FR_L0_TAC
  | "NI0" -> S2N_FR_NI0_TAC
  | "NI1" -> S2N_FR_NI1_TAC
  | "VI0" -> S2N_FR_VI0_TAC
  | _ ->
    let n = String.sub name 0 (String.length name - 1) in
    (match n with
       "S0CF" | "S0N" -> S2N_FR_VLEAF_TAC S2N_FR_RUN_V0_TAC
     | "S1E0" | "S1E1" | "S1E2" | "S2L" | "S2E2" | "S2E3" | "S3L" | "S3E2"
     | "S3E3" -> S2N_FR_VLEAF_TAC S2N_FR_RUN_V1_TAC
     | _ -> failwith ("S2N_FR_LEAF: "^name));;

let S2N_FR_MAIN_TAC = S2N_FR_MAIN_WITH S2N_FR_LEAF;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_FR_MAIN_TAC);;
