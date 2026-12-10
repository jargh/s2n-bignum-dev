(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_L972_GLUE2 (s2n_l972_sh_spec.ml): the six calls of the tail  *)
(* of the write pass of s2n_negotiate_impl (offsets 972 to 1036) for the     *)
(* server's ServerHello, relative to the theorems of the callees (the        *)
(* transcript update, the wipe of a stuffer, the secrets update with the     *)
(* workspace of the hashes and the decoders of the environment               *)
(* (S2N_L972SH_WS_ENV of s2n_l972_sh_ws_proof.ml), the key schedule update   *)
(* through the contract of the server's key schedule, and the advance of the *)
(* message number). The secrets update is the one of the type 2 from the     *)
(* extract secret of the type 0: it extracts the Early Secret and the        *)
(* Handshake Secret from the shared secret of the key exchange (the two keys *)
(* of the exchange, which it frees and wipes), derives the handshake traffic *)
(* secrets and the keys of the Finished messages.                            *)
(*                                                                           *)
(* The proof is that of s2n_l972_fin_proof.ml (the glue of the type 3, a     *)
(* copy of s2n_l972_glue_proof.ml: the run of the code with stops at the     *)
(* exits of the label lemma, the PCs 308, 1040, 1012 and 1024), with these   *)
(* differences. The secrets that the call leaves are those of the type 2, in *)
(* seven regions (S2N_L972SH_SEC_FRAME, _FROZEN, _KEPT). The instance of the *)
(* theorem of the secrets update has its facts about the key objects at the  *)
(* region of AWS-LC at the call (they are those of the entry by the ties of  *)
(* the decoders, S2N_L972SH_KV_TAC), the empty KEM blobs and pre-shared keys *)
(* make the allocator keep every live block (S2N_L972SH_KEPT0), and the post *)
(* of the instance, whose success branch also wipes the key exchange state,  *)
(* is weakened to the shape of the other glues (S2N_L972SH_WEAKEN).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_L972SH_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_negotiate_impl"; "plt_tls_get_addr";
                         "plt_errno_location"];;

let s2n_l972sh_ex = S2N_L972SH_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Helpers copied from s2n_finish_read_proof.ml (the prefix S2N_FR is        *)
(* S2N_FRG here).                                                            *)
(* ------------------------------------------------------------------------- *)

let rec S2N_L972SH_FLAT_IMP_CONV tm =
  match tm with
    Comb(Comb(Const("==>",_),a),c) ->
      if is_conj a then (REWR_CONV IMP_CONJ THENC S2N_L972SH_FLAT_IMP_CONV) tm
      else RAND_CONV S2N_L972SH_FLAT_IMP_CONV tm
  | _ -> REFL tm;;

let S2N_L972SH_INTRO_TAC =
  CONV_TAC S2N_L972SH_FLAT_IMP_CONV THEN REPEAT DISCH_TAC THEN
  W(fun (asl,w) ->
    let contract = find (fun th ->
      match strip_comb(concl th) with
        (Const("tls_get_addr_contract",_),_) -> true | _ -> false)
      (map snd asl) in
    S2N_TLS_CONTRACTS_TAC contract);;

let S2N_L972SH_FRAME_PRESERVES_TAC (asl,w) =
  ACCEPT_TAC(TAC_PROOF(([],w),ALLOC_FRAME_PRESERVES_TAC)) (asl,w);;

let S2N_L972SH_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED_FRONT) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_L972SH_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))));;

let S2N_L972SH_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED_FRONT) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_L972SH_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

(* the registers that the function saves: x29, x19, x20 (and the link      *)
(* register and the stack pointer, restored by its epilogue)                *)
let S2N_L972SH_PREP_TAC =
  S2N_L972SH_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_L972SH_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_L972SH_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_L972SH_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_L972SH_PRESERVED_TAC "x20_init" `X20`;;

let S2N_L972SH_SUB32 = prove
 (`!sp:int64. word_sub (word_add sp (word 2080)) (word 32) =
              word_add sp (word 2048)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

(* The contents of the live blocks after the extraction, ALL (\blk. read ..  *)
(* = (if blk = (ad,n) then wiped else cont blk)) (live h'), as a snapshot:   *)
(* the right side as a function applied to the block.                        *)

let S2N_L972SH_ETA_TAC sv =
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
    | _ -> failwith "S2N_L972SH_ETA_TAC";;

(* After the extraction (wiped): the predicate on the state as the facts     *)

let S2N_L972SH_WIPED_TAC sv =
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_tcss_wiped_gcc13_O2",_),args) when last args = sv ->
        STRIP_ASSUME_TAC (REWRITE_RULE[s2n_tcss_wiped_gcc13_O2] th)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_H_CONTAINED_TAC =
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
    | _ -> failwith "S2N_L972SH_H_CONTAINED_TAC");;

let rec S2N_L972SH_H_EX_CONTAINED_TAC g =
  ((DISJ1_TAC THEN (ALLOC_CONTAINED_TAC ORELSE S2N_L972SH_H_CONTAINED_TAC) THEN
    NO_TAC) ORELSE
   (DISJ2_TAC THEN S2N_L972SH_H_EX_CONTAINED_TAC) ORELSE
   ((ALLOC_CONTAINED_TAC ORELSE S2N_L972SH_H_CONTAINED_TAC) THEN NO_TAC)) g;;

let S2N_L972SH_H_REGIONS_SUBSUMED = prove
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

let S2N_L972SH_MAP_APPEND1 = prove
 (`!(l1:(int64#num)list) l2.
     MAYCHANGE (MAP (\r. memory :> bytes r) l1) subsumed
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_L972SH_H_REGIONS_SUBSUMED THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN ASM_MESON_TAC[CONTAINED_REFL]);;

let S2N_L972SH_MAP_APPEND2 = prove
 (`!(l1:(int64#num)list) l2.
     MAYCHANGE (MAP (\r. memory :> bytes r) l2) subsumed
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_L972SH_H_REGIONS_SUBSUMED THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN ASM_MESON_TAC[CONTAINED_REFL]);;

(* every region of the list regions lies in a region of a longer list that *)
(* ends with regions                                                        *)

let S2N_L972SH_H_ALL_TAIL_TAC =
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[EX] THEN
  REPEAT DISJ2_TAC THEN REWRITE_TAC[GSYM EX_MEM; MEM_APPEND] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL];;

let S2N_L972SH_H_ALL_EX_TAC =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[EX] THEN S2N_L972SH_H_EX_CONTAINED_TAC THEN NO_TAC;
         S2N_L972SH_H_ALL_TAIL_TAC];;

(* ASSIGNS of a word-sized memory component subsumed by the frame of a list *)
(* of regions, if some region contains it                                    *)

let S2N_L972SH_H_SUBSUMED_TRANS = prove
 (`!(a:A->B->bool) b c. a subsumed b /\ b subsumed c ==> a subsumed c`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_L972SH_H_BYTES_REGIONS =
  map (fun (w,k) ->
    prove(parse_term
     ("!a:int64 regions. EX (contained (a," ^ string_of_int k ^ ")) regions " ^
      "==> ASSIGNS (memory :> bytes" ^ string_of_int w ^ " a) subsumed " ^
      "MAYCHANGE (MAP (\\r. memory :> bytes r) regions)"),
     REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_L972SH_H_SUBSUMED_TRANS THEN
     EXISTS_TAC(parse_term("ASSIGNS (memory :> bytes(a:int64," ^
                           string_of_int k ^ "))")) THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
       REWRITE_TAC[ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32;
                   ASSIGNS_BYTES64; ASSIGNS_BYTES128; SUBSUMED_REFL];
       MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[]]))
   [8,1; 16,2; 32,4; 64,8; 128,16];;

let S2N_L972SH_H_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_L972SH_H_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) ORELSE
    (MATCH_ACCEPT_TAC S2N_L972SH_MAP_APPEND1 THEN NO_TAC) ORELSE
    (MATCH_ACCEPT_TAC S2N_L972SH_MAP_APPEND2 THEN NO_TAC) ORELSE
    (MATCH_MP_TAC S2N_L972SH_H_REGIONS_SUBSUMED THEN S2N_L972SH_H_ALL_EX_TAC
      THEN
     NO_TAC) ORELSE
    (FIRST(map MATCH_MP_TAC
            (MAYCHANGE_REGIONS_SUBSUMED :: S2N_L972SH_H_BYTES_REGIONS)) THEN
     REWRITE_TAC[EX] THEN S2N_L972SH_H_EX_CONTAINED_TAC THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_L972SH_H_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_L972SH_H_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_L972SH_H_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_L972SH_H_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_L972SH_H_FRAME_SPLIT_CONV =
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

let S2N_L972SH_H_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_L972SH_H_FRAME_SPLIT_CONV tm in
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

let S2N_L972SH_H_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_L972SH_H_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_L972SH_H_STACK_NORM_CONV =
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

let S2N_L972SH_H_SNAPSHOT_TAC sv =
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

let S2N_L972SH_H_DEEP_CONJUNCTS =
  let rec f th = if is_conj(concl th) then flat(map f (CONJUNCTS th))
                 else [th] in f;;

let S2N_L972SH_H_IMP_FACTS_TAC =
  fun (asl,w as gl) ->
    if not(is_imp w) then failwith "S2N_L972SH_H_IMP_FACTS_TAC" else
    let p = lhand w in
    let pth = ASSUME p in
    let facts = flat(mapfilter (fun (_,th) ->
      let c = concl th in
      if is_imp c && aconv (lhand c) p
      then S2N_L972SH_H_DEEP_CONJUNCTS (MP th pth) else failwith "") asl) in
    (DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     MAP_EVERY ASSUME_TAC facts) gl;;

let S2N_L972SH_H_HSIDE_TAC =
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
      (S2N_L972SH_H_IMP_FACTS_TAC THEN REPEAT CONJ_TAC THEN side_tac) ORELSE
      (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"))) gl in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN side_tac;;

let S2N_L972SH_H_ADDADD = prove
 (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                 word_add x (word(a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

let S2N_L972SH_H_NORM_RULE th =
  REWRITE_RULE[]
   (CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC S2N_VAL_WORD_NUMERAL_CONV ORELSEC
                         NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_EQ_CONV))
     (REWRITE_RULE[S2N_L972SH_H_ADDADD] th));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_H_ASSIGNS_IN_BLOCK = prove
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

let S2N_L972SH_H_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_L972SH_H_ASSIGNS_IN_BLOCK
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

let S2N_L972SH_H_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_L972SH_H_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_L972SH_H_FINAL_STATE_TAC sv =
  S2N_L972SH_H_IDEMPOT_TAC THEN
  S2N_L972SH_H_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_L972SH_H_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_L972SH_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_L972SH_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_L972SH_CONTAINED_TAC");;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_L972SH_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_L972SH_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_L972SH_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_L972SH_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_L972SH_FLIP (MATCH_MP S2N_L972SH_SUBREGION
                         (CONJ (S2N_L972SH_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_L972SH_F_SUBREAD = prove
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

let S2N_L972SH_F_SUBREADS = prove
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
  MATCH_MP_TAC S2N_L972SH_F_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_F_STATE_FRAME = prove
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
             `s':armstate`] S2N_L972SH_F_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes carried frozen through the simulation: one memory    *)
(* fact of their 496 bytes, and their representation (or, after a failed     *)
(* update, the fact that their contexts are contexts) as a pure fact         *)
(* !s. read (memory :> bytes(hs,496)) s = v ==> P s, as these predicates     *)
(* depend on those bytes only (S2N_L972SH_F_FREEZE_TAC);
   S2N_L972SH_F_THAW_TAC *)
(* gives the predicates back at the current state.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_F_REPR_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k; `40`;
                  `s:armstate`; `s':armstate`] S2N_L972SH_F_SUBREAD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_L972SH_F_STATE_FRAME th]))
   [0; 56; 112; 168; 224; 280; 336; 440]);;

let S2N_L972SH_F_LIVE_FRAME = prove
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
                               S2N_L972SH_F_SUBREADS)
                        (ASSUME `read (memory :> bytes(hs,496)) s =
                                 read (memory :> bytes(hs,496)) s'`))) THEN
    CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 32; 56; 88; 112; 144; 168; 200; 224; 256; 280; 312; 336; 368;
    440; 472]);;

let S2N_L972SH_F_REPR_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s0.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                   s`,
  MESON_TAC[S2N_L972SH_F_REPR_FRAME]);;

let S2N_L972SH_F_LIVE_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s0.
     s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s`,
  MESON_TAC[S2N_L972SH_F_LIVE_FRAME]);;

let s2n_l972sh_f_freeze_count = ref 0;;

let S2N_L972SH_F_FREEZE_TAC =
  let is_pred sv th =
    match strip_comb(concl th) with
      (Const(n,_),l) ->
        (n = "s2n_handshake_hashes_gcc13_O2" ||
         n = "s2n_handshake_hashes_live_gcc13_O2") && last l = sv
    | _ -> false in
  let rule th =
    match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_gcc13_O2",_),_) ->
        MATCH_MP S2N_L972SH_F_REPR_FROZEN th
    | _ -> MATCH_MP S2N_L972SH_F_LIVE_FROZEN th in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = filter (is_pred sv) (map snd asl) in
    if ths = [] then failwith "S2N_L972SH_F_FREEZE_TAC" else
    let () = s2n_l972sh_f_freeze_count := !s2n_l972sh_f_freeze_count + 1 in
    let v = mk_var("vh"^string_of_int(!s2n_l972sh_f_freeze_count),`:num`) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_pred sv))) THEN
    MAP_EVERY (ASSUME_TAC o rule) ths THEN
    ABBREV_TAC(mk_eq(v,vsubst [sv,`s:armstate`]
                       `read (memory :> bytes(hs,496)) s`)));;

let S2N_L972SH_F_THAW_TAC =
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

let s2n_l972sh_is_atom th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | _ -> false;;

(* Hiding: the pure facts that NONOVERLAPPING_TAC scans at each store (the
   atoms and the numeric facts) are packed into one assumption
   ALL (\x. x) [facts] for the steps that do not need them *)

let s2n_l972sh_is_numfact th =
  let numty = `:num` in
  let tm = concl th in
  let is_rel t = exists (fun op -> is_binary op t &&
                   (let x,_ = dest_binary op t in type_of x = numty))
                 ["=";"<";"<=";">";">="] in
  (is_rel tm || (is_neg tm && is_rel(rand tm))) &&
  not(can (find_term (fun u -> match u with
        Const(("read"|"write"),_) -> true | _ -> false)) tm);;

let s2n_l972sh_keepnum th =
  (* the tests of pointers for NULL (not val x = 0) stay *)
  match concl th with
    Comb(Const("~",_),Comb(Comb(Const("=",_),Comb(Const("val",_),_)),n)) ->
      n = `0`
  | Comb(Comb(Const("<",_),m),Comb(Const("val",_),_)) -> m = `33`
  | Comb(Comb(Const("<=",_),Comb(Comb(Const("EL",_),_),_)),n) -> n = `48`
  | _ -> false;;

let s2n_l972sh_hidden : (term * thm list) list ref = ref [];;

let S2N_L972SH_UNHIDE_TAC =
  fun (asl,w as g) ->
    let packs = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(x,b)),_) -> b = x && type_of x = `:bool`
      | _ -> false) asl in
    if packs = [] then ALL_TAC g else
    let th = snd(hd packs) in
    let ths = assoc (concl th) !s2n_l972sh_hidden in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o
                          check (fun t -> concl t = concl th))) THEN
     MAP_EVERY ASSUME_TAC ths) g;;

(* ------------------------------------------------------------------------- *)
(* Packing of the pure facts about regions and numbers while the simulation  *)
(* steps (as S2N_FR_HIDE_TAC of the copy of the helpers of the proof of      *)
(* s2n_tls13_secrets_update), but keeping the atoms for the frame of this    *)
(* function (the stores of its prologue check the facts against them).       *)
(* ------------------------------------------------------------------------- *)

let s2n_l972sh_q_keep th =
  s2n_l972sh_is_atom th &&
  (match concl th with
     Comb(Comb(Const("nonoverlapping",_),_),r) ->
       r = `word_add stackpointer (word 2048):int64,32`
   | _ -> false);;

let s2n_l972sh_q_hideable th =
  (s2n_l972sh_is_atom th && not(s2n_l972sh_q_keep th)) ||
  (s2n_l972sh_is_numfact th && not(s2n_l972sh_keepnum th));;

let S2N_L972SH_Q_HIDE_TAC =
  fun (asl,w as g) ->
    let hid = filter (fun (_,th) -> s2n_l972sh_q_hideable th) asl in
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
    s2n_l972sh_hidden := (concl pack,ths) :: !s2n_l972sh_hidden;
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check s2n_l972sh_q_hideable)) THEN
     ASSUME_TAC pack) g;;

(* the frame of the function: (word_add sp (word 2048),32) is the sub-window *)
(* a = sk + 2048 of length 32 (with sp + 2048 = (sp - sk) + (sk + 2048))     *)

let S2N_L972SH_OWN = prove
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

let S2N_L972SH_WSUB_ID1 = prove
 (`!(sp:int64) a d e.
     a = d + e
     ==> word_sub (word_sub sp (word d)) (word_sub sp (word a)) = word e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word d)) (word_sub sp (word a)):int64 =
                word_sub (word a) (word d)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_L972SH_WSUB_ID2 = prove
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

let S2N_L972SH_WINDOW = prove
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
                 S2N_L972SH_WSUB_ID2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(SPECL [`(sk + c) - m`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* the atoms nonoverlapping X (window) among the assumptions, with the     *)
(* window of the statement on either side                                   *)

let s2n_l972sh_main_window = `word_sub stackpointer (word sk):int64,sk +
  2080`;;

let S2N_L972SH_W_ATOMS_TAC lemma_of =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let have = map concl ths in
    let bw = s2n_l972sh_main_window in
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

let S2N_L972SH_W_OWN_TAC =
  S2N_L972SH_W_ATOMS_TAC
    (fun bound th -> MATCH_MP S2N_L972SH_OWN (CONJ bound th));;

(* conditional facts of the initial state: save and recover (copied from *)
(* s2n_extract_handshake_secret_proof.ml)                               *)

let S2N_L972SH_C_READ_FRAME_TAC =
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
    | _ -> failwith "S2N_L972SH_C_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let s2n_l972sh_c_cond0 = ref ([]:thm list);;

let S2N_L972SH_C_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    s2n_l972sh_c_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th
      else if is_eq(concl th) && vfree_in s0 (concl th) &&
              can (find_term ((=) `config:int64`)) (concl th) then th
      else fail()) asl;
    ALL_TAC);;

let s2n_l972sh_c_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

(* the atoms about the window of the statement (stackpointer - sk, sk +      *)
(* 2080) give those about the window below the frame (sk + 2048 bytes)       *)
let s2n_l972sh_own_of asl th =
  let wmain = `(word_sub stackpointer (word sk):int64,sk + 2080)` in
  let bound = snd(find (fun (_,t) -> concl t = `sk + 2080 <= 2 EXP 64`) asl) in
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),b) when b = wmain ->
      MATCH_MP S2N_L972SH_OWN (CONJ bound th)
  | Comb(Comb(Const("nonoverlapping",_),a),_) when a = wmain ->
      MATCH_MP S2N_L972SH_OWN (CONJ bound (S2N_L972SH_FLIP th))
  | _ -> fail();;

(* the stores of the frame of the function, 8 bytes each: sub-regions of     *)
(* the frame (word_add sp (word 2048),32)                                    *)
let S2N_L972SH_OWN8 = prove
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

let s2n_l972sh_own8_of th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),a),b)
      when b = `word_add stackpointer (word 2048):int64,32` ->
        CONJUNCTS(MATCH_MP S2N_L972SH_OWN8 th)
  | Comb(Comb(Const("nonoverlapping",_),a),b)
      when a = `word_add stackpointer (word 2048):int64,32` ->
        CONJUNCTS(MATCH_MP S2N_L972SH_OWN8 (S2N_L972SH_FLIP th))
  | _ -> fail();;

let s2n_l972sh_wb_of th =
  let wmain = `(word_sub stackpointer (word sk):int64,sk + 2080)` in
  let le = ARITH_RULE `sk + 2048 <= sk + 2080` in
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),b) when b = wmain ->
      S2N_L972SH_FLIP
        (MATCH_MP S2N_L972SH_SUBREGION (CONJ (S2N_L972SH_FLIP th) le))
  | Comb(Comb(Const("nonoverlapping",_),a),_) when a = wmain ->
      MATCH_MP S2N_L972SH_SUBREGION (CONJ th le)
  | _ -> fail();;

let rec S2N_L972SH_C_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl @ (flat(map snd !s2n_l972sh_hidden))) in
    let rths = flat(map CONJUNCTS res) in
    let rths = rths @ mapfilter s2n_l972sh_wb_of rths @
                     mapfilter (s2n_l972sh_own_of asl) rths in
    let rths = rths @ flat(mapfilter s2n_l972sh_own8_of rths) in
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
        | _ -> fail())
        (map snd asl @ (flat(map snd !s2n_l972sh_hidden)))) blks) in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons) @ asl in
    DISCH c (S2N_L972SH_C_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (S2N_L972SH_C_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (S2N_L972SH_C_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if s2n_l972sh_c_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (S2N_L972SH_C_KEEP_RULE asl tr_th l2))
  else if s2n_l972sh_c_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),S2N_L972SH_C_READ_FRAME_TAC) in
    let th0 = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ th0 tr_th))
  else th;;

let S2N_L972SH_C_RECOVER_FILTER_TAC fil sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(S2N_L972SH_C_KEEP_RULE asl tr_th th))
              (filter fil !s2n_l972sh_c_cond0));;

(* The current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition)                                                   *)

let S2N_L972SH_EXPAND th =
  CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2;
                 WORD_ADD_0]
     th);;

(* facts about alg *)

let S2N_L972SH_ALG_FACTS_TAC =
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

let S2N_L972SH_OWN_TAC =
  MAP_EVERY (fun v ->
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v))))
   [`own:int64`; `peer:int64`; `pcurve:int64`; `hown:int64`;
    `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`];;

let S2N_L972SH_KEPT_READ_TAC =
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

let S2N_L972SH_KEPT_BYTES = prove
 (`!sp a l (f:num->bool).
     nonoverlapping (a,l) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. f(read (memory :> bytes(a,l)) s))`,
  S2N_L972SH_KEPT_READ_TAC);;

(* the equality forms *)

let S2N_L972SH_KEPT_AND = prove
 (`!sp (J1:armstate->bool) J2.
     s2n_key_schedule_update_kept_gcc13_O2 sp J1 /\
     s2n_key_schedule_update_kept_gcc13_O2 sp J2
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (\s. J1 s /\ J2 s)`,
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN MESON_TAC[]);;

let S2N_L972SH_H_NONOV_WS = prove
 (`!(x:int64) (regions:(int64#num)list) (ws:(int64#num)list).
     EX (contained (x,1)) regions /\
     ALL (\r. ALL (nonoverlapping r) regions) ws
     ==> ALL (nonoverlapping (x,1)) ws`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_L972SH_H_SNAPSHOT_MAP = prove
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
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_L972SH_H_NONOV_WS THEN
     EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]));;

(* The snapshot at the state sv' after a call that keeps the allocator, from *)
(* the snapshot at the state sv before it and the frame of the call (the     *)
(* assumption between sv and sv'), like S2N_L972SH_H_SNAPSHOT_UPDATE_TAC
   with *)
(* the frame of a call (which may end with MAYCHANGE (MAP .. ws)).           *)

let S2N_L972SH_H_SNAPSHOT_FRAME2_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_L972SH_H_ASSIGNS_IN_BLOCK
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
                      S2N_L972SH_H_SNAPSHOT_MAP in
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

let S2N_L972SH_H_SNAPSHOT_STEP_TAC sv sv' =
  fun (asl,w as gl) ->
    let snap_th = snd(find (fun (_,th) -> is_alloc_snapshot(concl th) &&
                                          rand(concl th) = sv) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv' o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_L972SH_H_SNAPSHOT_FRAME2_TAC) in
    let nth = MP (SPECL [sb; sv'] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* the call of a callee that keeps the allocator: S2N_FRH_SUB_TAC with a     *)
(* hook before the rebasing (the hook gets the states sv and sv'), the       *)
(* snapshot carried to sv' through the frame of the callee, and only the     *)
(* snapshots of states other than sv' dropped                                *)

(* n < 0 is false: for the case stype = 0, where val est < val stype *)
let S2N_L972SH_LT0 = prove(`!n:num. n < 0 <=> F`, ARITH_TAC);;

(* MAYCHANGE [memory :> bytes r1; ..] as                                     *)
(* MAYCHANGE (MAP (\r. memory :> bytes r) [r1; ..]): the form of the frames  *)
(* that the heap tactics of alloc_call.ml expect, for the callees whose      *)
(* frame does not end with a list of regions                                 *)
let S2N_L972SH_MAYCHANGE_MAP_CONV tm =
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
      else failwith "S2N_L972SH_MAYCHANGE_MAP_CONV"
  | _ -> failwith "S2N_L972SH_MAYCHANGE_MAP_CONV";;

let s2n_l972sh_frame_map th =
  try
    let en = find_term (fun t -> match t with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),_) -> true
      | _ -> false) (concl th) in
    let fr = rand en in
    if can (find_term (fun t -> try fst(dest_const t) = "MAP"
                                with Failure _ -> false)) fr then th else
    CONV_RULE(ONCE_DEPTH_CONV S2N_L972SH_MAYCHANGE_MAP_CONV) th
  with Failure _ -> th;;

let S2N_L972SH_H_SUB_TAC_K hook (execth,subth) =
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
    let th0 = S2N_L972SH_H_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] (SPECL ilist subth)) in
    S2N_L972SH_H_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth;
                   S2N_L972SH_LT0]) th0 in
      let th1 = REWRITE_RULE[]
        (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                              NUM_EQ_CONV)) th1) in
      MP_TAC(s2n_l972sh_frame_map(CONV_RULE(ONCE_DEPTH_CONV
        S2N_L972SH_H_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_L972SH_H_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[S2N_L972SH_LT0] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    hook sv sv' THEN
    TRY(S2N_L972SH_H_SNAPSHOT_STEP_TAC sv sv') THEN
    S2N_L972SH_H_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && not(rand(concl th) = sv')))) THEN
    TRY(S2N_L972SH_WIPED_TAC sv') THEN TRY(S2N_L972SH_ETA_TAC sv') THEN
    TRY(S2N_L972SH_H_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let s2n_l972sh_e3_cond = `bit 8 (fl:int32) /\ ~(rctx:int64 = word 0)`;;

let S2N_L972SH_E3_GEN written =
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
  let cc = if written then s2n_l972sh_e3_cond else mk_neg s2n_l972sh_e3_cond in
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

let S2N_L972SH_E3B = S2N_L972SH_E3_GEN false;;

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

let S2N_L972SH_SUBW = prove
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
                 S2N_L972SH_WSUB_ID1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 2048) - d) MOD 2 EXP 64 = (sk + 2048) - d`
      SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the same for a list of regions apart from the window *)

let S2N_L972SH_SUBW_ALL = prove
 (`!(l:(int64#num)list) (sp:int64) sk d m.
     d <= sk + 2048 /\ m <= d /\ sk + 2080 <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub sp (word(sk + 2048)),sk + 2080)) l
     ==> ALL (nonoverlapping (word_sub sp (word d),m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int64`; `k:num`; `sp:int64`; `sk:num`; `d:num`; `m:num`]
               S2N_L972SH_SUBW) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     MESON_TAC[NONOVERLAPPING_SYM]]));;

(* the window (m <= d bytes at d below sp) lies in the window of the         *)
(* statement: for the frames                                                 *)

let S2N_L972SH_CONT = prove
 (`!(sp:int64) sk d m.
     d <= sk + 2048 /\ m <= d /\ sk + 2080 <= 2 EXP 64
     ==> contained (word_sub sp (word d),m)
                   (word_sub sp (word(sk + 2048)),sk + 2048)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  MP_TAC(SPECL [`sp:int64`; `sk + 2048`; `d:num`; `(sk + 2048) - d`]
               S2N_L972SH_WSUB_ID1) THEN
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

let s2n_l972sh_wm =
  `(word_sub stackpointer (word(sk + 2048)):int64,sk + 2080)`;;

let s2n_l972sh_wb =
  `(word_sub stackpointer (word(sk + 2048)):int64,sk + 2048)`;;

let S2N_L972SH_COROLLARY_STMT th ant_tr hsub fsub evars ehyps =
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

let S2N_L972SH_NEST = prove
 (`!(x:int64) a b. word_sub (word_sub x (word a)) (word b) =
                   word_sub x (word(a + b))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_L972SH_SUMCONV tm =
  match tm with
    Comb(Comb(Const("+",_),a),Comb(Comb(Const("+",_),s),b))
      when is_numeral a && is_numeral b && s = `sk:num` ->
        ARITH_RULE(mk_eq(tm,mk_binop `(+):num->num->num` s
                              (mk_numeral(dest_numeral a +/ dest_numeral b))))
  | _ -> failwith "S2N_L972SH_SUMCONV";;

let S2N_L972SH_NORMWIN_RULE th =
  CONV_RULE(DEPTH_CONV S2N_L972SH_SUMCONV)
    (REWRITE_RULE[S2N_L972SH_NEST] th);;

(* an atom of a hypothesis of a callee: the region of stack of the callee    *)
(* on either side, from the fact for the window of the statement             *)

let S2N_L972SH_WIN_ATOM_TAC =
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
        MATCH_MP_TAC S2N_L972SH_SUBW THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN flip_accept
    | Comb(Comb(Const("nonoverlapping",_),a),b) when is_win a ->
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
        MATCH_MP_TAC S2N_L972SH_SUBW THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN flip_accept
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),a)),_)
        when is_win a ->
        MATCH_MP_TAC S2N_L972SH_SUBW_ALL THEN EXISTS_TAC `sk:num` THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN
        CONJ_TAC THENL [arith; ALL_TAC] THEN FIRST_ASSUM ACCEPT_TAC
    | _ -> NO_TAC);;

(* the hypotheses of the callee from those of the corollary: the goal is a   *)
(* nest of conjunctions and implications; the leaves are assumptions (up to  *)
(* the orientation of nonoverlapping) or atoms with the regions of stack     *)

let S2N_L972SH_MONO_AND = TAUT
  `(a ==> c) /\ (b ==> d) ==> (a /\ b ==> c /\ d)`;;

let S2N_L972SH_MONO_IMP = TAUT
  `(q ==> q') ==> ((p ==> q) ==> (p ==> q'))`;;

let rec S2N_L972SH_MONO_TAC (asl,w as g) =
  match w with
    Comb(Comb(Const("==>",_),a),c) ->
      (match a,c with
         Comb(Comb(Const("/\\",_),_),_),Comb(Comb(Const("/\\",_),_),_) ->
           (MATCH_MP_TAC S2N_L972SH_MONO_AND THEN CONJ_TAC THEN
            S2N_L972SH_MONO_TAC) g
       | Comb(Comb(Const("==>",_),p),_),Comb(Comb(Const("==>",_),p'),_)
           when aconv p p' ->
           (MATCH_MP_TAC S2N_L972SH_MONO_IMP THEN S2N_L972SH_MONO_TAC) g
       | _ ->
           if aconv a c then DISCH_THEN ACCEPT_TAC g
           else (DISCH_TAC THEN FIRST [S2N_L972SH_WIN_ATOM_TAC;
                  (PRINT_GOAL_TAC THEN
                   FAIL_TAC "S2N_L972SH_MONO_TAC: leaf")]) g)
  | _ -> failwith "S2N_L972SH_MONO_TAC: not an implication";;

(* the containment of a region of stack of a callee in the window of 2048   *)
(* + sk bytes below sp, for the frames: with symbolic sizes (D's n + 32)     *)

let S2N_L972SH_W_CONTAINED_TAC =
  S2N_L972SH_CONTAINED_TAC ORELSE
  (MATCH_MP_TAC S2N_L972SH_CONT THEN REPEAT CONJ_TAC THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       let c = concl th in
       (is_binary "<" c || is_binary "<=" c) &&
       type_of(lhand c) = `:num`))) THEN ARITH_TAC)));;

let S2N_L972SH_W_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_L972SH_W_CONTAINED_TAC in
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

let S2N_L972SH_W_SUBSUMED_TAC =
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
      | _ -> S2N_L972SH_W_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* a frame step by step (for the frames whose components the canonical form  *)
(* of ALLOC_FRAME_CANON_CONV cannot absorb: a region of symbolic size        *)
(* n + 32)                                                                   *)

let S2N_L972SH_BYTES1_SUBSUMED = prove
 (`!(a:int64) m (b:int64) n.
     contained (a,m) (b,n)
     ==> MAYCHANGE [memory :> bytes(a,m)] subsumed
         MAYCHANGE [memory :> bytes(b,n)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`[(a:int64,m:num)]`; `[(b:int64,n:num)]`]
                S2N_L972SH_H_REGIONS_SUBSUMED) THEN
  REWRITE_TAC[MAP; ALL; EX] THEN ASM_REWRITE_TAC[]);;

let rec S2N_L972SH_STRUCT_TAC (asl,w as g) =
  match w with
    Comb(Comb(Const("subsumed",_),l),r) ->
      (match l,r with
         Comb(Comb(Const(",,",_),_),_),Comb(Comb(Const(",,",_),_),_) ->
           (MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
            S2N_L972SH_STRUCT_TAC) g
       | _ ->
           if l = r then MATCH_ACCEPT_TAC SUBSUMED_REFL g
           else (MATCH_MP_TAC S2N_L972SH_BYTES1_SUBSUMED THEN
                 REWRITE_TAC[GSYM contained] THEN S2N_L972SH_W_CONTAINED_TAC)
                   g)
  | _ -> failwith "S2N_L972SH_STRUCT_TAC";;

(* the frame: the old frame is subsumed by the new one (the regions of       *)
(* stack of the callee in the window below sp)                               *)

let S2N_L972SH_PAIR = prove
 (`!(sp:int64) sk. sk + 2048 <= 2 EXP 64
     ==> nonoverlapping (word_sub sp (word 80),80)
                        (word_sub sp (word(sk + 2048)),sk + 1968)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub sp (word 80):int64`; `sk + 1968`; `80`]
                ALLOC_STACK_DISJOINT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_L972SH_NEST; ARITH_RULE `80 + sk + 1968 = sk + 2048`;
              ARITH_RULE `80 + (sk + 1968) = sk + 2048`]);;

(* drop the element w1 from the lists of the hypotheses ALL (nonoverlapping  *)
(* w2) l                                                                     *)

let s2n_l972sh_drop_pair ant w2 w1 =
  let ts = find_terms (fun t -> match t with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),w)),l) ->
        w = w2 && (try mem w1 (dest_list l) with Failure _ -> false)
    | _ -> false) ant in
  subst (map (fun t ->
    let l = rand t in
    (mk_comb(rator t,mk_list(filter (fun x -> not(x = w1)) (dest_list l),
                             `:int64#num`)),t)) ts) ant;;

let S2N_L972SH_COROLLARY pairs th hsub fsub evars ehyps =
  let th = S2N_L972SH_NORMWIN_RULE th in
  let ant_tr ant =
    itlist (fun (w2,w1) a -> s2n_l972sh_drop_pair a w2 w1) pairs ant in
  let stmt = S2N_L972SH_COROLLARY_STMT th ant_tr hsub fsub evars ehyps in
  let th0 = SPEC_ALL th in
  let ant,c = dest_imp(concl th0) in
  let f = last(snd(strip_comb c)) in
  let frame_tac =
    if subst fsub f = f then MATCH_ACCEPT_TAC SUBSUMED_REFL
    else REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
         REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
         FIRST [S2N_L972SH_W_SUBSUMED_TAC; S2N_L972SH_STRUCT_TAC] in
  let ne = length ehyps in
  let rec split n t =
    if n = 0 then [t] else CONJUNCT1 t :: split (n - 1) (CONJUNCT2 t) in
  let hyp_tac a_th =
    let mono = MP_TAC a_th THEN REWRITE_TAC[ALL; ALLPAIRS] THEN
               S2N_L972SH_MONO_TAC in
    if pairs = [] then mono else
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`] S2N_L972SH_PAIR) THEN
    (ANTS_TAC THENL
      [ASM_ARITH_TAC;
       DISCH_THEN(fun pth ->
         MP_TAC a_th THEN REWRITE_TAC[EQT_INTRO pth; ALL; ALLPAIRS] THEN
         S2N_L972SH_MONO_TAC)]) in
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

let s2n_l972sh_sk_bound = `sk + 2080 <= 2 EXP 64`;;

(* the transcript update: its window of sk + 240 bytes *)
let S2N_L972SH_A_THM =
  let w = `(word_sub stackpointer (word(sk + 240)):int64,sk + 240)` in
  S2N_L972SH_COROLLARY []
    S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_l972sh_wm,w] [s2n_l972sh_wb,w] [] [s2n_l972sh_sk_bound];;

(* the wipe: 48 bytes *)
let S2N_L972SH_B_THM =
  let w = `(word_sub stackpointer (word 48):int64,48)` in
  S2N_L972SH_COROLLARY []
    S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_l972sh_wm,w] [s2n_l972sh_wb,w] [`sk:num`] [s2n_l972sh_sk_bound];;

(* the key schedule: the frame of 32 bytes and the window of n + 32 bytes *)
let S2N_L972SH_D_THM =
  let w1 = `(word_sub stackpointer (word 32):int64,32)`
  and w2 = `(word_sub stackpointer (word(n + 32)):int64,n + 32)` in
  S2N_L972SH_COROLLARY []
    S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [s2n_l972sh_wm,w1; s2n_l972sh_wm,w2] [s2n_l972sh_wb,w1; s2n_l972sh_wb,w2]
    [`sk:num`] [s2n_l972sh_sk_bound; `n <= sk + 2016`];;

let S2N_L972SH_EB_THM =
  let w = `(word_sub stackpointer (word 96):int64,96)` in
  S2N_L972SH_COROLLARY [] S2N_L972SH_E3B
    [s2n_l972sh_wm,w] [s2n_l972sh_wb,w] [`sk:num`] [s2n_l972sh_sk_bound];;

(* ------------------------------------------------------------------------- *)
(* The arguments of the callees from the variables of the statement (by name *)
(* and type, with overrides).                                                *)
(* ------------------------------------------------------------------------- *)

(* the facts about the contents of a region whose length is val x for a     *)
(* variable x (the message of the transcript update, the wiped bytes of the  *)
(* stuffer): as numbers, as the simulation keeps only those (a symbolic      *)
(* length that is not bounded drops the fact about the list)                 *)
let S2N_L972SH_SYMBYTELIST_TO_BYTES_TAC =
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
let S2N_L972SH_DBACK_TAC =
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
let S2N_L972SH_AR_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_A_THM;;


let S2N_L972SH_BR_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_B_THM;;

let S2N_L972SH_DR_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_D_THM;;

let S2N_L972SH_EBR_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_EB_THM;;

(* a call without the allocator: the atoms unpacked and the hashes thawed    *)
(* before it, the hashes frozen and the atoms packed after it                *)
let S2N_L972SH_PLAIN tac =
  fun k ->
    TRY S2N_L972SH_F_THAW_TAC THEN S2N_L972SH_UNHIDE_TAC THEN tac k THEN
    TRY S2N_L972SH_F_FREEZE_TAC THEN S2N_L972SH_Q_HIDE_TAC;;

(* the current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition), or m at the start *)
let S2N_L972SH_W_KAV asl =
  try rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),c),_) -> c = `memory :> bytes(ka:int64,kl)`
     | _ -> false)) asl)))
  with Failure _ -> `m:num`;;

let s2n_l972sh_bss1 =
  `\a. if s2n_conn_hash_updated_gcc13_O2 (rq:num->byte) a
       then APPEND ((bss:num->byte list) a) (d:byte list) else bss a`;;

(* the results 0 and -1 of a callee, as the branches on w0 see them *)
let S2N_L972SH_RES = prove
 (`word_zx (word 0:int64):int32 = word 0 /\
   word_zx (word 0xffffffff:int64):int32 = word 0xffffffff /\
   ~(bit 31 (word 0:int32)) /\ bit 31 (word 0xffffffff:int32)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

(* the branch after a call: split the disjunction of the outcomes of the    *)
(* callee on X0 (if any), and resolve the PC with the results               *)
let s2n_l972sh_x0_disj th =
  let c = concl th in
  is_disj c &&
  (let l,r = dest_disj c in
   let has t = can (find_term ((=) `X0`)) t in has l && has r);;

(* a contradiction from two different values of X0 *)
let S2N_L972SH_CONTRA_TAC =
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
let S2N_L972SH_X0COND_TAC =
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
let S2N_L972SH_VALM1 = prove
 (`val(word 4294967295:int32) = 4294967295`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972SH_NZM1 = prove(`~(4294967295 = 0)`, ARITH_TAC);;

let S2N_L972SH_BRANCH_TAC =
  TRY S2N_L972SH_X0COND_TAC THEN
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
                    check s2n_l972sh_x0_disj)) THEN
  S2N_PC_TAC [S2N_L972SH_RES; WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32; WORD_ZX_ZX_32_64; VAL_WORD_0; S2N_L972SH_VALM1;
              S2N_L972SH_NZM1];;

let s2n_l972sh_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

(* run to the return, resolving the branches on the results of the calls    *)
let S2N_L972SH_RUNALL_TAC run =
  let rec go g =
    (TRY S2N_L972SH_CONTRA_TAC THEN run THEN
     W(fun (asl,w as g') ->
       if (try is_cond(s2n_l972sh_pc g') with Failure _ -> false)
       then S2N_L972SH_BRANCH_TAC THEN
            W(fun g'' ->
              if (try is_cond(s2n_l972sh_pc g'') with Failure _ -> false)
              then failwith "S2N_L972SH_RUNALL_TAC: the PC is unresolved"
              else ALL_TAC) THEN go
       else ALL_TAC)) g in
  go;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the postcondition, from the facts about the last state *)
(* ------------------------------------------------------------------------- *)

(* the bounds of the lengths of the hashes' messages, which the initial      *)
(* expansion of the lists of the statement turned into seven facts, as the   *)
(* callee states them (the list)                                             *)
let S2N_L972SH_FOLD_BSS_TAC =
  SUBGOAL_THEN
   `ALL (\a. LENGTH((bss:num->byte list) a) + val(wc:int32) < 2 EXP 64)
        [1; 2; 3; 4; 5; 6; 7]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the atoms for the region of the message (iodata, val wc) from those for   *)
(* the region of the stuffer's data (iodata, val hwm), wc <= hwm            *)
let S2N_L972SH_WC_TAC =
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
              MATCH_MP S2N_L972SH_SUBREGION (CONJ th le)
        | Comb(Comb(Const("nonoverlapping",_),_),
               Comb(Comb(Const(",",_),a),n))
            when a = `iodata:int64` && n = `val(hwm:int32)` ->
              S2N_L972SH_FLIP (MATCH_MP S2N_L972SH_SUBREGION
                            (CONJ (S2N_L972SH_FLIP th) le))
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
let S2N_L972SH_RED_CONV =
  ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
  DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC NUM_LE_CONV);;

let S2N_L972SH_RED_TAC =
  CONV_TAC S2N_L972SH_RED_CONV THEN REWRITE_TAC[S2N_L972SH_LT0];;

let S2N_L972SH_NOTNULL_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(sec:int64) = 0) /\
                ~(val(cs:int64) = 0) /\ ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* the common beginning of the leaves: introduction, the structures that    *)
(* the statement defines, the allocator's stack                             *)
(* the equation of the type of the secrets, after the case split on it,     *)
(* has a numeral on the left (0 = s2n_tsu_stype ..): turned round so that    *)
(* the simulation's rewriting does not replace every 0 by the type           *)
let S2N_L972SH_STYPE_FLIP_TAC =
  TRY(FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),l),
           Comb(Comb(Const("s2n_tsu_stype_gcc13_O2",_),_),_))
        -> ASSUME_TAC(SYM th)
    | _ -> NO_TAC));;

(* the registers saved by the function, the first state, and the snapshot   *)
(* of the allocator in it                                                    *)
(* the conjunctions about the initial state that the case split on est or   *)
(* stype leaves (a guard that became true): split into their conjuncts      *)
let S2N_L972SH_SPLIT_S0_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && vfree_in `s0:armstate` (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC));;

let S2N_L972SH_V_PREP_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_L972SH_SPLIT_S0_TAC THEN
  S2N_L972SH_H_SNAPSHOT_TAC `s0:armstate`;;

(* the atoms of the window below the frame of the function (the window of   *)
(* the callees: 2048 + sk bytes) and of the frame itself                    *)
let S2N_L972SH_V_ATOMS_TAC =
  S2N_L972SH_SUBSTACK_TAC 2080 2048 THEN S2N_L972SH_W_OWN_TAC;;

(* the callee theorems with the numeral sums folded, as the assumptions of  *)
(* the leaves for TLS 1.3 have them (they fold the statement's sums)         *)
(* word_sub (word_add x (word a)) (word b) with numerals a >= b *)
let S2N_L972SH_NUMSUB_CONV =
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
    | _ -> failwith "S2N_L972SH_NUMSUB_CONV";;

let s2n_l972sh_fold th =
  CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC S2N_L972SH_NUMSUB_CONV))
           (REWRITE_RULE[ALL; ALLPAIRS] th);;

let S2N_L972SH_AV_THM = s2n_l972sh_fold S2N_L972SH_AR_THM;;

let S2N_L972SH_BV_THM = s2n_l972sh_fold S2N_L972SH_BR_THM;;

let S2N_L972SH_EBV_THM = s2n_l972sh_fold S2N_L972SH_EBR_THM;;

let S2N_L972SH_DV_THM = s2n_l972sh_fold S2N_L972SH_DR_THM;;

(* the atoms for the region (word_sub (word_add sp (word c)) (word m),m) of  *)
(* the stack of a callee, in the normal form of the callee theorems         *)
let S2N_L972SH_SWIN_TAC c m =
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
    S2N_L972SH_W_ATOMS_TAC (fun bound th ->
      CONV_RULE(DEPTH_CONV S2N_L972SH_NUMSUB_CONV)
        (MATCH_MP S2N_L972SH_WINDOW (CONJ le1 (CONJ le2 (CONJ bound th))))));;

(* Q r at the state sv from Q r at the state sk of the last call of the key  *)
(* schedule, the frame between sk and sv, and the hypothesis that the frame  *)
(* of the steps keeps Q                                                     *)
let S2N_L972SH_QEND_TAC sv : tactic =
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
       S2N_L972SH_SUB32; WORD_ADD_0] rel in
    let f = rand(concl rth) in
    let idem_th = S2N_L972SH_H_FRAME_IDEMPOT_RULE f in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_L972SH_H_ALLOC_SUBSUMED_TAC idem_th) in
    let fth = MP (SPECL [sk; sv] (REWRITE_RULE[subsumed] sth)) tr_th in
    let fpart_th = EQ_MP (SYM(AP_THM (AP_THM rth sk) sv)) fth in
    ASSUME_TAC (MP k3' (CONJ qth fpart_th)) gl;;

(* ?h'. heap_repr h' s /\ live h' = live h from a fact heap_repr hh s       *)
let S2N_L972SH_HREPR_TAC =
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



(* with no KEM blobs and no pre-shared keys the secrets update frees         *)
(* nothing: the live blocks that its two wipes keep are all of them (no     *)
(* live block of the allocator is at the address 0)                          *)
let S2N_L972SH_FILTER_NOT0 = prove
 (`!l:(int64#num)list. ALL (\(p,n). ~(p = word 0)) l
       ==> FILTER (\(q,n). ~(q = word 0)) l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONS_11] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_L972SH_FILTER_T = prove
 (`!l:(int64#num)list. FILTER (\(q,n). T) l = l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_MOD0 = NUM_REDUCE_CONV `0 MOD 2 EXP 64`;;

let S2N_L972SH_KEPT0_LIST = prove
 (`!(l:(int64#num)list). ALL (\(p,n). ~(p = word 0)) l
       ==> s2n_tcss_kept_gcc13_O2 0 0 0 0 0 0 [] l = l`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_L972SH_FILTER_NOT0) THEN
  REWRITE_TAC[s2n_tcss_kept_gcc13_O2; s2n_blobv_data; MAP; MEM;
              S2N_L972SH_MOD0] THEN
  REWRITE_TAC[DISJ_ACI; S2N_L972SH_FILTER_T]);;

let S2N_L972SH_KEPT0 = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> s2n_tcss_kept_gcc13_O2 0 0 0 0 0 0 [] (live h) = live h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC S2N_L972SH_KEPT0_LIST THEN
    MATCH_MP_TAC ALL_IMP THEN
    EXISTS_TAC `\(p:int64,n:num). ~(p = word 0) /\ aligned align p /\
                                  EX (contained (p,n)) regions` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[];
      ACCEPT_TAC th]));;

(* the six empty key exchange blobs are freeable and distinct *)
let S2N_L972SH_DIVS =
  map NUM_REDUCE_CONV
    [`0 DIV 2 EXP 64 MOD 2 EXP 32`; `0 DIV 2 EXP 96 MOD 2 EXP 32`;
     `0 DIV 2 EXP 128 MOD 2 EXP 8`];;

let S2N_L972SH_ZBLOB = prove
 (`!l:(int64#num)list. s2n_blob_freeable l 0`,
  REWRITE_TAC[s2n_blob_freeable; s2n_blobv_data; s2n_blobv_size;
              s2n_blobv_alloc; s2n_blobv_flags; S2N_L972SH_MOD0] THEN
  REWRITE_TAC S2N_L972SH_DIVS THEN REWRITE_TAC[]);;

let S2N_L972SH_ZBLOBS = prove
 (`!l:(int64#num)list.
     ALL (s2n_blob_freeable l) [0; 0; 0; 0; 0; 0] /\
     s2n_blobs_distinct [0; 0; 0; 0; 0; 0]`,
  GEN_TAC THEN
  REWRITE_TAC[ALL; S2N_L972SH_ZBLOB; s2n_blobs_distinct; PAIRWISE;
              s2n_blobv_data; S2N_L972SH_MOD0]);;

(* the two keys of the exchange, with no hybrid keys, are freeable *)
let S2N_L972SH_PAIR_NE_PUB = prove
 (`!g k g' (pp:byte list).
     ~(SOME(Kex_pkey(Evp_pkey_pair g k)) =
       SOME(Kex_pkey(Evp_pkey_public g' pp)))`,
  REWRITE_TAC[injectivity "option"; injectivity "kex_obj";
              distinctness "evp_pkey_val"]);;

let S2N_L972SH_KEYS_FREEABLE = prove
 (`!(kv:num->int64->kex_obj option) m (a:int64) b g k (pp:byte list).
     ~(a = word 0) /\ ~(b = word 0) /\
     kv m a = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
     kv m b = SOME(Kex_pkey(Evp_pkey_public g pp))
     ==> s2n_evp_keys_freeable kv m [a; b; word 0; word 0]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_evp_keys_freeable; ALL; PAIRWISE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a:int64 = b)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[S2N_L972SH_PAIR_NE_PUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v. (kv:num->int64->kex_obj option) m a = SOME(Kex_pkey v)`
    ASSUME_TAC THENL [EXISTS_TAC `Evp_pkey_pair g k` THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
  SUBGOAL_THEN `?v. (kv:num->int64->kex_obj option) m b = SOME(Kex_pkey v)`
    ASSUME_TAC THENL [EXISTS_TAC `Evp_pkey_public g pp` THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof of the glue statement.                                          *)
(* ------------------------------------------------------------------------- *)

(* dev part 1: statement-specific setup *)
let s2n_l972sh_vars = fst(strip_forall S2N_L972_GLUE2_STMT);;

let S2N_L972SH_GEN_TAC =
  let vs0 = s2n_l972sh_vars in
  let n = index `stackpointer:int64` vs0 in
  let before = fst(chop_list n vs0) in
  let after = snd(chop_list (n + 1) vs0) in
  MAP_EVERY X_GEN_TAC before THEN WORD_FORALL_OFFSET_TAC 2080 THEN
  MAP_EVERY X_GEN_TAC (`stackpointer:int64`::after);;

let S2N_L972SH_PRE_TAC =
  S2N_L972SH_GEN_TAC THEN
  REWRITE_TAC[S2N_L972SH_SUB32; ALLOC_STACK_OFFSET; WORD_ADD_0; ALLPAIRS; ALL;
              ALL_APPEND; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV);;

let s2n_l972sh_case c k =
  ASM_CASES_TAC c THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_REWRITE_TAC[] THEN k];;

let s2n_l972sh_case_pos c k =
  ASM_CASES_TAC c THENL
   [ASM_REWRITE_TAC[] THEN k; ASM_REWRITE_TAC[] THEN NO_TAC];;

(* the case that the hypotheses give: rewrite, evaluate the comparisons of  *)
(* numerals that the guards of the statements of the callees have (2 < 3)   *)
let s2n_l972sh_case_red c k =
  ASM_CASES_TAC c THENL
   [ASM_REWRITE_TAC[S2N_L972SH_LT0] THEN S2N_L972SH_RED_TAC THEN k;
    ASM_REWRITE_TAC[] THEN NO_TAC];;

let s2n_l972sh_cf = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
                   (val(htype:int32)) (val(mn:int32)) = CLIENT_FINISHED`;;

(* the equations cmode = word 0 and sm = word 2 substituted in the other   *)
(* assumptions, which the case splits rewrote in the goal only              *)
let S2N_L972SH_ASSUM_SUBST_TAC =
  W(fun (asl,w) ->
    let eqs = filter (fun th -> let c = concl th in
                       c = `cmode:int32 = word 0` || c = `sm:int32 = word 2`)
                     (map snd asl) in
    RULE_ASSUM_TAC(fun th -> if mem th eqs then th else REWRITE_RULE eqs th));;

(* the split of the case facts *)
let S2N_L972SH_SPLIT_TAC (leaf:string->tactic) =
  s2n_l972sh_case `conn:int64 = word 0`
   (s2n_l972sh_case `config:int64 = word 0`
   (s2n_l972sh_case_pos `33 < val(s2n_connection_protocol_version_gcc13_O2
                              actual cmode cv sv)`
   (s2n_l972sh_case `iodata:int64 = word 0`
   (s2n_l972sh_case `obdata:int64 = word 0`
   (s2n_l972sh_case_red `val(stype:int32) = 2`
   (s2n_l972sh_case_red `val(est:int32) = 0`
   (s2n_l972sh_case_pos `cmode:int32 = word 0`
   (s2n_l972sh_case_pos `sm:int32 = word 2`
   (s2n_l972sh_case `bit 8 (cfl:int32) /\ ~(rctx:int64 = word 0)`
    (ASM_REWRITE_TAC[] THEN S2N_L972SH_ASSUM_SUBST_TAC THEN
     leaf "S3E2"))))))))));;

let S2N_L972SH_HEAD_TAC =
  S2N_L972SH_INTRO_TAC THEN S2N_L972SH_STYPE_FLIP_TAC THEN S2N_L972SH_OWN_TAC
    THEN
  ALLOC_STACK_TAC;;

let S2N_L972SH_TAIL_TAC =
  S2N_L972SH_NOTNULL_TAC THEN
  TRY(CONV_TAC(RAND_CONV S2N_L972SH_H_FRAME_SPLIT_CONV)) THEN
  S2N_L972SH_ALG_FACTS_TAC THEN S2N_L972SH_FOLD_BSS_TAC THEN
  S2N_L972SH_WC_TAC THEN
  S2N_L972SH_V_ATOMS_TAC THEN
  S2N_L972SH_Q_HIDE_TAC THEN S2N_L972SH_V_PREP_TAC THEN
  TRY S2N_L972SH_SYMBYTELIST_TO_BYTES_TAC THEN
  TRY S2N_L972SH_F_FREEZE_TAC THEN S2N_L972SH_C_SAVE_TAC;;

(* dev part 2: the arguments of the callees and the calls *)
let s2n_l972sh_default v =
  let ty = type_of v and n = fst(dest_var v) in
  if n = "curve" then `word(pc + data_s2n_ecc_curve_none):int64`
  else if n = "own" then `spkey:int64`
  else if n = "peer" then `cpkey:int64`
  else if ty = `:int64` then `word 0:int64`
  else if ty = `:int32` then `word 0:int32`
  else if ty = `:int16` then `word 0:int16`
  else if ty = `:byte` then `word 0:byte`
  else if ty = `:num` then `0`
  else if ty = `:bool` then `F`
  else if ty = `:byte list` then `[]:byte list`
  else if ty = `:num->int64->kex_obj option` then
    `\(a:num) (b:int64). NONE:kex_obj option`
  else if ty = `:num->num->byte list->byte list` then
    `\(a:num) (b:num) (c:byte list). []:byte list`
  else failwith ("s2n_l972sh_default: "^n);;

let s2n_l972sh_subst = ["cmode",`word 0:int32`; "sm",`word 2:int32`];;

let S2N_L972SH_ILIST overrides th =
  let vs = fst(strip_forall(concl th)) in
  map (fun v ->
    let n = fst(dest_var v) in
    try assoc n overrides with Failure _ ->
    try assoc n s2n_l972sh_subst with Failure _ ->
    try find (fun u -> fst(dest_var u) = n && type_of u = type_of v)
             s2n_l972sh_vars
    with Failure _ -> s2n_l972sh_default v) vs;;

let S2N_L972SH_VA_TAC =
  S2N_L972SH_PLAIN (fun k -> TRY S2N_L972SH_DBACK_TAC THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_l972sh_ex, S2N_L972SH_AV_THM)
   (S2N_L972SH_ILIST ["returnaddress",`read X30 s`] S2N_L972SH_AV_THM) k);;

let S2N_L972SH_VB_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x30 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read X30:armstate->int64`,sv)) asl))) in
    let is_out = can (find_term (fun t -> t = `437916`)) x30 in
    let ov = if is_out then
        ["stuffer",`word_add conn (word 1752):int64`;
         "bdata",`obdata:int64`; "hwm",`ohwm:int32`; "fl",`ofl:byte`]
      else
        ["stuffer",`word_add conn (word 1872):int64`;
         "bdata",`iodata:int64`; "hwm",`hwm:int32`; "fl",`flb:byte`] in
    S2N_L972SH_PLAIN (fun k ->
      S2N_SUBROUTINE_SIM_TAC
       (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_l972sh_ex, S2N_L972SH_BV_THM)
       (S2N_L972SH_ILIST (ov @ ["returnaddress",`read X30 s`])
          S2N_L972SH_BV_THM) k THEN
      TRY S2N_L972SH_SYMBYTELIST_TO_BYTES_TAC) k);;

(* dev part 3: the corollary of the secrets update with the workspace *)
let S2N_L972SH_C_THM =
  let w1 = `(word_sub stackpointer (word(sk + 2048)):int64,sk + 1968)`
  and w2 = `(word_sub stackpointer (word 80):int64,80)` in
  S2N_L972SH_COROLLARY [w2,w1]
    S2N_L972SH_WS_ENV
    [s2n_l972sh_wm,w1; s2n_l972sh_wm,w2] [] [] [s2n_l972sh_sk_bound];;

let S2N_L972SH_CR_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_C_THM;;

let S2N_L972SH_CRX_THM = s2n_l972sh_fold (S2N_L972SH_EXPAND
  S2N_L972SH_CR_THM);;

(* dev part 4: Ik along the calls, the secrets update *)
let s2n_l972sh_ik_hyp asl =
  snd(find (fun (_,th) ->
    match concl th with
      Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
        Comb(Comb(Const("==>",_),a),Comb(Var("Ik",_),_)))))) -> is_conj a
    | _ -> false) asl);;

(* Ik at the state sv' from Ik at s0 and the frame between s0 and sv' *)
let S2N_L972SH_IK_END_TAC sv' : tactic =
  fun (asl,w as gl) ->
    let k2 = s2n_l972sh_ik_hyp asl in
    let ik0 = snd(find (fun (_,th) ->
      match concl th with
        Comb(Var("Ik",_),s) -> exists (fun (_,t) -> is_frame_between s sv' t)
                                      asl
      | _ -> false) asl) in
    let s0 = rand(concl ik0) in
    let tr_th = snd(find (is_frame_between s0 sv' o snd) asl) in
    let k2' = SPECL [s0; sv'] k2 in
    let ant,_ = dest_imp(concl k2') in
    let f = rator(rator(rand ant)) in
    let idem_th = S2N_L972SH_H_FRAME_IDEMPOT_RULE f in
    let t = rator(rator(concl tr_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_L972SH_H_ALLOC_SUBSUMED_TAC idem_th) in
    let fth = MP (SPECL [s0; sv'] (REWRITE_RULE[subsumed] (sub t))) tr_th in
    ASSUME_TAC (MP k2' (CONJ ik0 fth)) gl;;

(* the conditional fact of the postcondition of the secrets update (the     *)
(* hashes after the derivation of the resumption secret) is erased by the   *)
(* next step: resolve it at the return, when the result is 0                *)
let S2N_L972SH_RESOLVE_IMP_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let a = mk_eq(mk_comb(`read X0:armstate->int64`,sv),`word 0:int64`) in
    let imp = find (fun (_,th) -> is_imp(concl th) && lhand(concl th) = a)
                   asl in
    let ax = find (fun (_,th) -> concl th = a) asl in
    STRIP_ASSUME_TAC (MP (snd imp) (snd ax)));;

let S2N_L972SH_TES0 = prove
 (`!H alg sb eb ss.
     s2n_tes_secret_gcc13_O2 H alg 0 2 sb T eb ss =
     s2n_tes_next_gcc13_O2 H alg
       (tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg)
         (s2n_hmac_block_gcc13_O2 alg)
         (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0))
         (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0)))
       ss`,
  REWRITE_TAC[s2n_tes_secret_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[ARITH_EQ]);;

let S2N_L972SH_W01 = prove
 (`(word 0:int32 = word 1) = F`, CONV_TAC WORD_REDUCE_CONV);;

(* the facts about the key objects at the region of the call from those at m *)
let S2N_L972SH_KV_TAC : tactic = fun (asl,w as g) ->
  let ths = map snd asl in
  let fr = find (fun th -> match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x;ps;_]) ->
        x = `m:num` &&
        ps = `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64)`
    | _ -> false) ths in
  let m1 = rand(concl fr) in
  let ties = find (fun th -> match strip_comb(concl th) with
      (Const("s2n_l972sh_ties",_),_) -> true | _ -> false) ths in
  let t1 = CONJUNCT1 (REWRITE_RULE[s2n_l972sh_ties] ties) in
  let koeq = CONJUNCT2
    (REWRITE_RULE[s2n_handshake_hashes_frame_gcc13_O2] fr) in
  let eqs = CONJUNCTS (MP (SPECL [m1; `m:num`] t1) koeq) in
  let kvm = el 3 eqs in
  let kfact x =
    find (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),y)),_) ->
          mm = `m:num` && y = x
      | _ -> false) ths in
  let derive x = TRANS (AP_THM kvm x) (kfact x) in
  let k1 = derive `spkey:int64` and k2 = derive `cpkey:int64` in
  let nz1 = find (fun th -> concl th = `~(spkey:int64 = word 0)`) ths
  and nz2 = find (fun th -> concl th = `~(cpkey:int64 = word 0)`) ths in
  let g1 = rand(rand(rand(rand(concl k1)))) and gk = rand(rand(concl k1)) in
  ignore g1; ignore gk;
  let free = MATCH_MP S2N_L972SH_KEYS_FREEABLE
    (CONJ nz1 (CONJ nz2 (CONJ k1 k2))) in
  (MAP_EVERY ASSUME_TAC (eqs @ [k1; k2; free]) THEN
   ASSUME_TAC (SPEC `(live:H->(int64#num)list) (h:H)` S2N_L972SH_ZBLOB) THEN
   ASSUME_TAC (CONJUNCT2 (SPEC `(live:H->(int64#num)list) (h:H)`
                            S2N_L972SH_ZBLOBS)) THEN
   (fun (asl,w as g) ->
      let am = snd(find (fun (_,th) -> match strip_comb(concl th) with
          (Const("allocator_model",_),_) -> true | _ -> false) asl) in
      let hr = snd(find (fun (_,th) ->
          concl th = `(heap_repr:H->armstate->bool) h s0`) asl) in
      ASSUME_TAC (MATCH_MP S2N_L972SH_KEPT0 (CONJ am hr)) g)) g;;

let S2N_L972SH_NZM1_64 = prove
 (`~(word 0:int64 = word 4294967295)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_L972SH_WEAKEN_Q (q:term) : term =
  let (sv,qb) = dest_abs q in
  let cs = conjuncts qb in
  if length cs <> 4 then failwith "S2N_L972SH_WEAKEN_Q: shape" else
  let pcf = el 0 cs and xx = el 1 cs and d2 = el 2 cs and d3 = el 3 cs in
  let (m'v,b1) = dest_exists xx in
  let (h'v,xb) = dest_exists b1 in
  let xcs = conjuncts xb in
  let hrep = el 1 xcs in
  let (a1,b1) = dest_disj (el 2 xcs) in
  let a1cs = conjuncts a1 in
  let hframe_ks = el 0 a1cs and wiped = el 1 a1cs in
  let livea = el 2 a1cs and alla = el 3 a1cs in
  let hterm = rand(rand livea) in
  let allx = subst [hterm,h'v] alla in
  let hx = mk_exists(h'v,mk_conj(hrep,livea)) in
  let wterm = rhs(concl(REWRITE_CONV[s2n_tcss_wiped_gcc13_O2; COND_ID]
                          wiped)) in
  let (l2,r2) = dest_disj d2 in
  let d2' = mk_disj(mk_conj(l2,wterm),r2) in
  let (c3,e3) = dest_imp d3 in
  let (mv0,eb) = dest_exists e3 in
  let mv = variant (frees hframe_ks @ frees q) mv0 in
  let (c1,c2) = dest_conj (vsubst [mv,mv0] eb) in
  let hframe' = vsubst [mv,m'v] hframe_ks in
  let d3' = mk_imp(c3,mk_exists(mv,mk_conj(c1,mk_conj(hframe',c2)))) in
  mk_abs(sv,list_mk_conj [pcf;hx;allx;d2';d3']);;

let S2N_L972SH_D3_TAC : tactic = fun (asl,w as g) ->
  let x0eq = lhand w in
  let fnd p = snd(find (fun (_,t) -> p (concl t)) asl) in
  let d3 = fnd (fun c -> is_imp c && lhand c = x0eq) in
  let d3x = MP d3 (ASSUME x0eq) in
  let hf = fnd (fun c ->
    match strip_comb c with
      (Const("s2n_l972sh_hframe",_),_) -> true | _ -> false) in
  let m2 = rand(concl hf) in
  let kaeq = fnd (fun c ->
    match c with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),cc),_)),m') ->
        cc = `memory :> bytes(ka:int64,kl)` && m' = m2
    | _ -> false) in
  (DISCH_TAC THEN
   X_CHOOSE_THEN `m3:num` STRIP_ASSUME_TAC d3x THEN
   FIRST_X_ASSUM(fun th ->
     if is_eq(concl th) && rand(concl th) = `m3:num`
     then SUBST_ALL_TAC (TRANS (SYM th) kaeq) else NO_TAC) THEN
   EXISTS_TAC m2 THEN ASM_REWRITE_TAC[]) g;;

let S2N_L972SH_WEAKEN_TAC =
  GEN_TAC THEN BETA_TAC THEN
  REWRITE_TAC[s2n_tcss_wiped_gcc13_O2; COND_ID] THEN
  STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `(live:H->(int64#num)list) (h':H)`
        with Failure _ -> false)
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC)) THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [S2N_L972SH_CONTRA_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (DISCH_TAC THEN S2N_L972SH_CONTRA_TAC);
    S2N_L972SH_D3_TAC;
    (ASM_REWRITE_TAC[] THEN NO_TAC)];;

let S2N_L972SH_WEAKEN (th1:thm) : thm =
  let a,c = dest_imp (concl th1) in
  let (ens,args) = strip_comb c in
  let p = el 1 args and q = el 2 args and f = el 3 args in
  let q2 = S2N_L972SH_WEAKEN_Q q in
  let sv = `s:armstate` in
  let imp = prove(mk_forall(sv, mk_imp(mk_comb(q,sv), mk_comb(q2,sv))),
                  S2N_L972SH_WEAKEN_TAC) in
  DISCH a (MATCH_MP ENSURES_POSTCONDITION_THM
             (CONJ imp (UNDISCH th1)));;

let S2N_L972SH_H_SUB_TAC_K2 hook (execth,subth) =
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
    let th0 = S2N_L972SH_H_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] (SPECL ilist subth)) in
    S2N_L972SH_H_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth;
                   S2N_L972SH_LT0; s2n_tdx_secret_gcc13_O2; LE_0;
                   s2n_pw_blobs; s2n_pw_wiped; COND_ID; S2N_L972SH_TES0;
                   S2N_L972SH_W01; s2n_tcss_secret_gcc13_O2]) th0 in
      let th1 = REWRITE_RULE (filter (not o is_contract) (map snd asl))
        (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                              NUM_EQ_CONV)) th1) in
      let th1 = S2N_L972SH_WEAKEN th1 in
      MP_TAC(s2n_l972sh_frame_map(CONV_RULE(ONCE_DEPTH_CONV
        S2N_L972SH_H_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_L972SH_H_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[S2N_L972SH_LT0] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    hook sv sv' THEN
    TRY(S2N_L972SH_H_SNAPSHOT_STEP_TAC sv sv') THEN
    S2N_L972SH_H_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && not(rand(concl th) = sv')))) THEN
    TRY(S2N_L972SH_WIPED_TAC sv') THEN TRY(S2N_L972SH_ETA_TAC sv') THEN
    TRY(S2N_L972SH_H_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;



let S2N_L972SH_K2_EXPAND_TAC =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
        Comb(Comb(Const("==>",_),a),Comb(Var("Ik",_),_)))))) when is_conj a ->
          REWRITE_RULE[MAP] th
    | _ -> th);;

let S2N_L972SH_VC3_TAC =
  S2N_L972SH_PLAIN (fun k ->
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_L972SH_KV_TAC THEN
    S2N_L972SH_K2_EXPAND_TAC THEN
    S2N_L972SH_SWIN_TAC 2048 `80` THEN
    S2N_L972SH_C_RECOVER_FILTER_TAC
      (fun th -> not(can (find_term ((=) `rctx:int64`)) (concl th))) sv THEN
    W(fun (asl,w) ->
      S2N_L972SH_H_SUB_TAC_K2
       (fun sv sv' -> TRY(S2N_L972SH_IK_END_TAC sv) THEN
                      S2N_L972SH_IK_END_TAC sv')
       (s2n_l972sh_ex, S2N_L972SH_CRX_THM)
       (S2N_L972SH_ILIST ["ms",`ms1:(byte list)list`; "bss",s2n_l972sh_bss1;
                          "sb2",`sb2:byte list`;
                          "m",S2N_L972SH_W_KAV asl;
                          "returnaddress",`read X30 s`] S2N_L972SH_CRX_THM)
       k));;

(* dev part 5: the predicates kept by the changes around the key schedule *)
let S2N_L972SH_FIN_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) hs ctx cf alg rq bss d wa wr
    ka kl (s:armstate) (s':armstate).
     read (memory :> bytes(hs,496)) s' = read (memory :> bytes(hs,496)) s /\
     read (memory :> bytes(ka,kl)) s' = read (memory :> bytes(ka,kl)) s
     ==> (s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss d wa wr ka kl
            s' <=>
          s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss d wa wr ka kl
            s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hfr_fin_hashes] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_L972SH_F_REPR_FRAME THEN ASM_REWRITE_TAC[]);;

let S2N_L972SH_FIN_KEPT = prove
 (`!sp pc mds (mdr:num->int64->num->byte list->bool) hs ctx cf alg rq bss d
    wa wr ka kl.
     nonoverlapping (hs,496) (word_sub sp (word 32),32) /\
     nonoverlapping (ka,kl) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss d wa wr ka kl)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(hs,496)) (s':armstate) =
                read (memory :> bytes(hs,496)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `hs:int64`; `496`;
      `\x:num. x = read (memory :> bytes(hs,496)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ka,kl)) (s':armstate) =
                read (memory :> bytes(ka,kl)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `ka:int64`; `kl:num`;
      `\x:num. x = read (memory :> bytes(ka,kl)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_MESON_TAC[S2N_L972SH_FIN_FRAME]);;

let S2N_L972SH_Q_KEPT = prove
 (`!sp (Q:int32->armstate->bool) (R:armstate->bool) r.
     s2n_key_schedule_update_kept_gcc13_O2 sp (Q r) /\
     s2n_key_schedule_update_kept_gcc13_O2 sp R
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp (s2n_hfr_q Q R r)`,
  REWRITE_TAC[s2n_hfr_q; s2n_key_schedule_update_kept_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_L972SH_P_KEPT = prove
 (`!sp (Ik:armstate->bool) (PA:num->bool) ka kl (R:armstate->bool).
     s2n_key_schedule_update_kept_gcc13_O2 sp Ik /\
     nonoverlapping (ka,kl) (word_sub sp (word 32),32) /\
     s2n_key_schedule_update_kept_gcc13_O2 sp R
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (\s. (Ik s /\ PA(read (memory :> bytes(ka,kl)) s)) /\ R s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_L972SH_KEPT_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_KEPT_AND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_L972SH_KEPT_BYTES THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* the representation, conditional on p, frozen to the two memory facts it   *)
(* depends on (carried through the steps after the key schedule)             *)
let S2N_L972SH_FIN_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) hs ctx cf alg rq bss d wa wr
    ka kl (p:bool) (s0:armstate).
     (p ==> s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss d wa wr ka kl
              s0)
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0 /\
             read (memory :> bytes(ka,kl)) s =
             read (memory :> bytes(ka,kl)) s0
             ==> (p ==> s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq bss d
                          wa wr ka kl s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`pc:num`; `mds:num->int64`;
                 `mdr:num->int64->num->byte list->bool`; `hs:int64`;
                 `ctx:num->int64`; `cf:bool`; `alg:num`; `rq:num->byte`;
                 `bss:num->byte list`; `d:byte list`; `wa:num`; `wr:bool`;
                 `ka:int64`; `kl:num`; `s0:armstate`; `s:armstate`]
                S2N_L972SH_FIN_FRAME) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* dev part 6: the key schedule update and advance message *)
let s2n_l972sh_contract_args asl =
  let (_,cth) = find (fun (_,th) ->
    match strip_comb(concl th) with
      (Const("s2n_key_schedule_contract_gcc13_O2",_),_) -> true
    | _ -> false) asl in
  snd(strip_comb(concl cth));;

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* The secrets of the type 3 carried through the calls after the secrets     *)
(* update: s2n_tsu_secrets depends on five regions of the connection (the    *)
(* extract secret, its type and the secrets of the type 3), so it is the     *)
(* same at two states that agree on them. The frozen form (!s. the regions   *)
(* agree ==> the predicate) is carried through the steps like the values of  *)
(* the regions at the state of the call are.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_RDLIST = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytelist(a,n)) s =
     bytelist_of_num n (read (memory :> bytes(a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read]);;

let S2N_L972SH_RD32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_L972SH_BYTELIST_FRAME = prove
 (`!(a:int64) n b (s:armstate) (s':armstate).
     n <= b /\
     read (memory :> bytes(a,b)) s' = read (memory :> bytes(a,b)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_L972SH_RDLIST] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `b:num`; `n:num`; `read memory (s:armstate)`]
    READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:int64`; `b:num`; `n:num`; `read memory (s':armstate)`]
    READ_BYTES_MOD) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
  SUBGOAL_THEN `MIN b n = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let S2N_L972SH_RD8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_L972SH_SEC_FRAME = prove
 (`!H (conn:int64) alg sb2 ms (s:armstate) (s':armstate).
     EL alg s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) s /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) s' =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) s
     ==> (s2n_tsu_secrets_gcc13_O2 H conn alg 2 sb2 ms s' <=>
          s2n_tsu_secrets_gcc13_O2 H conn alg 2 sb2 ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun a ->
    MP_TAC(ISPECL [a; `EL alg s2n_hmac_digest_sizes_gcc13_O2`; `48`;
                   `s:armstate`; `s':armstate`] S2N_L972SH_BYTELIST_FRAME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
   [`word_add conn (word
     s2n_tls13_secret_extract):int64`;
    `word_add conn (word
     s2n_tls13_secret_client_hs):int64`;
    `word_add conn (word
     s2n_tls13_secret_server_hs):int64`;
    `word_add conn (word
     s2n_connection__handshake__client_finished):int64`;
    `word_add conn (word
     s2n_connection__handshake__server_finished):int64`] THEN
  REWRITE_TAC[s2n_tsu_secrets_gcc13_O2; ARITH_EQ; S2N_L972SH_RD32;
              S2N_L972SH_RD8] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_SEC_FROZEN = prove
 (`!H (conn:int64) alg sb2 ms (s0:armstate).
     EL alg s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
     s2n_tsu_secrets_gcc13_O2 H conn alg 2 sb2 ms s0
     ==> !s.
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) s =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) s =
     read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) s =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) s =
     read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) s =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) s =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) s0 /\
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) s =
     read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) s0
             ==> s2n_tsu_secrets_gcc13_O2 H conn alg 2 sb2 ms s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:num->byte list->byte list`; `conn:int64`; `alg:num`;
                 `sb2:byte list`; `ms:(byte list)list`; `s0:armstate`;
                 `s:armstate`] S2N_L972SH_SEC_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;

(* a sub-region of the connection is apart from what the connection is      *)
(* apart from                                                                *)
let S2N_L972SH_CONN_SUB = prove
 (`!(conn:int64) k m n (b:int64) r.
     k + m <= n /\ nonoverlapping (conn,n) (b,r)
     ==> nonoverlapping (word_add conn (word k),m) (b,r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word k),m) (conn,n)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN `word_sub (word_add conn (word k)) conn:int64 = word k`
      SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `k:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
    REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,n:num)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* kept by the changes around the key schedule: the five regions are apart  *)
(* from the frame of 32 bytes below sp                                       *)
let S2N_L972SH_SEC_KEPT = prove
 (`!sp H (conn:int64) alg sb2 ms.
     EL alg s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
     nonoverlapping (conn,s2n_connection_size) (word_sub sp (word 32),32)
     ==> s2n_key_schedule_update_kept_gcc13_O2 sp
           (s2n_tsu_secrets_gcc13_O2 H conn alg 2 sb2 ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_tls13_secret_extract),48)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_connection__secrets__extract_secret_type),4)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_tls13_secret_client_hs),48)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_tls13_secret_server_hs),48)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_connection__handshake__finished_len),1)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_connection__handshake__client_finished),48)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word
      s2n_connection__handshake__server_finished),48)
     (word_sub (sp:int64) (word 32),32)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CONN_SUB THEN EXISTS_TAC `s2n_connection_size:num`
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_tls13_secret_extract):int64`; `48`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_extract),48)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_connection__secrets__extract_secret_type):int64`; `4`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_connection__secrets__extract_secret_type),4)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_tls13_secret_client_hs):int64`; `48`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_client_hs),48)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_tls13_secret_server_hs):int64`; `48`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_tls13_secret_server_hs),48)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_connection__handshake__finished_len):int64`; `1`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__finished_len),1)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_connection__handshake__client_finished):int64`; `48`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__client_finished),48)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) (s':armstate) =
    read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sp:int64`; `word_add conn (word
     s2n_connection__handshake__server_finished):int64`; `48`;
      `\x:num. x = read (memory :> bytes(word_add conn (word
       s2n_connection__handshake__server_finished),48)) (s:armstate)`]
      S2N_L972SH_KEPT_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:num->byte list->byte list`; `conn:int64`; `alg:num`;
                 `sb2:byte list`; `ms:(byte list)list`; `s:armstate`;
                 `s':armstate`] S2N_L972SH_SEC_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;

let S2N_L972SH_KSKEPT_TAC =
  W(fun (asl,w) ->
    let args = s2n_l972sh_contract_args asl in
    let p = el 6 args and q = el 7 args in
    let sp = `word_add stackpointer (word 2048):int64` in
    let kept = `s2n_key_schedule_update_kept_gcc13_O2:
                int64->(armstate->bool)->bool` in
    let ptm = mk_comb(mk_comb(kept,sp),p) in
    let qtm = mk_forall(`r:int32`,
                        mk_comb(mk_comb(kept,sp),mk_comb(q,`r:int32`))) in
    let acc = TRY(CONV_TAC(DEPTH_CONV S2N_L972SH_NUMSUB_CONV)) THEN
              (FIRST_ASSUM ACCEPT_TAC ORELSE
               (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                FIRST_ASSUM ACCEPT_TAC)) in
    let fin_kept = MATCH_MP_TAC S2N_L972SH_FIN_KEPT THEN CONJ_TAC THEN acc in
    let sec_kept = MATCH_MP_TAC S2N_L972SH_SEC_KEPT THEN CONJ_TAC THENL
                    [FIRST_ASSUM ACCEPT_TAC; acc] in
    let rkept = MATCH_MP_TAC S2N_L972SH_KEPT_AND THEN
                CONV_TAC(DEPTH_CONV ETA_CONV) THEN CONJ_TAC THENL
                 [sec_kept; fin_kept] in
    let sv = `s:armstate` in
    let pbody = snd(dest_abs p) in
    let c1,rbody = dest_conj pbody in
    let iks,pas = dest_conj c1 in
    let ik = rator iks and pa = rator pas in
    let ka,kl = dest_pair(rand(rand(rand(rator(rand pas))))) in
    let r = mk_abs(sv,rbody) in
    let pk = BETA_RULE(ISPECL [sp; ik; pa; ka; kl; r] S2N_L972SH_P_KEPT) in
    (SUBGOAL_THEN ptm ASSUME_TAC THENL
      [MATCH_MP_TAC pk THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; acc; rkept];
       ALL_TAC]) THEN
    (SUBGOAL_THEN qtm ASSUME_TAC THENL
      [GEN_TAC THEN MATCH_MP_TAC S2N_L972SH_Q_KEPT THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_ACCEPT_TAC; fin_kept];
       ALL_TAC]));;

(* PA of the contents of AWS-LC's region at the state sv, from PA m and the *)
(* closure of PA under the two digest frames                                 *)
let S2N_L972SH_PA_TAC sv =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let kaeq = find (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s)),_) ->
          c = `memory :> bytes(ka:int64,kl)` && s = sv
      | _ -> false) ths in
    let mc = rand(concl kaeq) in
    let ctxs = `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64)` in
    let is_hf t =
      try fst(dest_const t) = "s2n_l972sh_hframe" with Failure _ -> false in
    let is_cl1 th =
      is_forall(concl th) &&
      can (find_term ((=) `PA:num->bool`)) (concl th) &&
      can (find_term ((=) ctxs)) (concl th) in
    let is_cl2 th =
      is_forall(concl th) &&
      can (find_term ((=) `PA:num->bool`)) (concl th) &&
      can (find_term is_hf) (concl th) in
    let cl1 = find is_cl1 ths and cl2 = find is_cl2 ths in
    let frame_with ps x = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x';ps';_]) ->
          x' = x && ps' = ps
      | _ -> false) ths in
    let hframe_from x = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_l972sh_hframe",_),args) -> el 6 args = x
      | _ -> false) ths in
    let pa0 = find (fun th -> concl th = `(PA:num->bool) m`) ths in
    let fr1 = frame_with ctxs `m:num` in
    let m1 = rand(concl fr1) in
    let pa1 = MP (MP (SPECL [`m:num`; m1] cl1) fr1) pa0 in
    let fr2 = hframe_from m1 in
    let m2 = rand(concl fr2) in
    let pa2 = MP (MP (SPECL [m1; m2] cl2) fr2) pa1 in
    let pa3 = EQ_MP (AP_TERM `PA:num->bool` (SYM kaeq))
                (if m2 = mc then pa2
                 else failwith "S2N_L972SH_PA_TAC: m2 <> mc") in
    ASSUME_TAC pa3);;

(* the representation of the hashes in the contract's precondition at the   *)
(* state sv: unfold it and the hashes facts of the state                    *)
let S2N_L972SH_R_TAC =
  REWRITE_TAC[s2n_hfr_fin_hashes; s2n_hfr_bss1] THEN
  ASM_REWRITE_TAC[] THEN NO_TAC;;

let s2n_l972sh_sec_regions_str =
 ["word_add conn (word s2n_tls13_secret_extract)", "48";
  "word_add conn (word s2n_connection__secrets__extract_secret_type)", "4";
  "word_add conn (word s2n_tls13_secret_client_hs)", "48";
  "word_add conn (word s2n_tls13_secret_server_hs)", "48";
  "word_add conn (word s2n_connection__handshake__finished_len)", "1";
  "word_add conn (word s2n_connection__handshake__client_finished)", "48";
  "word_add conn (word s2n_connection__handshake__server_finished)", "48"];;

let S2N_L972SH_SEC_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let secth = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("s2n_tsu_secrets_gcc13_O2",_),args) -> last args = sv
      | _ -> false) asl) in
    let le48 = snd(find (fun (_,th) ->
      concl th = `EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <= 48`)
      asl) in
    let fr = MATCH_MP S2N_L972SH_SEC_FROZEN (CONJ le48 secth) in
    ASSUME_TAC fr THEN
    MAP_EVERY (fun ((a,n),vn) ->
      ABBREV_TAC (mk_eq(mk_var(vn,`:num`),
        vsubst [sv,`s:armstate`]
          (parse_term (Printf.sprintf
            "read (memory :> bytes(%s,%s)) (s:armstate)" a n)))))
      (zip s2n_l972sh_sec_regions_str
         ["vsa";"vsb";"vsc";"vsd";"vse";"vsf";"vsg"]));;

let S2N_L972SH_SEC_THAW_TAC sv =
  W(fun (asl,w) ->
    let fr = snd(find (fun (_,th) ->
      is_forall(concl th) && can (find_term ((=) `vsa:num`)) (concl th))
      asl) in
    let th1 = SPEC sv fr in
    let cons = rand(concl th1) in
    SUBGOAL_THEN cons ASSUME_TAC THENL
     [MP_TAC th1 THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC]);;

let S2N_L972SH_KSPRE_TAC sv =
  S2N_L972SH_IK_END_TAC sv THEN S2N_L972SH_PA_TAC sv THEN
  S2N_L972SH_SEC_THAW_TAC sv THEN
  W(fun (asl,w) ->
    let args = s2n_l972sh_contract_args asl in
    let p = el 6 args in
    let pt = rhs(concl(BETA_CONV(mk_comb(p,sv)))) in
    let cs = conjuncts pt in
    let rt = last cs in
    SUBGOAL_THEN rt ASSUME_TAC THENL [S2N_L972SH_R_TAC; ALL_TAC] THEN
    SUBGOAL_THEN pt ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]);;

let S2N_L972SH_ECALL th k =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_l972sh_ex, th)
   (S2N_L972SH_ILIST ["mode",`word 0:int32`; "fl",`cfl:int32`;
                  "sctx",`sioc:int64`;
                  "returnaddress",`read X30 s`] th) k;;

let S2N_L972SH_VE_TAC k =
  S2N_L972SH_PLAIN (S2N_L972SH_ECALL S2N_L972SH_EBV_THM) k;;

(* dev part 7: after the key schedule: Q r and the frozen representation *)
let S2N_L972SH_DPOST_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let qth = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("s2n_hfr_q",_),[_;_;_;s']) -> s' = sv
      | _ -> false) asl) in
    let th1 = REWRITE_RULE[s2n_hfr_q] qth in
    let qr,imp = CONJ_PAIR th1 in
    let fr = MATCH_MP S2N_L972SH_FIN_FROZEN imp in
    ASSUME_TAC qr THEN ASSUME_TAC fr THEN
    ABBREV_TAC (mk_eq(`vhd:num`, vsubst [sv,`s:armstate`]
                  `read (memory :> bytes(hs,496)) s`)) THEN
    ABBREV_TAC (mk_eq(`vkd:num`, vsubst [sv,`s:armstate`]
                  `read (memory :> bytes(ka,kl)) s`)));;

let S2N_L972SH_VD_TAC =
  S2N_L972SH_PLAIN (fun k ->
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_L972SH_SWIN_TAC 2048 `32` THEN S2N_L972SH_SWIN_TAC 2048 `n + 32` THEN
    S2N_L972SH_KSKEPT_TAC THEN
    S2N_L972SH_KSPRE_TAC sv THEN
    W(fun (asl,w) ->
      let args = s2n_l972sh_contract_args asl in
      S2N_L972SH_H_SUB_TAC_K (fun sv sv' -> ALL_TAC)
       (s2n_l972sh_ex, S2N_L972SH_DV_THM)
       (S2N_L972SH_ILIST ["mode",`word 0:int32`; "P",el 6 args; "Q",el 7 args;
                      "returnaddress",`read X30 s`] S2N_L972SH_DV_THM) k) THEN
    TRY S2N_L972SH_DPOST_TAC);;

(* the advance of the message number with its error: the corollary of the  *)
(* theorem of s2n_advance_message whose postcondition keeps the error code  *)
(* of the failure (the result -1 comes with S2N_ERR_NULL)                   *)
let S2N_L972SH_E3_GEN2 written =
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
               (read X0 s = word 0 \/
                read X0 s = word 0xffffffff /\
                read (memory :> bytes32(word_add tlsb
                       (word tls_s2n_errno))) s = word S2N_ERR_NULL)` in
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
  let cc = if written then s2n_l972sh_e3_cond else mk_neg s2n_l972sh_e3_cond in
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

let S2N_L972SH_E3B2 = S2N_L972SH_E3_GEN2 false;;

let S2N_L972SH_EB2_THM =
  let w = `(word_sub stackpointer (word 96):int64,96)` in
  S2N_L972SH_COROLLARY [] S2N_L972SH_E3B2
    [s2n_l972sh_wm,w] [s2n_l972sh_wb,w] [`sk:num`] [s2n_l972sh_sk_bound];;

let S2N_L972SH_EBR2_THM = S2N_L972SH_REBASE 2048 S2N_L972SH_EB2_THM;;

let S2N_L972SH_EBV2_THM = s2n_l972sh_fold S2N_L972SH_EBR2_THM;;

let S2N_L972SH_VE2_TAC k =
  S2N_L972SH_PLAIN (S2N_L972SH_ECALL S2N_L972SH_EBV2_THM) k;;

(* dev part 8: the ends of the paths *)
let S2N_L972SH_RFROZEN_TAC =
  W(fun (asl,w) ->
    let sE = rand w in
    FIRST_ASSUM(fun fr ->
      if is_forall(concl fr) &&
         can (find_term (fun t -> t = `vhd:num`)) (concl fr)
      then MP_TAC (SPEC sE fr) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; REWRITE_TAC[]]
      else NO_TAC));;

let S2N_L972SH_NEQ_CONTRA_TAC =
  W(fun (asl,w) ->
    let p = find (fun (_,th) -> match concl th with
        Comb(Const("~",_),e) ->
          is_eq e && exists (fun (_,t) -> concl t = e) asl
      | _ -> false) asl in
    let e = dest_neg(concl(snd p)) in
    let q = find (fun (_,t) -> concl t = e) asl in
    ACCEPT_TAC(CONTR w (MP (NOT_ELIM(snd p)) (snd q))));;

let S2N_L972SH_HFRQ_TAC =
  REWRITE_TAC[s2n_hfr_q] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    TRY DISCH_TAC THEN
    FIRST [S2N_L972SH_NEQ_CONTRA_TAC; S2N_L972SH_RFROZEN_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC]];;

(* ?m1. frame m ctxs m1 /\ (D1 \/ D2) *)
let S2N_L972SH_VEXISTS_TAC =
  W(fun (asl,w) ->
    let fr = find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x;ps;_]) ->
          x = `m:num` &&
          ps = `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64)`
      | _ -> false) asl in
    let m1 = rand(concl(snd fr)) in
    let heap = S2N_L972SH_HREPR_TAC in
    EXISTS_TAC m1 THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      (DISJ2_TAC THEN REPEAT CONJ_TAC THENL
        [heap; FIRST_ASSUM ACCEPT_TAC;
         W(fun (asl,w) ->
           let sE = rand(snd(dest_exists w)) in
           let qr = find (fun (_,th) -> match concl th with
               Comb(Comb(Var("Q",_),r),s) -> s = sE | _ -> false) asl in
           EXISTS_TAC (rand(rator(concl(snd qr)))) THEN
           S2N_L972SH_HFRQ_TAC)]) ORELSE
      (DISJ1_TAC THEN REPEAT CONJ_TAC THENL
        [W(fun (asl,w) ->
           let c1 = fst(dest_conj(snd(dest_exists w))) in
           let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,
                            rand(lhand c1)) in
           let mv = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = ka) asl))) in
           EXISTS_TAC mv THEN CONJ_TAC THENL
            [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM ACCEPT_TAC ORELSE
             MATCH_ACCEPT_TAC S2N_HANDSHAKE_HASHES_FRAME_REFL]);
         heap; FIRST_ASSUM ACCEPT_TAC])]);;


let S2N_L972SH_STOPS = ref [308; 1040; 1012; 1024];;
let s2n_l972sh_trace = ref false;;

let s2n_l972sh_pc_offset t =
  match t with
    Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
      when is_numeral n -> Some(dest_small_numeral n)
  | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
         Comb(Const("word",_),n))
      when is_numeral n -> Some(dest_small_numeral n)
  | _ -> None;;

let S2N_L972SH_RUN_TAC =
  let pcread = `read PC:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_L972SH_RUN_TAC: no current state" in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_L972SH_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_L972SH_RUN_TAC: no decoding" in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match s2n_l972sh_pc_offset
              (try value asl pcread s
               with Failure m ->
                 (Printf.printf "@@ RUN: no PC fact for s%d: %s\n%!" (k-1) m;
                  failwith m)) with
        None -> ALL_TAC gl
      | Some n ->
         ((if !s2n_l972sh_trace then
             Printf.printf "@@ RUN s%d pc %d\n%!" (k-1) (n - 436928));
          if mem (n - 436928) !S2N_L972SH_STOPS then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_L972SH_RUN_V0_TAC =
  S2N_L972SH_RUN_TAC
   (s2n_l972sh_ex,
    [layout "s2n_handshake_transcript_update", S2N_L972SH_VA_TAC;
     layout "s2n_stuffer_wipe", S2N_L972SH_VB_TAC;
     layout "s2n_tls13_secrets_update", S2N_L972SH_VC3_TAC;
     layout "s2n_tls13_key_schedule_update", S2N_L972SH_VD_TAC;
     layout "s2n_advance_message", S2N_L972SH_VE2_TAC]);;

(* the driver: after a run, resolve the branches on the results of the calls *)
(* (as S2N_L972SH_RUNALL_TAC does), and at the tests of the results of the *)
(* secrets and key schedule updates (the PCs 1012 and 1024): a result 0 goes *)
(* on through the test, anything else ends the path there (an exit of the   *)
(* label lemma)                                                              *)
let S2N_L972SH_RUNALL2_TAC run =
  let x0_zero_fact (asl,w) =
    let l = mk_comb(`read X0:armstate->int64`,rand w) in
    exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l &&
                          rand(concl th) = `word 0:int64`) asl in
  let rec go g =
    (TRY S2N_L972SH_CONTRA_TAC THEN run THEN
     W(fun (asl,w as g') ->
       let pcv = try Some(s2n_l972sh_pc g') with Failure _ -> None in
       match pcv with
         None -> ALL_TAC
       | Some pt ->
          if is_cond pt then
            S2N_L972SH_BRANCH_TAC THEN
            W(fun g'' ->
              if (try is_cond(s2n_l972sh_pc g'') with Failure _ -> false)
              then failwith "S2N_L972SH_RUNALL2_TAC: the PC is unresolved"
              else ALL_TAC) THEN go
          else
            (match s2n_l972sh_pc_offset pt with
               Some n when n = 436928 + 1012 || n = 436928 + 1024 ->
                 TRY S2N_L972SH_X0COND_TAC THEN
                 TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
                                   check s2n_l972sh_x0_disj)) THEN
                 W(fun g'' ->
                   if x0_zero_fact g'' then
                     (TRY S2N_L972SH_RESOLVE_IMP_TAC THEN
                      TRY S2N_L972SH_SEC_FREEZE_TAC THEN
                      TRY S2N_L972SH_F_FREEZE_TAC THEN
                      (let nm = fst(dest_var(rand(snd g''))) in
                       let k = (int_of_string(String.sub nm 1
                                 (String.length nm - 1))) + 1 in
                       ARM_STEPS_TAC s2n_l972sh_ex [k]) THEN go)
                   else ALL_TAC)
             | _ -> ALL_TAC))) g in
  go;;

(* ?m1. frame m ctxs m1 /\ (?r. s2n_hfr_q Q R r s): m1 from the frame fact   *)
(* of the state, r from the fact Q r s                                       *)
let S2N_L972SH_VEXISTS2_TAC =
  W(fun (asl,w) ->
    let fr = find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;x;ps;_]) ->
          x = `m:num` &&
          ps = `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64)`
      | _ -> false) asl in
    let m1 = rand(concl(snd fr)) in
    EXISTS_TAC m1 THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,w) ->
        let sE = rand(snd(dest_exists w)) in
        let qr = find (fun (_,th) -> match concl th with
            Comb(Comb(Var("Q",_),r),s) -> s = sE | _ -> false) asl in
        EXISTS_TAC (rand(rator(concl(snd qr)))) THEN
        S2N_L972SH_HFRQ_TAC)]);;

let S2N_L972SH_SEC_CLOSE_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_tsu_secrets_gcc13_O2",_),args) ->
        let sE = last args in
        let fr = snd(find (fun (_,th) ->
          is_forall(concl th) && can (find_term ((=) `vsa:num`)) (concl th))
          asl) in
        MP_TAC(SPEC sE fr) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC]
    | _ -> NO_TAC);;

let rec S2N_L972SH_VPOST_TAC g =
  (REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN REPEAT CONJ_TAC THEN
   FIRST
    [FIRST_ASSUM ACCEPT_TAC;
     S2N_L972SH_SEC_CLOSE_TAC;
     (DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);
     (DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC);
     (W(fun (asl,w) -> if is_exists w
                       then (S2N_L972SH_HREPR_TAC ORELSE
                         S2N_L972SH_VEXISTS2_TAC)
                       else NO_TAC));
     (DISCH_TAC THEN S2N_L972SH_CONTRA_TAC);
     (W(fun (asl,w) -> if is_imp w then DISCH_TAC THEN S2N_L972SH_VPOST_TAC
                       else NO_TAC));
     (REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_REPLICATE] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC);
     (W(fun (asl,w) ->
        if (try fst(dest_const(fst(strip_comb w))) = "s2n_hfr_q"
            with Failure _ -> false)
        then S2N_L972SH_HFRQ_TAC else NO_TAC));
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);
     (ASM_REWRITE_TAC[] THEN NO_TAC);
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE)]) g;;

(* the exit of the label lemma by the PC of the end state *)
(* the exit of the label lemma by the PC of the end state *)
let S2N_L972SH_EXIT_TAC =
  W(fun (asl,w) ->
    let sE = find (fun v -> type_of v = `:armstate`) (frees w) in
    let pct = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read PC:armstate->int64`,sE)) asl))) in
    match s2n_l972sh_pc_offset pct with
      Some n when n = 436928 + 308 -> DISJ1_TAC
    | Some n when n = 436928 + 1040 -> DISJ2_TAC THEN DISJ1_TAC
    | Some n when n = 436928 + 1012 || n = 436928 + 1024 ->
        DISJ2_TAC THEN DISJ2_TAC
    | _ -> failwith "S2N_L972SH_EXIT_TAC: unknown exit");;

let S2N_L972SH_VEND_TAC =
  TRY S2N_L972SH_UNHIDE_TAC THEN
  TRY(W(fun (asl,w) -> S2N_L972SH_QEND_TAC (rand w))) THEN
  W(fun (asl,w) -> S2N_L972SH_H_FINAL_STATE_TAC (rand w)) THEN
  S2N_L972SH_EXIT_TAC THEN S2N_L972SH_VPOST_TAC;;

let S2N_L972SH_LEAF_TAC =
  S2N_L972SH_HEAD_TAC THEN S2N_L972SH_TAIL_TAC THEN
  S2N_L972SH_RUNALL2_TAC S2N_L972SH_RUN_V0_TAC THEN S2N_L972SH_VEND_TAC;;

let S2N_L972SH_MAIN_TAC =
  S2N_L972SH_PRE_TAC THEN S2N_L972SH_SPLIT_TAC (fun name ->
    S2N_L972SH_LEAF_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_GLUE2 = prove
 (S2N_L972_GLUE2_STMT,
  S2N_L972SH_MAIN_TAC);;
