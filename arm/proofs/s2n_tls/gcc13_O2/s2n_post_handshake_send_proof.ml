(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_post_handshake_send_spec.ml: split on the     *)
(* NULL test and on the protocol version (above 33 or not). A NULL conn is   *)
(* the error report, a version up to 33 returns 0 after the frame is saved   *)
(* and restored. For TLS 1.3 the stack pointer is the bottom of the frame    *)
(* (WORD_FORALL_OFFSET_TAC 32), so that the region below the stack pointer   *)
(* of the four callees is part of the stack window of the statement, and the *)
(* frame of the goal ends with the regions ws of the callees, as the frames  *)
(* of utils/alloc_call.ml end with the owned regions. The four callees are   *)
(* called through their contracts (the tactics of utils/alloc_call.ml rebase *)
(* the frame at the call and carry the facts across it); each call is        *)
(* followed by a split of the two outcomes of the contract (a negative       *)
(* result, or a record view for which vw holds) and of the branch on the     *)
(* result, and each failure exit (result -1) is simulated to the return.     *)
(* The helpers of the frame and of the calls are copies of those of          *)
(* s2n_sendv_with_offset_impl_proof.ml (S2N_SVO_), with the prefix S2N_PSD_. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_POST_HANDSHAKE_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_post_handshake_send"; "plt_tls_get_addr"];;

let S2N_PSD_EXEC = S2N_POST_HANDSHAKE_SEND_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path and at the calls (copies of the helpers of *)
(* s2n_sendv_with_offset_impl_proof.ml): a frame that ends with the regions  *)
(* ws, its idempotence, the subsumption of the frames of the paths in it,    *)
(* the rebase at a call and the call of a contract with such a frame.        *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_SP_RESTORE = prove
 (`!(x:int64) k. word_add (word_sub x (word k)) (word k) = x`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_PSD_FRAME_SPLIT_CONV =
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

let S2N_PSD_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PSD_FRAME_SPLIT_CONV tm in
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


(* a region in the free part of a buffer is contained in the buffer *)
let S2N_PSD_CONTAINED_TAIL = prove
 (`!(a:int64) m n. m <= n ==> contained (word_add a (word m),n - m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `m + i:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let S2N_PSD_SUBSUMED_LEAF_TAC =
  let mem_gen norm ctac =
    (if norm then CONV_TAC S2N_STACK_ADDR_CONV else ALL_TAC) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN ctac in
  let mem_tac =
    mem_gen false (REWRITE_TAC[GSYM contained] THEN
                   (ALLOC_CONTAINED_TAC ORELSE
                    (MATCH_MP_TAC S2N_PSD_CONTAINED_TAIL THEN
                     FIRST_ASSUM ACCEPT_TAC))) ORELSE
    mem_gen true CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;
let S2N_PSD_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PSD_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* the idempotence of a frame without regions in a MAP list: standard *)
let S2N_PSD_CONCRETE_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let th = prove(mk_eq(mk_binop seq_armstate tm tm,tm),
                 MAYCHANGE_IDEMPOT_TAC) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_PSD_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = (try S2N_PSD_FRAME_IDEMPOT_RULE f with Failure _ ->
             S2N_PSD_CONCRETE_IDEMPOT_RULE f) in
    ALL_TAC);;

(* the frame at the end of a path (up to the post) *)
let S2N_PSD_FRAME_TAC =
  S2N_PSD_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    W(fun (asl,w) ->
      let fsv = rand w in
      let f = rator(rator fsv) and sb = rand(rator fsv) in
      let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
      let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
      let t = rator(rator(concl tr_th)) in
      let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                          S2N_PSD_SUBSUMED_TAC idem_th) in
      CONJ_TAC THENL
       [ALL_TAC;
        ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]));;
let S2N_PSD_FINAL_BIG =
  S2N_PSD_FRAME_TAC THEN REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC WORD_RULE);;

let S2N_PSD_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PSD_SUBSUMED_TAC idem_th) in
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

(* the call of a contract (or a lemma) whose frame has the regions ws, with
   the facts ths about the case rewritten into its theorem; the frame is
   rebased at the state after the call, and only then the cases of the
   postcondition are split (the rebase is done once, not once per case) *)
let S2N_PSD_MAPCALL2 name ilist0 k ths =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
  S2N_PSD_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (l,_) -> l = name) asl) in
    let value t =
      try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                            lhand(concl th) = t) asl)))
      with Failure _ -> t in
    let value t =
      let v = value t in
      try rhs(concl(REWRITE_CONV[S2N_PSD_SP_RESTORE] v))
      with Failure _ -> v in
    let th2 = SPECL (map value ilist) cth in
    let ant = lhand(concl th2) in
    SUBGOAL_THEN ant ASSUME_TAC THENL
     [REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE([MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
             MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
             MODIFIABLE_UPPER_SIMD_REGS] @ ths) (MP th2 (ASSUME ant)))) THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[S2N_PSD_SP_RESTORE] THEN
    FAIL_TAC "S2N_PSD_MAPCALL2: precondition";
    ALL_TAC] THEN
  X_GEN_TAC sv' THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psd_post") ASSUME_TAC) THEN
  S2N_PSD_REBASE_TAC sv sv' THEN
  ALLOC_CALL_UPDATE_TAC S2N_PSD_EXEC sv sv' THEN
  ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
  DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
  REMOVE_THEN "psd_post" STRIP_ASSUME_TAC;;



(* ------------------------------------------------------------------------- *)
(* The stack of the function: the region of the statement, (sp - m,m + 32)   *)
(* for the stack pointer sp of the calls, holds the frame (sp,32) and the    *)
(* window (sp - m,m) of the callees, which are apart from each other and     *)
(* from what the whole is apart from (as S2N_TKSU_STACK_FACTS of            *)
(* s2n_tls13_key_schedule_update_proof.ml, with the lists of both kinds).    *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_STACK_FACTS = prove
 (`!(sp:int64) n p l (nl:(int64#num)list) (ws:(int64#num)list).
     nonoverlapping (word_sub sp (word n),n + 32) (p,l) /\ ~(l = 0) /\
     ALL (nonoverlapping (word_sub sp (word n),n + 32)) nl /\
     ALL (nonoverlapping (word_sub sp (word n),n + 32)) ws
     ==> n + 32 <= 2 EXP 64 /\
         nonoverlapping (sp,32) (word_sub sp (word n),n) /\
         nonoverlapping (word_sub sp (word n),n) (p,l) /\
         ALL (nonoverlapping (word_sub sp (word n),n)) nl /\
         ALL (nonoverlapping (sp,32)) nl /\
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
                     (nl:(int64#num)list)`;
    UNDISCH_TAC `ALL (nonoverlapping (word_sub sp (word n),n + 32))
                     (ws:(int64#num)list)`] THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word n):int64,n + 32)` THEN
  ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, the     *)
(* condition HI after a CMP with 33 (for the byte, through the zero          *)
(* extension to 32 bits), the sign bit of a 32-bit result, the sign bit of   *)
(* the result of the arithmetic shift right by 31 and the number -1.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_PSD_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_PSD_HI8 = prove
 (`!x:byte.
     (&(val x) - &33:int = &(val(word_sub (word_zx x:int32) (word 33))) /\
      ~(val(word_sub (word_zx x:int32) (word 33)) = 0)) <=> 33 < val x`,
  GEN_TAC THEN MP_TAC(SPEC `word_zx (x:byte):int32` S2N_PSD_HI) THEN
  REWRITE_TAC[S2N_PSD_ZX]);;

let S2N_PSD_Z31 = prove
 (`!x:int64. val(word_zx x:int32) = 0 ==> ~bit 31 x`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN BITBLAST_TAC);;

let S2N_PSD_B31 = prove
 (`!x:int64. bit 31 (word_zx x:int32) <=> bit 31 x`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_PSD_ASRB = prove
 (`!x:int64.
     bit 31 (word_zx (word_zx (word_zx (word_ishr (word_zx x:int32) 31):int64)
                       :int32):int64) <=> bit 31 x`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_PSD_BIT31_NUM = prove
 (`bit 31 (word 4294967295:int64)`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the paths: the preserved registers (the frame of the goal  *)
(* has the regions ws, except in the path up to TLS 1.2), the simulation of  *)
(* the code, with the error report of a NULL conn (S2N_RUN_TAC), the         *)
(* introduction of the hypotheses and the facts about the stack.             *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_PRES_BIG =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20`;;

let S2N_PSD_PRES_SMALL =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20`;;

let S2N_PSD_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_PSD_EXEC;;

let S2N_PSD_RUN =
  S2N_RUN_TAC (S2N_PSD_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_PSD_CS [`pc:num`; `read X30 s`] k)]);;

(* the variables of the statement *)
let S2N_PSD_VARS_TAC =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `blocked:int64`; `ver:byte`;
    `cv1a:num`; `lwe:int64`; `cv1b:num`; `cv2a:num`; `act:int64`;
    `cv2b:num`; `cv3:num`; `osize:int32`; `orc:int32`; `owc:int32`;
    `vw:num->num->num->num->num->bool`; `ws:(int64#num)list`; `m:num`;
    `pc:num`; `returnaddress:int64`];;

(* the hypotheses of a path without the contracts of the callees *)
let S2N_PSD_INTRO_TAC rw =
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC rw THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* the facts about the stack for the regions nl that it is apart from *)
let S2N_PSD_FACTS_TAC nl =
  MP_TAC(SPECL [`stackpointer:int64`; `m:num`; `word pc:int64`;
                `libs2n_size:num`; nl; `ws:(int64#num)list`]
               S2N_PSD_STACK_FACTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; ARITH_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC;;

let S2N_PSD_NL =
  `[word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size]
   :(int64#num)list`;;

(* ------------------------------------------------------------------------- *)
(* A NULL conn: the error report, with the frame of the statement.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_NULL_TAC =
  WORD_FORALL_OFFSET_TAC 32 THEN REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  S2N_PSD_INTRO_TAC [ALL] THEN S2N_PSD_FACTS_TAC S2N_PSD_NL THEN
  S2N_PSD_PRES_BIG THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PSD_RUN THEN S2N_PSD_FINAL_BIG;;

(* ------------------------------------------------------------------------- *)
(* A version up to 33 (TLS 1.2): the result is 0.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_VERSION_TAC =
  S2N_PC_TAC [WORD_ZX_ZX_32_64; S2N_PSD_ZX] THEN S2N_PC_TAC [S2N_PSD_HI8];;

let S2N_PSD_LE33_TAC =
  WORD_FORALL_OFFSET_TAC 32 THEN REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  S2N_PSD_INTRO_TAC [ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_PSD_FACTS_TAC S2N_PSD_NL THEN
  S2N_PSD_PRES_SMALL THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_PSD_RUN THEN S2N_PSD_VERSION_TAC THEN S2N_PSD_RUN THEN
  S2N_PSD_FINAL_BIG;;

(* ------------------------------------------------------------------------- *)
(* A version above 33 (TLS 1.3). The contracts of the four callees, labelled *)
(* wr, ku, ns and sr (as in the statement, with the list of regions that the *)
(* window avoids expanded), and the values of the arguments of a contract:   *)
(* the pieces of the record view, the cursors and the size of the output     *)
(* stuffer at the state of the call (the call tactic replaces each by the    *)
(* value that the facts of the goal give).                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_ARGS =
  [`read (memory :> bytes(word_add conn (word 4),108)) s`;
   `read (memory :> bytes64(word_add conn
          (word s2n_connection__last_write_elapsed))) s`;
   `read (memory :> bytes(word_add conn (word 120),1632)) s`;
   `read (memory :> bytes(word_add conn (word 1912),168)) s`;
   `read (memory :> bytes64(word_add conn
          (word s2n_connection__active_application_bytes_consumed))) s`;
   `read (memory :> bytes(word_add conn (word 2088),16)) s`;
   `read (memory :> bytes(word_add conn (word 2112),2168)) s`;
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__out__blob__size))) s`;
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__out__read_cursor))) s`;
   `read (memory :> bytes32(word_add conn
          (word s2n_connection__out__write_cursor))) s`;
   `read X30 s`; `read SP s`];;

let S2N_PSD_INTRO13_TAC =
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let rec flat th =
      if is_conj(concl th) then flat(CONJUNCT1 th) @ flat(CONJUNCT2 th)
      else [th] in
    let head th =
      try fst(dest_const(fst(strip_comb(concl th)))) with Failure _ -> "" in
    let ths = flat th in
    let steps,others = partition
      (fun th -> head th = "s2n_psend_step_contract_gcc13_O2") ths in
    let tls = find (fun th -> head th = "tls_get_addr_contract") others in
    let unf th = REWRITE_RULE[s2n_psend_step_contract_gcc13_O2; APPEND] th in
    match steps with
      [wr; ku; ns; sr] ->
        S2N_TLS_CONTRACTS_TAC tls THEN
        LABEL_TAC "wr" (unf wr) THEN LABEL_TAC "ku" (unf ku) THEN
        LABEL_TAC "ns" (unf ns) THEN LABEL_TAC "sr" (unf sr) THEN
        MAP_EVERY ASSUME_TAC others
    | _ -> failwith "S2N_PSD_INTRO13_TAC") THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC];;

let S2N_PSD_NL13 =
  `[word(pc + libs2n_data),libs2n_data_size; ea,el; tlsb,libs2n_tls_size;
    conn,s2n_connection_size; blocked,4]:(int64#num)list`;;

let S2N_PSD_PREP13_TAC =
  WORD_FORALL_OFFSET_TAC 32 THEN REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  S2N_PSD_INTRO13_TAC THEN S2N_PSD_FACTS_TAC S2N_PSD_NL13 THEN
  S2N_PSD_PRES_BIG THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* ------------------------------------------------------------------------- *)
(* After a call: the result x0n (a ghost named by the state) and its 32-bit  *)
(* value in W0, as the code tests w0, not x0.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_GHOST_X0 k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let rd = mk_comb(`read X0:armstate->int64`,sv) in
  let xv = mk_var("x0n"^string_of_int k,`:int64`) in
  SUBGOAL_THEN (mk_exists(xv,mk_eq(rd,xv))) MP_TAC THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN xv (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th));;

let S2N_PSD_W k n =
  let sk = mk_var("s"^string_of_int k,`:armstate`) in
  let x = mk_comb(parse_term (Printf.sprintf "read X%d:armstate->int64" n),
                  sk)
  and w = mk_comb(parse_term (Printf.sprintf "read W%d:armstate->int32" n),
                  sk) in
  W(fun (asl,_) ->
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = x) asl))) in
    let tm = mk_eq(w,mk_comb(`word_zx:int64->int32`,v)) in
    SUBGOAL_THEN tm (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV
        (TRY_CONV WORD_REDUCE_CONV)) th)) THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[]; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The failure exits (result -1 in w0): the simulation to the return, and    *)
(* the postcondition, whose first disjunct holds (the number -1 has bit 31   *)
(* set), with the frame of the statement (the frames of the callees are      *)
(* rebased at each call).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_FAIL_FINAL =
  S2N_PSD_FRAME_TAC THEN REPEAT CONJ_TAC THEN
  ASM_REWRITE_TAC[S2N_PSD_BIT31_NUM] THEN TRY(CONV_TAC WORD_RULE);;

let S2N_PSD_FAIL_EXIT = S2N_PSD_RUN THEN S2N_PSD_FAIL_FINAL;;

(* ------------------------------------------------------------------------- *)
(* A call tested by cbnz w0 (write_records, nst_send): in the case of a      *)
(* result with bit 31 the branch is taken (W0 is not 0), in the case of a    *)
(* view it is taken or not by a case split on W0 = 0.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_CBNZ_CALL name k =
  let xv = mk_var("x0n"^string_of_int k,`:int64`) in
  let wz = mk_comb(`val:int32->num`,mk_comb(`word_zx:int64->int32`,xv)) in
  let t0 = mk_eq(wz,`0`) in
  S2N_PSD_MAPCALL2 name S2N_PSD_ARGS k [] THENL
   [S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN
    ARM_STEPS_TAC S2N_PSD_EXEC [k+1] THEN
    SUBGOAL_THEN (mk_neg t0) ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP S2N_PSD_Z31) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_PC_TAC [] THEN S2N_PSD_FAIL_EXIT;
    S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN
    ARM_STEPS_TAC S2N_PSD_EXEC [k+1] THEN
    ASM_CASES_TAC t0 THENL
     [S2N_PC_TAC [];
      S2N_PC_TAC [] THEN S2N_PSD_FAIL_EXIT]];;

(* ------------------------------------------------------------------------- *)
(* A call tested by tbnz w0,#31 (key_update_send).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_TBNZ_CALL name k =
  let xv = mk_var("x0n"^string_of_int k,`:int64`) in
  let b31 = mk_comb(`bit 31:int64->bool`,xv) in
  S2N_PSD_MAPCALL2 name S2N_PSD_ARGS k [] THENL
   [S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN
    ARM_STEPS_TAC S2N_PSD_EXEC [k+1] THEN
    S2N_PC_TAC [S2N_PSD_B31] THEN S2N_PSD_FAIL_EXIT;
    S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN
    ARM_STEPS_TAC S2N_PSD_EXEC [k+1] THEN
    ASM_CASES_TAC b31 THENL
     [S2N_PC_TAC [S2N_PSD_B31] THEN S2N_PSD_FAIL_EXIT;
      S2N_PC_TAC [S2N_PSD_B31]]];;

(* ------------------------------------------------------------------------- *)
(* The last call (s2n_stuffer_resize): the result is the sign of its result  *)
(* (asr w2,w0,#31), so that bit 31 of the result of the function is bit 31   *)
(* of the result of the callee; if it is not set the view of the callee is   *)
(* the one of the postcondition (the witnesses are read from the facts).     *)
(* ------------------------------------------------------------------------- *)

let S2N_PSD_WITNESSES =
  let rds = [`read (memory :> bytes(word_add conn (word 4),108)) s`;
             `read (memory :> bytes(word_add conn (word 120),1632)) s`;
             `read (memory :> bytes(word_add conn (word 1912),168)) s`;
             `read (memory :> bytes(word_add conn (word 2088),16)) s`;
             `read (memory :> bytes(word_add conn (word 2112),2168)) s`;
             `read (memory :> bytes32(word_add conn
               (word s2n_connection__out__read_cursor))) s`;
             `read (memory :> bytes32(word_add conn
               (word s2n_connection__out__write_cursor))) s`] in
  W(fun (asl,w) ->
    let sv = find (fun v -> type_of v = `:armstate`) (frees w) in
    let vals = map (fun t ->
      let t' = vsubst [sv,`s:armstate`] t in
      rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = t') asl)))) rds in
    MAP_EVERY EXISTS_TAC vals);;

let S2N_PSD_LAST_NEG =
  S2N_PSD_FRAME_TAC THEN REPEAT CONJ_TAC THEN
  ASM_REWRITE_TAC[S2N_PSD_ASRB] THEN TRY(CONV_TAC WORD_RULE);;

let S2N_PSD_LAST_POS =
  S2N_PSD_FRAME_TAC THEN REPEAT CONJ_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) THEN NO_TAC) THEN
  DISJ2_TAC THEN S2N_PSD_WITNESSES THEN ASM_REWRITE_TAC[];;

let S2N_PSD_LAST_CALL k =
  let xv = mk_var("x0n"^string_of_int k,`:int64`) in
  let b31 = mk_comb(`bit 31:int64->bool`,xv) in
  S2N_PSD_MAPCALL2 "sr" S2N_PSD_ARGS k [] THENL
   [S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN S2N_PSD_RUN THEN
    S2N_PSD_LAST_NEG;
    S2N_PSD_GHOST_X0 k THEN S2N_PSD_W k 0 THEN S2N_PSD_RUN THEN
    ASM_CASES_TAC b31 THENL [S2N_PSD_LAST_NEG; S2N_PSD_LAST_POS]];;

let S2N_PSD_RUN13 =
  S2N_RUN_TAC (S2N_PSD_EXEC,
   [layout "s2n_post_handshake_write_records",
    (fun k -> S2N_PSD_CBNZ_CALL "wr" k);
    layout "s2n_key_update_send",
    (fun k -> S2N_PSD_TBNZ_CALL "ku" k);
    layout "s2n_tls13_server_nst_send",
    (fun k -> S2N_PSD_CBNZ_CALL "ns" k);
    layout "s2n_stuffer_resize",
    (fun k -> S2N_PSD_LAST_CALL k)]);;

let S2N_PSD_TLS13_TAC =
  S2N_PSD_PREP13_TAC THEN S2N_PSD_RUN THEN S2N_PSD_VERSION_TAC THEN
  S2N_PSD_RUN13;;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_PSD_VARS_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_PSD_NULL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val (ver:byte) <= 33` THENL
   [SUBGOAL_THEN `~(33 < val (ver:byte))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_PSD_LE33_TAC;
    SUBGOAL_THEN `33 < val (ver:byte)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_PSD_TLS13_TAC]);;
