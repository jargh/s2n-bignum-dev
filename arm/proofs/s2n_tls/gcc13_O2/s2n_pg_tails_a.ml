(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tail I of s2n_pg_tails_spec.ml: the code of s2n_process_client_hello from *)
(* the label 0x516cc (the store of the curve of the client into the          *)
(* connection and the call of s2n_extension_list_process) to the return of   *)
(* the function.                                                             *)
(*                                                                           *)
(* The tail stores the curve at the offset 600 of the connection, calls the  *)
(* extension list processing for the ClientHello (its gen theorem, with the  *)
(* callbacks of the extension types as contracts), and returns -1 if the     *)
(* result is negative. Otherwise it continues at the label 0x516e4, the tail *)
(* H of s2n_pg_tails_b.ml, which is used as an assumed theorem: the goal of  *)
(* the success path is its application as a continuation of the state after  *)
(* the call (EVENTUALLY_REBASE), for which the proof builds the state at the *)
(* label: the atoms of H about the connection read from its bytes after the  *)
(* call, the atoms about the tables and the policy kept by the call (the     *)
(* predicates JT and JC of s2n_pg_tails_jinv.ml), the pure facts of H        *)
(* (S2N_PGG_H_PURE of s2n_pg_tails_lemmas.ml) and the ghosts of the          *)
(* postcondition of the function, introduced as abbreviations of the         *)
(* contents of the connection after the call. The heap is the model of the   *)
(* allocator, which neither the extension list nor H changes but for the 8   *)
(* bytes at the secret of the key share.                                     *)
(*                                                                           *)
(* The proof is one tactic, in the stages of the sections below: the prefix  *)
(* (the folds of the predicates JT and JC, the four instructions and the     *)
(* store, the facts for the call), the call, the error path (the result of   *)
(* the extension list is an error: the return of the code), and the success  *)
(* path.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_jinv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_lemmas.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_shortstr tm n =
  let s = String.concat " " (String.split_on_char (Char.chr 10)
                               (string_of_term tm)) in
  let s = String.concat " " (String.split_on_char ' ' s) in
  if String.length s > n then String.sub s 0 n else s;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the store of the curve into the connection (the number of the   *)
(* connection after the store is a splice of the number before it).          *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_PUT_SPLICE = prove
 (`!c n k l v. c < 2 EXP (8 * n) /\ k + l <= n
     ==> s2n_elp_put_gcc13_O2 c k l v =
         s2n_prch_splice_gcc13_O2 c 0 n [(k,l,v)]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_prch_splice_gcc13_O2; FST; SND;
              MULT_CLAUSES; EXP; DIV_1; SUB_0; ADD_CLAUSES] THEN
  SUBGOAL_THEN `c DIV 2 EXP (8 * (k + l)) < 2 EXP (8 * (n - (k + l)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    SUBGOAL_THEN `2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l))) =
                  2 EXP (8 * n)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC]);;

let S2N_PGI_VAL_BYTES64 = prove
 (`!(a:int64) s. val(read (memory :> bytes64 a) s) =
                 read (memory :> bytes(a,8)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGI_VAL64_LT = prove
 (`!x:int64. val x < 18446744073709551616`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGI_SPLICE600 = prove
 (`!(conn:int64) (c:num) (v:num) (s:armstate).
     c < 2 EXP (8 * 4280) /\ v < 18446744073709551616 /\
     read (memory :> bytes(conn,600)) s = s2n_elp_bytes_gcc13_O2 c 0 600 /\
     read (memory :> bytes(word_add conn (word 600),8)) s = v /\
     read (memory :> bytes(word_add conn (word 608),3672)) s =
     s2n_elp_bytes_gcc13_O2 c 608 3672
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_prch_splice_gcc13_O2 c 0 4280 [600,8,v]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conn:int64`; `4280`; `c:num`; `600`; `8`; `v:num`;
                 `s:armstate`] S2N_ERGA_SPLICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC;
           CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`c:num`; `4280`; `600`; `8`; `v:num`] S2N_PGI_PUT_SPLICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The extension list process theorem and its arguments at the call.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_ELP =
  S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_pgi_elp_ilist =
  map (fun v ->
    match fst(dest_var v) with
      "list_type" -> `word 0:int32`
    | "parsed" -> `word_add (conn:int64) (word 2808)`
    | "ins" -> `true`
    | "cc" -> `ccx:num`
    | "ma" -> `m:num`
    | "returnaddress" -> `read X30 s:int64`
    | "stackpointer" -> `read SP s:int64`
    | _ -> v) (fst(strip_forall(concl S2N_PGI_ELP)));;

(* ------------------------------------------------------------------------- *)
(* Tactics of the prefix: the memory facts of the entry that the call does   *)
(* not need are dropped, and the pure facts that the early stores do not     *)
(* need are hidden in one assumption during them.                            *)
(* ------------------------------------------------------------------------- *)

(* clear the atoms of the kept precondition that the folds and the later    *)
(* derivations replace (the memory facts about s0 that the call does not    *)
(* need): the simulation checks every memory fact at each store             *)
let s2n_pgi_needed_rhs =
  [`tga:int64`; `mmf:int64`; `msf:int64`; `word 0:byte`; `ev:num`; `xv:num`;
   `dv:num`; `m:num`; `cci:num`; `x29_init:int64`; `returnaddress:int64`;
   `x19_init:int64`; `x20_init:int64`; `pol:int64`];;

let S2N_PGI_CLEAR_TAC (st:term) : tactic = fun (asl,w) ->
  let mem_c = `memory` in
  let drop th =
    let c = concl th in
    can (find_term (fun u -> u = mem_c)) c && vfree_in st c &&
    not (is_eq c && mem (rand c) s2n_pgi_needed_rhs) in
  let n0 = length asl in
  let asl' = filter (fun (_,th) -> not (drop th)) asl in
  Printf.printf "CLEAR: %d -> %d assumptions\n%!" n0 (length asl');
  ALL_TAC (asl',w);;

(* hide the pure facts that the early stores do not need as one assumption  *)
(* T ==> p1 /\ ... /\ pk (the simulation does not rewrite with them)       *)
let S2N_PGI_HIDE_TAC (states:term list) (keep:term->bool) : tactic = fun
  (asl,w) ->
  let ms c = exists (fun st -> vfree_in st c) states in
  let (hid,kept) = partition (fun (_,th) ->
      let c = concl th in not (ms c) && not (keep c)) asl in
  if hid = [] then ALL_TAC (asl,w) else
  let hth = list_mk_conj (map (fun (_,th) -> concl th) hid) in
  let ith = DISCH `T` (end_itlist CONJ (map snd hid)) in
  Printf.printf "HIDE: %d facts hidden, %d remain\n%!" (length hid) (length
    kept);
  ASSUME_TAC ith (kept,w);;

let S2N_PGI_UNHIDE_TAC : tactic = fun (asl,w) ->
  let hs = filter (fun (_,th) -> let c = concl th in is_imp c && lhand c = `T`)
    asl in
  match hs with
    [] -> ALL_TAC (asl,w)
  | (_,th)::_ ->
      let asl' = filter (fun (_,t) -> concl t <> concl th) asl in
      let t0 = MP th TRUTH in
      MAP_EVERY ASSUME_TAC (CONJUNCTS t0) (asl',w);;

let s2n_pgi_keep_early c =
  (is_eq c && is_var(lhs c)) ||
  (match c with
     Comb(Comb(Const("nonoverlapping",_),_),_) -> vfree_in `conn:int64` c
   | _ -> false) ||
  (match c with
     Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) ->
       vfree_in `conn:int64` c
   | _ -> false);;

(* ------------------------------------------------------------------------- *)
(* Tactics of the memory kept by the store and by the call.                  *)
(* ------------------------------------------------------------------------- *)

(* stage 3: MEMKEPT, JT at s5, nz2808, the call of the extension list *)
let S2N_PGI_NODEF_TAC (tac:tactic) : tactic = fun (asl,w as g) ->
  let isdef th = let c = concl th in
    is_eq c && is_var(lhs c) &&
    mem (fst(dest_var(lhs c))) ["curve0";"pt";"ccx";"cci";"pol"] in
  let eqs = filter (fun (_,th) -> isdef th) asl in
  (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check isdef)) THEN tac THEN
   MAP_EVERY ASSUME_TAC (map snd eqs)) g;;

let S2N_PGI_FRAME_MEMKEPT_X (extra:tactic) : tactic =
  REWRITE_TAC[S2N_PGI_MEMKEPT] THEN
  X_GEN_TAC `rg0:int64` THEN X_GEN_TAC `rn0:num` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL_APPEND; ALL] th))) THEN
  extra THEN
  W(fun (asl,w) ->
    let s' = rand(lhs w) and s = rand(rhs w) and c = rand(rator(lhs w)) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(rel,x),y) -> x = s && y = s' && maychange_term rel
      | _ -> false) (map snd asl) in
    let rel = rator(rator(concl fh)) in
    let st = mk_var("s",`:armstate`) and st' = mk_var("s'",`:armstate`) in
    let gth = mk_forall(st,mk_forall(st',
      mk_imp(list_mk_comb(rel,[st;st']),
             mk_eq(list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st']),
                   list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st]))))) in
    (SUBGOAL_THEN gth (fun th -> ACCEPT_TAC(MP (SPECL [s;s'] th) fh)) THEN
     S2N_PGI_KEEP_FRAME_TAC));;

let s2n_pgi_conn600_extra : tactic =
  SUBGOAL_THEN `nonoverlapping (word_add (conn:int64) (word 600),8)
    (rg0:int64,rn0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_NOV_CONTAINED THEN EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `nonoverlapping (word_add (conn:int64)
    (word 600),8) (rg0:int64,rn0)`
                        then ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
                          th) else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of the extension list: the tactic of the call of the heap-aware  *)
(* theorem (a copy of the generic one that drops the memory facts about the  *)
(* state before the call and derives the memory kept by the call from its    *)
(* frame), and the facts about the regions of the call.                      *)
(* ------------------------------------------------------------------------- *)

(* the conjuncts !j. j < n ==> .. of a callee's precondition from the       *)
(* caller's assumption with the same quantifier (the lists of regions are   *)
(* expanded in the instance, and the callee's lists are shorter)            *)

let rec s2n_pgi_all_conjs th =
  if is_conj(concl th)
  then s2n_pgi_all_conjs(CONJUNCT1 th) @ s2n_pgi_all_conjs(CONJUNCT2 th)
  else [th];;

let S2N_PGI_QUANT_TAC : tactic =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_forall c &&
       (let (v,b) = dest_forall c in
        is_imp b && is_binary "<" (lhand b) && rand(lhand b) = `n:num` &&
        can (find_term (fun u -> u = `wo:num->num`)) b &&
        can (find_term (fun u -> u = `tys:num->int64`)) b)
    then
      (let th1 = MP (SPEC `j:num` th) (ASSUME `(j:num) < n`) in
       let ths = s2n_pgi_all_conjs (REWRITE_RULE[ALL] th1) in
       let isnov th = (match concl th with
           Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false) in
       let mths = map (REWRITE_RULE[NONOVERLAPPING_CLAUSES])
                    (filter isnov ths) in
       let nths = mapfilter (fun th ->
         let th' = CONV_RULE NUM_REDUCE_CONV th in
         if concl th' = concl th then failwith "same" else th') ths in
       MAP_EVERY ASSUME_TAC (ths @ mths @ nths))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; (ASM_REWRITE_TAC[] THEN NO_TAC);
         NONOVERLAPPING_TAC;
         (PRINT_GOAL_TAC THEN FAIL_TAC "PGI_QUANT")];;

let S2N_PGI_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_forall w then S2N_PGI_QUANT_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* the call tactic with timing and with the memory facts about the state    *)
(* before the call dropped before the update (only the registers and the    *)
(* saved words on the stack are needed after it)                            *)
let s2n_pgi_tm name (tac:tactic) : tactic = fun g ->
  let t0 = Sys.time() in
  let r = tac g in
  Printf.printf "PHASE %s %.1f\n%!" name (Sys.time() -. t0); r;;

let s2n_pgi_stack_rhs =
  [`x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
   `x20_init:int64`; `pol:int64`];;

let S2N_PGI_CLEAR_OLD_TAC (st:term) (st':term) : tactic = fun (asl,w) ->
  let drop th =
    let c = concl th in
    vfree_in st c && not (vfree_in st' c) && not (is_alloc_snapshot c) &&
    not (vfree_in `blocks:(int64#num)list` c) &&
    (can (find_term (fun u -> u = `memory`)) c ||
     s2n_pgi_has_c "S2N_PGI_JT" c || s2n_pgi_has_c "S2N_PGI_JC" c ||
     s2n_pgi_has_c "S2N_PGI_MEMKEPT" c) &&
    not (is_eq c && mem (rand c) s2n_pgi_stack_rhs) in
  let n0 = length asl in
  let asl' = filter (fun (_,th) -> not (drop th)) asl in
  Printf.printf "CLEAR_OLD: %d -> %d assumptions\n%!" n0 (length asl');
  ALL_TAC (asl',w);;

(* the frame of a call is subsumed by that of the function: as              *)
(* S2N_ERGA_SUBSUMED_LEAF_TAC with the unfolding of EX for the regions and  *)
(* the containments among the assumptions                                   *)
let S2N_PGI_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ALLOC_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN REWRITE_TAC[EX] THEN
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

let S2N_PGI_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PGI_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PGI_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PGI_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_PGI_SUB_GEN (hook:tactic) (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  let is_def th =
    let c = concl th in
    is_eq c && is_var(lhs c) &&
    mem (fst(dest_var(lhs c))) ["curve0";"pt";"ccx";"cci";"pol"] in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    s2n_pgi_tm "idempot" S2N_ERGA_IDEMPOT_TAC THEN
    s2n_pgi_tm "snapupd" (ALLOC_SNAPSHOT_UPDATE_TAC sv) THEN
    s2n_pgi_tm "instance" (W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (fun th -> not(is_contract th) && not(is_def th))
                    (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; VAL_WORD_0; ARITH;
                   fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ERGA_STACK_NORM_CONV) th1)))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    s2n_pgi_tm "side" (W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PGI_HSIDE_TAC; ALL_TAC]
      else ALL_TAC)) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN
    s2n_pgi_tm "pre" (CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC]) THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL (CONJUNCTS_THEN ORELSE_TCL
      CHOOSE_THEN) ASSUME_TAC) ASSUME_TAC) THEN
    s2n_pgi_tm "rebase" (S2N_PGI_ALLOC_REBASE_TAC sv sv') THEN
    s2n_pgi_tm "hook" hook THEN
    S2N_PGI_CLEAR_OLD_TAC sv sv' THEN
    s2n_pgi_tm "update" (ALLOC_CALL_UPDATE_TAC execth sv sv') THEN
    s2n_pgi_tm "snapshot" (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
      (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv')) THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    s2n_pgi_tm "discard" (DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))));;

(* the memory kept by the whole of the steps and the call of the extension  *)
(* list: MEMKEPT of the list of the frame of the call from the frames       *)
let S2N_PGI_MEMKEPT_TRANS = prove
 (`!l (s:armstate) (s':armstate) (s'':armstate).
     S2N_PGI_MEMKEPT l s s' /\ S2N_PGI_MEMKEPT l s' s''
     ==> S2N_PGI_MEMKEPT l s s''`,
  REWRITE_TAC[S2N_PGI_MEMKEPT] THEN MESON_TAC[]);;

let S2N_PGI_MEMKEPT_CONN = prove
 (`!(conn:int64) (w:int64#num) (ka:int64) kl (tlsb:int64)
   (regions:(int64#num)list)
    (s:armstate) (s':armstate).
     S2N_PGI_MEMKEPT [(conn,4280)] s s'
     ==> S2N_PGI_MEMKEPT (APPEND [w; (conn,4280); (ka,kl); (tlsb,36)] regions)
                         s s'`,
  REWRITE_TAC[S2N_PGI_MEMKEPT; ALL_APPEND; ALL] THEN MESON_TAC[]);;

let s2n_pgi_parsed_extra : tactic =
  SUBGOAL_THEN `nonoverlapping (word_add (conn:int64) (word 2808),704)
    (rg0:int64,rn0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_NOV_CONTAINED THEN EXISTS_TAC `(conn:int64,4280)` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `nonoverlapping (word_add (conn:int64)
    (word 2808),704) (rg0:int64,rn0)`
                        then ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
                          th) else NO_TAC);;

let s2n_pgi_lbt_tm = `APPEND [word_sub (stackpointer:int64) (word 65760),65760;
                              conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                             (regions:(int64#num)list)`;;

let s2n_pgi_call_hook (sv:term) (sv':term) : tactic =
  let mk t = subst [sv,`s5:armstate`; sv',`s6:armstate`] t in
  SUBGOAL_THEN (mk `S2N_PGI_MEMKEPT (APPEND [word_sub (stackpointer:int64)
    (word 65760),65760;
                              conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                             (regions:(int64#num)list)) s5 s6`) ASSUME_TAC
                               THENL
   [S2N_PGI_FRAME_MEMKEPT_X s2n_pgi_parsed_extra; ALL_TAC] THEN
  SUBGOAL_THEN (mk `S2N_PGI_MEMKEPT (APPEND [word_sub (stackpointer:int64)
    (word 65760),65760;
                              conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                             (regions:(int64#num)list)) s0 s5`) ASSUME_TAC
                               THENL
   [MATCH_MP_TAC S2N_PGI_MEMKEPT_CONN THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
     THEN
  SUBGOAL_THEN (mk `S2N_PGI_MEMKEPT (APPEND [word_sub (stackpointer:int64)
    (word 65760),65760;
                              conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                             (regions:(int64#num)list)) s0 s6`) ASSUME_TAC
                               THENL
   [MATCH_MP_TAC S2N_PGI_MEMKEPT_TRANS THEN EXISTS_TAC sv THEN CONJ_TAC THEN
     FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Tactics and definitions of the facts at the call.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_conn_cont =
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 600),8) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
     THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 2808),704) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
     THEN
  SUBGOAL_THEN `contained (conn:int64,4280) (conn,4280)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2; ALL_TAC] THEN
  SUBGOAL_THEN `contained (ka:int64,kl) (ka,kl)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2; ALL_TAC] THEN
  SUBGOAL_THEN `contained (tlsb:int64,36) (tlsb,36)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2; ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word 65760),65760)
    (word_sub stackpointer (word 65760),65760)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2; ALL_TAC];;

let S2N_PGI_EXPAND_PARSED : tactic =
  W(fun (asl,w) ->
    let pt = `word_add (conn:int64) (word 2808)` in
    let is_target c =
      (let (h,args) = strip_comb c in
       is_const h && mem (fst(dest_const h)) ["ALL";"ALLPAIRS"] &&
       can (find_term (fun u -> u =
         `nonoverlapping:int64#num->int64#num->bool`)) c &&
       can (find_term (fun u -> u = pt)) c) in
    let ths = mapfilter (fun (_,th) ->
      if is_target (concl th) then CONJUNCTS(REWRITE_RULE[ALL; ALLPAIRS] th)
      else failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat ths));;

let S2N_PGI_SNAP = new_definition
 `S2N_PGI_SNAP (blocks:(int64#num)list) (cont:int64#num->num) (s:armstate) <=>
    ALL (\b. read (memory :> bytes b) s = cont b) blocks`;;

(* ------------------------------------------------------------------------- *)
(* The error path of the call and the shared case split: the tactics of its  *)
(* postcondition.                                                            *)
(* ------------------------------------------------------------------------- *)

(* the witnesses of the success case of the call are chosen under their own  *)
(* names (the contents of the connection after the call are called ccw, as  *)
(* the existential of the postcondition of the callee names them c1, which  *)
(* is also a ghost of the postcondition of the function): STRIP_ASSUME_TAC  *)
(* with this rename; a renaming of the assumptions by INST would leave      *)
(* hypotheses with the old name in the theorem that the proof builds        *)
let rec s2n_pgi_choose_renamed : thm_tactic = fun th ->
  let c = concl th in
  if is_conj c then CONJUNCTS_THEN s2n_pgi_choose_renamed th
  else if is_exists c then
    let (v,_) = dest_exists c in
    let v' = if v = `c1:num` then `ccw:num` else v in
    X_CHOOSE_THEN v' s2n_pgi_choose_renamed th
  else STRIP_ASSUME_TAC th;;

let S2N_PGI_MONO =
  W(fun (asl,w) ->
     let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE (rator(rator w)) in
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_PGI_ALLOC_SUBSUMED_TAC idem_th]);;

let S2N_PGI_FLIP_EQS =
  W(fun (asl,_) ->
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      if is_eq c && is_var(lhand c) && type_of(lhand c) <> `:bool` &&
         not(vfree_in (lhand c) (rand c)) &&
         mem (fst(dest_var(lhand c))) ["pol"; "cci"; "ccx"; "pt"]
      then FIRST_X_ASSUM(fun t -> if t = th then ASSUME_TAC(SYM th)
                                  else NO_TAC)
      else ALL_TAC) asl);;

(* the snapshot of the blocks gives what the postcondition says of them *)
let S2N_PGI_KEPT_OF = prove
 (`!(blocks:(int64#num)list) cont (sec:int64) (s:armstate).
     ALL (\b. read (memory :> bytes b) s = cont b) blocks
     ==> S2N_CHV2_KEPT blocks cont sec s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_CHV2_KEPT] THEN
  SUBGOAL_THEN `!b. MEM b blocks ==> read (memory :> bytes b) (s:armstate) =
                                      cont b` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\b. read (memory :> bytes b) (s:armstate) = cont b)
                      blocks` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(sec:int64,k:num)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* The success path: the memory kept at the return of the call, and the      *)
(* ghost block of the postcondition of the function with the contents of the *)
(* connection after the call.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_MEMKEPT_PCEV = prove
 (`!l (s:armstate) (s':armstate).
     (MAYCHANGE [PC] ,, MAYCHANGE [events]) s s' ==> S2N_PGI_MEMKEPT l s s'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_PGI_FRAME_MEMKEPT_X ALL_TAC);;

let S2N_PGI_BYTES_LT = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 256 EXP l`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; S2N_PGG_256EXP] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x DIV 2 EXP (8 * k)`; `2 EXP (8 * l)`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN STRIP_TAC);;

(* the definitions of the ghosts, in the order of the ghost list *)
let s2n_pgi_defs () : (term*term) list =
  let ccw = `ccw:num` in
  List.map (fun g ->
    let nm = fst(dest_var g) in
    let r =
      if nm = "sn" then
        `bytelist_of_num 256 (s2n_elp_bytes_gcc13_O2 ccw 2128 256)`
      else if nm = "a_ss" then
        `list_of_seq (\i. word (s2n_elp_bytes_gcc13_O2 ccw (1156 + 2 * i)
          2):int16)
                     (s2n_elp_bytes_gcc13_O2 ccw 1412 1)`
      else if nm = "fem6" then
        `\t. word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8):int64`
      else if nm = "fwm6" then
        `\t. word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8):int64`
      else if mem nm ["r";"b";"cr"] then g
      else
        let e = find (fun e -> is_eq e && (rand e = g || lhand e = g))
                     s2n_pgg_inner in
        vsubst [ccw,`ccp:num`] (if rand e = g then lhand e else rand e) in
    (g,r)) s2n_pgg_ghost_vars;;

let s2n_pgi_abbrevs () =
  MAP_EVERY (fun (g,r) -> ABBREV_TAC (mk_eq(g,r)))
    (filter (fun (g,_) -> not(mem (fst(dest_var g))
      ["r";"b";"cr";"res_a";"res_v"]))
            (s2n_pgi_defs ()));;

(* res_a and res_v are defined by the results r, b and cr of the callbacks:  *)
(* they are abbreviated after the witnesses r0, b0 and cr0 of the block of   *)
(* the antecedent have been chosen, with the definitions in terms of them    *)
let s2n_pgi_rbc_inst =
  [`r0:num->int32`,`r:num->int32`; `b0:num->byte`,`b:num->byte`;
   `cr0:num->int32`,`cr:num->int32`];;

let s2n_pgi_abbrevs2 () =
  MAP_EVERY (fun (g,r) -> ABBREV_TAC (mk_eq(g,vsubst s2n_pgi_rbc_inst r)))
    (filter (fun (g,_) -> mem (fst(dest_var g)) ["res_a";"res_v"])
            (s2n_pgi_defs ()));;

(* the equations and facts of the inner block (all but the contracts and the *)
(* final conditional), with ccw for ccp                                      *)
let s2n_pgi_inner_facts () =
  map (vsubst [`ccw:num`,`ccp:num`]) (butlast(butlast s2n_pgg_inner));;

(* the facts of the inner block that do not mention the results r, b and cr *)
(* of the callbacks, and those that do (with the witnesses for them)         *)
let s2n_pgi_inner_split () =
  let (plain,withr) = partition (fun f ->
    not(exists (fun v -> mem v (frees f))
           [`r:num->int32`; `b:num->byte`; `cr:num->int32`]))
    (s2n_pgi_inner_facts ()) in
  (plain, map (vsubst s2n_pgi_rbc_inst) withr);;

(* the ghosts are unfolded by their defining equations (assumptions of the  *)
(* form expression = ghost made by ABBREV_TAC) *)
let s2n_pgi_unfold_ghosts : tactic =
  W(fun (asl,w) ->
    let gvs = s2n_pgg_ghost_vars in
    let eqs = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && is_var(rand c) && mem (rand c) gvs &&
         not(vfree_in (rand c) (lhand c))
      then SYM th else failwith "no") asl in
    REWRITE_TAC eqs);;

let s2n_pgi_eq_tac : tactic =
  s2n_pgi_unfold_ghosts THEN
  FIRST [
    (REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ] THEN NO_TAC);
    (MATCH_MP_TAC NUM_OF_BYTELIST_OF_NUM_EQ THEN
     REWRITE_TAC[S2N_PGI_BYTES_LT] THEN NO_TAC);
    (REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
     ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN NO_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The pure facts of the tail H and the facts about the connection fields    *)
(* that the call keeps.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_ghosts35 = fst(chop_list 35 s2n_pgg_ghost_vars);;

let s2n_pgi_hp_vs = fst(strip_forall(concl S2N_PGG_H_PURE));;

let s2n_pgi_hp_ilist = map (fun v -> if v = `ccp:num` then `ccw:num`
                              else if v = `r:num->int32` then `r0:num->int32`
                              else if v = `b:num->byte` then `b0:num->byte`
                              else if v = `cr:num->int32` then `cr0:num->int32`
                                else v) s2n_pgi_hp_vs;;

let S2N_PGI_SPLICE1_BEFORE = prove
 (`!c a l v n q k. q + k <= a
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c 0 n [(a,l,v)]) q k
       = s2n_elp_bytes_gcc13_O2 c q k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND; s2n_elp_bytes_gcc13_O2;
              MULT_CLAUSES; SUB_0; EXP; DIV_1; ADD_CLAUSES] THEN
  MP_TAC(SPECL [`c MOD 2 EXP (8 * a)`;
    `v MOD 2 EXP (8 * l) + 2 EXP (8 * l) *
       ((c DIV 2 EXP (8 * (a + l))) MOD 2 EXP (8 * (n - (a + l))))`;
    `8 * a`; `8 * q`; `8 * k`] S2N_PGG_LOW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_PGG_MODDIV THEN ASM_ARITH_TAC);;

let S2N_PGI_KEEPS_RANGE = prove
 (`!(L:(num#num)list) ccx ccw p l a b.
     s2n_erg_keeps_gcc13_O2 L ccx ccw /\ MEM (p,l) L /\
     p <= a /\ a + b <= p + l
     ==> s2n_elp_bytes_gcc13_O2 ccw a b = s2n_elp_bytes_gcc13_O2 ccx a b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccw p l =
                s2n_elp_bytes_gcc13_O2 ccx p l` ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_erg_keeps_gcc13_O2 (L:(num#num)list) ccx ccw` THEN
    REWRITE_TAC[s2n_erg_keeps_gcc13_O2; GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:num,l:num)`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV) th));
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. s2n_elp_bytes_gcc13_O2 x a b =
                    s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x p l)
                                           (a - p) b` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`x:num`; `p:num`; `l:num`; `a - p`; `b:num`]
                 S2N_PGG_BYTES_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `p + (a - p) = a` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(SPEC `ccw:num` th) THEN
                        ASSUME_TAC(SPEC `ccx:num` th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_PGI_CKF = prove
 (`!c0 cci ccx ccw sv v k l.
     (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,sv]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v] /\
     (k + l <= 162 \/ 164 <= k) /\ (k + l <= 600 \/ 608 <= k) /\
     k + l <= 4280 /\
     s2n_elp_bytes_gcc13_O2 ccw k l = s2n_elp_bytes_gcc13_O2 ccx k l
     ==> s2n_elp_bytes_gcc13_O2 ccw k l = s2n_elp_bytes_gcc13_O2 c0 k l`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccx k l =
                s2n_elp_bytes_gcc13_O2 cci k l` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `ccx:num`
                            then SUBST1_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC o check (fun th ->
      is_disj(concl th) &&
      can (find_term (fun u -> u = `600`)) (concl th))) THENL
     [MATCH_MP_TAC S2N_PGI_SPLICE1_BEFORE THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_PGG_SPLICE1_AFTER THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun u -> u = `c0:num`)) (concl th))) THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC o check (fun th ->
      is_disj(concl th) &&
      can (find_term (fun u -> u = `162`)) (concl th))) THENL
     [MP_TAC(SPECL [`c0:num`; `162`; `2`; `sv:num`; `4280`; `k:num`; `l:num`]
       S2N_PGI_SPLICE1_BEFORE) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`c0:num`; `162`; `2`; `sv:num`; `4280`; `k:num`; `l:num`]
        S2N_PGG_SPLICE1_AFTER) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The atoms of the connection at the return of the call (read from its      *)
(* bytes), and the instance of the tail H.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_READ_BYTELIST = prove
 (`!(a:int64) n s. read (memory :> bytelist (a,n)) s =
                   bytelist_of_num n (read (memory :> bytes (a,n)) s)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read]);;

let S2N_PGI_CURID_READ = prove
 (`!(ecnt:byte) (ecv:num->int64) (eids:num->int16) (x:int64) (s:armstate).
     (exists i. i < val ecnt /\ x = ecv i) /\
     (forall i. i < val ecnt ==> read (memory :> bytes16 (ecv i)) s = eids i)
     ==> read (memory :> bytes16 x) s = S2N_CHV2_CURID ecnt ecv eids x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_CURID] THEN
  MP_TAC(ISPECL [`\i. i < val (ecnt:byte) /\ (ecv:num->int64) i = x`;
                 `i:num`] SELECT_AX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) then
    MP_TAC(SPEC `@i. i < val (ecnt:byte) /\ (ecv:num->int64) i = x` th) else
      NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let (s2n_pgi_hvs,s2n_pgi_hb) = strip_forall S2N_PGG_TAIL_H_STMT;;

let (s2n_pgi_hante,s2n_pgi_hens) = dest_imp s2n_pgi_hb;;

let s2n_pgi_hpure = conjuncts s2n_pgi_hante;;

let s2n_pgi_hpre = (match strip_comb s2n_pgi_hens with (_,[_;p;_;_]) ->
  conjuncts (snd(dest_abs p)) | _ -> []);;

let s2n_pgi_hpre_conn = filter (fun t -> vfree_in `conn:int64` t && not (mem t
  s2n_pgg_kept)) s2n_pgi_hpre;;

let s2n_pgi_kconn = filter (fun t -> vfree_in `conn:int64` t) (filter (fun t ->
  mem t s2n_pgg_kept) s2n_pgi_hpre);;

let s2n_pgi_atom_km t =
  let l = lhs t in
  let c = rand(rator l) in
  let (nm,a) = (match c with Comb(Comb(Const(":>",_),_),Comb(Const(nm,_),a)) ->
    (nm,a)
                          | _ -> failwith "atom_km") in
  let addr_k a = if a = `conn:int64` then 0 else
    (match a with
       Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),n)) ->
         int_of_string(string_of_term n)
     | _ -> failwith "addr_k") in
  match nm with
    "bytes8" -> (addr_k a,1) | "bytes16" -> (addr_k a,2)
  | "bytes32" -> (addr_k a,4) | "bytes64" -> (addr_k a,8)
  | "bytes" | "bytelist" ->
      let (a',n) = dest_pair a in (addr_k a', int_of_string(string_of_term n))
  | _ -> failwith "atom_km";;

let s2n_pgi_simple_atoms = filter (fun t -> try ignore(s2n_pgi_atom_km t);
  is_eq t with Failure _ -> false) (s2n_pgi_hpre_conn @ s2n_pgi_kconn);;

let s2n_pgi_simple_atoms = filter (fun t -> not (rand t = `win0:num`))
  s2n_pgi_simple_atoms;;

let s2n_pgi_km_pairs = setify (map s2n_pgi_atom_km s2n_pgi_simple_atoms);;

let s2n_pgi_allkm = setify (s2n_pgi_km_pairs @
  [(1440,66);(1412,1);(616,8);(624,8);(632,8);(640,8)]);;

let s2n_pgi_sv_x = `(if val (sv0:byte) <= 33 then val sv0 else 33) + 256 * (if
  val sv0 <= 33 then val sv0 else 33)`;;

let s2n_pgi_v_x = `val (if (ecnt:byte) = word 0 then word 0:int64 else if
  exists i. i < val ecnt /\ (eids:num->int16) i = word 23 then word (pc +
  1017648) else (ecv:num->int64) 0)`;;

let s2n_pgi_ck_fields = [(8,8,3,80); (16,8,3,80); (92,4,89,72);
  (176,8,164,436);
   (1592,8,1588,12); (2032,4,2032,28); (3512,8,3477,643);
   (3520,4,3477,643); (3586,1,3477,643)];;

(* the equations with 616 + k normalized *)
let s2n_pgi_t616a = `616 + 8` and s2n_pgi_t616b = `616 + 16` and s2n_pgi_t616c
  = `616 + 24`;;

let s2n_pgi_with (cs:term list) (tac:thm list -> tactic) : tactic =
  W(fun (asl,_) -> tac (map (fun c -> snd(find (fun (_,th) -> concl th = c)
    asl)) cs));;

let s2n_pgi_specials = filter (fun t -> not (mem t s2n_pgi_simple_atoms) && not
  (t = `read X19 s = conn`) && not (rand t = `win0:num`)) (s2n_pgi_hpre_conn @
  s2n_pgi_kconn);;

let s2n_pgi_sp0 = List.nth s2n_pgi_specials 0 and sp1 = List.nth
  s2n_pgi_specials 1;;

let s2n_pgi_sp0_7 = subst [`s7:armstate`,`s:armstate`] s2n_pgi_sp0;;

let s2n_pgi_sp1_7 = subst [`s7:armstate`,`s:armstate`] sp1;;

let s2n_pgi_gp_dir t = FIRST_ASSUM(fun gpnz -> if concl gpnz = `~(gp:int64 =
  word 0)` then
    FIRST_ASSUM(fun th -> if concl th = mk_imp(concl gpnz, t) then ACCEPT_TAC
      (MP th gpnz) else NO_TAC)
  else NO_TAC);;

let s2n_pgi_curve_tac (p,d) =
  let pdisj = mk_disj(mk_eq(p,`word 0:int64`), mk_exists(`i:num`, mk_conj(`i <
    val (ecnt:byte)`, mk_eq(p, `(ecv:num->int64) i`)))) in
  let nzp = mk_neg(mk_eq(p,`word 0:int64`)) in
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = d &&
    is_comb(lhand(concl th)) && s2n_pgi_has_c "S2N_CHV2_CURID" (concl th)
                        then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_PGI_CURID_READ THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = pdisj then
       DISJ_CASES_THEN2 (fun h -> FIRST_ASSUM(fun nz -> if concl nz = nzp then
         CONTR_TAC (MP (NOT_ELIM nz) h) else NO_TAC)) ACCEPT_TAC th
     else NO_TAC);
    FIRST_ASSUM ACCEPT_TAC];;

(* the instance of tail H *)
let s2n_pgi_h_vars = fst(strip_forall(concl S2N_PGG_TAIL_H));;

let s2n_pgi_h_ilist = map (fun v ->
  let nm = fst(dest_var v) in
  if nm = "mk" then `m':num`
  else if nm = "win0" then `s2n_elp_bytes_gcc13_O2 ccw 1440 66`
  else if nm = "r" then `r0:num->int32` else if nm = "b" then `b0:num->byte`
  else if nm = "cr" then `cr0:num->int32` else v) s2n_pgi_h_vars;;

let s2n_pgi_h_inst = SPECL s2n_pgi_h_ilist S2N_PGG_TAIL_H;;

let (s2n_pgi_h_ante,s2n_pgi_h_ens) = dest_imp (concl s2n_pgi_h_inst);;

let s2n_pgi_h_pre = (match strip_comb s2n_pgi_h_ens with (_,[_;p;_;_]) ->
  conjuncts (snd(dest_abs p)) | _ -> []);;

let s2n_pgi_h_post = (match strip_comb s2n_pgi_h_ens with (_,[_;_;q;_]) -> q |
  _ -> failwith "h_post");;

let s2n_pgi_h_frame = (match strip_comb s2n_pgi_h_ens with (_,[_;_;_;f]) -> f |
  _ -> failwith "h_frame");;

(* ------------------------------------------------------------------------- *)
(* The remaining atoms of H (the policy, the effective values, the           *)
(* certificate compatibility).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_SCA_DATA_NORM = prove
 (`!pc n suites (av:byte) cs csv svv fs fc ciph rafn cifn s.
     ~(av = word 30)
     ==> (s2n_sca_data_gcc13_O2 pc n suites av cs csv svv fs fc ciph rafn cifn
       s <=>
          s2n_sca_data_gcc13_O2 pc n suites (word 0) cs csv svv fs fc ciph rafn
            cifn s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_sca_data_gcc13_O2; s2n_sca_eff_gcc13_O2;
    s2n_sca_effv_gcc13_O2] THEN
  ASM_REWRITE_TAC[S2N_PGG_NE30_0]);;

let s2n_pgi_h7 t = subst [`s7:armstate`,`s:armstate`] t;;

let s2n_pgi_atom_tac_pol i = (SUBGOAL_THEN (s2n_pgi_h7 (List.nth s2n_pgi_h_pre
  i)) ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `pol:int64`
    then REWRITE_TAC[SYM th] else NO_TAC) THEN
   FIRST_ASSUM ACCEPT_TAC; ALL_TAC]);;

let s2n_pgi_norm_av0 = (let ne = ASSUME `~(av0:byte = word 30)` in
                let th = MP (SPEC `av0:byte` S2N_PGG_EFF_NORM) ne in [CONJUNCT1
                  th; CONJUNCT2 th]);;

let s2n_pgi_norm_00 = (let th = MP (SPEC `word 0:byte` S2N_PGG_EFF_NORM)
  S2N_PGG_NE30_0 in [CONJUNCT1 th; CONJUNCT2 th]);;

let s2n_pgi_eff_atom i = (SUBGOAL_THEN (s2n_pgi_h7 (List.nth s2n_pgi_h_pre i))
  ASSUME_TAC THENL
  [REWRITE_TAC s2n_pgi_norm_av0 THEN
   FIRST_ASSUM(fun th -> if s2n_pgi_has_c "s2n_sca_eff_gcc13_O2" (concl th) ||
     s2n_pgi_has_c "s2n_sca_effv_gcc13_O2" (concl th)
                         then ACCEPT_TAC (REWRITE_RULE s2n_pgi_norm_00 th) else
                           NO_TAC);
   ALL_TAC]);;

let s2n_pgi_use_forall : tactic = fun (asl,w as g) ->
  tryfind (fun (_,th) ->
    let c = concl th in
    if is_forall c && String.length (string_of_term c) < 600 then
      (let th1 = SPEC `i:num` th in
       let rec peel t = let c = concl t in
         if is_imp c then
           let a = lhand c in
           let ha = snd(find (fun (_,x) -> concl x = a) asl) in
           peel (MP t ha)
         else t in
       ACCEPT_TAC (peel th1) g)
    else failwith "no") asl;;

let s2n_pgi_unguard_by (c:term) : tactic =
  FIRST_ASSUM(fun ch -> if concl ch = c then
    W(fun (asl,_) -> MAP_EVERY (fun (_,th) ->
      if is_imp(concl th) && lhand(concl th) = c && vfree_in `s7:armstate`
        (concl th)
      then ASSUME_TAC (MP th ch) else ALL_TAC) asl)
  else NO_TAC);;

let s2n_pgi_cond65 = `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`;;

let s2n_pgi_nz_prefs = `~(a_prefs:int64 = word 0)`;;

let s2n_pgi_use_forall_v (v:term) : tactic = fun (asl,w as g) ->
  tryfind (fun (_,th) ->
    let c = concl th in
    if is_forall c && String.length (string_of_term c) < 700 then
      (let th1 = SPEC v th in
       let rec prove_ante a =
         if is_conj a then CONJ (prove_ante (lhand a)) (prove_ante (rand a))
         else snd(find (fun (_,x) -> concl x = a) asl) in
       let rec peel t = let c = concl t in
         if is_imp c then peel (MP t (prove_ante (lhand c))) else t in
       ACCEPT_TAC (peel th1) g)
    else failwith "no") asl;;

let s2n_pgi_compat_term = `s2n_compatible_cert_gcc13_O2 fex6 fwc6
  ((fem6:num->int64) t) ((fwm6:num->int64) t) ((dc:num->int64) t)`;;

(* ------------------------------------------------------------------------- *)
(* Containments of the regions of H in those of the function.                *)
(* ------------------------------------------------------------------------- *)

(* containments of the windows of the stack *)
let S2N_PGI_VAL_SUB = prove
 (`!sp:int64 k. k <= val sp ==> val(word_sub sp (word k)) = val sp - k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_REWRITE_TAC[]);;

let S2N_PGI_CONT_WIN = prove
 (`!k sp:int64. k <= 65760 /\ 65760 <= val sp
      ==> contained (word_sub sp (word k),k) (word_sub sp (word 65760),65760)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[contained; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word_sub sp (word k):int64) = val sp - k` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_VAL_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub sp (word 65760):int64) = val sp - 65760`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_VAL_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONTAINED_TAC);;

let S2N_PGI_CONT_FRAME = prove
 (`!(sp:int64) a m. a + m <= 64 /\ 0 < m /\ val sp + 64 <= 2 EXP 64
     ==> contained (word_add sp (word a),m) (sp,64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[contained; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word_add sp (word a):int64) = val sp + a` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_PGT_VAL_ADD_SMALL THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC);;

(* the containments of the regions of the frame of H in those of the frame
   of the function *)
let s2n_pgi_cont_facts =
  [`contained (word_sub (stackpointer:int64) (word 4880),4880) (word_sub
    stackpointer (word 65760),65760)`,
     (MP_TAC(SPECL [`4880`; `stackpointer:int64`] S2N_PGI_CONT_WIN) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC]);
   `contained (word_add (stackpointer:int64) (word 40),2) (stackpointer,64)`,
     (MP_TAC(SPECL [`stackpointer:int64`; `40`; `2`] S2N_PGI_CONT_FRAME) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM
        ACCEPT_TAC]; DISCH_THEN ACCEPT_TAC]);
   `contained (conn:int64,4) (conn,4280)`, (MATCH_MP_TAC
     S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC);
   `contained (sec:int64,8) (sec,8)`, MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2]
     @
  map (fun (k,n) ->
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
        mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`, `conn:int64`),
          mk_comb(`word:num->int64`, mk_small_numeral k)),
          mk_small_numeral n)),
        `(conn:int64,4280)`),
     (MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV)))
   [(600,8); (664,16); (752,8); (904,8); (1416,24); (1857,1); (2028,4);
    (2060,4); (4120,4); (1440,66)];;

(* ------------------------------------------------------------------------- *)
(* The application of the tail H as a continuation of the state at the       *)
(* return of the call.                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_hstep (post_tac:tactic) : tactic = fun (asl,w as gl) ->
  let (step,sp,q,f,sb) = goal_frame_of w in
  let svar = `s7:armstate` in
  let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
  let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; svar]
    EVENTUALLY_REBASE) in
  (MATCH_MP_TAC lth THEN
   CONJ_TAC THENL [S2N_PGI_MONO; ALL_TAC] THEN
   CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
   MP_TAC s2n_pgi_h_inst THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
            (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM
              ACCEPT_TAC);
            W(fun (asl,w) -> Printf.printf "FAILPURE: %s\n%!" (s2n_pgi_shortstr
              w 400); FAIL_TAC "H pure")];
     ALL_TAC] THEN
   REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC svar) THEN
   ANTS_TAC THENL
    [BETA_TAC THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            W(fun (asl,w) -> Printf.printf "FAILPRE: %s\n%!" (s2n_pgi_shortstr
              w 400); FAIL_TAC "H pre")];
     ALL_TAC] THEN
   MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
   X_GEN_TAC `s':armstate` THEN BETA_TAC THEN
   DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
   post_tac) gl;;

(* ------------------------------------------------------------------------- *)
(* The heap after H: the 8 bytes at the secret (inside the live block of 952 *)
(* bytes) are the only region of the allocator that H writes.                *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_NOV_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_PGI_PAIRWISE_MEM = prove
 (`!(R:A->A->bool) l x y. PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y)
                          ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM];
    X_GEN_TAC `x:A` THEN X_GEN_TAC `y:A` THEN
    REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC
      "h2"))
      (CONJUNCTS_THEN2 (LABEL_TAC "h3")
        (CONJUNCTS_THEN2 (LABEL_TAC "h4") (LABEL_TAC "h5")))) THEN
    REMOVE_THEN "h3" (DISJ_CASES_THEN2 (LABEL_TAC "hx") (LABEL_TAC "hx'"))
      THENL
     [REMOVE_THEN "h4" (DISJ_CASES_THEN2 (LABEL_TAC "hy") (LABEL_TAC "hy'"))
      THENL
       [REMOVE_THEN "h5" MP_TAC THEN ASM_REWRITE_TAC[];
        DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "h1" (fun th -> MATCH_MP_TAC th) THEN ASM_REWRITE_TAC[]];
      REMOVE_THEN "h4" (DISJ_CASES_THEN2 (LABEL_TAC "hy") (LABEL_TAC "hy'"))
      THENL
       [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "h1" (fun th -> MATCH_MP_TAC th) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
        ASM_REWRITE_TAC[]]]]);;

let S2N_PGI_LH_APART = prove
 (`!(X:int64#num) (sec:int64) regions (lH:(int64#num)list).
     nonoverlapping X (sec,8) /\ EX (contained X) regions
     ==> ALL (\y. y = (sec,8) \/ ALL (nonoverlapping y) regions) lH
     ==> ALL (nonoverlapping X) lH`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`lH:(int64#num)list`,`lH:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) then
       DISJ_CASES_THEN2 (fun h -> ASM_REWRITE_TAC[h])
         (fun h -> MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
                   EXISTS_TAC `regions:(int64#num)list` THEN
                   ASM_REWRITE_TAC[h]) th
     else NO_TAC);
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a region apart from the block (sec,952) is apart from its first 8 bytes *)
let S2N_PGI_SEC8_FROM952 = prove
 (`!(b:int64#num) (sec:int64).
     nonoverlapping b (sec,952) ==> nonoverlapping b (sec,8)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[S2N_PGI_NOV_SYM] THEN
  MATCH_MP_TAC S2N_PGI_NOV_CONTAINED THEN EXISTS_TAC `(sec:int64,952)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC;
    ONCE_REWRITE_TAC[S2N_PGI_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_PGI_EX_CONT_TRANS = prove
 (`!(x:int64#num) y (l:(int64#num)list).
     contained x y /\ EX (contained y) l ==> EX (contained x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PGG_EX_MEM] THEN STRIP_TAC THEN
  EXISTS_TAC `x':int64#num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PGI_CONTAINED_TRANS2 THEN EXISTS_TAC `y:int64#num` THEN
  ASM_REWRITE_TAC[]);;

(* a region apart from every live block is apart from the 8 bytes at sec *)
let S2N_PGI_SEC8_APART = prove
 (`!(X:int64#num) (sec:int64) l.
     MEM (sec,952) l /\ ALL (nonoverlapping X) l
     ==> nonoverlapping X (sec,8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PGI_SEC8_FROM952 THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),_) -> true | _ -> false)) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(sec:int64,952)`) THEN ASM_REWRITE_TAC[]);;

(* the regions of the memory components of a frame *)
let rec s2n_pgi_frame_regions (fr:term) : term list =
  match fr with
    Comb(Comb(Const(",,",_),a),b) -> s2n_pgi_frame_regions a @
      s2n_pgi_frame_regions b
  | Comb(Const("MAYCHANGE",_),l) when is_list l ->
      (let els = dest_list l in
       if forall (fun e -> match e with
              Comb(Comb(Const(":>",_),Const("memory",_)),
                   Comb(Const("bytes",_),_)) -> true
            | _ -> false) els
       then map (fun e -> rand(rand e)) els else [])
  | _ -> [];;

let s2n_pgi_lH = s2n_pgi_frame_regions s2n_pgi_h_frame;;

let s2n_pgi_lH_term = mk_list(s2n_pgi_lH,`:int64#num`);;

let s2n_pgi_hfm_stmt = mk_forall(`s:armstate`,mk_forall(`s':armstate`,
   mk_imp(mk_comb(mk_comb(s2n_pgi_h_frame,`s:armstate`),`s':armstate`),
          list_mk_comb(`S2N_PGI_MEMKEPT`,
                  [s2n_pgi_lH_term; `s:armstate`; `s':armstate`]))));;

let S2N_PGI_H_FRAME_MEMKEPT = prove(s2n_pgi_hfm_stmt,
  REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_PGI_FRAME_MEMKEPT_X ALL_TAC);;

let S2N_PGI_HEAP_SEC = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) blocks
    (cont:int64#num->num) (sec:int64) (lH:(int64#num)list) s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\b. read (memory :> bytes b) s = cont b) blocks /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     MEM (sec,952) blocks /\
     S2N_PGI_MEMKEPT lH s s' /\
     ALL (\y. y = (sec,8) \/ ALL (nonoverlapping y) regions) lH
     ==> heap_repr h s' /\ S2N_CHV2_KEPT blocks cont sec s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b:int64#num. MEM b blocks
                              ==> EX (contained b) (regions:(int64#num)list)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                   `s:armstate`; `blocks:(int64#num)list`]
                  S2N_ERGA_BLOCKS_CONTAINED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[GSYM ALL_MEM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b blocks
                              ==> read (memory :> bytes b) s = cont b`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,_)),_) ->
        ACCEPT_TAC(REWRITE_RULE[GSYM ALL_MEM] th)
    | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (sec:int64,952) (live (h:H))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `PAIRWISE nonoverlapping ((live:H->(int64#num)list) (h:H)) /\
    PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(REWRITE_RULE[allocator_model]
      (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
                live alloc free`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o
      CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:int64#num. MEM b blocks /\ ~(FST b = sec)
                              ==> nonoverlapping b (sec,8)` ASSUME_TAC THENL
   [X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_PGI_SEC8_FROM952 THEN
    MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                   `(live:H->(int64#num)list) (h:H)`; `b:int64#num`;
                   `(sec:int64,952)`] S2N_PGI_PAIRWISE_MEM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> MP_TAC(AP_TERM `FST:int64#num->int64` th)) THEN
      REWRITE_TAC[FST] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_PGI_NOV_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:num. MEM (sec:int64,k) blocks ==> k = 952` ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = 952` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(\(p:int64,m:num) (q:int64,n:num). ~(p = q))`;
                   `(live:H->(int64#num)list) (h:H)`; `(sec:int64,k:num)`;
                   `(sec:int64,952)`] S2N_PGI_PAIRWISE_MEM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add (sec:int64) (word 8),944) (sec,8)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (word_add (sec:int64) (word 8),944))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_EX_CONT_TRANS THEN EXISTS_TAC `(sec:int64,952)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM(fun th -> if concl th = `!b:int64#num. MEM b blocks
          ==> EX (contained b) (regions:(int64#num)list)`
        then FIRST_ASSUM(fun hm -> if concl hm = `MEM (sec:int64,952) blocks`
          then ACCEPT_TAC(MP (SPEC `(sec:int64,952)` th) hm) else NO_TAC)
        else NO_TAC)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X:int64#num. nonoverlapping X (sec,8) /\
                              EX (contained X) regions
                              ==> S2N_PGI_KEPT X s s'` ASSUME_TAC THENL
   [X_GEN_TAC `X:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `lH:(int64#num)list` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`X:int64#num`; `sec:int64`; `regions:(int64#num)list`;
                  `lH:(int64#num)list`] S2N_PGI_LH_APART) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[allocator_model]
      (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
                live alloc free`)))) THEN
    DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> if concl th = `!X:int64#num. nonoverlapping X (sec,8)
      /\
                              EX (contained X) regions
                              ==> S2N_PGI_KEPT X s s'` then
      MP_TAC(SPEC `(x:int64,1)` th) else NO_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGI_SEC8_APART THEN
      EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(MATCH_MP (el 3 (CONJUNCTS
      S2N_PGI_KEPT_READS)) th));
    ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_KEPT] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `S2N_PGI_KEPT (b:int64#num) s s'` MP_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `!X:int64#num. nonoverlapping X
       (sec,8) /\
                              EX (contained X) regions
                              ==> S2N_PGI_KEPT X s s'` then
        MP_TAC(SPEC `b:int64#num` th) else NO_TAC) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(fun th -> if concl th = `!b:int64#num. MEM b blocks
           /\ ~(FST b = sec)
                              ==> nonoverlapping b (sec,8)` then
            MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM(fun th -> if concl th = `!b:int64#num. MEM b blocks
                              ==> EX (contained b) (regions:(int64#num)list)`
                                then
            MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[]];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[S2N_PGI_KEPT] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> if concl th = `!b:int64#num. MEM b blocks
                              ==> read (memory :> bytes b) s = cont b` then
      MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if concl th = `!k:num. MEM (sec:int64,k) blocks ==> k
      = 952`
      then FIRST_ASSUM(fun hm -> if concl hm = `MEM (sec:int64,k:num) blocks`
        then SUBST_ALL_TAC(MP (SPEC `k:num` th) hm) else NO_TAC)
      else NO_TAC) THEN
    SUBGOAL_THEN `S2N_PGI_KEPT (word_add (sec:int64) (word 8),944) s s'`
      MP_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `!X:int64#num. nonoverlapping X
       (sec,8) /\
                              EX (contained X) regions
                              ==> S2N_PGI_KEPT X s s'` then
        MP_TAC(SPEC `(word_add (sec:int64) (word 8),944)` th) else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[S2N_PGI_KEPT; ARITH_RULE `952 - 8 = 944`] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> if concl th = `!b:int64#num. MEM b blocks
                              ==> read (memory :> bytes b) s = cont b` then
      FIRST_ASSUM(fun hm -> if concl hm = `MEM (sec:int64,952) blocks` then
        SUBST1_TAC(SYM(MP (SPEC `(sec:int64,952)` th) hm)) else NO_TAC)
      else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
                READ_BYTES_DIV; ARITH_RULE `952 - 8 = 944`]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the success path: the memory kept by H, the heap, and the      *)
(* postcondition of the function.                                            *)
(* ------------------------------------------------------------------------- *)

(* the facts of the end state: the memory kept by the frame of H, the heap *)
let s2n_pgi_frame_h_fact : goal -> thm = fun (asl,_) -> snd(find (fun (_,th) ->
  is_frame_between `s7:armstate` `s':armstate` th) asl);;

let s2n_pgi_fold : tactic =
  W(fun (asl,_) ->
    let eqs = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && is_var(rand c) &&
         mem (fst(dest_var(rand c))) ["pol"; "cci"; "ccx"; "pt"] &&
         not(is_var(lhand c))
      then th else failwith "no") asl in
    REWRITE_TAC eqs);;

let s2n_pgi_kind_tac : tactic =
  W(fun (asl,_) ->
    let ne1 = snd(find (fun (_,th) -> concl th = `~(config:int64 = word 0)`)
      asl)
    and ne2 = snd(find (fun (_,th) -> concl th = `~(override:int64 = word 0
      /\ cpolicy:int64 = word 0)`) asl) in
    FIRST_ASSUM(fun th -> if s2n_pgi_has_c "s2n_sks_kind_gcc13_O2" (concl th)
      && is_eq(concl th)
                          then ACCEPT_TAC (REWRITE_RULE [EQF_INTRO ne1;
                            EQF_INTRO ne2] th)
                          else NO_TAC));;

let s2n_pgi_guard_tac : tactic =
  W(fun (asl,_) ->
    let nzc = snd(find (fun (_,th) -> concl th = `~(conn:int64 = word 0)`) asl)
    and nzs = snd(find (fun (_,th) -> concl th = `~(sec:int64 = word 0)`) asl)
      in
    FIRST_ASSUM(fun th -> let c = concl th in
      if is_imp c && lhand c = `~(conn:int64 = word 0) /\ ~(sec:int64 = word
        0)` &&
         s2n_pgi_has_c "s2n_kex_supported_callback_contract_gcc13_O2" c
      then ACCEPT_TAC (MP th (CONJ nzc nzs)) else NO_TAC));;

let s2n_pgi_sel_tac : tactic =
  W(fun (asl,_) ->
    let ne1 = snd(find (fun (_,th) -> concl th = `~(config:int64 = word 0)`)
      asl)
    and ne2 = snd(find (fun (_,th) -> concl th = `~(override:int64 = word 0
      /\ cpolicy:int64 = word 0)`) asl) in
    FIRST_ASSUM(fun th -> if is_cond(concl th) && s2n_pgi_has_c
      "s2n_prch_sel_ok_gcc13_O2" (concl th)
                          then ACCEPT_TAC (REWRITE_RULE [EQF_INTRO ne1;
                            EQF_INTRO ne2] th)
                          else NO_TAC));;

let s2n_pgi_ghost_wits = map (fun g -> if g = `r:num->int32` then
  `r0:num->int32`
                                else if g = `b:num->byte` then `b0:num->byte`
                                else if g = `cr:num->int32` then
                                  `cr0:num->int32` else g) s2n_pgg_ghost_vars;;


(* ------------------------------------------------------------------------- *)
(* The stages of the proof, one tactic for each step.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Prefix: the entry, the folds, the four instructions and the store.        *)
(* ------------------------------------------------------------------------- *)

(* Introduce the variables and the facts of the antecedent. *)
let S2N_PGI_P_INTRO : tactic =
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
    THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* The invariance lemma of the table atoms at the variables of the
   statement. *)
let S2N_PGI_P_JTINV : tactic =
  MP_TAC(SPECL s2n_pgi_ivs S2N_PGI_JTINV) THEN ANTS_TAC THENL [REPEAT CONJ_TAC
    THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* The invariance lemma of the atoms of H at the variables of the
   statement. *)
let S2N_PGI_P_JCINV : tactic =
  MP_TAC(SPECL s2n_pgi_ivs S2N_PGI_JCINV) THEN ANTS_TAC THENL [REPEAT CONJ_TAC
    THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* Expand the lists of separation facts into single facts. *)
let S2N_PGI_P_EXPAND : tactic =
  S2N_PGT_EXPAND_COPIES THEN S2N_PGI_EXPAND_ALL;;

(* The initial state s0 of the symbolic execution. *)
let S2N_PGI_P_INIT : tactic =
  ENSURES_INIT_TAC "s0";;

(* The facts about the image in the form that the loads use. *)
let S2N_PGI_P_PCREL : tactic =
  S2N_PCREL_MEMORY_TAC;;

(* The snapshot of the live blocks of the allocator at s0. *)
let S2N_PGI_P_SNAP0 : tactic =
  S2N_ERGA_SNAP0_TAC;;

(* Fold the table atoms at s0 into the predicate JT. *)
let S2N_PGI_P_FOLDJT : tactic =
  SUBGOAL_THEN (s2n_pgi_jt `s0:armstate`) ASSUME_TAC THENL
    [REWRITE_TAC[S2N_PGI_JT] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* Fold the atoms of H at s0 into the predicate JC. *)
let S2N_PGI_P_FOLDJC : tactic =
  SUBGOAL_THEN (s2n_pgi_jc `s0:armstate`) ASSUME_TAC THENL
    [REWRITE_TAC[S2N_PGI_JC] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* Drop the memory facts about s0 that the folds replace. *)
let S2N_PGI_P_CLEAR : tactic =
  S2N_PGI_CLEAR_TAC `s0:armstate`;;

(* Hide the pure facts that the stores do not need. *)
let S2N_PGI_P_HIDE : tactic =
  S2N_PGI_HIDE_TAC [`s0:armstate`] s2n_pgi_keep_early;;

(* The bytes of the connection on both sides of the stored curve. *)
let S2N_PGI_P_GAPS : tactic =
  SUBGOAL_THEN `cci < 2 EXP (8 * 4280)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `cci:num`; `s0:armstate`]
     S2N_ERGA_READ_BOUND) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(conn,600)) s0 = s2n_elp_bytes_gcc13_O2
    cci 0 600` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `cci:num`; `0`; `600`; `s0:armstate`]
     S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; REWRITE_TAC[WORD_ADD_0]];
      ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 608),3672)) s0 =
    s2n_elp_bytes_gcc13_O2 cci 608 3672` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `4280`; `cci:num`; `608`; `3672`;
     `s0:armstate`] S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; REWRITE_TAC[]];
      ALL_TAC];;

(* The store of the curve and the three instructions that set the
   arguments. *)
let S2N_PGI_P_STEPS4 : tactic =
  ARM_STEPS_TAC S2N_PGT_EXEC (1--4);;

(* The connection after the store: a splice of the number before it. *)
let S2N_PGI_P_CCX : tactic =
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 600),8)) s4 = val
    (curve0:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM S2N_PGI_VAL_BYTES64] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(conn,4280)) s4 = ccx` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`conn:int64`; `cci:num`; `val (curve0:int64)`;
     `s4:armstate`] S2N_PGI_SPLICE600) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[S2N_PGI_VAL64_LT]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `ccx:num` then
      SUBST1_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `curve0:int64`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REFL_TAC;
    ALL_TAC];;

(* The call instruction. *)
let S2N_PGI_P_BL : tactic =
  ARM_STEPS_TAC S2N_PGT_EXEC [5];;

(* Restore the hidden pure facts. *)
let S2N_PGI_P_UNHIDE : tactic =
  S2N_PGI_UNHIDE_TAC;;

(* The store keeps all the memory but the 8 bytes at conn + 600. *)
let S2N_PGI_P_MEMKEPT : tactic =
  SUBGOAL_THEN `S2N_PGI_MEMKEPT [(conn:int64,4280)] s0 s5` ASSUME_TAC THENL
   [S2N_PGI_FRAME_MEMKEPT_X s2n_pgi_conn600_extra; ALL_TAC];;

(* The table atoms hold after the store. *)
let S2N_PGI_P_JT5 : tactic =
  SUBGOAL_THEN (s2n_pgi_jt `s5:armstate`) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) && s2n_pgi_has_c "S2N_PGI_JT"
     (concl th)
                          then MATCH_MP_TAC (SPECL
                            [`s0:armstate`;`s5:armstate`] th) THEN CONJ_TAC
                            THEN FIRST_ASSUM ACCEPT_TAC
                          else NO_TAC);
    ALL_TAC];;

(* The address conn + 2808 of the parsed extensions is not NULL. *)
let S2N_PGI_P_NZ2808 : tactic =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGT_NZ_ADD THEN
    FIRST_X_ASSUM(fun th -> if concl th = `val (conn:int64) + 4280 <= 2 EXP 64`
      then MP_TAC th else NO_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN S2N_PGT_UNGUARD;;

(* ------------------------------------------------------------------------- *)
(* The facts for the call and the call of the extension list.                *)
(* ------------------------------------------------------------------------- *)

(* The first argument of the call, the list type (w0 is zero). *)
let S2N_PGI_C_W0 : tactic =
  SUBGOAL_THEN `read W0 s5 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN ASM_REWRITE_TAC[WORD_ZX_0]; ALL_TAC];;

(* The bytes of the parsed extensions at the call. *)
let S2N_PGI_C_PTFACT : tactic =
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 2808),704)) s5 = pt`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `pt:num` then
     SUBST1_TAC th else NO_TAC) THEN
    MP_TAC(ISPECL [`conn:int64`; `4280`; `ccx:num`; `2808`; `704`;
      `s5:armstate`] S2N_ERGA_READ_BYTES) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* Expand the table atoms, which the callee reads. *)
let S2N_PGI_C_JTEXP : tactic =
  FIRST_ASSUM(fun th -> if concl th = s2n_pgi_jt `s5:armstate` then MAP_EVERY
    ASSUME_TAC (CONJUNCTS(REWRITE_RULE[S2N_PGI_JT] th)) else NO_TAC);;

(* Containments of the regions of the connection that the call uses. *)
let S2N_PGI_C_CONTFACTS : tactic =
  s2n_pgi_conn_cont;;

(* Expand the separation facts about the parsed extensions. *)
let S2N_PGI_C_EXPPARSED : tactic =
  S2N_PGI_EXPAND_PARSED;;

(* The snapshot as a predicate on the state, which the call keeps. *)
let S2N_PGI_C_SNAP0PRED : tactic =
  FIRST_ASSUM(fun th -> if is_alloc_snapshot(concl th) then
    ASSUME_TAC(REWRITE_RULE[GSYM S2N_PGI_SNAP]
    (CONJUNCT2(REWRITE_RULE[alloc_snapshot] th))) else NO_TAC);;

(* The call of the extension list processing, with the heap and the tables. *)
let S2N_PGI_C_ELP : tactic =
  S2N_PGI_NODEF_TAC (S2N_PGI_SUB_GEN (s2n_pgi_call_hook `s5:armstate`
    `s6:armstate`) (S2N_PGT_EXEC, S2N_PGI_ELP) s2n_pgi_elp_ilist 6);;

(* ------------------------------------------------------------------------- *)
(* The error path (the extension list returns an error).                     *)
(* ------------------------------------------------------------------------- *)

(* The two outcomes of the call: an error (-1) or the success (0), whose
   witnesses are named h', m' and ccw. *)
let S2N_PGI_E_CASESPLIT : tactic =
  FIRST_X_ASSUM(fun th ->
   if is_disj(concl th) && s2n_pgi_has_c "s2n_elg_error_gcc13_O2" (concl th)
   then DISJ_CASES_THEN2 STRIP_ASSUME_TAC s2n_pgi_choose_renamed th else
     NO_TAC);;

(* The result is an error: w0 is the 32-bit value -1. *)
let S2N_PGI_E_W0 : tactic =
  SUBGOAL_THEN `read W0 s6 = word 4294967295` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC];;

(* The test of the result and the return of the function. *)
let S2N_PGI_E_STEPS : tactic =
  ARM_STEPS_TAC S2N_PGT_EXEC (7--12);;

(* The final state of the error path. *)
let S2N_PGI_E_FINAL : tactic =
  ENSURES_FINAL_STATE_TAC;;

(* The snapshot of the allocator at the final state. *)
let S2N_PGI_E_SNAPUPD : tactic =
  ALLOC_SNAPSHOT_UPDATE_TAC `s12:armstate`;;

(* Unfold the snapshot. *)
let S2N_PGI_E_UNSNAP : tactic =
  FIRST_X_ASSUM(fun th -> if is_alloc_snapshot(concl th) && vfree_in
    `s12:armstate` (concl th) then MAP_EVERY ASSUME_TAC
    (CONJUNCTS(REWRITE_RULE[alloc_snapshot] th)) else NO_TAC);;

(* The conjuncts of the postcondition: the heap, the kept blocks, the code. *)
let S2N_PGI_E_CONJ : tactic =
  REPEAT CONJ_TAC;;

(* The heap after the call is that of the callee. *)
let S2N_PGI_E_SG0 : tactic =
  EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[];;

(* The live blocks keep their contents. *)
let S2N_PGI_E_SG1 : tactic =
  MATCH_MP_TAC S2N_PGI_KEPT_OF THEN ASM_REWRITE_TAC[];;

(* The contents of AWS-LC's region after the call. *)
let S2N_PGI_E_SG2 : tactic =
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[];;

(* Orient the equations of the definitions of the ghosts. *)
let S2N_PGI_E_FLIP : tactic =
  S2N_PGI_FLIP_EQS;;

(* The error case of the postcondition. *)
let S2N_PGI_E_SG3 : tactic =
  DISJ1_TAC THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; MAP_EVERY EXISTS_TAC [`i:num`; `m'':num`; `c:num`;
    `e':num`] THEN ASM_REWRITE_TAC[]];;

(* The contents of the region of AWS-LC for the frame. *)
let S2N_PGI_E_SG3B : tactic =
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[];;

(* The frame of the function contains that of the path. *)
let S2N_PGI_E_FRAME : tactic =
  S2N_PGI_MONO;;

(* ------------------------------------------------------------------------- *)
(* The success path (the call returns zero: the tail H follows).             *)
(* ------------------------------------------------------------------------- *)

(* The result of the call is zero. *)
let S2N_PGI_S_W0 : tactic =
  SUBGOAL_THEN `read W0 s6 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN ASM_REWRITE_TAC[WORD_ZX_0]; ALL_TAC];;

(* The test falls through to the label of the tail H. *)
let S2N_PGI_S_STEP7 : tactic =
  ARM_STEPS_TAC S2N_PGT_EXEC [7];;

(* The memory kept from the start to the label. *)
let S2N_PGI_S_MK07 : tactic =
  SUBGOAL_THEN `S2N_PGI_MEMKEPT (APPEND [word_sub (stackpointer:int64) (word
    65760),65760; conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
    (regions:(int64#num)list)) s0 s7` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_MEMKEPT_TRANS THEN EXISTS_TAC `s6:armstate` THEN
     CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_PGI_MEMKEPT_PCEV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* Unfold the snapshot of the live blocks. *)
let S2N_PGI_S_SNAPUNF : tactic =
  FIRST_ASSUM(fun th -> if concl th = `S2N_PGI_SNAP (blocks:(int64#num)list)
    cont s0` then ASSUME_TAC(REWRITE_RULE[S2N_PGI_SNAP] th) else NO_TAC);;

(* The atoms of H that the call keeps hold at the label. *)
let S2N_PGI_S_JC7 : tactic =
  SUBGOAL_THEN (s2n_pgi_jc `s7:armstate`) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_forall(concl th) && s2n_pgi_has_c "S2N_PGI_JC"
     (concl th) && s2n_pgi_has_c "S2N_PGI_MEMKEPT" (concl th)
                          then MATCH_MP_TAC (SPECL
                            [`s0:armstate`;`s7:armstate`] th) THEN REPEAT
                            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
                          else NO_TAC);
    ALL_TAC];;

(* Expand them. *)
let S2N_PGI_S_JCEXP : tactic =
  FIRST_ASSUM(fun th -> if concl th = s2n_pgi_jc `s7:armstate` then MAP_EVERY
    ASSUME_TAC (CONJUNCTS(REWRITE_RULE[S2N_PGI_JC] th)) else NO_TAC);;

(* The ghosts of the postcondition, as abbreviations of the contents of the
   connection (but res_a, res_v). *)
let S2N_PGI_S_ABBREV : tactic =
  s2n_pgi_abbrevs ();;

(* The equations and facts of the inner block that do not mention the
   witnesses. *)
let S2N_PGI_S_INNER : tactic =
  MAP_EVERY (fun e -> SUBGOAL_THEN e ASSUME_TAC THENL [s2n_pgi_eq_tac;
    ALL_TAC]) (fst (s2n_pgi_inner_split ()));;

(* The facts of the K/T block for the reachable state (m', ccw). *)
let S2N_PGI_S_KT1 : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && s2n_pgi_has_c "s2n_erg_keeps_gcc13_O2" c &&
      not(s2n_pgi_has_c "S2N_PGI_JC" c) then
      (MP_TAC (SPECL [`m':num`; `ccw:num`] th) THEN
       ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MAP_EVERY ASSUME_TAC
         o CONJUNCTS)])
    else NO_TAC);;

(* The instance of the K/T block at the ghosts of the postcondition. *)
let S2N_PGI_S_KT2 : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && fst(dest_var(fst(dest_forall c))) = "sn" then
      (MP_TAC (SPECL s2n_pgi_ghosts35 th) THEN
       ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                       DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)])
    else NO_TAC);;

(* Name the witnesses of the block. *)
let S2N_PGI_S_CHOOSE : tactic =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_exists c && fst(dest_var(fst(dest_exists c))) = "r" then
      X_CHOOSE_THEN `r0:num->int32` (X_CHOOSE_THEN `b0:num->byte`
        (X_CHOOSE_THEN `cr0:num->int32` ASSUME_TAC)) th
    else NO_TAC);;

(* The ghosts res_a and res_v, defined by the witnesses of the block. *)
let S2N_PGI_S_ABBREV2 : tactic =
  s2n_pgi_abbrevs2 ();;

(* The equations of the inner block that mention the witnesses. *)
let S2N_PGI_S_INNER2 : tactic =
  MAP_EVERY (fun e -> SUBGOAL_THEN e ASSUME_TAC THENL [s2n_pgi_eq_tac;
    ALL_TAC]) (snd (s2n_pgi_inner_split ()));;

(* The pure facts of the tail H, from their derivation. *)
let S2N_PGI_S_HPURE : tactic =
  MP_TAC (SPECL s2n_pgi_hp_ilist S2N_PGG_H_PURE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
           (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
           W(fun (asl,w) -> Printf.printf "FAILHYP: %s\n%!" (s2n_pgi_shortstr w
             500); FAIL_TAC "H_PURE hyp")];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* The bytes of the connection at the offsets that H reads. *)
let S2N_PGI_S_FACTSF : tactic =
  MAP_EVERY (fun (k,m) ->
   let kt = mk_small_numeral k and mt = mk_small_numeral m in
   MP_TAC(ISPECL [`conn:int64`; `4280`; `ccw:num`; kt; mt; `s7:armstate`]
     S2N_ERGA_READ_BYTES) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                   DISCH_THEN (fun th -> ASSUME_TAC (if k = 0 then
                     REWRITE_RULE[WORD_ADD_0] th else th))]) s2n_pgi_allkm;;

(* The contents of the connection before the call: the clamp of the version
   or not. *)
let S2N_PGI_S_HYP1 : tactic =
  SUBGOAL_THEN `cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,(if
    val (sv0:byte) <= 33 then val sv0 else 33) + 256 * (if val sv0 <= 33 then
    val sv0 else 33)]` ASSUME_TAC THENL
   [ASM_CASES_TAC `s2n_sps_supports_tls13_gcc13_O2 (pol:int64) ntab ptab ftab
     cp ncs mrv` THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;

(* The fields of the connection that the call keeps. *)
let S2N_PGI_S_CK : tactic =
  MAP_EVERY (fun (k,l,p,ll) ->
  let kt = mk_small_numeral k and lt = mk_small_numeral l and pt' =
    mk_small_numeral p and llt = mk_small_numeral ll in
  let ebytes x a b = mk_comb(mk_comb(mk_comb(`s2n_elp_bytes_gcc13_O2`,x),a),b)
    in
  SUBGOAL_THEN (mk_eq(ebytes `ccw:num` kt lt, ebytes `c0:num` kt lt))
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`c0:num`; `cci:num`; `ccx:num`; `ccw:num`;
     s2n_pgi_sv_x; s2n_pgi_v_x; kt; lt] S2N_PGI_CKF) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; ARITH_TAC;
       ARITH_TAC;
      MATCH_MP_TAC (SPECL [`S2N_CHV2_KEEPS_LIST`; `ccx:num`; `ccw:num`; pt';
        llt; kt; lt] S2N_PGI_KEEPS_RANGE) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_CHV2_KEEPS_LIST; MEM; PAIR_EQ] THEN CONV_TAC
          NUM_REDUCE_CONV;
        ARITH_TAC; ARITH_TAC]];
    ALL_TAC]) s2n_pgi_ck_fields;;

(* Normalize the offsets 616 + k. *)
let S2N_PGI_S_NORM616 : tactic =
  W(fun (asl,w) ->
  MAP_EVERY (fun (_,th) ->
    let c = concl th in
    if String.length (string_of_term c) < 300 &&
       can (find_term (fun u -> u = s2n_pgi_t616a || u = s2n_pgi_t616b || u =
         s2n_pgi_t616c)) c &&
       not(is_forall c) && is_eq c
    then ASSUME_TAC (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) else ALL_TAC)
      asl);;

let S2N_PGI_S_CATOMS : tactic =
  MAP_EVERY (fun t ->
    SUBGOAL_THEN (subst [`s7:armstate`,`s:armstate`] t) ASSUME_TAC THENL
     [REWRITE_TAC[S2N_ERGA_BYTES_WORD; S2N_PGI_READ_BYTELIST] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC]) s2n_pgi_simple_atoms;;

(* The list of signature schemes of the connection. *)
let S2N_PGI_S_SIG : tactic =
  SUBGOAL_THEN s2n_pgi_sp0_7 ASSUME_TAC THENL
  [REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2] THEN CONJ_TAC THENL
    [SUBGOAL_THEN `word_add (word_add (conn:int64) (word 1156)) (word 256) =
      word_add conn (word 1412)` SUBST1_TAC THENL
      [CONV_TAC WORD_RULE; ALL_TAC] THEN
     s2n_pgi_with [`read (memory :> bytes (word_add conn (word 1412),1)) s7 =
       s2n_elp_bytes_gcc13_O2 ccw 1412 1`;
                   `s2n_elp_bytes_gcc13_O2 ccw 1412 1 = LENGTH
                     (a_ss:(int16)list)`]
       (fun ths -> REWRITE_TAC (S2N_ERGA_BYTES_WORD :: ths));
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN `word_add (word_add (conn:int64) (word 1156)) (word (2 * i))
       = word_add conn (word (1156 + 2 * i))` SUBST1_TAC THENL
      [CONV_TAC WORD_RULE; ALL_TAC] THEN
     MP_TAC(ISPECL [`conn:int64`; `4280`; `ccw:num`; `1156 + 2 * i`; `2`;
       `s7:armstate`] S2N_ERGA_READ_BYTES) THEN
     ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        (FIRST_ASSUM(fun th -> if concl th = `LENGTH (a_ss:(int16)list) <= 128`
          then MP_TAC th else NO_TAC) THEN
         UNDISCH_TAC `i < LENGTH (a_ss:(int16)list)` THEN ARITH_TAC)];
           DISCH_TAC] THEN
     s2n_pgi_with [`forall i. i < LENGTH (a_ss:(int16)list) ==> word
       (s2n_elp_bytes_gcc13_O2 ccw (1156 + 2 * i) 2) = EL i a_ss`;
                   `read (memory :> bytes (word_add conn (word (1156 + 2 *
                     i)),2)) s7 = s2n_elp_bytes_gcc13_O2 ccw (1156 + 2 * i) 2`]
       (fun [th27;thF] -> REWRITE_TAC[S2N_ERGA_BYTES_WORD; thF] THEN
          MP_TAC(SPEC `i:num` th27) THEN
          FIRST_ASSUM(fun hi -> if concl hi = `i < LENGTH (a_ss:(int16)list)`
            then DISCH_THEN(fun t -> ACCEPT_TAC(MP t hi)) else NO_TAC))];
   ALL_TAC];;

(* The identifiers of the curves of the extension. *)
let S2N_PGI_S_ECVFACT : tactic =
  FIRST_ASSUM(fun nz -> if concl nz = `~(eccp:int64 = word 0)` then
    FIRST_ASSUM(fun th -> let c = concl th in
      if is_imp c && lhand c = concl nz && vfree_in `s7:armstate` c && vfree_in
        `ecv:num->int64` c then
        (let th' = MP th nz in
         let fa = CONJUNCT2(CONJUNCT2 th') in
         ASSUME_TAC (GEN `i:num` (DISCH `i < val (ecnt:byte)` (CONJUNCT2 (MP
           (SPEC `i:num` fa) (ASSUME `i < val (ecnt:byte)`))))))
      else NO_TAC)
  else NO_TAC);;

(* The group preferences of the policy (the count, the list, the curve
   ids). *)
let S2N_PGI_S_GP : tactic =
  SUBGOAL_THEN s2n_pgi_sp1_7 ASSUME_TAC THENL
  [DISCH_TAC THEN REPEAT CONJ_TAC THENL
    ([s2n_pgi_gp_dir `read (memory :> bytes8 (gp:int64)) s7 = cnt`;
      s2n_pgi_gp_dir `read (memory :> bytes64 (word_add (gp:int64) (word 8)))
        s7 = ids`;
      s2n_pgi_gp_dir `read (memory :> bytes (ids:int64,2 * val (cnt:byte))) s7
        = idv`] @
     (map (fun _ -> CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
       REWRITE_TAC[S2N_ERGA_BYTES_WORD] THEN ASM_REWRITE_TAC[] THEN NO_TAC)
       [1;2;3;4]) @
     (map s2n_pgi_curve_tac [(`p0:int64`,`d0:int16`); (`p1:int64`,`d1:int16`);
       (`p2:int64`,`d2:int16`); (`p3:int64`,`d3:int16`);
       (`cc:int64`,`cid:int16`)]));
   ALL_TAC];;

(* The version byte of the policy is not 30. *)
let S2N_PGI_S_NE30 : tactic =
  SUBGOAL_THEN `~(av0:byte = word 30)` ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if concl th = `val (av0:byte) = 34` then ACCEPT_TAC
    (MATCH_MP S2N_PGG_NE30 th) else NO_TAC); ALL_TAC];;

(* An atom at the policy pointer. *)
let S2N_PGI_S_POL4 : tactic =
  s2n_pgi_atom_tac_pol 4;;

(* An atom at the policy pointer. *)
let S2N_PGI_S_POL5 : tactic =
  s2n_pgi_atom_tac_pol 5;;

(* An atom at the policy pointer. *)
let S2N_PGI_S_POL50 : tactic =
  s2n_pgi_atom_tac_pol 50;;

(* An atom at the policy pointer. *)
let S2N_PGI_S_POL86 : tactic =
  s2n_pgi_atom_tac_pol 86;;

(* The data of the cipher selection, for a version byte that is not 30. *)
let S2N_PGI_S_A56 : tactic =
  SUBGOAL_THEN (s2n_pgi_h7 (List.nth s2n_pgi_h_pre 56)) ASSUME_TAC THENL
  [FIRST_ASSUM(fun ne -> if concl ne = `~(av0:byte = word 30)` then
     REWRITE_TAC[MATCH_MP (SPEC_ALL S2N_PGI_SCA_DATA_NORM) ne] THEN FIRST_ASSUM
       ACCEPT_TAC
   else NO_TAC); ALL_TAC];;

(* An effective value of the cipher selection. *)
let S2N_PGI_S_A72 : tactic =
  s2n_pgi_eff_atom 72;;

(* An effective value of the cipher selection. *)
let S2N_PGI_S_A73 : tactic =
  s2n_pgi_eff_atom 73;;

(* Orient the equations of the definitions of the ghosts. *)
let S2N_PGI_S_FLIP : tactic =
  S2N_PGI_FLIP_EQS;;

(* The preferences of the policy, under the conditions of the override. *)
let S2N_PGI_S_A65 : tactic =
  SUBGOAL_THEN (s2n_pgi_h7 (List.nth s2n_pgi_h_pre 65)) ASSUME_TAC THENL
  [FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `pol:int64` &&
    is_cond(lhand(concl th)) then REWRITE_TAC[th] else NO_TAC) THEN
   DISCH_TAC THEN s2n_pgi_unguard_by s2n_pgi_cond65 THEN CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC;
     DISCH_TAC THEN s2n_pgi_unguard_by s2n_pgi_nz_prefs THEN REPEAT CONJ_TAC
       THENL
      [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
        [s2n_pgi_use_forall;
         DISCH_TAC THEN REPEAT CONJ_TAC THEN s2n_pgi_use_forall]]];
   ALL_TAC];;

(* The compatibility of the four certificate types with the suite. *)
let S2N_PGI_S_A66 : tactic =
  SUBGOAL_THEN (s2n_pgi_h7 (List.nth s2n_pgi_h_pre 66)) ASSUME_TAC THENL
  [X_GEN_TAC `t:num` THEN STRIP_TAC THEN
   MP_TAC(SPECL [`fex6:byte`; `fwc6:byte`; `(fem6:num->int64) t`;
     `(fwm6:num->int64) t`; `(dc:num->int64) t`] S2N_PGG_COMPAT) THEN
   ANTS_TAC THENL
    [FIRST_ASSUM(fun th -> let c = concl th in
       if is_forall c && can (find_term (fun u -> u = `fem6:num->int64`)) c &&
          can (find_term (fun u -> u = `fwm6:num->int64`)) c && not(can
            (find_term (fun u -> u = `s7:armstate`)) c) &&
          is_imp(snd(dest_forall c)) && is_conj(rand(snd(dest_forall c))) &&
            is_disj(lhand(rand(snd(dest_forall c))))
       then (MP_TAC(SPEC `t:num` th) THEN FIRST_ASSUM(fun ht -> if concl ht =
         `t < 4` then DISCH_THEN(fun t -> ACCEPT_TAC (MP t ht)) else NO_TAC))
         else NO_TAC);
     ALL_TAC] THEN
   STRIP_TAC THENL
    [FIRST_X_ASSUM(fun th -> if is_neg(concl th) && s2n_pgi_has_c
      "s2n_compatible_cert_gcc13_O2" (concl th) then
        MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
     FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
       s2n_pgi_compat_term then REWRITE_TAC[th] else NO_TAC) THEN
     FIRST_ASSUM(fun th -> if is_neg(concl th) && s2n_pgi_has_c
       "s2n_compatible_cert_gcc13_O2" (concl th) then
        MP_TAC (REWRITE_RULE[] th) else NO_TAC) THEN DISCH_TAC THEN
     FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) =
       s2n_pgi_compat_term then
        (RULE_ASSUM_TAC(REWRITE_RULE[th])) else NO_TAC) THEN
     REPEAT CONJ_TAC THEN TRY(DISCH_TAC) THEN TRY(REPEAT CONJ_TAC) THEN
       TRY(DISCH_TAC) THEN TRY(REPEAT CONJ_TAC) THEN s2n_pgi_use_forall_v
       `t:num`];
   ALL_TAC];;

(* Containments of the regions of H in those of the function. *)
let S2N_PGI_S_CONTFACTS : tactic =
  MAP_EVERY (fun (t,tac) -> SUBGOAL_THEN t ASSUME_TAC THENL [tac; ALL_TAC])
    s2n_pgi_cont_facts;;

(* The application of the tail H as a continuation of the state at the
   label. *)
let S2N_PGI_S_HSTEP : tactic =
  s2n_pgi_hstep ALL_TAC;;

(* The memory kept by the frame of H. *)
let S2N_PGI_S_MEMKEPTH : tactic =
  fun (asl,w as g) ->
  let fh = s2n_pgi_frame_h_fact g in
  (SUBGOAL_THEN (list_mk_comb(`S2N_PGI_MEMKEPT`,
                  [s2n_pgi_lH_term; `s7:armstate`; `s':armstate`])) ASSUME_TAC
                    THENL
    [ACCEPT_TAC (MP (SPECL [`s7:armstate`;`s':armstate`]
      S2N_PGI_H_FRAME_MEMKEPT) fh); ALL_TAC]) g;;

(* The heap model holds at the label. *)
let S2N_PGI_S_HEAP7 : tactic =
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) s7` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
     `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
          `h':H`;
        `[]:(int64#num)list`; `s6:armstate`; `s7:armstate`] S2N_PGI_HEAP_FRAME)
          THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_PGI_MEMKEPT_PCEV THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* The heap model and the live blocks after H (the 8 bytes at the secret). *)
let S2N_PGI_S_HEAPSEC : tactic =
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
          `h':H`;
        `blocks:(int64#num)list`; `cont:int64#num->num`; `sec:int64`;
          s2n_pgi_lH_term;
        `s7:armstate`; `s':armstate`] S2N_PGI_HEAP_SEC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
            (DISJ2_TAC THEN S2N_PGI_ALLREG_TAC));
           W(fun (asl,w) -> Printf.printf "FAILHS: %s\n%!" (s2n_pgi_shortstr w
             300); FAIL_TAC "heapsec")];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)];;

(* The postcondition of the function: the heap, the blocks, the ghost
   block, the frame. *)
let S2N_PGI_S_POST : tactic =
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `h':H` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM
     ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN EXISTS_TAC `m':num` THEN EXISTS_TAC `ccw:num` THEN
    CONJ_TAC THENL
     [FIRST [FIRST_ASSUM ACCEPT_TAC; (s2n_pgi_fold THEN FIRST_ASSUM
       ACCEPT_TAC)];
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY EXISTS_TAC s2n_pgi_ghost_wits THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; (s2n_pgi_fold THEN FIRST_ASSUM
          ACCEPT_TAC); s2n_pgi_kind_tac; s2n_pgi_guard_tac; s2n_pgi_sel_tac;
               W(fun (asl,w) -> Printf.printf "FAILG: %s\n%!" (s2n_pgi_shortstr
                 w 300); FAIL_TAC "ghost")]]];
    S2N_PGI_MONO];;


(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_PREFIX_TAC : tactic =
  S2N_PGI_P_INTRO THEN S2N_PGI_P_JTINV THEN S2N_PGI_P_JCINV THEN
  S2N_PGI_P_EXPAND THEN S2N_PGI_P_INIT THEN S2N_PGI_P_PCREL THEN
  S2N_PGI_P_SNAP0 THEN S2N_PGI_P_FOLDJT THEN S2N_PGI_P_FOLDJC THEN
  S2N_PGI_P_CLEAR THEN S2N_PGI_P_HIDE THEN S2N_PGI_P_GAPS THEN
  S2N_PGI_P_STEPS4 THEN S2N_PGI_P_CCX THEN S2N_PGI_P_BL THEN
  S2N_PGI_P_UNHIDE THEN S2N_PGI_P_MEMKEPT THEN S2N_PGI_P_JT5 THEN
  S2N_PGI_P_NZ2808;;

let S2N_PGI_CALL_TAC : tactic =
  S2N_PGI_C_W0 THEN S2N_PGI_C_PTFACT THEN S2N_PGI_C_JTEXP THEN
  S2N_PGI_C_CONTFACTS THEN S2N_PGI_C_EXPPARSED THEN S2N_PGI_C_SNAP0PRED THEN
  S2N_PGI_C_ELP;;

let S2N_PGI_ERROR_TAC : tactic =
  S2N_PGI_E_W0 THEN S2N_PGI_E_STEPS THEN S2N_PGI_E_FINAL THEN
  S2N_PGI_E_SNAPUPD THEN S2N_PGI_E_UNSNAP THEN S2N_PGI_E_CONJ THENL
   [S2N_PGI_E_SG0; S2N_PGI_E_SG1; S2N_PGI_E_SG2;
    S2N_PGI_E_FLIP THEN S2N_PGI_E_SG3 THEN S2N_PGI_E_SG3B; S2N_PGI_E_FRAME];;

let S2N_PGI_SUCCESS_TAC : tactic =
  S2N_PGI_S_W0 THEN S2N_PGI_S_STEP7 THEN
  S2N_PGI_S_MK07 THEN S2N_PGI_S_SNAPUNF THEN S2N_PGI_S_JC7 THEN
  S2N_PGI_S_JCEXP THEN S2N_PGI_S_ABBREV THEN S2N_PGI_S_INNER THEN
  S2N_PGI_S_KT1 THEN S2N_PGI_S_KT2 THEN S2N_PGI_S_CHOOSE THEN
  S2N_PGI_S_ABBREV2 THEN S2N_PGI_S_INNER2 THEN
  S2N_PGI_S_HPURE THEN S2N_PGI_S_FACTSF THEN
  S2N_PGI_S_HYP1 THEN S2N_PGI_S_CK THEN S2N_PGI_S_NORM616 THEN
  S2N_PGI_S_CATOMS THEN S2N_PGI_S_SIG THEN S2N_PGI_S_ECVFACT THEN
  S2N_PGI_S_GP THEN S2N_PGI_S_NE30 THEN S2N_PGI_S_POL4 THEN
  S2N_PGI_S_POL5 THEN S2N_PGI_S_POL50 THEN S2N_PGI_S_POL86 THEN
  S2N_PGI_S_A56 THEN S2N_PGI_S_A72 THEN S2N_PGI_S_A73 THEN
  S2N_PGI_S_FLIP THEN S2N_PGI_S_A65 THEN S2N_PGI_S_A66 THEN
  S2N_PGI_S_CONTFACTS THEN S2N_PGI_S_HSTEP THEN S2N_PGI_S_MEMKEPTH THEN
  S2N_PGI_S_HEAP7 THEN S2N_PGI_S_HEAPSEC THEN S2N_PGI_S_POST;;


let S2N_PGG_TAIL_I = prove(S2N_PGG_TAIL_I_STMT,
  S2N_PGI_PREFIX_TAC THEN S2N_PGI_CALL_TAC THEN S2N_PGI_E_CASESPLIT THENL
   [S2N_PGI_ERROR_TAC; S2N_PGI_SUCCESS_TAC]);;
