(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics shared by the proofs of the tails of s2n_pg_tails_spec.ml: the    *)
(* generic ones of the proof of the committed tails in                       *)
(* s2n_process_client_hello_proof.ml (guarded assumptions, instances at a    *)
(* bounded index, names for reads), with the prefix S2N_PGT_.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

(* the code of the function and the stub of __tls_get_addr that it calls *)

let S2N_PGT_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_process_client_hello"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Resolve guarded assumptions p ==> q whose antecedent conjuncts are all    *)
(* assumptions, adding q (repeat for nesting).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PGT_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c =
      is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "S2N_PGT_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;

let S2N_PGT_UNGUARD = REPEAT S2N_PGT_UNGUARD_ONCE;;

(* ------------------------------------------------------------------------- *)
(* Keep the pure facts as they are (for rewriting callee instances) and add  *)
(* the copies with the ALL lists expanded (drivers of NONOVERLAPPING_TAC).   *)
(* ------------------------------------------------------------------------- *)

let S2N_PGT_EXPAND_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let th' = REWRITE_RULE[ALL] th in
      if concl th' = concl th then failwith "same" else th') asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* split the conjunctions among the assumptions (keeping the pieces) *)

let S2N_PGT_SPLIT_CONJS =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_conj(concl th) then th else failwith "noconj") asl in
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun t -> if t = th then ALL_TAC else
      NO_TAC) THEN STRIP_ASSUME_TAC th) ths);;

(* for each assumption !t. t < 4 ==> P t add P ct, from ct < 4 *)

let S2N_PGT_INST_LT4 ct =
  let lt4 = mk_comb(mk_comb(`(<):num->num->bool`,ct),`4`) in
  SUBGOAL_THEN lt4 ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c &&
         (let v,b = dest_forall c in
          is_imp b && (let a = lhand b in a = mk_comb(mk_comb(`(<):num->num->
            bool`,v),`4`)))
      then MP (SPEC ct th) (ASSUME lt4) else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* rewrite (with ths) the assumptions that mention a constant *)

let S2N_PGT_REWRITE_MENTIONING name ths =
  W(fun (asl,w) ->
    let mentions t = can (find_term (fun u -> is_const u && fst(dest_const u) =
      name)) t in
    MAP_EVERY (fun (_,th) ->
      if mentions (concl th) then
        FIRST_X_ASSUM(fun t -> if t = th then ASSUME_TAC(REWRITE_RULE ths th)
          else NO_TAC)
      else ALL_TAC) asl);;

let S2N_PGT_WORD_PC_NZ = prove
 (`!pc k. pc + k < 2 EXP 64 /\ 0 < k ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + k) MOD 2 EXP 64 = pc + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* name the value of a read at a state: adds the assumption rt = v *)

let S2N_PGT_NAME_READ v rt =
  SUBGOAL_THEN (mk_exists(v,mk_eq(rt,v))) (X_CHOOSE_TAC v) THENL
   [EXISTS_TAC rt THEN REFL_TAC; ALL_TAC];;

(* the variables of a theorem, as the ilist of its application at the same   *)
(* names (the state placeholder s for returnaddress and stackpointer)        *)

let S2N_PGT_ILIST th = fst(strip_forall(concl th));;

(* for each assumption x = word 0 or ~(x = word 0), the val form, which      *)
(* resolves CBZ and CBNZ                                                     *)

let S2N_PGT_VALS =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    if is_eq c' && (let r = rand c' in is_comb r && is_const(rator r) &&
                    fst(dest_const(rator r)) = "word" && rand r = `0`) &&
       (let ty = type_of (lhand c') in
        match ty with Tyapp("word",_) -> true | _ -> false)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_PGT_NZ_ADD = prove
 (`!(a:int64) k. 0 < val a + k /\ val a + k < 2 EXP 64
                 ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add a (word k):int64 = word(val a + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_PGT_VAL_ADD_SMALL = prove
 (`!(a:int64) k. val a + k < 2 EXP 64
                 ==> val (word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* the fallback of the signature scheme choice is NULL or one of the schemes *)

let S2N_PGT_FALLBACK_MEM = prove
 (`!ok sp sch (n:num).
     s2n_sig_fallback_gcc13_O2 ok sp sch n = word 0 \/
     ?i. i < n /\ s2n_sig_fallback_gcc13_O2 ok sp sch n = (sch:num->int64) i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_sig_fallback_gcc13_O2];
    REWRITE_TAC[s2n_sig_fallback_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
     (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LT] THEN
    ASM_ARITH_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Sub-windows of the window of the callees. The facts of the tails about    *)
(* regions with a base that is an application (the schemes of a policy, the  *)
(* pointers of a certificate) are stated for the window of 65760 bytes below *)
(* the frame; a callee needs them for its own window (word_sub stackpointer  *)
(* (word k),k), which NONOVERLAPPING_TAC does not derive for such bases.     *)
(* S2N_PGT_SUBWIN_TAC k adds, for each guarded or quantified fact about the  *)
(* big window, the same fact for the window k (proved by the lemma).         *)
(* ------------------------------------------------------------------------- *)

let S2N_PGT_SUBWIN_LEMMA = prove
 (`!k sp:int64. k <= 65760 /\ 65760 <= val sp
      ==> (!a:int64 n. nonoverlapping (a,n) (word_sub sp (word 65760),65760)
                       ==> nonoverlapping (a,n) (word_sub sp (word k),k)) /\
          (!a:int64 n. nonoverlapping (word_sub sp (word 65760),65760) (a,n)
                       ==> nonoverlapping (word_sub sp (word k),k) (a,n))`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let s2n_pgt_cwb = `(word_sub stackpointer (word 65760),65760):int64#num`;;

let rec s2n_pgt_repl a b t =
  if t = a then b else
  match t with
    Comb(x,y) -> mk_comb(s2n_pgt_repl a b x, s2n_pgt_repl a b y)
  | Abs(v,y) -> mk_abs(v, s2n_pgt_repl a b y)
  | _ -> t;;

(* instances at an index of the quantified facts about the functions that   *)
(* are applied to it in the goal (a_sch i, a_curve i, a_ch t, ...)          *)

let S2N_PGT_INST_FOR v =
  W(fun (asl,w) ->
    let fs = setify (mapfilter (fun u ->
        if is_comb u && rand u = v && is_var (rator u) then rator u
        else failwith "no") (find_terms is_comb w)) in
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c && type_of (fst(dest_forall c)) = `:num` &&
         exists (fun f -> can (find_term (fun u -> u = f)) c) fs
      then SPEC v th else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* instances at a pointer of the quantified facts that mention the big      *)
(* window (the facts about the pointer of a scheme, a suite...)             *)

let S2N_PGT_INST_PTR v =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c && type_of (fst(dest_forall c)) = type_of v &&
         can (find_term (fun u -> u = s2n_pgt_cwb)) c
      then SPEC v th else failwith "no") asl in
    MAP_EVERY ASSUME_TAC ths);;

let s2n_pgt_is_all_nov w =
  let (h,args) = strip_comb w in
  is_const h && fst(dest_const h) = "ALL" &&
  can (find_term (fun u ->
        u = `nonoverlapping:int64#num->int64#num->bool`)) w;;

let rec s2n_pgt_sw lemL lemR : tactic = fun g ->
  let (asl,w) = g in
  (if is_conj w then (CONJ_TAC THEN s2n_pgt_sw lemL lemR)
   else if is_imp w then
     (DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      S2N_PGT_UNGUARD THEN s2n_pgt_sw lemL lemR)
   else if is_forall w then
     (let (v,_) = dest_forall w in
      X_GEN_TAC v THEN
      (if type_of v = `:num` then S2N_PGT_INST_FOR v
       else S2N_PGT_INST_PTR v) THEN
      S2N_PGT_UNGUARD THEN s2n_pgt_sw lemL lemR)
   else if s2n_pgt_is_all_nov w then
     (REWRITE_TAC[ALL] THEN s2n_pgt_sw lemL lemR)
   else
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC lemL THEN FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC lemR THEN FIRST_ASSUM ACCEPT_TAC]) g;;

let S2N_PGT_SUBWIN_TAC k : tactic = fun (asl,w as g) ->
  let kt = mk_small_numeral k in
  let wk = mk_pair(mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                    `stackpointer:int64`),
                    mk_comb(`word:num->int64`,kt)),kt) in
  let sp_ge = snd(find (fun (_,th) ->
      concl th = `65760 <= val (stackpointer:int64)`) asl) in
  let k_le = EQT_ELIM(NUM_REDUCE_CONV (mk_binary "<=" (kt,`65760`))) in
  let lem = MP (SPECL [kt; `stackpointer:int64`] S2N_PGT_SUBWIN_LEMMA)
                (CONJ k_le sp_ge) in
  let (lemL,lemR) = CONJ_PAIR lem in
  let has_all c = can (find_term (fun u -> is_const u &&
                                   fst(dest_const u) = "ALL")) c in
  let facts = filter (fun (_,th) ->
      let c = concl th in
      (is_forall c || is_imp c || has_all c) &&
      can (find_term (fun u -> u = s2n_pgt_cwb)) c) asl in
  MAP_EVERY (fun (_,th) ->
    let c' = s2n_pgt_repl s2n_pgt_cwb wk (concl th) in
    SUBGOAL_THEN c' ASSUME_TAC THENL
     [s2n_pgt_sw lemL lemR; ALL_TAC]) facts g;;
