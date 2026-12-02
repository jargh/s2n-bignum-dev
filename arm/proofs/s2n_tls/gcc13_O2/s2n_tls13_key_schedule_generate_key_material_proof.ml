(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_key_schedule_generate_key_material_     *)
(* spec.ml: split on the NULL tests (in the order of the nested              *)
(* preconditions of s2n_key_material_init, so that its preconditions about   *)
(* the pointers not yet tested are decided), on the error of the HMAC        *)
(* algorithm and on whether the key material fits, then on the mode (1 or 0, *)
(* substituted); each path runs through the calls (the theorems at the       *)
(* stack pointer of the calls, the window of the callee of symbolic stack    *)
(* size by S2N_TKGKM_SUBSTACK_TAC, the facts about the blobs of the mode in  *)
(* the key material proved for the instantiated preconditions). The facts    *)
(* that the code does not need while it runs are kept aside (stores and      *)
(* calls check every memory fact against every fact of disjointness).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_generate_key_material_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_key_schedule_generate_key_material"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Helpers as in s2n_key_material_init_proof.ml: zero extensions, values of  *)
(* registers, addresses that are not NULL, splits of conditional             *)
(* assumptions, arithmetic with the numeric facts, the tests of CMP.         *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_TKGKM_ZX_CONV =
  SIMP_CONV[S2N_TKGKM_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_TKGKM_VALUE asl c s =
  let l = mk_comb(c,s) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                      asl)));;

let S2N_TKGKM_WREG_TAC xr wr =
  W(fun (asl,w) ->
    let s = rand w in
    let v = S2N_TKGKM_VALUE asl xr s in
    let t = mk_comb(`word_zx:int64->int32`,v) in
    let th = (S2N_TKGKM_ZX_CONV THENC WORD_REDUCE_CONV) t in
    let v' = rand(concl th) in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v')) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN ACCEPT_TAC th;
      ALL_TAC]);;

let S2N_TKGKM_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TKGKM_ZX8V = prove
 (`!k:byte. val(word_zx k:int32) = val k`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_TKGKM_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

let S2N_TKGKM_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    (is_binary "<=" c' || is_binary "<" c') &&
    type_of(lhand c') = `:num` &&
    not(can (find_term (fun t -> match t with
              Const("read",_) -> true | _ -> false)) c)))) THEN
  ARITH_TAC;;

let S2N_TKGKM_SUBK = prove
 (`!x:int32 k. k < 2 EXP 32 ==> (val(word_sub x (word k)) = 0 <=> val x = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_TKGKM_SUBK_THS =
  map (fun k -> REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
         (SPEC (mk_small_numeral k) (SPEC `x:int32` S2N_TKGKM_SUBK))))
      [1; 2; 3; 31];;


(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_tls13_key_schedule_set_key_proof.ml): REBASE, SUBSTACK, STACK.        *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKGKM_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TKGKM_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKGKM_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TKGKM_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TKGKM_FLIP (MATCH_MP S2N_TKGKM_SUBREGION
                         (CONJ (S2N_TKGKM_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TKGKM_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* Subregions of a region (the key material): disjoint from what the region  *)
(* is disjoint from, and disjoint from each other at disjoint offsets.       *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_SUB = prove
 (`!(a:int64) k i n b l.
     nonoverlapping (a,k) (b,l) /\ i + n <= k
     ==> nonoverlapping (word_add a (word i),n) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,k:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a (word i)) a:int64 = word i`]
    THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
      (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKGKM_SUB2 = prove
 (`!(a:int64) i m j n.
     i + m <= j /\ j + n < 2 EXP 64
     ==> nonoverlapping (word_add a (word i),m) (word_add a (word j),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add a (word i)) (word x):int64 =
    word_add (word_add a (word j)) (word y) <=>
    word(i + x):int64 = word(j + y)`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i + x) MOD 2 EXP 64 = i + x /\ (j + y) MOD 2 EXP 64 = j + y`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the callees for the stack pointer of the calls.           *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_AT1664 th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = `word_add stackpointer (word 1664):int64` in
  GENL vs (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV)
            (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKGKM_KMI_TH =
  S2N_TKGKM_AT1664 S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* s2n_tls13_key_schedule_get_keying_material for the secret type 3 and the  *)
(* mode mdv (word 1 or word 0), at the stack pointer of the call             *)

let S2N_TKGKM_GKM_TH mdv =
  let th = S2N_TKGKM_REBASE 1664
   S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let vs = fst(strip_forall(concl th)) in
  let tv = find (fun v -> fst(dest_var v) = "ty") vs
  and mv = find (fun v -> fst(dest_var v) = "md") vs in
  GENL (filter (fun v -> v <> tv && v <> mv) vs)
   (REWRITE_RULE[ARITH_EQ; LE_REFL; ARITH_RULE `0 <= 1`]
     (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)
       (INST [`word 3:int32`,tv; mdv,mv] (SPEC_ALL th))));;

(* ------------------------------------------------------------------------- *)
(* The setup and the preparation of a path (as in                            *)
(* s2n_tls13_key_schedule_set_key_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `md:int32`; `km:int64`; `sec:int64`; `cs:int64`;
    `ra:int64`; `ciph:int64`; `ver:byte`; `halg:int32`; `ctype:int32`;
    `ivb:byte`; `mks:byte`; `kms:byte`; `mac:num`; `iv:num`; `prf:int32`;
    `est:int32`; `slot:int64`; `sv:byte list`; `fips:byte`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1712 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_TKGKM_STACK_BOUND = prove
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

let S2N_TKGKM_FLIP_STACK_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          ASSUME_TAC(S2N_TKGKM_FLIP th)
      | _ -> ALL_TAC) ths);;

(* The implications among the assumptions whose antecedents (pointers not    *)
(* NULL) are decided                                                         *)

let S2N_TKGKM_DISCH_TAC =
  let decided asl a =
    forall (fun c -> exists (fun (_,th) -> concl th = c) asl) (conjuncts a) in
  let rec tac (asl,w) =
    try let th = snd(find (fun (_,th) ->
          is_imp(concl th) &&
          (let a = lhand(concl th) in
           forall (fun c -> is_neg c && is_eq(dest_neg c) &&
                            rand(dest_neg c) = `word 0:int64`)
                  (conjuncts a) &&
           decided asl a)) asl) in
        let thc c = snd(find (fun (_,t) -> concl t = c) asl) in
        let ath = end_itlist CONJ (map thc (conjuncts(lhand(concl th)))) in
        (UNDISCH_THEN (concl th) (fun th ->
           STRIP_ASSUME_TAC(MP th ath)) THEN tac) (asl,w)
    with Failure _ -> ALL_TAC (asl,w) in
  tac;;

let S2N_TKGKM_VAL_TAC p =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with a discharge of the       *)
(* callee's preconditions that also handles implications whose antecedents   *)
(* (pointers not NULL) are not decided on the path: under them, the          *)
(* implications among the assumptions and the split of the stack region give *)
(* the facts (as in the NULL paths, where the later pointers are unknown).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let nono_tac =
    NONOVERLAPPING_TAC ORELSE
    (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (REPEAT STRIP_TAC THEN S2N_TKGKM_DISCH_TAC THEN S2N_TKGKM_FLIP_STACK_TAC
     THEN ALLOC_STACK_TAC THEN NONOVERLAPPING_TAC) in
  fun ilist0 n ->
    let sname' = "s"^string_of_int n in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_TKGKM_SIM_TAC: subth vars do not match ilist0" in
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
      nono_tac;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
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
            "S2N_TKGKM_SIM_TAC: could not discharge the precondition"));;


(* The facts about regions of symbolic size (the callee space of sk bytes):  *)
(* kept as one implication from T while the code runs (stores check every    *)
(* memory fact against every fact of disjointness), and restored before the  *)
(* call that needs them                                                      *)

let S2N_TKGKM_STASH_TAC =
  W(fun (asl,w) ->
    let ths = filter (fun (_,th) ->
      let c = concl th in
      free_in `sk:num` c &&
      (match strip_comb c with
         (Const("nonoverlapping",_),_) -> true | _ -> false)) asl in
    if ths = [] then ALL_TAC else
    let c = end_itlist CONJ (map snd ths) in
    MAP_EVERY (fun (_,th) -> UNDISCH_THEN (concl th) (K ALL_TAC)) ths THEN
    LABEL_TAC "stash" (DISCH `T` c));;

let S2N_TKGKM_UNSTASH_TAC =
  REMOVE_THEN "stash" (fun th -> STRIP_ASSUME_TAC(MP th TRUTH));;

(* The same for the facts of disjointness that the stores of the frame do    *)
(* not use (those not about the frame of the function), until the call of    *)
(* s2n_key_material_init                                                     *)

let S2N_TKGKM_STASH2_TAC =
  let fr = `stackpointer:int64,1712` in
  W(fun (asl,w) ->
    let ths = filter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) -> a <> fr && b <> fr
      | _ -> false) asl in
    if ths = [] then ALL_TAC else
    let c = end_itlist CONJ (map snd ths) in
    MAP_EVERY (fun (_,th) -> UNDISCH_THEN (concl th) (K ALL_TAC)) ths THEN
    LABEL_TAC "stash2" (DISCH `T` c));;

let S2N_TKGKM_UNSTASH2_TAC =
  REMOVE_THEN "stash2" (fun th -> STRIP_ASSUME_TAC(MP th TRUTH));;

(* The 32-bit mode in W1 at s0 as the zero extension of the ghost x1 of X1   *)

let S2N_TKGKM_WGHOST_TAC =
  W(fun (asl,w) ->
    let l = `read W1 s0` in
    let md = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                   lhand(concl th) = l) asl))) in
    SUBGOAL_THEN (mk_eq(`word_zx(x1:int64):int32`,md)) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = l)) THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `x1:int64`
                            then REWRITE_TAC[WREG_EXPAND_CLAUSES;
                                   READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                                   th]
                            else NO_TAC) THEN
      MESON_TAC[];
      ALL_TAC]);;

let S2N_TKGKM_PREP_TAC =
  S2N_TKGKM_FLIP_STACK_TAC THEN
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1712):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `1712`; `word pc:int64`;
                `libs2n_size:num`] S2N_TKGKM_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_TKGKM_WGHOST_TAC THEN S2N_TKGKM_STASH_TAC THEN
  S2N_TKGKM_STASH2_TAC;;

let S2N_TKGKM_KMI_ARGS =
  [`km:int64`; `conn:int64`; `sec:int64`; `cs:int64`; `ra:int64`;
   `ciph:int64`; `ver:byte`; `halg:int32`; `ctype:int32`; `ivb:byte`;
   `mks:byte`; `kms:byte`; `mac:num`; `iv:num`; `pc:num`; `read X30 s`;
   `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;


(* ------------------------------------------------------------------------- *)
(* The blobs of the mode in the key material for the call of                 *)
(* s2n_tls13_key_schedule_get_keying_material: the key and IV blobs and      *)
(* their data (offsets into the key block) for mdv word 1 or word 0.         *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_BLOBS mdv =
  let kmw t = mk_comb(mk_comb(`word_add:int64->int64->int64`,`km:int64`),
                      mk_comb(`word:num->int64`,t)) in
  if mdv = `word 1:int32` then
    kmw `208`, kmw `256`, kmw `2 * mac`, kmw `2 * mac + 2 * val(kms:byte)`
  else
    kmw `232`, kmw `280`, kmw `2 * mac + val(kms:byte)`,
    kmw `2 * mac + 2 * val(kms:byte) + iv`;;

(* The facts about the key, the IV and their data in the hypotheses of the   *)
(* callee, as the call instantiates them                                     *)

let S2N_TKGKM_KM_FACTS mdv =
  let key,ivp,kd,id = S2N_TKGKM_BLOBS mdv in
  let th = SPEC_ALL (S2N_TKGKM_GKM_TH mdv) in
  let vs = frees (concl th) in
  let v n = find (fun t -> fst(dest_var t) = n &&
                  (n <> "iv" || type_of t = `:int64`)) vs in
  let th' = INST [key,v "key"; ivp,v "iv"; kd,v "kdata";
                  `word_zx(kms:byte):int32`,v "ksize"; id,v "idata";
                  `word iv:int32`,v "isize"] th in
  let hyps = conjuncts(lhand(concl th')) in
  let imp = find (fun t -> is_imp t &&
                   can (find_term ((=) key)) (rand t)) hyps in
  filter (fun c -> match c with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),p)),_) ->
        mem (fst(dest_pair p)) [key; ivp; kd; id]
    | _ -> false) (conjuncts(rand imp));;

(* One fact nonoverlapping (a,m) (b,n) for subregions of the key material    *)

let S2N_TKGKM_KMNO_TAC =
  let is_km t = t = `km:int64` ||
    (match t with
       Comb(Comb(Const("word_add",_),k),Comb(Const("word",_),_)) ->
         k = `km:int64`
     | _ -> false) in
  let off t = if t = `km:int64` then `0` else rand(rand t) in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        if is_km a && is_km b then
          let i = off a and j = off b in
          (MATCH_MP_TAC S2N_TKGKM_SUB2 THEN S2N_TKGKM_ARITH_TAC) ORELSE
          (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
           MATCH_MP_TAC S2N_TKGKM_SUB2 THEN S2N_TKGKM_ARITH_TAC)
        else if is_km a then
          MATCH_MP_TAC S2N_TKGKM_SUB THEN EXISTS_TAC `304` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_TKGKM_ARITH_TAC]
        else if is_km b then
          ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
          MATCH_MP_TAC S2N_TKGKM_SUB THEN EXISTS_TAC `304` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; S2N_TKGKM_ARITH_TAC]
        else failwith "S2N_TKGKM_KMNO_TAC"
    | _ -> failwith "S2N_TKGKM_KMNO_TAC");;

let S2N_TKGKM_KM_FACTS_TAC mdv =
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t (fun th ->
      ASSUME_TAC th THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL] th))) THENL
     [REWRITE_TAC[ALL; S2N_TKGKM_ZX8V] THEN
      FIRST_ASSUM(fun th ->
        if concl th = `val(word iv:int32) = iv` then REWRITE_TAC[th]
        else NO_TAC) THEN
      REPEAT CONJ_TAC THEN S2N_TKGKM_KMNO_TAC;
      ALL_TAC]) (S2N_TKGKM_KM_FACTS mdv);;

(* ------------------------------------------------------------------------- *)
(* The run of a path: the call of s2n_key_material_init (its outcome split), *)
(* then for the mode mdv that of s2n_tls13_key_schedule_get_keying_material  *)
(* (its outcomes split); branches decided by the assumptions.                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_BRANCH_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let asms = filter (fun t -> not(concl t = concl th) &&
      (let c = concl t in
       not(can (find_term (fun u -> match u with
                 Const("read",_) -> true | _ -> false)) c))) (map snd asl) in
    let cc = S2N_TKGKM_ZX_CONV THENC REWRITE_CONV (S2N_TKGKM_SUBK_THS @ asms)
             THENC DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV THENC
             REWRITE_CONV[] in
    let th' = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV cc)) THENC
                                  REWRITE_CONV[COND_CLAUSES])) th in
    if is_cond(rand(concl th')) then
      failwith "S2N_TKGKM_BRANCH_TAC: branch not decided"
    else
      UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC th');;

let S2N_TKGKM_GKM_ARGS mdv =
  let key,ivp,kd,id = S2N_TKGKM_BLOBS mdv in
  [`conn:int64`; ivp; key; `sec:int64`; `cs:int64`; `ra:int64`;
   `ciph:int64`; `prf:int32`; `kms:byte`; `est:int32`; `slot:int64`;
   `sv:byte list`; kd; `word_zx(kms:byte):int32`; id; `word iv:int32`;
   `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
   `HL:num->num`; `m:num`; `pc:num`; `read X30 s`; `stackpointer:int64`;
   `tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

(* The memory facts that the rest of a path does not need after the call of  *)
(* s2n_key_material_init (those about the fields that only it reads, and     *)
(* the blobs other than the key and IV blobs of the mode), and the facts     *)
(* about the stack regions other than the window of                          *)
(* s2n_tls13_key_schedule_get_keying_material after its preparation: every   *)
(* step and call checks each memory fact against the frames                  *)

let S2N_TKGKM_DROP_READS_TAC mdv =
  let kmw n = mk_comb(mk_comb(`word_add:int64->int64->int64`,`km:int64`),
                      mk_comb(`word:num->int64`,mk_small_numeral n)) in
  let keep = map kmw (if mdv = `word 1:int32` then [208; 216; 256; 264]
                      else [232; 240; 280; 288]) in
  let gone = [`word_add conn (word 163):int64`;
              `word_add ra (word 8):int64`; `ciph:int64`;
              `word_add ciph (word 8):int64`;
              `word_add ciph (word 10):int64`] in
  let addr c = match c with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
           Comb(_,a))),_) -> a
    | _ -> failwith "addr" in
  let km_based a = a = `km:int64` ||
    (match a with
       Comb(Comb(Const("word_add",_),k),_) -> k = `km:int64` | _ -> false) in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_eq c &&
    (try let a = addr(lhand c) in
         mem a gone || (km_based a && not(mem a keep))
     with Failure _ -> false))));;

let S2N_TKGKM_DROP_BIG_TAC =
  let big = [`word_sub stackpointer (word sk):int64,sk + 1712`;
             `word_sub stackpointer (word sk):int64,sk`] in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),a),b) -> mem a big || mem b big
    | _ -> false)));;

(* The frame of the function above the window of a callee (as                *)
(* S2N_TKSSK_STACK_ABOVE of s2n_tls13_key_schedule_set_key_proof.ml)         *)

let S2N_TKGKM_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TKGKM_ABOVE_TAC =
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `1664`; `1712`]
          S2N_TKGKM_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* The call of s2n_tls13_key_schedule_get_keying_material for the mode mdv   *)
(* at the step k: the theorem instantiated and its hypotheses discharged as  *)
(* in S2N_TKGKM_SIM_TAC, then its precondition at the current state proved   *)
(* first, so that the facts that the rest of the path does not need (all     *)
(* the memory facts but the saved registers in the frame, the facts of       *)
(* disjointness about the structures read) can be dropped before the big     *)
(* step, which checks each kept fact against the callee's frame.             *)

let S2N_TKGKM_GKM_CALL_TAC mdv k =
  let ex = S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let subth = REWRITE_RULE[lth] (S2N_TKGKM_GKM_TH mdv) in
  let keep = map (fun n -> mk_comb(mk_comb(`word_add:int64->int64->int64`,
                     `stackpointer:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral n)))
                 [1664; 1672; 1680; 1688; 1696; 1704] in
  let addr c = match c with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
           Comb(_,a))),_) -> a
    | _ -> failwith "addr" in
  let gone = [`conn:int64`; `sec:int64`; `cs:int64`; `ra:int64`;
              `ciph:int64`; `slot:int64`; `ea:int64`] in
  let nono_tac =
    NONOVERLAPPING_TAC ORELSE
    (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (REPEAT STRIP_TAC THEN S2N_TKGKM_DISCH_TAC THEN S2N_TKGKM_FLIP_STACK_TAC
     THEN ALLOC_STACK_TAC THEN NONOVERLAPPING_TAC) in
  let sname' = "s"^string_of_int k in
  W(fun (asl,w) ->
    let s = rand w in
    let ilist = map (vsubst[s,`s:armstate`]) (S2N_TKGKM_GKM_ARGS mdv) in
    let th = TWEAK_PC_OFFSET(SPECL ilist subth) in
    MP_TAC th THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      nono_tac;
      ALL_TAC] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      let ens = lhand w in
      let p = rand(rator(rator ens)) in
      let pre = rhs(concl(BETA_CONV(mk_comb(p,s)))) in
      SUBGOAL_THEN pre ASSUME_TAC THENL
       [ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]; ALL_TAC]) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in
      (is_eq c && (try not(mem (addr(lhand c)) keep) with Failure _ -> false))
      ||
      (match strip_comb c with
         (Const("nonoverlapping",_),_) ->
            exists (fun v -> free_in v c) gone
       | _ -> false)))) THEN
    ARM_BIGSTEP_TAC ex sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC]))));;

(* The key and IV data of the callee's frame apart from the frame of the     *)
(* function (the saved registers that the code reloads after the call)       *)

let S2N_TKGKM_FRAME_SLOTS_TAC mdv =
  let key,ivp,kd,id = S2N_TKGKM_BLOBS mdv in
  let fr = `word_add stackpointer (word 1664):int64,48` in
  let mk_no a b = mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  a),b) in
  SUBGOAL_THEN (mk_no `km:int64,304` fr) ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (d,n) ->
    SUBGOAL_THEN (mk_no (mk_pair(d,n)) fr) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_TKGKM_SUB THEN EXISTS_TAC `304` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_TKGKM_ZX8V] THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val(word iv:int32) = iv` then REWRITE_TAC[th]
          else NO_TAC) THEN
        S2N_TKGKM_ARITH_TAC];
      ALL_TAC])
   [kd,`val(word_zx(kms:byte):int32)`; id,`val(word iv:int32)`];;

let S2N_TKGKM_RUN_TAC mdv =
  let ex = S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let kmi_tac k =
    S2N_TKGKM_UNSTASH2_TAC THEN
    S2N_TKGKM_SIM_TAC (lth,ex,S2N_TKGKM_KMI_TH) S2N_TKGKM_KMI_ARGS k
    THEN REPEAT S2N_TKGKM_COND_TAC THEN
    (if mdv = `md:int32` then ALL_TAC else S2N_TKGKM_DROP_READS_TAC mdv)
  and gkm_tac k =
    S2N_TKGKM_WREG_TAC `read X1:armstate->int64` `read W1` THEN
    S2N_TKGKM_WREG_TAC `read X2:armstate->int64` `read W2` THEN
    S2N_TKGKM_UNSTASH_TAC THEN S2N_TKGKM_ABOVE_TAC THEN
    S2N_TKGKM_SUBSTACK_TAC 1712 1664 THEN S2N_TKGKM_DROP_BIG_TAC THEN
    S2N_TKGKM_KM_FACTS_TAC mdv THEN S2N_TKGKM_FRAME_SLOTS_TAC mdv THEN
    MAP_EVERY (fun i ->
      MP_TAC(SPECL [`km:int64`; `304`; mk_small_numeral i] S2N_TKGKM_NONZERO)
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                           DISCH_TAC])
     (if mdv = `word 1:int32` then [208; 256] else [232; 280]) THEN
    S2N_TKGKM_GKM_CALL_TAC mdv k THEN
    S2N_TKGKM_DROP_TAC `word_sub (stackpointer:int64) (word sk)` THEN
    REPEAT S2N_TKGKM_COND_TAC THEN
    TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
      is_disj(concl th) &&
      can (find_term ((=) `read X0:armstate->int64`)) (concl th)))) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_key_material_init", kmi_tac;
    layout "s2n_tls13_key_schedule_get_keying_material", gkm_tac]) in
  let rec drive n g =
    if n = 0 then failwith "S2N_TKGKM_RUN_TAC: too many branches" else
    (run THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pc = S2N_TKGKM_VALUE asl `read PC:armstate->int64` s in
       if is_cond pc then S2N_TKGKM_BRANCH_TAC THEN drive (n - 1)
       else ALL_TAC)) g in
  drive 4;;

let S2N_TKGKM_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TKGKM_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TKGKM_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TKGKM_CONTAINED_TAC");;


(* contained (word_add km (word e),n) (km,304) for an offset e and a length  *)
(* n bounded by the sizes of the key material                                *)

let S2N_TKGKM_KMCONT_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),_)),
           Comb(Comb(Const(",",_),b),_))
        when b = `km:int64` ->
        let e = match a with
            Comb(Comb(Const("word_add",_),k),Comb(Const("word",_),e))
              when k = b -> e
          | _ -> failwith "S2N_TKGKM_KMCONT_TAC" in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        REWRITE_TAC[WORD_RULE `word_sub (word_add km (word x)) km:int64 =
                               word x`] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [e; e] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        REWRITE_TAC[S2N_TKGKM_ZX8V] THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val(word iv:int32) = iv` then REWRITE_TAC[th]
          else NO_TAC) THEN
        S2N_TKGKM_ARITH_TAC
    | _ -> failwith "S2N_TKGKM_KMCONT_TAC");;

let S2N_TKGKM_LEAF2_TAC =
  let cont_tac =
    S2N_TKGKM_CONTAINED_TAC ORELSE S2N_TKGKM_KMCONT_TAC ORELSE
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) when a = b ->
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN
          REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           FIRST_ASSUM(fun th ->
             if concl th = mk_neg(mk_binop `(<):num->num->bool` n m)
             then MP_TAC th THEN ARITH_TAC else NO_TAC))
      | _ -> NO_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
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

let S2N_TKGKM_SUBSUMED2_TAC =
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
      | _ -> S2N_TKGKM_LEAF2_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;


let S2N_TKGKM_FRAME2_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TKGKM_SUBSUMED2_TAC;;


(* The memory of AWS-LC at the end: the value of the existential             *)

let S2N_TKGKM_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let l = lhand c1 in
    let v = if is_eq c1 && rand c1 = x && not(is_comb l) then l
            else S2N_TKGKM_VALUE asl (rator l) (rand l) in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[]);;

let S2N_TKGKM_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKGKM_FRAME2_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKGKM_KA_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKGKM_PATH_TAC mdv =
  S2N_TKGKM_PREP_TAC THEN S2N_TKGKM_RUN_TAC mdv THEN S2N_TKGKM_END_TAC;;

let S2N_TKGKM_MAIN_TAC =
  let split p =
    ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
     [S2N_TKGKM_PATH_TAC `md:int32`;
      S2N_TKGKM_VAL_TAC p THEN S2N_TKGKM_DISCH_TAC] in
  let numeral_conv = DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV in
  S2N_TKGKM_SETUP_TAC THEN
  split `conn:int64` THEN split `sec:int64` THEN split `cs:int64` THEN
  split `ra:int64` THEN split `ciph:int64` THEN split `km:int64` THEN
  ASM_CASES_TAC `~(val(ctype:int32) = 3) /\ 8 < val(halg:int32)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_TKGKM_PATH_TAC `md:int32`; ALL_TAC] THEN
  ASM_CASES_TAC `160 < 2 * mac + 2 * val(kms:byte) + 2 * iv` THEN
  ASM_REWRITE_TAC[] THENL [S2N_TKGKM_PATH_TAC `md:int32`; ALL_TAC] THEN
  SUBGOAL_THEN `val(word iv:int32) = iv` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `~(160 < 2 * mac + 2 * val(kms:byte) + 2 * iv)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `md:int32 = word 1 \/ md = word 0` MP_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC numeral_conv THEN
    UNDISCH_TAC `val(md:int32) <= 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ] o CONV_RULE numeral_conv) THEN
  CONV_TAC numeral_conv THEN REWRITE_TAC[ARITH_EQ] THENL
   [S2N_TKGKM_PATH_TAC `word 1:int32`; S2N_TKGKM_PATH_TAC `word 0:int32`];;


(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
   (S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    S2N_TKGKM_MAIN_TAC);;
