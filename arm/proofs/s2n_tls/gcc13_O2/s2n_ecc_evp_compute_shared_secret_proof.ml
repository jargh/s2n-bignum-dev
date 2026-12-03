(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_evp_compute_shared_secret_spec.ml: the    *)
(* NULL tests are split on first; then the paths through the calls (of       *)
(* AWS-LC's functions through the PLT with the contracts, of                 *)
(* s2n_is_in_fips_mode, and of s2n_alloc and s2n_free through the heap) are  *)
(* simulated by S2N_RUN_TAC, with handlers that split on the results of the  *)
(* contracts, on the length of the secret and the allocation (after the      *)
(* first derivation) and on the branches of the code on data (the group and  *)
(* the FIPS mode), whose meaning the postcondition does not need. The        *)
(* helpers are those of s2n_ecc_evp_write_params_point_proof.ml (calls of    *)
(* AWS-LC and the decoder) and s2n_stuffer_alloc_proof.ml (the heap), with   *)
(* the subsumption of frames of utils/alloc_call.ml for stack regions at     *)
(* symbolic offsets.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ecc_evp_compute_shared_secret"; "plt_tls_get_addr";
    "plt_EVP_PKEY_get1_EC_KEY"; "plt_EC_KEY_check_fips";
    "plt_EC_KEY_check_key"; "plt_EC_KEY_free"; "plt_EVP_PKEY_CTX_new";
    "plt_EVP_PKEY_derive_init"; "plt_EVP_PKEY_derive_set_peer";
    "plt_EVP_PKEY_derive"; "plt_EVP_PKEY_CTX_free"];;

(* ------------------------------------------------------------------------- *)
(* Calls of AWS-LC functions and the decoder (as in                          *)
(* s2n_ecc_evp_write_params_point_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_WREGS_TAC sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let t =
        match r with
          Comb(Const("word_zx",_),t) when type_of t = `:int32` -> t
        | Comb(Const("word",_),n) when is_numeral n ->
            mk_comb(`word:num->int32`,n)
        | _ -> fail() in
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;

let S2N_ECCS_SIDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  FIRST
   [REWRITE_TAC[nonoverlapping_modulo; LT] THEN NO_TAC;
    NONOVERLAPPING_TAC;
    REWRITE_TAC[option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
                EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
                EVP_CTX_VAL_DISTINCT] THEN
    W(fun (asl,w) ->
      let kvs = filter (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),_) -> true
        | _ -> false) (map snd asl) in
      MESON_TAC kvs)];;

let S2N_ECCS_CONTRACT_SIM_TAC execth contract_th ilist0 n =
  let sname' = "s"^string_of_int n in
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  MP_TAC(SPECL ilist contract_th) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  W(fun (asl,w) ->
    if is_imp w && is_imp(lhand w) then
      ANTS_TAC THENL [S2N_ECCS_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

(* After a call whose frame fact is evp_kex_frame kv ko m1 p m2, with m2     *)
(* the contents of AWS-LC's region in the state sN: each fact kv m1 x = v    *)
(* about another object x carried over to m2.                                *)

let S2N_ECCS_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m1 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m2 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let s2n_eccs_inj =
  [option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
   EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
   EVP_CTX_VAL_DISTINCT];;

let S2N_ECCS_NEQ1 = prove
 (`!(kv:num->int64->kex_obj option) m x p a b.
        kv m x = a /\ kv m p = b /\ ~(a = b) ==> ~(x = p)`,
  MESON_TAC[]);;

let S2N_ECCS_NEQ2 = prove
 (`!(kv:num->int64->kex_obj option) m x p a Q.
        kv m x = SOME a /\ ~(x = word 0) /\
        (~(p = word 0) ==> kv m p = NONE /\ Q)
        ==> ~(x = p)`,
  MESON_TAC[option_DISTINCT]);;

(* A key is not the EC_KEY that EVP_PKEY_get1_EC_KEY returned.               *)

let S2N_ECCS_NEQ3 = prove
 (`!(kv:num->int64->kex_obj option) m m' x p a.
        kv m x = SOME(Kex_pkey a) /\ ~(x = word 0) /\
        (~(p = word 0)
         ==> ?n. kv m' p = SOME(Kex_ec_key n) /\
                 kv m p = (if n = 0 then NONE
                           else SOME(Kex_ec_key(n - 1))))
        ==> ~(x = p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `x:int64 = p`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; KEX_OBJ_DISTINCT]);;

let S2N_ECCS_PROPAGATE_TAC n =
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int n,`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let m2 = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    let fth = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("evp_kex_frame",_),[_;_;_;_;m2'] -> m2' = m2
      | _ -> false) asl) in
    let m1 = el 2 (snd(strip_comb(concl fth)))
    and p = el 3 (snd(strip_comb(concl fth))) in
    let facts = mapfilter (fun (_,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),m1'),x)),v)
          when m1' = m1 && x <> p && x <> `word 0:int64` -> (x,v,th)
      | _ -> fail()) asl in
    let pfacts = mapfilter (fun (_,th) ->
      let c = concl th in
      if (is_imp c && lhand c = mk_neg(mk_eq(p,`word 0:int64`))) ||
         (is_eq c && lhs c = mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                             m1),p))
      then th else fail()) asl in
    let neq_tac x th =
      let nzx = mapfilter (fun (_,th) ->
        if concl th = mk_neg(mk_eq(x,`word 0:int64`)) then th else fail())
        asl in
      let byfact pf g =
        let c = concl pf in
        if is_eq c then
          let ne = EQF_ELIM(REWRITE_CONV s2n_eccs_inj (mk_eq(rhs(concl th),
                                                            rhs c))) in
          ACCEPT_TAC(MATCH_MP S2N_ECCS_NEQ1 (CONJ th (CONJ pf ne))) g
        else
          FIRST (map (fun lem g ->
                   ACCEPT_TAC(MATCH_MP lem (CONJ th (CONJ (hd nzx) pf))) g)
                 [S2N_ECCS_NEQ2; S2N_ECCS_NEQ3]) g in
      FIRST(FIRST_ASSUM ACCEPT_TAC :: map byfact pfacts) in
    let one (x,v,th) =
      TRY(SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                              m2),x),v))
           ASSUME_TAC THENL
          [MATCH_MP_TAC S2N_ECCS_KEEP THEN
           MAP_EVERY EXISTS_TAC [`ko:num->K`; m1; p] THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN neq_tac x th;
           ALL_TAC]) in
    MAP_EVERY one facts);;

let S2N_ECCS_CALL_AT_TAC ex label ilist n =
  S2N_ECCS_WREGS_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let mv = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    let x0 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
               lhs(concl th) = mk_comb(`read X0:armstate->int64`,sv)) asl))) in
    let nref = try
      let c = concl(snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),x)),
               Comb(Const("SOME",_),Comb(Const("Kex_ec_key",_),_))) ->
            mm = mv && x = x0
        | _ -> false) asl)) in
      [rand(rand(rhs c)),`nref:num`]
      with Failure _ -> [] in
    REMOVE_THEN label (fun th ->
      S2N_ECCS_CONTRACT_SIM_TAC ex th
        (map (subst ((mv,`m:num`)::nref)) ilist) n THEN
      LABEL_TAC label th)) THEN
  TRY(S2N_ECCS_PROPAGATE_TAC n);;

let S2N_ECCS_STUB_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3));;

let S2N_ECCS_CALL_TAC ex label ilist k =
  S2N_ECCS_STUB_TAC ex k THEN S2N_ECCS_CALL_AT_TAC ex label ilist (k + 4);;

let S2N_ECCS_X0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_ECCS_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let s2n_eccs_kv_facts asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),x)),v) -> (mm,x,v,th)
    | _ -> fail()) asl;;

let s2n_eccs_frames asl =
  mapfilter (fun (_,th) ->
    match strip_comb(concl th) with
      Const("evp_kex_frame",_),[_;_;m1;p;m2] -> (m1,p,m2,th)
    | _ -> fail()) asl;;

(* Two facts about kv at the same object and contents: their values are      *)
(* equal, and a variable among them (as v of ?v. kv m p = SOME(Kex_pkey v))  *)
(* is replaced by the other value.                                           *)

let S2N_ECCS_UNIFY_TAC =
  let inj = [option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ] in
  let step (asl,w as g) =
    let kvf = s2n_eccs_kv_facts asl in
    let pairs = flat(map (fun (m1,x1,v1,th1) ->
      mapfilter (fun (m2,x2,v2,th2) ->
        if m1 = m2 && x1 = x2 && v1 <> v2 then (th1,th2) else fail()) kvf)
      kvf) in
    let try_pair (th1,th2) =
      let eth = REWRITE_RULE inj (TRANS (SYM th1) th2) in
      let c = concl eth in
      if is_eq c && is_var(lhs c) && not(vfree_in (lhs c) (rhs c))
      then SUBST_ALL_TAC eth
      else if is_eq c && is_var(rhs c) && not(vfree_in (rhs c) (lhs c))
      then SUBST_ALL_TAC(SYM eth)
      else failwith "S2N_ECCS_UNIFY_TAC" in
    FIRST (map try_pair pairs) g in
  REPEAT step;;

let S2N_ECCS_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_ECCS_PTR_RESULT_TAC k =
  W(fun g ->
    let r = S2N_ECCS_X0 k g in
    ASM_CASES_TAC (mk_eq(r,`word 0:int64`)) THENL
     [ALL_TAC;
      S2N_ECCS_RESOLVE_TAC THEN S2N_ECCS_UNIFY_TAC THEN S2N_ECCS_VALS_TAC]);;

let S2N_ECCS_INT_RESULT_TAC k =
  W(fun g ->
    let r = S2N_ECCS_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL
     [S2N_ECCS_RESOLVE_TAC THEN S2N_ECCS_UNIFY_TAC THEN S2N_ECCS_VALS_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of the decoder at the end of a path. The   *)
(* frames of the calls are evp_kex_frame kv ko m1 p m2 facts; objects at     *)
(* which kv is SOME and NONE in the same contents are different              *)
(* (S2N_ECCS_NEQ_TAC); the facts about kv are carried along the frames in    *)
(* both directions (S2N_ECCS_CLOSURE_TAC); the frame of the statement is     *)
(* shown pointwise, with a split on the objects of the calls                 *)
(* (S2N_ECCS_KFRAME_TAC), and its other facts by rewriting.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_KV_NEQ = prove
 (`!(kv:num->int64->kex_obj option) m a b u.
        kv m a = SOME u /\ kv m b = NONE ==> ~(a = b) /\ ~(b = a)`,
  MESON_TAC[option_DISTINCT]);;

let S2N_ECCS_NEQ_TAC =
  W(fun (asl,w) ->
    let kvf = s2n_eccs_kv_facts asl in
    let somes = filter (fun (_,_,v,_) ->
      is_comb v && is_const(rator v) && fst(dest_const(rator v)) = "SOME")
      kvf
    and nones = filter (fun (_,_,v,_) -> is_const v) kvf in
    let cs = map (concl o snd) asl in
    let new_ths = flat(map (fun (m1,a,_,th1) ->
      mapfilter (fun (m2,b,_,th2) ->
        if m1 = m2 && a <> b && not(mem (mk_neg(mk_eq(a,b))) cs)
        then MATCH_MP S2N_ECCS_KV_NEQ (CONJ th1 th2) else fail()) nones)
      somes) in
    MAP_EVERY STRIP_ASSUME_TAC new_ths);;

let S2N_ECCS_KEEP_BACK = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m2 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m1 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_ECCS_CLOSURE_TAC =
  let setify_thms ths =
    let rec go seen acc l = match l with
        [] -> rev acc
      | th::t -> if mem (concl th) seen then go seen acc t
                 else go (concl th::seen) (th::acc) t in
    go [] [] ths in
  let step (asl,w as g) =
    let frames = s2n_eccs_frames asl and kvf = s2n_eccs_kv_facts asl in
    let cs = map (concl o snd) asl in
    let known t = mem t cs in
    let derive lemma (mf,p,mt,fth) (mm,x,v,th) =
      let target = mk_eq(mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                         mt),x),v) in
      if known target || x = p || x = `word 0:int64` then fail() else
      let nz = find (fun t -> t = mk_neg(mk_eq(x,`word 0:int64`))) cs
      and np = if p = `word 0:int64` then mk_neg(mk_eq(x,p))
               else find (fun t -> t = mk_neg(mk_eq(x,p))) cs in
      let nzth = snd(find (fun (_,th) -> concl th = nz) asl)
      and npth = snd(find (fun (_,th) -> concl th = np) asl) in
      MATCH_MP lemma (CONJ fth (CONJ th (CONJ nzth npth))) in
    let fwd = flat(map (fun (m1,p,m2,fth) ->
      mapfilter (fun (mm,x,v,th) ->
        if mm = m1 then derive S2N_ECCS_KEEP (m1,p,m2,fth) (mm,x,v,th)
        else fail()) kvf) frames)
    and bwd = flat(map (fun (m1,p,m2,fth) ->
      mapfilter (fun (mm,x,v,th) ->
        if mm = m2 then derive S2N_ECCS_KEEP_BACK (m2,p,m1,fth) (mm,x,v,th)
        else fail()) kvf) frames) in
    let news = setify_thms (fwd @ bwd) in
    if news = [] then failwith "S2N_ECCS_CLOSURE_TAC" else
    MAP_EVERY ASSUME_TAC news g in
  REPEAT(S2N_ECCS_NEQ_TAC THEN step) THEN S2N_ECCS_NEQ_TAC;;

let S2N_ECCS_NULLS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    rhs(concl th) = `word 0:int64`)));;

let S2N_ECCS_KFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      Const("evp_kex_frame",_),[kv;ko;m0;p;mn] ->
        let frames = s2n_eccs_frames asl in
        let objs = setify(filter (fun ob -> ob <> p && ob <> `word 0:int64`)
                            (map (fun (_,ob,_,_) -> ob) frames)) in
        let rules = map (fun (_,_,_,th) ->
          REWRITE_RULE[evp_kex_frame] th) frames in
        let xv = `x:int64` in
        REWRITE_TAC[evp_kex_frame] THEN CONJ_TAC THENL
         [X_GEN_TAC xv THEN STRIP_TAC THEN
          MAP_EVERY (fun ob ->
            ASM_CASES_TAC (mk_eq(xv,ob)) THENL
             [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
              NO_TAC;
              ALL_TAC]) objs THEN
          ASM_SIMP_TAC(map CONJUNCT1 rules);
          REWRITE_TAC(map CONJUNCT2 rules)]
    | _ ->
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
                  EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ] THEN
      MESON_TAC[]);;

(* Splits on the objects whose being NULL is not known, with the             *)
(* implications about them resolved.                                         *)

let S2N_ECCS_SPLIT_NULLS_TAC =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let xs = setify(mapfilter (fun c ->
      if is_imp c then
        match lhand c with
          Comb(Const("~",_),Comb(Comb(Const("=",_),x),z))
            when z = `word 0:int64` && is_var x -> x
        | _ -> fail()
      else fail()) cs) in
    let xs = filter (fun x ->
      not(mem (mk_neg(mk_eq(x,`word 0:int64`))) cs) &&
      not(mem (mk_eq(x,`word 0:int64`)) cs)) xs in
    MAP_EVERY (fun x ->
      ASM_CASES_TAC (mk_eq(x,`word 0:int64`)) THEN
      TRY S2N_ECCS_RESOLVE_TAC THEN S2N_ECCS_VALS_TAC) xs);;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_CONTAINED_TAC =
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
    | _ -> failwith "S2N_ECCS_CONTAINED_TAC");;

let S2N_ECCS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ECCS_CONTAINED_TAC) in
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

let S2N_ECCS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ECCS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ECCS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ECCS_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_ECCS_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ECCS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

let S2N_ECCS_SUBREGION_TAC (b,m) (a,n) d =
  let cth = prove
   (list_mk_comb(`contained:int64#num->int64#num->bool`,
                 [mk_pair(b,m); mk_pair(a,n)]),
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN (mk_eq(list_mk_icomb "word_sub" [b;a],
                        mk_comb(`word:num->int64`,mk_small_numeral d)))
     SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC) in
  let r1,r2 = CONJ_PAIR S2N_ECCS_SUB_NONOV in
  let reg = mk_pair(a,n) in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
        ASSUME_TAC(MATCH_MP r1 (CONJ cth th))
    | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
        ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP r1 (CONJ cth (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = reg ->
        ASSUME_TAC(MATCH_MP r2 (CONJ cth th))
    | _ -> ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_FRAME_SPLIT_CONV =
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

let S2N_ECCS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ECCS_FRAME_SPLIT_CONV tm in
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

let S2N_ECCS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ECCS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ECCS_FINAL_TAC sv =
  S2N_ECCS_IDEMPOT_TAC THEN S2N_ECCS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_ECCS_STACK_BOUND = prove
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

let S2N_ECCS_STACK_NORM_CONV =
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

let S2N_ECCS_SNAPSHOT_TAC sv =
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

let S2N_ECCS_HSIDE_TAC =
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
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_ECCS_SUB_TAC (execth,subth) =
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
    S2N_ECCS_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_ECCS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ECCS_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ECCS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ECCS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The fields of a blob whose 24 bytes are 0 (s2n_stuffer_alloc_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_ECCS_JOIN_INJ = prove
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

let S2N_ECCS_BYTES8_64 = prove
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

let S2N_ECCS_JOIN_0 = prove
 (`!(a:int32) (c:int32). word 0:int64 = word_join a c <=>
                         a = word 0 /\ c = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_ECCS_BYTES24_0 = prove
 (`!(b:int64) s.
     read (memory :> bytes(b,24)) s = 0
     ==> read (memory :> bytes64 b) s = word 0 /\
         read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN
  REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ; VAL_EQ_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:int64`; `s:armstate`] S2N_ECCS_BYTES64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s:armstate`]
               S2N_ECCS_BYTES8_64) THEN
  ASM_REWRITE_TAC[WORD_ZX_0; S2N_ECCS_JOIN_0] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the low half of a 64-bit size, and the empty secret.              *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_LOW32 = prove
 (`!(a:int64) n s.
     n < 2 EXP 32 /\ read (memory :> bytes64 a) s = word n
     ==> read (memory :> bytes32 a) s = word n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`memory`; `a:int64`; `s:armstate`]
    (el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:int64. word_subword x (0,32):int32`) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[WORD_SUBWORD_JOIN_LOWER; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `read (memory :> bytes32 a) s` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; DIV_1] THEN
  UNDISCH_TAC `n < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT;
           ARITH_RULE `n < 4294967296 ==> n < 18446744073709551616`] THEN
  MESON_TAC[]);;

let S2N_ECCS_VAL_LEN = prove
 (`!n. n < 2 EXP 32
       ==> val(word n:int64) = n /\ val(word n:int32) = n /\
           (word n:int32 = word 0 <=> n = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `2 EXP 32 = 4294967296`]) THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 4294967296 ==> n < 2 EXP 64`;
               ARITH_RULE `2 EXP 32 = 4294967296`]);;

(* ------------------------------------------------------------------------- *)
(* EC_KEY_free with the reference count n of the key instantiated (the       *)
(* simulation drops the quantified implication of the contract), and the     *)
(* frames of EVP_PKEY_get1_EC_KEY, the check and EC_KEY_free merged into one *)
(* that changes nothing, as the count is back to its value before.           *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCS_EKF_COR = prove
 (`!f ea el ev sk ka kl (kv:num->int64->kex_obj option) (ko:num->K).
     ec_key_free_contract f ea el ev sk ka kl kv ko
     ==> !key n m stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
           nonoverlapping (ka,kl) (ea,el) /\
           ~(key = word 0) /\ kv m key = SOME(Kex_ec_key n)
           ==> ensures arm
                (\s. read PC s = f /\
                     read SP s = stackpointer /\
                     read X30 s = returnaddress /\
                     read X0 s = key /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytes(ka,kl)) s = m)
                (\s. read PC s = returnaddress /\
                     ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                          evp_kex_frame kv ko m key m' /\
                          kv m' key = (if n = 0 then NONE
                                       else SOME(Kex_ec_key(n - 1))))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30] ,,
                 MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word sk),sk);
                   memory :> bytes(ka,kl)])`,
  REWRITE_TAC[ec_key_free_contract] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`key:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m':num` THEN ASM_MESON_TAC[]);;

let S2N_ECCS_COLLAPSE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m0 m1 m2 m3 r.
        evp_kex_frame kv ko m0 r m1 /\ evp_kex_frame kv ko m1 (word 0) m2 /\
        evp_kex_frame kv ko m2 r m3 /\ kv m3 r = kv m0 r
        ==> evp_kex_frame kv ko m0 (word 0) m3`,
  REWRITE_TAC[evp_kex_frame] THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `q:int64 = r` THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let S2N_ECCS_COLLAPSE_TAC n =
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int n,`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let m3 = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    let frames = s2n_eccs_frames asl in
    let m2,r,_,f3 = find (fun (_,_,mm,_) -> mm = m3) frames in
    let m1,_,_,f2 = find (fun (_,p,mm,_) ->
                      mm = m2 && p = `word 0:int64`) frames in
    let m0,_,_,f1 = find (fun (_,p,mm,_) -> mm = m1 && p = r) frames in
    let kvf = s2n_eccs_kv_facts asl in
    let _,_,v3,th3 = find (fun (mm,x,_,_) -> mm = m3 && x = r) kvf in
    let _,_,_,th0 = find (fun (mm,x,v,_) -> mm = m0 && x = r && v = v3)
                      kvf in
    let cth = MATCH_MP S2N_ECCS_COLLAPSE
                (CONJ f1 (CONJ f2 (CONJ f3 (TRANS th3 (SYM th0))))) in
    MAP_EVERY (fun th -> FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
                 concl th' = concl th))) [f1; f2; f3] THEN
    ASSUME_TAC cth);;

let S2N_ECCS_EMPTY = prove
 (`!(l:byte list) (a:int64) s.
     LENGTH l = 0 ==> read (memory :> bytelist(a,LENGTH l)) s = l`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_EQ_NIL]) THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

(* For X25519 the length of the secret is 32 (the length query), so a       *)
(* secret of length 0 is not one of X25519                                   *)

let S2N_ECCS_NOT_X25519 = prove
 (`!(g:num) (l:byte list). (g = 948 ==> LENGTH l = 32) /\ LENGTH l = 0
                           ==> ~(g = 948)`,
  MESON_TAC[ARITH_RULE `~(0 = 32)`]);;

let S2N_ECCS_BYTELIST_NIL = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`[]:byte list`; `a:int64`; `s:armstate`] S2N_ECCS_EMPTY) THEN
  REWRITE_TAC[LENGTH]);;

(* A branch on data that the assumptions do not decide: a split on its       *)
(* condition.                                                                *)

let S2N_ECCS_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhs(concl th) = pct) asl) in
    if not(is_cond(rhs(concl pth))) then failwith "S2N_ECCS_BRANCH_TAC" else
    S2N_PC_TAC ths THEN
    W(fun (asl,w) ->
      let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhs(concl th) = pct) asl) in
      if is_cond(rhs(concl pth)) then
        let c,_ = dest_cond(rhs(concl pth)) in
        ASM_CASES_TAC c THEN S2N_PC_TAC ths
      else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and fm = sim S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let al = S2N_ECCS_SUB_TAC
   (ex,S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and fr = S2N_ECCS_SUB_TAC
   (ex,S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let call = S2N_ECCS_CALL_TAC ex in
  let std () = [`read X0 s`; `m:num`; `read SP s`; `read X30 s`] in
  let lent = `LENGTH((dh:num->num->byte list->byte list) g k pp)` in
  let known t = W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = t) asl then ALL_TAC
    else NO_TAC) in
  (* After the first derivation: the facts about the length, and the cases *)
  (* of the allocation                                                     *)
  let after_len k =
    let s = mk_var("s"^string_of_int k,`:armstate`) in
    TRY(known `LENGTH((dh:num->num->byte list->byte list) g k pp) < 2 EXP 32`
        THEN
        MP_TAC(MATCH_MP S2N_ECCS_VAL_LEN
          (ASSUME `LENGTH((dh:num->num->byte list->byte list) g k pp) <
                   2 EXP 32`)) THEN
        STRIP_TAC THEN
        FIRST_ASSUM(fun th ->
          let c = concl th in
          if is_eq c && lhs c = vsubst [s,`s:armstate`]
               `read (memory :> bytes64(word_add stackpointer (word 56))) s`
          then ASSUME_TAC(MATCH_MP S2N_ECCS_LOW32
                 (CONJ (ASSUME `LENGTH((dh:num->num->byte list->byte list)
                                       g k pp) < 2 EXP 32`) th))
          else NO_TAC) THEN
        ASM_CASES_TAC (mk_eq(lent,`0`)) THENL
         [FIRST_ASSUM(fun l0 -> FIRST_X_ASSUM(fun th ->
            let c = concl th in
            if is_eq c && is_comb(lhs c) &&
               (match strip_comb(lhs c) with
                  Var("alloc",_),[_;_] -> true | _ -> false)
            then ASSUME_TAC(REWRITE_RULE[l0] th) else NO_TAC)) THEN
          W(fun (asl,w) ->
            let l0 = snd(find (fun (_,th) -> concl th = mk_eq(lent,`0`))
                              asl)
            and ith = snd(find (fun (_,th) -> concl th =
              `g = 948 ==> LENGTH((dh:num->num->byte list->byte list)
                                  g k pp) = 32`) asl) in
            ASSUME_TAC(MATCH_MP S2N_ECCS_NOT_X25519 (CONJ ith l0)));
          ASM_CASES_TAC `p:int64 = word 0`]) in
  let derive k =
    S2N_ECCS_STUB_TAC ex k THEN
    W(fun (asl,w) ->
      let second = exists (fun (_,th) -> concl th =
        `LENGTH((dh:num->num->byte list->byte list) g k pp) < 2 EXP 32`)
        asl in
      let sv = mk_var("s"^string_of_int(k+3),`:armstate`) in
      let query = exists (fun (_,th) -> concl th =
        mk_eq(mk_comb(`read X1:armstate->int64`,sv),`word 0:int64`)) asl in
      (if query then
         S2N_ECCS_CALL_AT_TAC ex "derive_q"
          [`read X0 s`; `read X2 s`; `read (memory :> bytes64(read X2 s)) s`;
           `own:int64`; `peer:int64`; `g:num`; `k:num`; `pp:byte list`;
           `m:num`; `read SP s`; `read X30 s`] (k + 4)
       else
         S2N_ECCS_CALL_AT_TAC ex "derive_w"
          [`read X0 s`; `read X1 s`; `read X2 s`; `own:int64`; `peer:int64`;
           `g:num`; `k:num`; `pp:byte list`; `m:num`; `read SP s`;
           `read X30 s`] (k + 4)) THEN
      S2N_ECCS_INT_RESULT_TAC (k + 4) THEN
      (if second then ALL_TAC else after_len (k + 4))) in
  (* s2n_alloc and s2n_free through the heap *)
  let alloc_call k =
    S2N_ECCS_WREGS_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
    al [`shared_key:int64`; `word(LENGTH((dh:num->num->byte list->byte list)
                                        g k pp)):int32`;
        `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
        `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ECCS_BYTES24_0 o
          check (fun th -> concl th = vsubst
            [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`]
            `read (memory :> bytes(shared_key:int64,24)) s = 0`))) THEN
    TRY(known `~(p:int64 = word 0)` THEN
        ALLOC_RESULT_TAC
         `(alloc:H->num->int64#H) h
            (LENGTH((dh:num->num->byte list->byte list) g k pp)) =
          (p,h1)` THEN
        S2N_ECCS_RESOLVE_TAC THEN
        ALLOC_BLOCK_NONOVERLAPPING_TAC
         `EX (contained (p,LENGTH((dh:num->num->byte list->byte list)
                                   g k pp))) (regions:(int64#num)list)`)
  and free_call k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    ABBREV_TAC(mk_eq(`g16:byte`,vsubst [s,`s:armstate`]
      `read (memory :> bytes8(word_add shared_key (word 16))) s`)) THEN
    W(fun (asl,w) ->
      if exists (fun (_,th) -> concl th = mk_eq(lent,`0`)) asl then
        fr [`shared_key:int64`; `word 0:int64`; `word 0:int32`;
            `word 0:int32`; `g16:byte`; `h:H`; `cont:int64#num->num`;
            `h:H`; `pc:num`; `read X30 s`; `read SP s`;
            `regions:(int64#num)list`; `align:num`;
            `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
            `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
            `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
            `el:num`; `ev:num`] k
      else
        fr [`shared_key:int64`; `p:int64`;
            `word(LENGTH((dh:num->num->byte list->byte list) g k pp)):int32`;
            `word(LENGTH((dh:num->num->byte list->byte list) g k pp)):int32`;
            `g16:byte`; `h1:H`; `cont:int64#num->num`;
            `(free:H->int64->H) h1 p`; `pc:num`; `read X30 s`;
            `read SP s`; `regions:(int64#num)list`; `align:num`;
            `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
            `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
            `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
            `el:num`; `ev:num`] k) THEN
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ECCS_BYTES24_0 o
          check (fun th -> concl th = vsubst
            [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`]
            `read (memory :> bytes(shared_key:int64,24)) s = 0`))) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_is_in_fips_mode",
    (fun k -> fm [`fips:byte`; `pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_get1_EC_KEY",
    (fun k -> call "gek" (std()) k THEN S2N_ECCS_PTR_RESULT_TAC (k + 4));
    layout "plt_EC_KEY_check_fips",
    (fun k -> call "ckf"
       [`read X0 s`; `nref:num`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_ECCS_INT_RESULT_TAC (k + 4));
    layout "plt_EC_KEY_check_key",
    (fun k -> call "ckk"
       [`read X0 s`; `nref:num`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_ECCS_INT_RESULT_TAC (k + 4));
    layout "plt_EC_KEY_free",
    (fun k -> call "ekf"
       [`read X0 s`; `nref:num`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_ECCS_COLLAPSE_TAC (k + 4));
    layout "plt_EVP_PKEY_CTX_new",
    (fun k -> call "cnew" (std()) k THEN S2N_ECCS_PTR_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_derive_init",
    (fun k -> call "dinit" (std()) k THEN S2N_ECCS_INT_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_derive_set_peer",
    (fun k -> call "speer"
       [`read X0 s`; `read X1 s`; `own:int64`; `m:num`; `read SP s`;
        `read X30 s`] k THEN
     S2N_ECCS_INT_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_derive", derive;
    layout "s2n_alloc", alloc_call;
    layout "s2n_free", free_call;
    layout "plt_EVP_PKEY_CTX_free", (fun k -> call "cfree" (std()) k)]) in
  let branch = S2N_ECCS_BRANCH_TAC[VAL_EQ_0; WORD_SUB_EQ_0] in
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun g -> if can branch g then branch THEN run THEN loop (n - 1)
               else ALL_TAC) in
  let final =
    W(fun (asl,w) -> S2N_ECCS_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    REPEAT CONJ_TAC THEN
    TRY(W(fun (asl,w) ->
      let hr = `heap_repr:H->armstate->bool` in
      let v,bod = dest_exists w in
      let sv = rand(find_term (fun t -> is_comb t && is_comb(rator t) &&
                                rator(rator t) = hr && rand(rator t) = v)
                              bod) in
      let hh = find (fun hh -> exists (fun (_,th) ->
                       concl th = list_mk_comb(hr,[hh;sv])) asl)
                    (mapfilter (fun (_,th) -> match concl th with
                       Comb(Comb(hr',hh),s) when hr' = hr && s = sv -> hh
                     | _ -> fail()) asl) in
      EXISTS_TAC hh)) THEN
    S2N_ECCS_SPLIT_NULLS_TAC THEN S2N_ECCS_NULLS_TAC THEN
    S2N_ECCS_UNIFY_TAC THEN S2N_ECCS_CLOSURE_TAC THEN S2N_ECCS_UNIFY_TAC THEN
    TRY(FIRST_ASSUM(fun th ->
      if concl th = mk_eq(lent,`0`)
      then ASSUME_TAC(REWRITE_RULE[LENGTH_EQ_NIL] th) else NO_TAC)) THEN
    ASM_REWRITE_TAC[S2N_ECCS_EMPTY; S2N_ECCS_BYTELIST_NIL; LENGTH] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN S2N_ECCS_KFRAME_TAC in
  let path =
    S2N_ECCS_VALS_TAC THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_ECCS_SNAPSHOT_TAC `s0:armstate` THEN
    run THEN loop 12 THEN final in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  MAP_EVERY X_GEN_TAC
   [`own:int64`; `peer:int64`; `iana:int16`; `shared_key:int64`;
    `blob:num`; `g:num`; `k:num`; `pp:byte list`; `fips:byte`; `m:num`;
    `h:H`; `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `gkf:int64`;
    `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`; `dif:int64`;
    `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 240 = (sk + 176) + 64`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let cl = ["gek",evp_pkey_get1_ec_key_contract;
              "ckf",ec_key_check_contract;
              "ckk",ec_key_check_contract;
              "ekf",ec_key_free_contract;
              "cnew",evp_pkey_ctx_new_contract;
              "dinit",evp_pkey_ctx_init_contract;
              "speer",evp_pkey_derive_set_peer_contract;
              "derive",evp_pkey_derive_contract;
              "cfree",evp_pkey_ctx_free_contract] in
    let rec labels l rest =
      match l with
        [] -> STRIP_ASSUME_TAC rest
      | ("derive",d)::t ->
          let c,rest' = CONJ_PAIR rest in
          let c1,c2 = CONJ_PAIR(REWRITE_RULE[d] c) in
          LABEL_TAC "derive_q" c1 THEN LABEL_TAC "derive_w" c2 THEN
          labels t rest'
      | ("ekf",_)::t ->
          let c,rest' = CONJ_PAIR rest in
          LABEL_TAC "ekf" (MATCH_MP S2N_ECCS_EKF_COR c) THEN labels t rest'
      | (n,d)::t -> let c,rest' = CONJ_PAIR rest in
                    LABEL_TAC n (REWRITE_RULE[d] c) THEN labels t rest' in
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 9 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN labels cl rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 176) + 64 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ECCS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  S2N_ECCS_SUBREGION_TAC
   (`word_sub stackpointer (word(sk + 80)):int64`, `sk + 80`)
   (`word_sub stackpointer (word(sk + 176)):int64`, `sk + 176`) 96 THEN
  S2N_ECCS_SUBREGION_TAC
   (`word_sub stackpointer (word sk):int64`, `sk:num`)
   (`word_sub stackpointer (word(sk + 176)):int64`, `sk + 176`) 176 THEN
  SUBGOAL_THEN
   `?p h1. (alloc:H->num->int64#H) h
             (LENGTH((dh:num->num->byte list->byte list) g k pp)) = (p,h1)`
   STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  split `peer:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `own:int64 = word 0` THENL [path; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  path);;
