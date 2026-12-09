(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_evp_parse_params_point_hvc_spec.ml: the   *)
(* proof of s2n_ecc_evp_parse_params_point_proof.ml (the early errors, and   *)
(* the paths through the calls of AWS-LC functions for X25519 and for the    *)
(* other curves, with S2N_RUN_TAC and handlers for their PLT stubs) with the *)
(* contracts of s2n_lib_vc_hvc_spec.ml: the calls that the generic proof     *)
(* splits into success and failure (the creation of the key and of the       *)
(* context, the type, the initialization, the curve, the generation of the   *)
(* parameters) have one outcome, and the result of the verdict contract for  *)
(* the point is split on its being 1 (ptv (val nid) b) or not. The helpers   *)
(* are those of the generic proof with the prefix S2N_HVC_EPPP_.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_hvc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ecc_evp_parse_params_point"; "plt_tls_get_addr";
    "plt_EVP_PKEY_new"; "plt_EVP_PKEY_set_type";
    "plt_EVP_PKEY_set1_tls_encodedpoint"; "plt_EVP_PKEY_CTX_new_id";
    "plt_EVP_PKEY_paramgen_init";
    "plt_EVP_PKEY_CTX_set_ec_paramgen_curve_nid"; "plt_EVP_PKEY_paramgen";
    "plt_EVP_PKEY_CTX_free"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_EPPP_SUBSUMED_TAC =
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
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HVC_EPPP_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HVC_EPPP_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* A call of an AWS-LC function through its PLT stub, whose first            *)
(* instruction is at step k: the contract with the label, at the arguments   *)
(* ilist, in which m stands for the current contents of AWS-LC's region.     *)
(* Then the result, the value of X0 after the call: for a pointer, a split   *)
(* on its being NULL, and for an int, on its being 1, with the implications  *)
(* of the postcondition resolved.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_EPPP_WREGS_TAC sv =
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

let S2N_HVC_EPPP_SIDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  FIRST
   [NONOVERLAPPING_TAC;
    REWRITE_TAC[option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
                EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
                EVP_CTX_VAL_DISTINCT] THEN
    W(fun (asl,w) ->
      let kvs = filter (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),_) -> true
        | _ -> false) (map snd asl) in
      MESON_TAC kvs)];;

let S2N_HVC_EPPP_CONTRACT_SIM_TAC execth contract_th ilist0 n =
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
      ANTS_TAC THENL [S2N_HVC_EPPP_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

(* After a call whose frame fact is evp_kex_frame kv ko m1 p m2, with m2     *)
(* the contents of AWS-LC's region in the state sN: each fact kv m1 x = v    *)
(* about another object x carried over to m2.                                *)

let S2N_HVC_EPPP_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m1 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m2 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let s2n_hvc_eppp_inj =
  [option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
   EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
   EVP_CTX_VAL_DISTINCT];;

let S2N_HVC_EPPP_NEQ1 = prove
 (`!(kv:num->int64->kex_obj option) m x p a b.
        kv m x = a /\ kv m p = b /\ ~(a = b) ==> ~(x = p)`,
  MESON_TAC[]);;

let S2N_HVC_EPPP_NEQ2 = prove
 (`!(kv:num->int64->kex_obj option) m x p a Q.
        kv m x = SOME a /\ ~(x = word 0) /\
        (~(p = word 0) ==> kv m p = NONE /\ Q)
        ==> ~(x = p)`,
  MESON_TAC[option_DISTINCT]);;

let S2N_HVC_EPPP_PROPAGATE_TAC n =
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
      let byfact pf =
        let c = concl pf in
        if is_eq c then
          let ne = EQF_ELIM(REWRITE_CONV s2n_hvc_eppp_inj (mk_eq(rhs(concl th),
                                                            rhs c))) in
          ACCEPT_TAC(MATCH_MP S2N_HVC_EPPP_NEQ1 (CONJ th (CONJ pf ne)))
        else
          ACCEPT_TAC(MATCH_MP S2N_HVC_EPPP_NEQ2
            (CONJ th (CONJ (hd nzx) pf))) in
      FIRST(FIRST_ASSUM ACCEPT_TAC :: map byfact pfacts) in
    let one (x,v,th) =
      TRY(SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                              m2),x),v))
           ASSUME_TAC THENL
          [MATCH_MP_TAC S2N_HVC_EPPP_KEEP THEN
           MAP_EVERY EXISTS_TAC [`ko:num->K`; m1; p] THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN neq_tac x th;
           ALL_TAC]) in
    MAP_EVERY one facts);;

let S2N_HVC_EPPP_CALL_TAC ex label ilist k =
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_HVC_EPPP_WREGS_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let mv = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    REMOVE_THEN label (fun th ->
      S2N_HVC_EPPP_CONTRACT_SIM_TAC ex th
        (map (subst [mv,`m:num`]) ilist) n THEN
      LABEL_TAC label th)) THEN
  TRY(S2N_HVC_EPPP_PROPAGATE_TAC n);;

let S2N_HVC_EPPP_X0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_HVC_EPPP_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th)
        then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP th ath))
        else NO_TAC)
    else NO_TAC));;

let s2n_hvc_eppp_kv_facts asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),x)),v) -> (mm,x,v,th)
    | _ -> fail()) asl;;

let s2n_hvc_eppp_frames asl =
  mapfilter (fun (_,th) ->
    match strip_comb(concl th) with
      Const("evp_kex_frame",_),[_;_;m1;p;m2] -> (m1,p,m2,th)
    | _ -> fail()) asl;;

(* Two facts about kv at the same object and contents: their values are      *)
(* equal, and a variable among them (as v of ?v. kv m p = SOME(Kex_pkey v))  *)
(* is replaced by the other value.                                           *)

let S2N_HVC_EPPP_UNIFY_TAC =
  let inj = [option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ] in
  let step (asl,w as g) =
    let kvf = s2n_hvc_eppp_kv_facts asl in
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
      else failwith "S2N_HVC_EPPP_UNIFY_TAC" in
    FIRST (map try_pair pairs) g in
  REPEAT step;;

let S2N_HVC_EPPP_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_HVC_EPPP_PTR_RESULT_TAC k =
  W(fun g ->
    let r = S2N_HVC_EPPP_X0 k g in
    ASM_CASES_TAC (mk_eq(r,`word 0:int64`)) THENL
     [ALL_TAC;
      S2N_HVC_EPPP_RESOLVE_TAC THEN S2N_HVC_EPPP_UNIFY_TAC THEN
      S2N_HVC_EPPP_VALS_TAC]);;

let S2N_HVC_EPPP_INT_RESULT_TAC k =
  W(fun g ->
    let r = S2N_HVC_EPPP_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL
     [S2N_HVC_EPPP_RESOLVE_TAC THEN S2N_HVC_EPPP_UNIFY_TAC THEN
      S2N_HVC_EPPP_VALS_TAC;
      ALL_TAC]);;

(* The calls whose result the contracts of s2n_lib_vc_hvc_spec.ml fix: the   *)
(* facts of the postcondition are plain conjuncts, with the values of the    *)
(* objects unified.                                                          *)

let S2N_HVC_EPPP_KNOWN_TAC =
  S2N_HVC_EPPP_RESOLVE_TAC THEN S2N_HVC_EPPP_UNIFY_TAC THEN
  S2N_HVC_EPPP_VALS_TAC;;

(* The result of the verdict contract of the point (the call k steps after   *)
(* the first: the state sk): split on its being 1, with the verdict ptv      *)
(* (val nid) b of the library in each case                                   *)

let S2N_HVC_EPPP_SET1_RESULT_TAC k =
  W(fun g ->
    let r = S2N_HVC_EPPP_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    let iff_th = snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && type_of(lhs c) = bool_ty && lhs c = t) (fst g)) in
    ASM_CASES_TAC t THENL
     [FIRST_ASSUM(fun th -> if concl th = t
        then ASSUME_TAC(EQ_MP iff_th th) else NO_TAC) THEN
      S2N_HVC_EPPP_RESOLVE_TAC THEN S2N_HVC_EPPP_UNIFY_TAC THEN
      S2N_HVC_EPPP_VALS_TAC;
      FIRST_ASSUM(fun th -> if concl th = mk_neg t
        then ASSUME_TAC(REWRITE_RULE[th] iff_th) else NO_TAC)]);;

(* The share size of the group as the length of the point: the antecedent   *)
(* val ss = ssz (val nid) is replaced by the equation in the other           *)
(* direction (the lengths of the point stay val ss, which the simulation     *)
(* knows to be less than 256: the facts about the bytes of the point with a  *)
(* symbolic length are dropped otherwise), and for X25519 the numeral        *)
(* version ssz 948 = val ss is added.                                        *)

let S2N_HVC_EPPP_SSZ_TAC : tactic = fun (asl,w) ->
  let t0 = `val(ss:byte) = ssz (val(nid:int32))` in
  let th = snd(find (fun (_,th) -> concl th = t0) asl) in
  (FIRST_X_ASSUM(fun th -> if concl th = t0 then ALL_TAC else NO_TAC) THEN
   ASSUME_TAC(SYM th)) (asl,w);;

let S2N_HVC_EPPP_SSZ948_TAC : tactic = fun (asl,w) ->
  let t0 = `ssz (val(nid:int32)) = val(ss:byte)` in
  let th = snd(find (fun (_,th) -> concl th = t0) asl) in
  let n = snd(find (fun (_,th) -> concl th = `nid:int32 = word 948`) asl) in
  ASSUME_TAC(CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)
              (REWRITE_RULE[n] th)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of the decoder at the end of a path. The   *)
(* frames of the calls are evp_kex_frame kv ko m1 p m2 facts; objects at     *)
(* which kv is SOME and NONE in the same contents are different              *)
(* (S2N_HVC_EPPP_NEQ_TAC); the facts about kv are carried along the frames   *)
(* in both directions (S2N_HVC_EPPP_CLOSURE_TAC); the frame of the           *)
(* statement is shown pointwise, with a split on the objects of the calls    *)
(* (S2N_HVC_EPPP_KFRAME_TAC), and its other facts by rewriting.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_EPPP_KV_NEQ = prove
 (`!(kv:num->int64->kex_obj option) m a b u.
        kv m a = SOME u /\ kv m b = NONE ==> ~(a = b) /\ ~(b = a)`,
  MESON_TAC[option_DISTINCT]);;

let S2N_HVC_EPPP_NEQ_TAC =
  W(fun (asl,w) ->
    let kvf = s2n_hvc_eppp_kv_facts asl in
    let somes = filter (fun (_,_,v,_) ->
      is_comb v && is_const(rator v) && fst(dest_const(rator v)) = "SOME")
      kvf
    and nones = filter (fun (_,_,v,_) -> is_const v) kvf in
    let cs = map (concl o snd) asl in
    let new_ths = flat(map (fun (m1,a,_,th1) ->
      mapfilter (fun (m2,b,_,th2) ->
        if m1 = m2 && a <> b && not(mem (mk_neg(mk_eq(a,b))) cs)
        then MATCH_MP S2N_HVC_EPPP_KV_NEQ (CONJ th1 th2) else fail()) nones)
      somes) in
    MAP_EVERY STRIP_ASSUME_TAC new_ths);;

let S2N_HVC_EPPP_KEEP_BACK = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m2 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m1 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_HVC_EPPP_CLOSURE_TAC =
  let setify_thms ths =
    let rec go seen acc l = match l with
        [] -> rev acc
      | th::t -> if mem (concl th) seen then go seen acc t
                 else go (concl th::seen) (th::acc) t in
    go [] [] ths in
  let step (asl,w as g) =
    let frames = s2n_hvc_eppp_frames asl and kvf = s2n_hvc_eppp_kv_facts asl in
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
        if mm = m1 then derive S2N_HVC_EPPP_KEEP (m1,p,m2,fth) (mm,x,v,th)
        else fail()) kvf) frames)
    and bwd = flat(map (fun (m1,p,m2,fth) ->
      mapfilter (fun (mm,x,v,th) ->
        if mm = m2 then derive S2N_HVC_EPPP_KEEP_BACK (m2,p,m1,fth) (mm,x,v,th)
        else fail()) kvf) frames) in
    let news = setify_thms (fwd @ bwd) in
    if news = [] then failwith "S2N_HVC_EPPP_CLOSURE_TAC" else
    MAP_EVERY ASSUME_TAC news g in
  REPEAT(S2N_HVC_EPPP_NEQ_TAC THEN step) THEN S2N_HVC_EPPP_NEQ_TAC;;

let S2N_HVC_EPPP_NULLS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    rhs(concl th) = `word 0:int64`)));;

let S2N_HVC_EPPP_KFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      Const("evp_kex_frame",_),[kv;ko;m0;p;mn] ->
        let frames = s2n_hvc_eppp_frames asl in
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

let S2N_HVC_EPPP_SPLIT_NULLS_TAC =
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
      TRY S2N_HVC_EPPP_RESOLVE_TAC THEN S2N_HVC_EPPP_VALS_TAC) xs);;

(* The end of a path: the postcondition and the frame                        *)

let S2N_HVC_EPPP_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    S2N_HVC_EPPP_SPLIT_NULLS_TAC THEN S2N_HVC_EPPP_NULLS_TAC THEN
    S2N_HVC_EPPP_UNIFY_TAC THEN S2N_HVC_EPPP_CLOSURE_TAC THEN
    S2N_HVC_EPPP_UNIFY_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN S2N_HVC_EPPP_KFRAME_TAC;
    S2N_HVC_EPPP_FRAME_TAC];;

(* ------------------------------------------------------------------------- *)
(* The additions for this function: facts of the form SOME u = SOME v left   *)
(* by the simulation's rewriting of kv facts with each other (injectivity,   *)
(* and a contradiction for different constructors); the end of a path; the   *)
(* result of EVP_PKEY_set_type, split on its being 1 (which gives the value  *)
(* of the key) and otherwise on its sign (which the code tests); the 32-bit  *)
(* comparison of the size with the share size; the size of the point as the *)
(* 64-bit length argument of EVP_PKEY_set1_tls_encodedpoint.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_EPPP_INJ_TAC =
  let ths = [option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ;
             option_DISTINCT; KEX_OBJ_DISTINCT; EVP_PKEY_VAL_DISTINCT;
             EVP_CTX_VAL_DISTINCT] in
  let is_some t =
    match t with Comb(Const("SOME",_),_) -> true | _ -> false in
  let one th =
    let c = concl th in
    if not(is_eq c && is_some(lhs c) && is_some(rhs c)) then NO_TAC else
    let th' = REWRITE_RULE ths th in
    let c' = concl th' in
    if c' = `F` then CONTR_TAC th'
    else if c' = `T` then ALL_TAC
    else if is_eq c' && is_var(rhs c') && not(vfree_in (rhs c') (lhs c'))
    then SUBST_ALL_TAC(SYM th')
    else if is_eq c' && is_var(lhs c') && not(vfree_in (lhs c') (rhs c'))
    then SUBST_ALL_TAC th'
    else STRIP_ASSUME_TAC th' in
  REPEAT(FIRST_X_ASSUM one);;

let S2N_HVC_EPPP_POST_TAC =
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  S2N_HVC_EPPP_SPLIT_NULLS_TAC THEN S2N_HVC_EPPP_NULLS_TAC THEN
  S2N_HVC_EPPP_INJ_TAC THEN
  S2N_HVC_EPPP_UNIFY_TAC THEN S2N_HVC_EPPP_CLOSURE_TAC THEN
  S2N_HVC_EPPP_UNIFY_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_HVC_EPPP_KFRAME_TAC;;

let S2N_HVC_EPPP_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w && not(maychange_term(lhand w))
    then CONJ_TAC THENL [S2N_HVC_EPPP_POST_TAC; S2N_HVC_EPPP_FRAME_TAC]
    else S2N_HVC_EPPP_FRAME_TAC);;

let S2N_HVC_EPPP_STYPE_RESULT_TAC k =
  W(fun g ->
    let r = S2N_HVC_EPPP_X0 (k + 4) g in
    let zr = mk_comb(`word_zx:int64->int32`,r) in
    let t = mk_eq(zr,`word 1:int32`) in
    let b31 = mk_comb(`bit 31:int32->bool`,zr) in
    ASM_CASES_TAC t THENL
     [POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th);
      POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th) THEN
      ASM_CASES_TAC b31]);;

let S2N_HVC_EPPP_BIT31_1 = prove
 (`bit 31 (word 1:int32) <=> F`,
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_HVC_EPPP_CMP_SIZE = prove
 (`!(psize:int32) (ss:byte).
     val(word_sub (word_zx(word_zx psize:int64):int32)
                  (word_zx(word_zx(word_zx ss:int32):int64):int32)) = 0 <=>
     val psize = val ss`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32] THEN
  MP_TAC(ISPEC `ss:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN SUBGOAL_THEN `val(ss:byte) MOD 2 EXP 32 = val ss`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(ss:byte) < 2 EXP 8` THEN
    ARITH_TAC;
    REWRITE_TAC[]]);;

let S2N_HVC_EPPP_VAL_ZX32 = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_EVP_PARSE_PARAMS_POINT_VC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let call = S2N_HVC_EPPP_CALL_TAC ex in
  let std () = [`read X0 s`; `m:num`; `read SP s`; `read X30 s`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_new",
    (fun k -> call "new" [`m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_set_type",
    (fun k -> call "stype"
       [`read X0 s`; `nid:int32`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_set1_tls_encodedpoint",
    (fun k -> ASSUME_TAC(ISPEC `psize:int32` S2N_HVC_EPPP_VAL_ZX32) THEN
     call "set1"
       [`read X0 s`; `read X1 s`; `read X2 s`; `b:byte list`; `m:num`;
        `val(nid:int32)`; `read SP s`; `read X30 s`] k THEN
     S2N_HVC_EPPP_SET1_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_CTX_new_id",
    (fun k -> call "new_id"
       [`word 408:int32`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_paramgen_init",
    (fun k -> call "pinit" (std()) k THEN S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_CTX_set_ec_paramgen_curve_nid",
    (fun k -> call "setc"
       [`read X0 s`; `nid:int32`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_paramgen",
    (fun k -> call "pgen"
       [`read X0 s`; `read X1 s`; `val(nid:int32)`; `m:num`; `read SP s`;
        `read X30 s`] k THEN
     S2N_HVC_EPPP_KNOWN_TAC);
    layout "plt_EVP_PKEY_CTX_free", (fun k -> call "free" (std()) k)]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; S2N_HVC_EPPP_CMP_SIZE;
                          S2N_HVC_EPPP_BIT31_1; WORD_ZX_ZX_32_64] in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` in
  let start =
    S2N_HVC_EPPP_VALS_TAC THEN preserved THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`point:int64`; `params:int64`; `pdata:int64`; `psize:int32`;
    `b:byte list`; `curve:int64`; `nid:int32`; `ss:byte`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `pnf:int64`; `stf:int64`;
    `s1f:int64`; `cnf:int64`; `pif:int64`; `scf:int64`; `pgf:int64`;
    `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pt:num->byte list->byte list`; `ptv:num->byte list->bool`;
    `ssz:num->num`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cl = ["new",evp_pkey_new_vc_contract;
              "stype",evp_pkey_set_type_vc_contract;
              "set1",evp_pkey_set1_tls_encodedpoint_vc_contract;
              "new_id",evp_pkey_ctx_new_id_vc_contract;
              "pinit",evp_pkey_ctx_init_vc_contract;
              "setc",evp_pkey_ctx_set_ec_paramgen_curve_nid_vc_contract;
              "pgen",evp_pkey_paramgen_vc_contract;
              "free",evp_pkey_ctx_free_contract] in
    let rec labels l rest =
      match l with
        [] -> STRIP_ASSUME_TAC rest
      | (n,d)::t -> let c,rest' = CONJ_PAIR rest in
                    LABEL_TAC n (REWRITE_RULE[d] c) THEN labels t rest' in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN labels cl rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `pdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL data pointer *)
    preserved THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_HVC_EPPP_END_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `curve:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL curve *)
    start THEN run THEN S2N_HVC_EPPP_END_TAC;
    ALL_TAC] THEN
  S2N_HVC_EPPP_RESOLVE_TAC THEN
  S2N_HVC_EPPP_SSZ_TAC THEN
  ASM_CASES_TAC `val(psize:int32) = val(ss:byte)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* A size other than the share size *)
    start THEN run THEN pc_tac THEN run THEN S2N_HVC_EPPP_END_TAC] THEN
  SUBGOAL_THEN `val(ss:byte) < 256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ss:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* X25519 and the other curves, with the calls of AWS-LC functions *)
  ASM_CASES_TAC `nid:int32 = word 948` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(nid:int32) = 948` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_HVC_EPPP_SSZ948_TAC;
    SUBGOAL_THEN `~(val(nid:int32) = 948)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(nid:int32 = word 948)` THEN
      REWRITE_TAC[GSYM VAL_EQ] THEN
      CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(nid:int32) = 415 \/ val nid = 715 \/ val nid = 716`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
        `val(nid:int32) = 948 \/ val nid = 415 \/ val nid = 715 \/
         val nid = 716`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]] THEN
  start THEN run THEN pc_tac THEN run THEN
  TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
  TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
  TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
  S2N_HVC_EPPP_END_TAC);;
