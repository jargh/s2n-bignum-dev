(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_evp_write_params_point_spec.ml: the NULL  *)
(* tests are split on before the simulation (the frame is conditional), and  *)
(* the paths through the calls of EVP_PKEY_get1_tls_encodedpoint (split on   *)
(* its length being the share size, and otherwise on the buffer it leaves),  *)
(* s2n_stuffer_write_bytes (with the facts about the buffer, inside AWS-LC's *)
(* region, prepared before the call) and OPENSSL_free are simulated by       *)
(* S2N_RUN_TAC. The helpers are those of                                     *)
(* s2n_ecc_evp_generate_key_nist_curves_proof.ml.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_write_params_point_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ecc_evp_write_params_point"; "plt_tls_get_addr";
    "plt_EVP_PKEY_get1_tls_encodedpoint"; "plt_OPENSSL_free"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml, with     *)
(* the containment of stack regions at symbolic offsets of                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCW_CONTAINED_TAC =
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
    | _ -> failwith "S2N_ECCW_CONTAINED_TAC");;

let S2N_ECCW_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ECCW_CONTAINED_TAC) in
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

let S2N_ECCW_SUBSUMED_TAC =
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
      | _ -> S2N_ECCW_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ECCW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ECCW_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* A call of an AWS-LC function through its PLT stub, whose first            *)
(* instruction is at step k: the contract with the label, at the arguments   *)
(* ilist, in which m stands for the current contents of AWS-LC's region.     *)
(* Then the result, the value of X0 after the call: for a pointer, a split   *)
(* on its being NULL, and for an int, on its being 1, with the implications  *)
(* of the postcondition resolved.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCW_WREGS_TAC sv =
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

let S2N_ECCW_SIDE_TAC =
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

let S2N_ECCW_CONTRACT_SIM_TAC execth contract_th ilist0 n =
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
      ANTS_TAC THENL [S2N_ECCW_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

(* After a call whose frame fact is evp_kex_frame kv ko m1 p m2, with m2     *)
(* the contents of AWS-LC's region in the state sN: each fact kv m1 x = v    *)
(* about another object x carried over to m2.                                *)

let S2N_ECCW_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m1 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m2 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let s2n_eccw_inj =
  [option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
   EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
   EVP_CTX_VAL_DISTINCT];;

let S2N_ECCW_NEQ1 = prove
 (`!(kv:num->int64->kex_obj option) m x p a b.
        kv m x = a /\ kv m p = b /\ ~(a = b) ==> ~(x = p)`,
  MESON_TAC[]);;

let S2N_ECCW_NEQ2 = prove
 (`!(kv:num->int64->kex_obj option) m x p a Q.
        kv m x = SOME a /\ ~(x = word 0) /\
        (~(p = word 0) ==> kv m p = NONE /\ Q)
        ==> ~(x = p)`,
  MESON_TAC[option_DISTINCT]);;

let S2N_ECCW_PROPAGATE_TAC n =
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
          let ne = EQF_ELIM(REWRITE_CONV s2n_eccw_inj (mk_eq(rhs(concl th),
                                                            rhs c))) in
          ACCEPT_TAC(MATCH_MP S2N_ECCW_NEQ1 (CONJ th (CONJ pf ne)))
        else
          ACCEPT_TAC(MATCH_MP S2N_ECCW_NEQ2
            (CONJ th (CONJ (hd nzx) pf))) in
      FIRST(FIRST_ASSUM ACCEPT_TAC :: map byfact pfacts) in
    let one (x,v,th) =
      TRY(SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                              m2),x),v))
           ASSUME_TAC THENL
          [MATCH_MP_TAC S2N_ECCW_KEEP THEN
           MAP_EVERY EXISTS_TAC [`ko:num->K`; m1; p] THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN neq_tac x th;
           ALL_TAC]) in
    MAP_EVERY one facts);;

let S2N_ECCW_CALL_TAC ex label ilist k =
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_ECCW_WREGS_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let mv = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    REMOVE_THEN label (fun th ->
      S2N_ECCW_CONTRACT_SIM_TAC ex th (map (subst [mv,`m:num`]) ilist) n THEN
      LABEL_TAC label th)) THEN
  TRY(S2N_ECCW_PROPAGATE_TAC n);;

let S2N_ECCW_X0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_ECCW_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let s2n_eccw_kv_facts asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),x)),v) -> (mm,x,v,th)
    | _ -> fail()) asl;;

let s2n_eccw_frames asl =
  mapfilter (fun (_,th) ->
    match strip_comb(concl th) with
      Const("evp_kex_frame",_),[_;_;m1;p;m2] -> (m1,p,m2,th)
    | _ -> fail()) asl;;

(* Two facts about kv at the same object and contents: their values are      *)
(* equal, and a variable among them (as v of ?v. kv m p = SOME(Kex_pkey v))  *)
(* is replaced by the other value.                                           *)

let S2N_ECCW_UNIFY_TAC =
  let inj = [option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ] in
  let step (asl,w as g) =
    let kvf = s2n_eccw_kv_facts asl in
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
      else failwith "S2N_ECCW_UNIFY_TAC" in
    FIRST (map try_pair pairs) g in
  REPEAT step;;

let S2N_ECCW_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_ECCW_PTR_RESULT_TAC k =
  W(fun g ->
    let r = S2N_ECCW_X0 k g in
    ASM_CASES_TAC (mk_eq(r,`word 0:int64`)) THENL
     [ALL_TAC;
      S2N_ECCW_RESOLVE_TAC THEN S2N_ECCW_UNIFY_TAC THEN S2N_ECCW_VALS_TAC]);;

let S2N_ECCW_INT_RESULT_TAC k =
  W(fun g ->
    let r = S2N_ECCW_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL
     [S2N_ECCW_RESOLVE_TAC THEN S2N_ECCW_UNIFY_TAC THEN S2N_ECCW_VALS_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of the decoder at the end of a path. The   *)
(* frames of the calls are evp_kex_frame kv ko m1 p m2 facts; objects at     *)
(* which kv is SOME and NONE in the same contents are different              *)
(* (S2N_ECCW_NEQ_TAC); the facts about kv are carried along the frames in    *)
(* both directions (S2N_ECCW_CLOSURE_TAC); the frame of the statement is     *)
(* shown pointwise, with a split on the objects of the calls                 *)
(* (S2N_ECCW_KFRAME_TAC), and its other facts by rewriting.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCW_KV_NEQ = prove
 (`!(kv:num->int64->kex_obj option) m a b u.
        kv m a = SOME u /\ kv m b = NONE ==> ~(a = b) /\ ~(b = a)`,
  MESON_TAC[option_DISTINCT]);;

let S2N_ECCW_NEQ_TAC =
  W(fun (asl,w) ->
    let kvf = s2n_eccw_kv_facts asl in
    let somes = filter (fun (_,_,v,_) ->
      is_comb v && is_const(rator v) && fst(dest_const(rator v)) = "SOME")
      kvf
    and nones = filter (fun (_,_,v,_) -> is_const v) kvf in
    let cs = map (concl o snd) asl in
    let new_ths = flat(map (fun (m1,a,_,th1) ->
      mapfilter (fun (m2,b,_,th2) ->
        if m1 = m2 && a <> b && not(mem (mk_neg(mk_eq(a,b))) cs)
        then MATCH_MP S2N_ECCW_KV_NEQ (CONJ th1 th2) else fail()) nones)
      somes) in
    MAP_EVERY STRIP_ASSUME_TAC new_ths);;

let S2N_ECCW_KEEP_BACK = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m2 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m1 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_ECCW_CLOSURE_TAC =
  let setify_thms ths =
    let rec go seen acc l = match l with
        [] -> rev acc
      | th::t -> if mem (concl th) seen then go seen acc t
                 else go (concl th::seen) (th::acc) t in
    go [] [] ths in
  let step (asl,w as g) =
    let frames = s2n_eccw_frames asl and kvf = s2n_eccw_kv_facts asl in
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
        if mm = m1 then derive S2N_ECCW_KEEP (m1,p,m2,fth) (mm,x,v,th)
        else fail()) kvf) frames)
    and bwd = flat(map (fun (m1,p,m2,fth) ->
      mapfilter (fun (mm,x,v,th) ->
        if mm = m2 then derive S2N_ECCW_KEEP_BACK (m2,p,m1,fth) (mm,x,v,th)
        else fail()) kvf) frames) in
    let news = setify_thms (fwd @ bwd) in
    if news = [] then failwith "S2N_ECCW_CLOSURE_TAC" else
    MAP_EVERY ASSUME_TAC news g in
  REPEAT(S2N_ECCW_NEQ_TAC THEN step) THEN S2N_ECCW_NEQ_TAC;;

let S2N_ECCW_NULLS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    rhs(concl th) = `word 0:int64`)));;

let S2N_ECCW_KFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      Const("evp_kex_frame",_),[kv;ko;m0;p;mn] ->
        let frames = s2n_eccw_frames asl in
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

let S2N_ECCW_SPLIT_NULLS_TAC =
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
      TRY S2N_ECCW_RESOLVE_TAC THEN S2N_ECCW_VALS_TAC) xs);;

(* The end of a path: the postcondition and the frame                        *)

let S2N_ECCW_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    S2N_ECCW_SPLIT_NULLS_TAC THEN S2N_ECCW_NULLS_TAC THEN
    S2N_ECCW_UNIFY_TAC THEN S2N_ECCW_CLOSURE_TAC THEN
    S2N_ECCW_UNIFY_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN S2N_ECCW_KFRAME_TAC;
    S2N_ECCW_FRAME_TAC];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the share size cs (a byte) zero-extended (S2N_ECCW_ZX_GEN is that *)
(* of s2n_connection_get_curve_proof.ml), the cursor after the               *)
(* write, and the buffer of AWS-LC inside its region.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCW_VAL_ZX = prove
 (`!x:byte. val(word_zx x:int64) = val x /\ val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_ECCW_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_ECCW_ZX_ZX = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ECCW_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_ECCW_ZX_ZX64 = prove
 (`!x:byte. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ECCW_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_ECCW_ZX_NZ = prove
 (`!x:byte. ~(x = word 0)
            ==> ~(word_zx x:int64 = word 0) /\ ~(word_zx x:int32 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ_0; S2N_ECCW_VAL_ZX]);;

let S2N_ECCW_ADD_ZX = prove
 (`!(w:int32) (x:byte). word_add w (word_zx x) = word(val w + val x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; S2N_ECCW_VAL_ZX]);;

let S2N_ECCW_IN_KA = prove
 (`!(b:int64) n ka kl c k.
        contained (b,n) (ka,kl) /\ nonoverlapping (ka,kl) (c,k)
        ==> nonoverlapping (b,n) (c,k) /\ nonoverlapping (c,k) (b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(ka:int64,kl:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    MESON_TAC[NONOVERLAPPING_SYM]]);;

(* The second stack region in the form of the callee's                       *)

let S2N_ECCW_SP128 = prove
 (`!sp:int64.
     word_add sp (word 18446744073709551488) = word_sub sp (word 128)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (x:int64) y = word_add x (word_neg y)`] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* For the buffer (b,n) contained in AWS-LC's region, the facts that it is   *)
(* apart from what the region is apart from.                                 *)

let S2N_ECCW_BUFFER_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("contained",_),_),
             Comb(Comb(Const(",",_),Var("ka",_)),Var("kl",_))) -> true
      | _ -> false) asl) in
    let facts = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),Var("ka",_)),Var("kl",_))),_) -> th
      | Comb(Comb(Const("nonoverlapping",_),_),
             Comb(Comb(Const(",",_),Var("ka",_)),Var("kl",_))) ->
          ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
      | _ -> fail()) asl in
    MAP_EVERY (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP S2N_ECCW_IN_KA (CONJ cth th))) facts);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wb = sim S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let call = S2N_ECCW_CALL_TAC ex in
  (* The length: the share size, or not *)
  let len_tac n =
    W(fun g ->
      let r = S2N_ECCW_X0 n g in
      ASM_CASES_TAC (mk_eq(r,`word_zx(cs:byte):int64`)) THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN S2N_ECCW_RESOLVE_TAC THEN
        S2N_ECCW_VALS_TAC;
        FIRST_ASSUM(ASSUME_TAC o GSYM) THEN
        S2N_ECCW_SPLIT_NULLS_TAC]) in
  (* The call of s2n_stuffer_write_bytes, with the facts about the buffer *)
  let wb_tac k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_ECCW_VAL_ZX]) THEN
    S2N_ECCW_BUFFER_TAC THEN
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
      `read W2 s = word_zx(cs:byte)`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[S2N_ECCW_ZX_ZX; WORD_ZX_ZX_32_64];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && can (find_term (fun t ->
           is_const t && fst(dest_const t) = "bytelist")) (lhs c)
      then STRIP_ASSUME_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th)
      else NO_TAC) THEN
    ASSUME_TAC(CONJUNCT2(SPEC `cs:byte` S2N_ECCW_VAL_ZX)) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_ECCW_ZX_NZ
      (ASSUME `~(cs:byte = word 0)`)) THEN
    SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + val(cs:byte)) /\
                  val(wc:int32) <= val(bsize:int32)`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `val(wc:int32) + val(cs:byte) <= val(bsize:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    wb [`out:int64`; `read X1 s`; `word_zx(cs:byte):int32`; `bdata:int64`;
        `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
        `num_of_bytelist((pub:num->num->byte list) g k)`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_get1_tls_encodedpoint",
    (fun k -> call "get1"
       [`pkey:int64`; `read X1 s`; `g:num`; `k:num`; `m:num`; `read SP s`;
        `read X30 s`] k THEN
     len_tac (k + 4));
    layout "s2n_stuffer_write_bytes", wb_tac;
    layout "plt_OPENSSL_free",
    (fun k -> call "free"
       [`read X0 s`; `m:num`; `read SP s`; `read X30 s`] k)]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; S2N_ECCW_ZX_ZX64] in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    S2N_ECCW_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
    TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL
         [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM;
                      UNWIND_THM1; UNWIND_THM2] THEN
          S2N_ECCW_SPLIT_NULLS_TAC THEN S2N_ECCW_NULLS_TAC THEN
          S2N_ECCW_UNIFY_TAC THEN S2N_ECCW_CLOSURE_TAC THEN
          S2N_ECCW_UNIFY_TAC THEN
          ASM_REWRITE_TAC[S2N_ECCW_ADD_ZX; READ_BYTELIST_EQ_BYTES;
                          S2N_ECCW_VAL_ZX] THEN
          CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
          REPEAT CONJ_TAC THEN S2N_ECCW_KFRAME_TAC;
          ALL_TAC]) THEN
    S2N_ECCW_FRAME_TAC in
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `out:int64`; `curve:int64`; `pkey:int64`; `cs:byte`;
    `g:num`; `k:num`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `gef:int64`;
    `osf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add stackpointer (word 48)) (word 176):int64 =
    word_sub stackpointer (word 128)`] THEN
  REWRITE_TAC[S2N_ECCW_SP128] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let c1,rest = CONJ_PAIR rest in
    let c2,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN
    LABEL_TAC "get1"
      (REWRITE_RULE[evp_pkey_get1_tls_encodedpoint_contract] c1) THEN
    LABEL_TAC "free" (REWRITE_RULE[openssl_free_contract] c2) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  split `params:int64 = word 0` THENL [path; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(params:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(params:int64 = word 0)`))
    else NO_TAC) THEN
  split `curve:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `pkey:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `out:int64 = word 0` THENL [path; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP S2N_ECCW_ZX_NZ (ASSUME `~(cs:byte = word 0)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
  THEN path);;
