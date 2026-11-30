(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_kem_encapsulate_spec.ml: the NULL KEM and *)
(* the NID 0 are split on before the simulation, which S2N_RUN_TAC does,     *)
(* with handlers for the PLT stubs of the AWS-LC functions that use the      *)
(* contracts (in forms with the 16-bit lengths of the KEM, corollaries       *)
(* below) and split on their results, and after a successful encapsulation   *)
(* on the lengths it gives back. The helpers for the calls, the decoder and  *)
(* the frame are those of s2n_ecc_evp_generate_key_x25519_proof.ml; the      *)
(* stack region has the symbolic size sk + 80.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_kem_encapsulate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_kem_encapsulate"; "plt_tls_get_addr";
    "plt_EVP_PKEY_kem_new_raw_public_key"; "plt_EVP_PKEY_CTX_new";
    "plt_EVP_PKEY_encapsulate"; "plt_EVP_PKEY_CTX_free";
    "plt_EVP_PKEY_free"];;

(* ------------------------------------------------------------------------- *)
(* The contracts with the 16-bit lengths that the code zero-extends: the     *)
(* length of the public key, and the sizes of the ciphertext and secret      *)
(* buffers that the code stores in its frame.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVPK_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int64) = val x /\ val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32;
                           DIMINDEX_64] THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  ARITH_TAC);;

let S2N_EVPK_NRAW_COR = prove
 (`!f ea el ev sk ka kl (kv:num->int64->kex_obj option) (ko:num->K).
     evp_pkey_kem_new_raw_public_key_contract f ea el ev sk ka kl kv ko
     ==> !nid inp (len:int16) bs m stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
           nonoverlapping (ka,kl) (ea,el)
           ==> ensures arm
                (\s. read PC s = f /\
                     read SP s = stackpointer /\
                     read X30 s = returnaddress /\
                     read W0 s = nid /\ read X1 s = inp /\
                     read X2 s = word_zx len /\
                     read (memory :> bytelist(inp,val len)) s = bs /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytes(ka,kl)) s = m)
                (\s. read PC s = returnaddress /\
                     ?r m'. read X0 s = r /\
                            read (memory :> bytes(ka,kl)) s = m' /\
                            evp_kex_frame kv ko m r m' /\
                            (~(r = word 0)
                             ==> kv m r = NONE /\
                                 kv m' r =
                                 SOME(Kex_pkey(Evp_pkey_public (val nid) bs))))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30] ,,
                 MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word sk),sk);
                   memory :> bytes(ka,kl)])`,
  REWRITE_TAC[evp_pkey_kem_new_raw_public_key_contract] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`nid:int32`; `inp:int64`; `word_zx(len:int16):int64`; `bs:byte list`;
    `m:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  ASM_REWRITE_TAC[S2N_EVPK_VAL_ZX16]);;

let S2N_EVPK_ENCAP_COR = prove
 (`!f ea el ev sk ka kl (kv:num->int64->kex_obj option) (ko:num->K)
    (kct:num->byte list->num->byte list) (kss:num->byte list->num->byte list).
     evp_pkey_encapsulate_contract f ea el ev sk ka kl kv ko kct kss
     ==> !ctx ct ctlen ss sslen (cl:int16) (sl:int16) p g pk m stackpointer
          returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
           nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
           nonoverlapping (ka,kl) (ea,el) /\
           ALL (nonoverlapping (ctlen,8))
               [word_sub stackpointer (word sk),sk; ka,kl; ea,el] /\
           ALL (nonoverlapping (sslen,8))
               [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8] /\
           ALL (nonoverlapping (ct,val cl))
               [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8;
                sslen,8] /\
           ALL (nonoverlapping (ss,val sl))
               [word_sub stackpointer (word sk),sk; ka,kl; ea,el; ctlen,8;
                sslen,8; ct,val cl] /\
           ~(ct = word 0) /\ ~(ss = word 0) /\
           kv m ctx = SOME(Kex_ctx(Evp_ctx_key p)) /\
           kv m p = SOME(Kex_pkey(Evp_pkey_public g pk))
           ==> ensures arm
                (\s. read PC s = f /\
                     read SP s = stackpointer /\
                     read X30 s = returnaddress /\
                     C_ARGUMENTS [ctx; ct; ctlen; ss; sslen] s /\
                     read (memory :> bytes64 ctlen) s = word_zx cl /\
                     read (memory :> bytes64 sslen) s = word_zx sl /\
                     read (memory :> bytes(ea,el)) s = ev /\
                     read (memory :> bytes(ka,kl)) s = m)
                (\s. read PC s = returnaddress /\
                     ?r m'. read X0 s = r /\
                            read (memory :> bytes(ka,kl)) s = m' /\
                            evp_kex_frame kv ko m (word 0) m' /\
                            (word_zx r:int32 = word 1
                             ==> ?x. LENGTH(kct g pk x) <= val cl /\
                                     LENGTH(kss g pk x) <= val sl /\
                                     read (memory :> bytes64 ctlen) s =
                                     word(LENGTH(kct g pk x)) /\
                                     read (memory :> bytes64 sslen) s =
                                     word(LENGTH(kss g pk x)) /\
                                     read (memory :> bytelist
                                            (ct,LENGTH(kct g pk x))) s =
                                     kct g pk x /\
                                     read (memory :> bytelist
                                            (ss,LENGTH(kss g pk x))) s =
                                     kss g pk x))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30] ,,
                 MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word sk),sk);
                   memory :> bytes(ka,kl);
                   memory :> bytes(ct,val cl);
                   memory :> bytes(ss,val sl);
                   memory :> bytes(ctlen,8);
                   memory :> bytes(sslen,8)])`,
  REWRITE_TAC[evp_pkey_encapsulate_contract] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ctx:int64`; `ct:int64`; `ctlen:int64`; `ss:int64`; `sslen:int64`;
    `word_zx(cl:int16):int64`; `word_zx(sl:int16):int64`; `p:int64`;
    `g:num`; `pk:byte list`; `m:num`; `stackpointer:int64`;
    `returnaddress:int64`]) THEN
  ASM_REWRITE_TAC[S2N_EVPK_VAL_ZX16]);;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_EVPK_SUBSUMED_TAC =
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

let S2N_EVPK_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVPK_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* A call of an AWS-LC function through its PLT stub, whose first            *)
(* instruction is at step k: the contract with the label, at the arguments   *)
(* ilist, in which m stands for the current contents of AWS-LC's region.     *)
(* Then the result, the value of X0 after the call: for a pointer, a split   *)
(* on its being NULL, and for an int, on its being 1, with the implications  *)
(* of the postcondition resolved (as in                                      *)
(* s2n_ecc_evp_generate_key_x25519_proof.ml).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVPK_WREGS_TAC sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let zx,t = dest_comb r in
      if fst(dest_const zx) <> "word_zx" || type_of t <> `:int32`
      then fail() else
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64];
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;

let S2N_EVPK_SIDE_TAC =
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

let S2N_EVPK_CONTRACT_SIM_TAC execth contract_th ilist0 n =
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
      ANTS_TAC THENL [S2N_EVPK_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

let S2N_EVPK_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m1 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m2 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let s2n_evpk_inj =
  [option_INJ; option_DISTINCT; KEX_OBJ_INJ; KEX_OBJ_DISTINCT;
   EVP_PKEY_VAL_INJ; EVP_PKEY_VAL_DISTINCT; EVP_CTX_VAL_INJ;
   EVP_CTX_VAL_DISTINCT];;

let S2N_EVPK_NEQ1 = prove
 (`!(kv:num->int64->kex_obj option) m x p a b.
        kv m x = a /\ kv m p = b /\ ~(a = b) ==> ~(x = p)`,
  MESON_TAC[]);;

let S2N_EVPK_NEQ2 = prove
 (`!(kv:num->int64->kex_obj option) m x p a Q.
        kv m x = SOME a /\ ~(x = word 0) /\
        (~(p = word 0) ==> kv m p = NONE /\ Q)
        ==> ~(x = p)`,
  MESON_TAC[option_DISTINCT]);;

(* After a call whose frame fact is evp_kex_frame kv ko m1 p m2, with m2     *)
(* the contents of AWS-LC's region in the state sN: each fact kv m1 x = v    *)
(* about another object x carried over to m2 (as in                          *)
(* s2n_ecc_evp_write_params_point_proof.ml).                                 *)

let S2N_EVPK_PROPAGATE_TAC n =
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
          let ne = EQF_ELIM(REWRITE_CONV s2n_evpk_inj (mk_eq(rhs(concl th),
                                                            rhs c))) in
          ACCEPT_TAC(MATCH_MP S2N_EVPK_NEQ1 (CONJ th (CONJ pf ne))) g
        else
          ACCEPT_TAC(MATCH_MP S2N_EVPK_NEQ2
            (CONJ th (CONJ (hd nzx) pf))) g in
      FIRST(FIRST_ASSUM ACCEPT_TAC :: map byfact pfacts) in
    let one (x,v,th) =
      TRY(SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`kv:num->int64->kex_obj option`,
                                              m2),x),v))
           ASSUME_TAC THENL
          [MATCH_MP_TAC S2N_EVPK_KEEP THEN
           MAP_EVERY EXISTS_TAC [`ko:num->K`; m1; p] THEN
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN neq_tac x th;
           ALL_TAC]) in
    MAP_EVERY one facts);;

let S2N_EVPK_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EVPK_ZX16_ZX = prove
 (`!x:int16. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_EVPK_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EVPK_CALL_TAC ex label ilist k =
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_EVPK_ZX16_ZX]) THEN
  S2N_EVPK_WREGS_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let mv = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    REMOVE_THEN label (fun th ->
      S2N_EVPK_CONTRACT_SIM_TAC ex th (map (subst [mv,`m:num`]) ilist) n THEN
      LABEL_TAC label th)) THEN
  TRY(S2N_EVPK_PROPAGATE_TAC n);;

let S2N_EVPK_X0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_EVPK_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let S2N_EVPK_PTR_RESULT_TAC k =
  W(fun g ->
    let r = S2N_EVPK_X0 k g in
    ASM_CASES_TAC (mk_eq(r,`word 0:int64`)) THENL
     [ALL_TAC;
      ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
        (ASSUME(mk_neg(mk_eq(r,`word 0:int64`))))) THEN
      S2N_EVPK_RESOLVE_TAC]);;

let S2N_EVPK_INT_RESULT_TAC k =
  W(fun g ->
    let r = S2N_EVPK_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL [S2N_EVPK_RESOLVE_TAC; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of the decoder at the end of a path (as in *)
(* s2n_ecc_evp_generate_key_x25519_proof.ml).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVPK_KV_NEQ = prove
 (`!(kv:num->int64->kex_obj option) m a b u.
        kv m a = SOME u /\ kv m b = NONE ==> ~(a = b) /\ ~(b = a)`,
  MESON_TAC[option_DISTINCT]);;

let s2n_evpk_kv_facts asl =
  mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),mm),x)),v) -> (mm,x,v,th)
    | _ -> fail()) asl;;

let s2n_evpk_frames asl =
  mapfilter (fun (_,th) ->
    match strip_comb(concl th) with
      Const("evp_kex_frame",_),[_;_;m1;p;m2] -> (m1,p,m2,th)
    | _ -> fail()) asl;;

let S2N_EVPK_NEQ_TAC =
  W(fun (asl,w) ->
    let kvf = s2n_evpk_kv_facts asl in
    let somes = filter (fun (_,_,v,_) ->
      is_comb v && is_const(rator v) && fst(dest_const(rator v)) = "SOME")
      kvf
    and nones = filter (fun (_,_,v,_) -> is_const v) kvf in
    let cs = map (concl o snd) asl in
    let new_ths = flat(map (fun (m1,a,_,th1) ->
      mapfilter (fun (m2,b,_,th2) ->
        if m1 = m2 && a <> b && not(mem (mk_neg(mk_eq(a,b))) cs)
        then MATCH_MP S2N_EVPK_KV_NEQ (CONJ th1 th2) else fail()) nones)
      somes) in
    MAP_EVERY STRIP_ASSUME_TAC new_ths);;

let S2N_EVPK_KEEP_BACK = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m1 p m2 x v.
        evp_kex_frame kv ko m1 p m2 /\ kv m2 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> kv m1 x = v`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_EVPK_CLOSURE_TAC =
  let setify_thms ths =
    let rec go seen acc l = match l with
        [] -> rev acc
      | th::t -> if mem (concl th) seen then go seen acc t
                 else go (concl th::seen) (th::acc) t in
    go [] [] ths in
  let step (asl,w as g) =
    let frames = s2n_evpk_frames asl and kvf = s2n_evpk_kv_facts asl in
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
        if mm = m1 then derive S2N_EVPK_KEEP (m1,p,m2,fth) (mm,x,v,th)
        else fail()) kvf) frames)
    and bwd = flat(map (fun (m1,p,m2,fth) ->
      mapfilter (fun (mm,x,v,th) ->
        if mm = m2 then derive S2N_EVPK_KEEP_BACK (m2,p,m1,fth) (mm,x,v,th)
        else fail()) kvf) frames) in
    let news = setify_thms (fwd @ bwd) in
    if news = [] then failwith "S2N_EVPK_CLOSURE_TAC" else
    MAP_EVERY ASSUME_TAC news g in
  REPEAT(S2N_EVPK_NEQ_TAC THEN step) THEN S2N_EVPK_NEQ_TAC;;

let S2N_EVPK_NULLS_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    rhs(concl th) = `word 0:int64`)));;

let S2N_EVPK_UNIFY_TAC =
  let inj = [option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ; EVP_CTX_VAL_INJ] in
  let step (asl,w as g) =
    let kvf = s2n_evpk_kv_facts asl in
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
      else failwith "S2N_EVPK_UNIFY_TAC" in
    FIRST (map try_pair pairs) g in
  REPEAT step;;

let S2N_EVPK_KFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      Const("evp_kex_frame",_),[kv;ko;m0;p;mn] ->
        let frames = s2n_evpk_frames asl in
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

let S2N_EVPK_SPLIT_NULLS_TAC =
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
      TRY S2N_EVPK_RESOLVE_TAC) xs);;

(* ------------------------------------------------------------------------- *)
(* The checks of the lengths that the encapsulation gives back: the code     *)
(* compares the 64-bit length with the zero-extended 16-bit length of the    *)
(* KEM, and the lengths are at most those (from the contract).               *)
(* ------------------------------------------------------------------------- *)

let S2N_EVPK_LEN_EQ = prove
 (`!(c:int16) n.
     n <= val c
     ==> (val(word_sub (word_zx(word_zx c:int32):int64) (word n)) = 0 <=>
          n = val c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_EVPK_ZX16_ZX; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; S2N_EVPK_VAL_ZX16; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n <= val(c:int16)` THEN
    UNDISCH_TAC `val(c:int16) < 2 EXP 16` THEN ARITH_TAC;
    ARITH_TAC]);;

(* At a branch that the simulation could not resolve: a split on its         *)
(* condition (as in s2n_ecc_evp_compute_shared_secret_proof.ml).             *)

let S2N_EVPK_BRANCH_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhs(concl th) = pct) asl) in
    if not(is_cond(rhs(concl pth))) then failwith "S2N_EVPK_BRANCH_TAC" else
    let c,_ = dest_cond(rhs(concl pth)) in
    let c' = if is_neg c then dest_neg c else c in
    ASM_CASES_TAC c' THEN S2N_PC_TAC[]);;

(* The facts LENGTH l = val c from the comparisons that succeeded (in the    *)
(* forms that the simulation leaves), and the bytes of the outputs in terms  *)
(* of val c.                                                                 *)

let S2N_EVPK_LEN_EQ1 = prove
 (`!(c:int16) n.
     n <= val c
     ==> (val(word_sub (word_zx c:int64) (word n)) = 0 <=> n = val c)`,
  REWRITE_TAC[GSYM S2N_EVPK_ZX16_ZX; S2N_EVPK_LEN_EQ]);;

let S2N_EVPK_LEN_WORD = prove
 (`!(c:int16) n. n <= val c /\ word_zx c:int64 = word n ==> n = val c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:int16`; `n:num`] S2N_EVPK_LEN_EQ1) THEN
  ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0]);;

let S2N_EVPK_LENGTHS_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_EVPK_ZX16_ZX]) THEN
  ASSUM_LIST(fun ths ->
    let les = filter (fun th ->
      match concl th with
        Comb(Comb(Const("<=",_),Comb(Const("LENGTH",_),_)),
             Comb(Const("val",_),c)) -> type_of c = `:int16`
      | _ -> false) ths in
    let derive th =
      let c = rand(rand(concl th)) and n = lhand(concl th) in
      let eqth = MATCH_MP S2N_EVPK_LEN_EQ1 th in
      let l = lhs(concl eqth) in
      let wt = mk_eq(mk_comb(`word_zx:int16->int64`,c),
                     mk_comb(`word:num->int64`,n)) in
      try EQ_MP eqth (find (fun th' -> concl th' = l) ths)
      with Failure _ ->
        let th' = find (fun th' -> concl th' = wt ||
                                   concl th' = mk_eq(rhs wt,lhs wt)) ths in
        let th'' = if concl th' = wt then th' else SYM th' in
        MATCH_MP S2N_EVPK_LEN_WORD (CONJ th th'') in
    let eqs = mapfilter derive les in
    MAP_EVERY (fun eq ->
      ASSUME_TAC eq THEN
      RULE_ASSUM_TAC(fun th ->
        if can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "bytelist")) (concl th)
        then REWRITE_RULE[eq] th else th)) eqs);;

(* The end of a path: the postcondition and the frame                        *)

let S2N_EVPK_FINAL_TAC =
  let post =
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    S2N_EVPK_LENGTHS_TAC THEN
    S2N_EVPK_SPLIT_NULLS_TAC THEN S2N_EVPK_NULLS_TAC THEN
    S2N_EVPK_UNIFY_TAC THEN S2N_EVPK_CLOSURE_TAC THEN
    S2N_EVPK_UNIFY_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [W(fun (asl,w) ->
        let x = fst(dest_exists w) in
        let xs = mapfilter (fun (_,th) -> match concl th with
            Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),
                 Comb(_,x'))),_) when type_of x' = type_of x -> x'
          | _ -> fail()) asl in
        EXISTS_TAC (hd xs)) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      S2N_EVPK_KFRAME_TAC] in
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w && maychange_term(rand w)
    then CONJ_TAC THENL [post; S2N_EVPK_FRAME_TAC]
    else if maychange_term w then S2N_EVPK_FRAME_TAC
    else post);;

let S2N_EVPK_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let call = S2N_EVPK_CALL_TAC ex in
  let std () = [`read X0 s`; `m:num`; `read SP s`; `read X30 s`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_kem_new_raw_public_key",
    (fun k -> call "nraw"
       [`nid:int32`; `pk:int64`; `pklen:int16`; `pkb:byte list`; `m:num`;
        `read SP s`; `read X30 s`] k THEN
     S2N_EVPK_PTR_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_CTX_new",
    (fun k -> call "cnew" (std()) k THEN S2N_EVPK_PTR_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_encapsulate",
    (fun k -> call "encap"
       [`read X0 s`; `ct:int64`; `read X2 s`; `ss:int64`; `read X4 s`;
        `ctlen:int16`; `sslen:int16`; `read X20 s`; `val(nid:int32)`;
        `pkb:byte list`; `m:num`; `read SP s`; `read X30 s`] k THEN
     S2N_EVPK_INT_RESULT_TAC (k + 4));
    layout "plt_EVP_PKEY_CTX_free", (fun k -> call "cfree" (std()) k);
    layout "plt_EVP_PKEY_free", (fun k -> call "pfree" (std()) k)]) in
  let pc_tac = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] in
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun g -> if can S2N_EVPK_BRANCH_TAC g
               then S2N_EVPK_BRANCH_TAC THEN run THEN loop (n - 1)
               else ALL_TAC) in
  let path =
    S2N_EVPK_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
    loop 4 THEN S2N_EVPK_FINAL_TAC in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  MAP_EVERY X_GEN_TAC
   [`kem:int64`; `ct:int64`; `ss:int64`; `pk:int64`; `nid:int32`;
    `pklen:int16`; `sslen:int16`; `ctlen:int16`; `pkb:byte list`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nrf:int64`; `cxf:int64`;
    `enf:int64`; `cff:int64`; `pff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let c1,rest = CONJ_PAIR rest in
    let c2,rest = CONJ_PAIR rest in
    let c3,rest = CONJ_PAIR rest in
    let c4,rest = CONJ_PAIR rest in
    let c5,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "nraw" (MATCH_MP S2N_EVPK_NRAW_COR c1) THEN
    LABEL_TAC "cnew" (REWRITE_RULE[evp_pkey_ctx_new_contract] c2) THEN
    LABEL_TAC "encap" (MATCH_MP S2N_EVPK_ENCAP_COR c3) THEN
    LABEL_TAC "cfree" (REWRITE_RULE[evp_pkey_ctx_free_contract] c4) THEN
    LABEL_TAC "pfree" (REWRITE_RULE[evp_pkey_free_contract] c5) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  split `kem:int64 = word 0` THENL
   [path;
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(kem:int64 = word 0)`
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(kem:int64 = word 0)`))
      else NO_TAC) THEN
    ALLOC_STACK_TAC THEN
    split `nid:int32 = word 0` THENL [path; path]]);;
