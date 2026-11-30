(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_server_key_share_send_hybrid_partial_ecc_spec.ml: the NULL tests and  *)
(* the cases of the generation (a key exists, no generation function) are    *)
(* split on before the simulation, which S2N_RUN_TAC does, with the two      *)
(* callees by their theorems, and their results split on in the handlers.    *)
(* The windows of the callees' stacks are at the top of the stack region     *)
(* below the frame (S2N_HPE_STACK_TOP). At the end the change of AWS-LC's    *)
(* objects by the generation (at the key) and by the writing (none) are      *)
(* composed (S2N_HPE_COMPOSE).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hybrid_partial_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_key_share_send_hybrid_partial_ecc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Stack regions at the top of a bigger one, and the facts that a contained  *)
(* region inherits.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HPE_STACK_TOP = prove
 (`!(sp:int64) k n. k <= n /\ n <= 2 EXP 64
                    ==> contained (word_sub sp (word k),k)
                                  (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k)) (word_sub sp (word n)) =
                (word(n - k):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k)) (word_sub sp (word n)):int64 =
      word_sub (word n) (word k)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`n - k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_HPE_STACK_BOUND = prove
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

let S2N_HPE_SUB_NONOV = prove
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

let S2N_HPE_SUBREGION_TH_TAC cth =
  let r1,r2 = CONJ_PAIR S2N_HPE_SUB_NONOV in
  let reg = rand(concl cth) in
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

(* The windows of the callees in the stack window (word_sub sp (word n),n)   *)

let S2N_HPE_WINDOWS_TAC n ks =
  W(fun (asl,w) ->
    let bt = mk_binary "<=" (n,`2 EXP 64`) in
    let bth = snd(find (fun (_,th) -> concl th = bt) asl) in
    MAP_EVERY (fun k ->
      let cth = MATCH_MP (SPECL [`stackpointer:int64`; k; n]
                           S2N_HPE_STACK_TOP)
                 (CONJ (ARITH_RULE(mk_binary "<=" (k,n))) bth) in
      S2N_HPE_SUBREGION_TH_TAC cth) ks);;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path, with stack regions at symbolic offsets    *)
(* (as in s2n_ecc_evp_generate_ephemeral_key_proof.ml), with in addition     *)
(* the containment of stack regions word_sub sp (word k) whose offsets in    *)
(* the stack region of the statement are symbolic (S2N_HPE_CONTAINED_SUB).   *)
(* ------------------------------------------------------------------------- *)

let S2N_HPE_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HPE_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' ->
             MATCH_MP_TAC S2N_HPE_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
           let t = list_mk_icomb "word_sub" [a;b] in
           let fvs = filter (fun v -> type_of v = `:int64` ||
                                      type_of v = `:num`) (frees t) in
           let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                          else `word 0:int64`),v) fvs) t in
           let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
           let d = rand(rhs(concl dth)) in
           let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                           REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
           MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
           REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
           CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC)
    | _ -> failwith "S2N_HPE_CONTAINED_TAC");;

let S2N_HPE_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_HPE_CONTAINED_TAC) in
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

let S2N_HPE_SUBSUMED_TAC =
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
      | _ -> S2N_HPE_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HPE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HPE_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The composition of the changes of AWS-LC's objects, the val forms of the  *)
(* facts that values are not 0, the result of a callee, and the resolution   *)
(* of a conditional postcondition by the assumptions.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HPE_COMPOSE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m1 m2.
     evp_kex_frame kv ko m p m1 /\ evp_kex_frame kv ko m1 (word 0) m2
     ==> evp_kex_frame kv ko m p m2 /\
         (!q. ~(q = word 0) ==> kv m2 q = kv m1 q)`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_HPE_NZ = prove
 (`!a:int64. nonoverlapping (a,1) (word 0,1) ==> ~(a = word 0)`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_HPE_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_HPE_RESULT_TAC k =
  let x0 = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_eq(concl th) && lhs(concl th) = x0) asl
    then ALL_TAC else
    ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) then
        STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
      else NO_TAC)));;

let S2N_HPE_COND_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* The private key k of the generated key pk: the variable in the fact       *)
(* kv m pk = SOME(Kex_pkey(Evp_pkey_pair g k)) among the assumptions         *)

let s2n_hpe_pair_key asl =
  let kvs = mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),
           Comb(Const("SOME",_),Comb(Const("Kex_pkey",_),
             Comb(Comb(Const("Evp_pkey_pair",_),_),k)))) -> k
    | _ -> fail()) asl in
  hd kvs;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HPE_RUN_TAC =
  let ex = S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ge = sim
   S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wp = sim
   S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ge_call k =
    ge [`word_add conn (word s2n_kss_hpe_ecc):int64`; `curve:int64`;
        `pk0:int64`; `gk:int64`; `nid:int32`;
        `read (memory :> bytes(ka:int64,kl:num)) s`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `cnf:int64`; `pif:int64`;
        `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
        `pff:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
        `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_HPE_COND_TAC THEN S2N_HPE_RESULT_TAC k
  and wp_call k =
    W(fun (asl,w) ->
      let kk = s2n_hpe_pair_key asl in
      wp [`word_add conn (word s2n_kss_hpe_ecc):int64`; `out:int64`;
          `curve:int64`;
          `read (memory :> bytes64(word_add conn (word s2n_kss_hpe_pkey))) s`;
          `cs:byte`; `val(nid:int32)`; kk; `bdata:int64`; `bsize:int32`;
          `wc:int32`; `hwm:int32`; `fl:byte`;
          `read (memory :> bytes(ka:int64,kl:num)) s`; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `gef:int64`;
          `osf:int64`; `sk:num`; `ka:int64`; `kl:num`;
          `kv:num->int64->kex_obj option`; `ko:num->K`;
          `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k) THEN
    S2N_HPE_COND_TAC THEN S2N_HPE_RESULT_TAC k in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_ecc_evp_generate_ephemeral_key", ge_call;
    layout "s2n_ecc_evp_write_params_point", wp_call]);;

(* The end of a path: the postcondition, with the changes of the objects     *)
(* composed, and the frame                                                   *)

let S2N_HPE_END_TAC =
  let post =
    W(fun (asl,w) ->
      let frames = mapfilter (fun (_,th) ->
        match strip_comb(concl th) with
          Const("evp_kex_frame",_),[_;_;m1;p;m2] -> th
        | _ -> fail()) asl in
      let comp = mapfilter (fun th1 -> tryfind (fun th2 ->
                   MATCH_MP S2N_HPE_COMPOSE (CONJ th1 th2)) frames) frames in
      MAP_EVERY STRIP_ASSUME_TAC comp) THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(W(fun (asl,w) ->
          let kk = s2n_hpe_pair_key asl in EXISTS_TAC kk) THEN
        ASM_SIMP_TAC[] THEN NO_TAC) THEN
    ASM_MESON_TAC[] in
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w && maychange_term(rand w)
    then CONJ_TAC THENL [post; S2N_HPE_FRAME_TAC]
    else if maychange_term w then S2N_HPE_FRAME_TAC
    else post);;

let S2N_HPE_PATH_TAC final =
  let run = S2N_HPE_RUN_TAC in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] in
  S2N_HPE_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN final;;

let S2N_HPE_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `out:int64`; `curve:int64`; `pk0:int64`; `gk:int64`;
    `nid:int32`; `cs:byte`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `pif:int64`;
    `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
    `pff:int64`; `cff:int64`; `mmf:int64`; `gef:int64`; `osf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
    `ko:num->K`; `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 208 = (sk + 176) + 32`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 176) + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HPE_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `(sk + 176) + 32 <= 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  S2N_HPE_WINDOWS_TAC `sk + 176` [`sk + 96`; `sk + 48`; `176`];;

let S2N_HPE_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let S2N_HPE_RESOLVE_IMP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

let S2N_HPE_MAIN_TAC final =
  let path = S2N_HPE_PATH_TAC final
  and split = S2N_HPE_SPLIT_TAC and resolve = S2N_HPE_RESOLVE_IMP_TAC in
  S2N_HPE_SETUP_TAC THEN
  split `conn:int64 = word 0` THENL
   [path;
    resolve `~(conn:int64 = word 0)` THEN
    SUBGOAL_THEN `~(word_add conn (word s2n_kss_hpe_ecc):int64 = word 0)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HPE_NZ THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    split `out:int64 = word 0` THENL
     [path;
      split `curve:int64 = word 0` THENL
       [path;
        resolve `~(curve:int64 = word 0)` THEN
        resolve `~(out:int64 = word 0)` THEN
        split `pk0:int64 = word 0` THENL
         [split `gk:int64 = word 0` THENL
           [path;
            FIRST_X_ASSUM(MP_TAC o check (fun th ->
              is_imp(concl th) &&
              lhand(concl th) = `pk0:int64 = word 0 /\ ~(gk:int64 = word 0)`))
            THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN path];
          path]]]];;

let S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_HPE_MAIN_TAC S2N_HPE_END_TAC);;
