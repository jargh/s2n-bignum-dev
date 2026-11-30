(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecdhe_send_public_key_spec.ml: the NULL tests *)
(* of params, the curve and the key pointer, and the test of the generation  *)
(* function, are split on before the simulation, which S2N_RUN_TAC does,     *)
(* with the calls of s2n_ecc_evp_generate_ephemeral_key and                  *)
(* s2n_ecc_evp_write_params_point by their theorems (the key pointer, the    *)
(* contents of AWS-LC's region and the key pair at the call taken from the   *)
(* assumptions), and the result of each call split on in its handler. At the *)
(* end the changes of AWS-LC's objects by the two calls are composed         *)
(* (S2N_ESPK_COMPOSE). The frame tactics are those of                        *)
(* s2n_ecdhe_parameters_send_proof.ml.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecdhe_send_public_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_ecdhe_send_public_key"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The changes of AWS-LC's objects: the generation changes only the object   *)
(* at pk, the writing none at all; and a key that the writing leaves alone.  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESPK_COMPOSE = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m pk m1 m2.
     evp_kex_frame kv ko m pk m1 /\ evp_kex_frame kv ko m1 (word 0) m2 /\
     ~(pk = word 0)
     ==> evp_kex_frame kv ko m pk m2 /\ kv m2 pk = kv m1 pk`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The val forms of the facts that values are not 0, the conditional         *)
(* postconditions of the callees and their results.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_ESPK_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_ESPK_COND_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

let S2N_ESPK_RESULT_TAC k =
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

(* ------------------------------------------------------------------------- *)
(* The simulation, with the two calls: the generation with the curve's       *)
(* values, the writing with the key pointer, the contents of AWS-LC's region *)
(* and the key pair (g,k) of the fact kv m pk = SOME(...) at the call.       *)
(* ------------------------------------------------------------------------- *)

let S2N_ESPK_RUN_TAC =
  let ex = S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ge = sim
   S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wp = sim
   S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let value asl s t =
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhs(concl th) = vsubst [s,`s:armstate`] t) asl))) in
  let ge_call k =
    ge [`params:int64`; `curve:int64`; `word 0:int64`; `gk:int64`;
        `nid:int32`; `read (memory :> bytes(ka:int64,kl:num)) s`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `cnf:int64`; `pif:int64`;
        `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
        `pff:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
        `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_ESPK_COND_TAC THEN S2N_ESPK_RESULT_TAC k
  and wp_call k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let pkey = value asl s
        `read (memory :> bytes64(word_add params (word 8))) s`
      and mv = value asl s `read (memory :> bytes(ka:int64,kl:num)) s` in
      let g,kk = tryfind (fun (_,th) ->
        match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),m'),p')),
               Comb(Const("SOME",_),Comb(Const("Kex_pkey",_),
                 Comb(Comb(Const("Evp_pkey_pair",_),g),kk))))
            when m' = mv && p' = pkey -> g,kk
        | _ -> fail()) asl in
      wp [`params:int64`; `out:int64`; `curve:int64`; pkey; `cs:byte`; g;
          kk; `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`;
          `fl:byte`; mv; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
          `mmf:int64`; `gef:int64`; `osf:int64`; `sk:num`; `ka:int64`;
          `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
          `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k) THEN
    S2N_ESPK_COND_TAC THEN S2N_ESPK_RESULT_TAC k in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_ecc_evp_generate_ephemeral_key", ge_call;
    layout "s2n_ecc_evp_write_params_point", wp_call]);;

(* ------------------------------------------------------------------------- *)
(* Stack regions at the top of a bigger one (as in                           *)
(* s2n_ecdhe_parameters_send_proof.ml).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ESPK_STACK_BOUND = prove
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

let S2N_ESPK_CONTAINED_SUB = prove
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

(* The frame at the end of a path (as in s2n_ecdhe_parameters_send_proof.ml) *)

let S2N_ESPK_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' ->
             MATCH_MP_TAC S2N_ESPK_CONTAINED_SUB THEN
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
    | _ -> failwith "S2N_ESPK_CONTAINED_TAC");;

let S2N_ESPK_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ESPK_CONTAINED_TAC) in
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

let S2N_ESPK_SUBSUMED_TAC =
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
      | _ -> S2N_ESPK_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ESPK_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ESPK_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESPK_PATH_TAC final =
  let run = S2N_ESPK_RUN_TAC in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] in
  S2N_ESPK_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
  TRY(pc_tac THEN run) THEN final;;

let S2N_ESPK_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `out:int64`; `curve:int64`; `pk0:int64`; `gk:int64`;
    `nid:int32`; `cs:byte`; `g:num`; `k:num`; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `pif:int64`;
    `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
    `pff:int64`; `cff:int64`; `mmf:int64`; `gef:int64`; `osf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
    `ko:num->K`; `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 224 = (sk + 176) + 48`] THEN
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
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 176) + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESPK_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `(sk + 176) + 48 <= 2 EXP 64` THEN ARITH_TAC; ALL_TAC];;

let S2N_ESPK_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let S2N_ESPK_RESOLVE_IMP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

(* The same, keeping the conclusion whole (the disjunction of the two        *)
(* generation functions, which the callee's precondition takes as it is)     *)

let S2N_ESPK_RESOLVE_KEEP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

(* The end of a path: the witnesses of the postcondition, and the facts      *)
(* about AWS-LC's objects by MESON from those about kv and the key pointer   *)
(* (with the composition of the changes), and the frame                      *)

let S2N_ESPK_POST_MESON_TAC =
  let kvv = `kv:num->int64->kex_obj option` in
  let is_contract c =
    match fst(strip_comb c) with
      Const(n,_) -> String.length n > 9 &&
                    String.sub n (String.length n - 9) 9 = "_contract"
    | _ -> false in
  let useful th =
    let c = concl th in
    (free_in kvv c && not(is_contract c)) ||
    can (find_term (fun t -> is_const t && fst(dest_const t) = "LENGTH")) c ||
    (is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`) in
  W(fun (asl,w) ->
    MESON_TAC(S2N_ESPK_COMPOSE :: filter useful (map snd asl)));;

let S2N_ESPK_END_TAC =
  let post =
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN
    S2N_ESPK_POST_MESON_TAC in
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w && maychange_term(rand w)
    then CONJ_TAC THENL [post; S2N_ESPK_FRAME_TAC]
    else if maychange_term w then S2N_ESPK_FRAME_TAC
    else post);;

let S2N_ESPK_MAIN_TAC final =
  let path = S2N_ESPK_PATH_TAC final
  and split = S2N_ESPK_SPLIT_TAC and resolve = S2N_ESPK_RESOLVE_IMP_TAC in
  S2N_ESPK_SETUP_TAC THEN
  split `params:int64 = word 0` THENL
   [path;
    resolve `~(params:int64 = word 0)` THEN
    split `curve:int64 = word 0` THENL
     [path;
      resolve `~(curve:int64 = word 0)` THEN
      split `pk0:int64 = word 0` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `pk0:int64 = word 0`)) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
        split `gk:int64 = word 0` THENL
         [path;
          S2N_ESPK_RESOLVE_KEEP_TAC `~(gk:int64 = word 0)` THEN path];
        resolve `~(pk0:int64 = word 0)` THEN path]]];;

let S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ESPK_MAIN_TAC S2N_ESPK_END_TAC);;
