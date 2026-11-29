(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_evp_generate_ephemeral_key_spec.ml: the   *)
(* paths are split on the NULL tests and on the generation function (that of *)
(* X25519 or that of the NIST curves) before the simulation, which           *)
(* S2N_RUN_TAC does, with the call through the function pointer simulated by *)
(* the theorem of the function, after the facts about the stack region of    *)
(* the callee (inside that of the caller) are derived; the conditional       *)
(* result of the callee is split on in its handler. The frame tactics are    *)
(* those of s2n_ecc_evp_generate_key_nist_curves_proof.ml.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_ephemeral_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ecc_evp_generate_ephemeral_key"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml), with    *)
(* stack regions at symbolic offsets: a region                               *)
(* (a,m) is contained in (b,n) if a - b is a constant d (WORD_RULE, with the *)
(* constant found by evaluating at zero) with d + m <= n                     *)
(* (S2N_ECCE_CONTAINED_TAC), used in the leaves of the subsumption as        *)
(* ALLOC_CONTAINED_TAC is in ALLOC_SUBSUMED_LEAF_TAC; and the val forms of   *)
(* the facts that pointers are not NULL.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCE_CONTAINED_TAC =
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
    | _ -> failwith "S2N_ECCE_CONTAINED_TAC");;

let S2N_ECCE_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ECCE_CONTAINED_TAC) in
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

let S2N_ECCE_SUBSUMED_TAC =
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
      | _ -> S2N_ECCE_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ECCE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ECCE_SUBSUMED_TAC;;

let S2N_ECCE_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* A region contained in another one is apart from what that one is apart    *)
(* from; S2N_ECCE_SUBREGION_TAC (b,m) (a,n) d adds, for the region (b,m)     *)
(* at the offset d in (a,n), the facts that the assumptions give for (a,n).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCE_SUB_NONOV = prove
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

let S2N_ECCE_SUBREGION_TAC (b,m) (a,n) d =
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
  let r1,r2 = CONJ_PAIR S2N_ECCE_SUB_NONOV in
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

(* The address of the key pointer is not NULL                                *)

let S2N_ECCE_NZ = prove
 (`!p:int64. nonoverlapping (p,16) (word 0,1)
             ==> ~(word_add p (word 8) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add p (word 8):int64,1) (word 0,1)`
  MP_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and xg = sim
   S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ng = sim
   S2N_ECC_EVP_GENERATE_KEY_NIST_CURVES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let region =
    (`word_sub stackpointer (word(sk + 64)):int64`, `sk + 64`) in
  let result k =
    let x0 = mk_comb(`read X0:armstate->int64`,
                     mk_var("s"^string_of_int k,`:armstate`)) in
    ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) then
        STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
      else NO_TAC)) THEN
    S2N_ECCE_VALS_TAC in
  let callx k =
    W(fun (asl,w) ->
      let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
      let mv = rhs(concl(snd(find (fun (_,th) ->
                 is_eq(concl th) && lhs(concl th) = lt) asl))) in
      xg [`curve:int64`; `read X1 s`; `nid:int32`; mv; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `cnf:int64`; `kif:int64`;
          `kgf:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
          `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k) THEN
    result k
  and calln k =
    W(fun (asl,w) ->
      let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
      let mv = rhs(concl(snd(find (fun (_,th) ->
                 is_eq(concl th) && lhs(concl th) = lt) asl))) in
      ng [`curve:int64`; `read X1 s`; `nid:int32`; mv; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `cnf:int64`; `pif:int64`;
          `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
          `pff:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
          `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k) THEN
    result k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_ecc_evp_generate_key_x25519", callx;
    layout "s2n_ecc_evp_generate_key_nist_curves", calln]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    S2N_ECCE_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
    TRY(pc_tac THEN run) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL
         [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM;
                      UNWIND_THM1; UNWIND_THM2] THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[option_INJ; KEX_OBJ_INJ; EVP_PKEY_VAL_INJ] THEN
          MESON_TAC[];
          ALL_TAC]) THEN
    S2N_ECCE_FRAME_TAC in
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `curve:int64`; `pk0:int64`; `gk:int64`; `nid:int32`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `pif:int64`;
    `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`; `kgf:int64`;
    `pff:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 96 = (sk + 64) + 32`] THEN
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
  split `curve:int64 = word 0` THENL [path; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(curve:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(curve:int64 = word 0)`))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
  THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping (params:int64,16) (word 0,1)`
    then ASSUME_TAC(MATCH_MP S2N_ECCE_NZ th) else NO_TAC) THEN
  S2N_ECCE_SUBREGION_TAC region
   (`word_sub stackpointer (word(sk + 64)):int64`, `(sk + 64) + 32`) 0 THEN
  S2N_ECCE_SUBREGION_TAC
   (`word_sub stackpointer (word(sk + 48)):int64`, `sk + 48`) region 16 THEN
  split `pk0:int64 = word 0` THENL [ALL_TAC; path] THEN
  split `gk:int64 = word 0` THENL [path; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_disj(rand(concl th)))) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN path);;
