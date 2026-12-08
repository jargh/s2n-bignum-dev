(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hssh_get_public_random_data_fair_spec.ml: the *)
(* proof of s2n_get_public_random_data_proof.ml (helpers copied with the     *)
(* prefix S2N_HGPF_) with the fair contract of the generator: the bytes of  *)
(* the success case are those that the contract gives, with its extra       *)
(* clause.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_get_public_random_data_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HSSH_GPRD_FAIR_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_get_public_random_data"; "plt_tls_get_addr";
    "plt_RAND_public_bytes"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path, the call of RAND_public_bytes through its *)
(* PLT stub with the contract (labelled "rand"), and the split on its result *)
(* (copies of the helpers of s2n_ecc_evp_parse_params_point_proof.ml).       *)
(* ------------------------------------------------------------------------- *)

let S2N_HGPF_SUBSUMED_TAC =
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

let S2N_HGPF_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HGPF_SUBSUMED_TAC;;

let S2N_HGPF_WREGS_TAC sv =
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

let S2N_HGPF_SIDE_TAC =
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  NONOVERLAPPING_TAC;;

let S2N_HGPF_CONTRACT_SIM_TAC execth contract_th ilist0 n =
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
      ANTS_TAC THENL [S2N_HGPF_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

let S2N_HGPF_X0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_HGPF_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let S2N_HGPF_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;


let S2N_HGPF_CALL_TAC ex label ilist k =
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_HGPF_WREGS_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
  W(fun (asl,w) ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
    let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv) in
    let mv = rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhs(concl th) = lt) asl))) in
    REMOVE_THEN label (fun th ->
      S2N_HGPF_CONTRACT_SIM_TAC ex th (map (subst [mv,`m:num`]) ilist) n THEN
      LABEL_TAC label th));;

let S2N_HGPF_INT_RESULT_TAC k =
  W(fun g ->
    let r = S2N_HGPF_X0 k g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL
     [S2N_HGPF_RESOLVE_TAC THEN S2N_HGPF_VALS_TAC; ALL_TAC]);;

(* The length argument of the generator, the 32-bit size zero-extended, and *)
(* the bytes at the data (the random bytes are whatever the generator left) *)

let S2N_HGPF_VAL_ZX32 = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_HGPF_RND = prove
 (`!(a:int64) n s.
     ?rnd. LENGTH rnd = n /\ read (memory :> bytelist(a,n)) s = rnd`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `read (memory :> bytelist(a:int64,n)) s` THEN
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

(* The fair success case: the bytes that the generator chose are the        *)
(* witness (its fairness clause is in the assumptions), and the error case   *)
(* has no bytes to show.                                                     *)

let S2N_HGPF_FIX_TAC =
  TRY(EXISTS_TAC `rnd:byte list` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
      REWRITE_TAC[]);;

let S2N_HGPF_END_TAC =
  TRY(FIRST_X_ASSUM(X_CHOOSE_THEN `rnd:byte list` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `tls_hello_retry_request_random`))
          (concl th)))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_HGPF_RND; COND_ID] THEN
  W(fun (asl,w) ->
    if is_conj w && not(maychange_term(lhand w))
    then CONJ_TAC THENL
          [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM;
                       UNWIND_THM1; UNWIND_THM2] THEN
           ASM_REWRITE_TAC[S2N_HGPF_RND; COND_ID] THEN S2N_HGPF_FIX_TAC;
           S2N_HGPF_FRAME_TAC]
    else S2N_HGPF_FRAME_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSSH_GPRD_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HSSH_GPRD_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HSSH_GPRD_FAIR_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let call = S2N_HGPF_CALL_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_RAND_public_bytes",
    (fun k -> ASSUME_TAC(ISPEC `size:int32` S2N_HGPF_VAL_ZX32) THEN
     call "rand"
       [`read X0 s`; `read X1 s`; `m:num`; `read SP s`; `read X30 s`] k
     THEN S2N_HGPF_INT_RESULT_TAC (k + 4))]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] in
  MAP_EVERY X_GEN_TAC
   [`blob:int64`; `data:int64`; `size:int32`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `rpf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let c1,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "rand" (REWRITE_RULE[rand_public_bytes_fair_contract] c1) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `blob:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL blob: the return without a frame *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_INIT_TAC "s0" THEN run THEN S2N_HGPF_END_TAC;
    ALL_TAC] THEN
  S2N_HGPF_RESOLVE_TAC THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_HGPF_RESOLVE_TAC THEN S2N_HGPF_VALS_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN TRY(pc_tac THEN run) THEN S2N_HGPF_END_TAC);;
