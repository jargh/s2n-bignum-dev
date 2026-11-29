(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_aead_cipher_aes_gcm_decrypt_spec.ml: the      *)
(* paths of the NULL and size tests, split at the start (the frame depends   *)
(* on them), each simulated to the return with S2N_RUN_TAC of common.ml      *)
(* (error reports included) and the branches resolved with the lemmas       *)
(* below; then, for an output that is the input and for one disjoint from    *)
(* it, the call of EVP_AEAD_CTX_open through the PLT with its contract, and  *)
(* the cases of its result and of the length of its output. The stack       *)
(* region has the symbolic size sk + 64, handled as in                       *)
(* s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those        *)
(* there).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_decrypt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_aead_cipher_aes_gcm_decrypt"; "plt_tls_get_addr";
    "plt_EVP_AEAD_CTX_open"];;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: the number of the current state sN of a goal          *)
(* eventually arm P sN, n more steps, the resolution of the implications     *)
(* among the assumptions whose antecedent an assumption decides (as the case *)
(* splits of the contracts on NULL arguments and results), a call through    *)
(* the PLT (the bl, the stub and the contract labelled l with the arguments  *)
(* args), the term t of the fact read (memory :> bytes(ka,kl)) sN = t, and   *)
(* the facts about the decoders at p from the aead_frame of the last change. *)
(* ------------------------------------------------------------------------- *)

let s2n_dec_state_number w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_dec_state_number";;

let S2N_DEC_STEPS_TAC ex n =
  W(fun (asl,w) -> let k = s2n_dec_state_number w in
    ARM_STEPS_TAC ex ((k+1)--(k+n)));;

let S2N_DEC_RESOLVE_TAC =
  let rec tac (asl,w as g) =
    let cs = map (concl o snd) asl in
    let decided a = mem a cs || mem (mk_neg a) cs ||
                    (is_neg a && mem (dest_neg a) cs) in
    match filter (fun (_,th) -> is_imp(concl th) &&
                    decided(lhand(concl th))) asl with
      [] -> ALL_TAC g
    | (_,th)::_ ->
        let a = lhand(concl th) in
        (UNDISCH_THEN (concl th)
          (fun th' -> if mem a cs then STRIP_ASSUME_TAC(MP th' (ASSUME a))
                      else ALL_TAC) THEN tac) g in
  tac;;

let S2N_DEC_PLTCALL_TAC ex l args =
  W(fun (asl,w) -> let k = s2n_dec_state_number w + 1 in
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC l ex args (k + 5) THEN S2N_DEC_RESOLVE_TAC);;

let s2n_dec_region (asl,w) =
  let k = s2n_dec_state_number w in
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let l = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_dec_is_aead_frame tm =
  try fst(dest_const(fst(strip_comb tm))) = "aead_frame"
  with Failure _ -> false;;

let S2N_DEC_CARRY_TAC p =
  W(fun (asl,w) ->
    let m' = s2n_dec_region (asl,w) in
    let frames = filter (fun (_,th) -> match concl th with
         Comb(_,v) when v = m' -> s2n_dec_is_aead_frame(concl th)
       | _ -> false) asl in
    MAP_EVERY (fun (_,th) ->
      MP_TAC(SPEC p (MATCH_MP AEAD_FRAME_OTHER th)) THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) frames);;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_DEC_SUBSUMED_TAC =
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

let S2N_DEC_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_DEC_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The postconditions about AWS-LC's objects. An existential is witnessed by *)
(* a term t of an equation t = x or x = t of its body; an aead_frame goal is *)
(* shown pointwise at a new address, with the aead_frame facts of the calls *)
(* there, by cases on the addresses in their sets; a fact about the decoders *)
(* at some addresses from those facts there, by MESON on the ground facts.   *)
(* ------------------------------------------------------------------------- *)

let S2N_DEC_EXISTS_TAC =
  W(fun (asl,w) ->
    let v,body = dest_exists w in
    let eqs = find_terms (fun t -> is_eq t &&
      (rand t = v && not(vfree_in v (lhand t)) ||
       lhand t = v && not(vfree_in v (rand t)))) body in
    let t = tryfind (fun e ->
      let l = if rand e = v then lhand e else rand e in
      if subset (frees l) (frees w) then l else fail()) eqs in
    EXISTS_TAC t);;

let s2n_dec_set_elems =
  let rec set_elems s =
    match s with
      Comb(Comb(Const("INSERT",_),a),rest) -> a :: set_elems rest
    | Comb(Comb(Const("UNION",_),x),y) -> set_elems x @ set_elems y
    | _ -> [] in
  set_elems;;

let S2N_DEC_FRAME_GOAL_TAC =
  let q = mk_var("qaf",`:int64`) in
  let sets tm =
    let args = snd(strip_comb tm) in
    flat(map s2n_dec_set_elems [el 5 args; el 6 args; el 7 args]) in
  W(fun (asl,w) ->
    let frames =
      filter (fun (_,th) -> s2n_dec_is_aead_frame(concl th)) asl in
    let specials =
      setify(flat(map (fun (_,th) -> sets(concl th)) frames) @ sets w) in
    let inst_tac =
      MAP_EVERY (fun (_,th) ->
        MP_TAC(SPEC q (MATCH_MP AEAD_FRAME_OTHER th)) THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
        STRIP_TAC) frames in
    let split_tac =
      MAP_EVERY (fun a -> W(fun (asl,_) ->
        let e = mk_eq(q,a) in
        if exists (fun (_,th) -> concl th = mk_neg e || concl th = e) asl
        then ALL_TAC else ASM_CASES_TAC e)) specials in
    REWRITE_TAC[aead_frame; IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
    REPEAT CONJ_TAC THEN
    TRY(X_GEN_TAC q THEN TRY DISCH_TAC) THEN
    inst_tac THEN split_tac THEN
    S2N_DEC_RESOLVE_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_DEC_POINT_TAC =
  let decvars = ["aeadv";"blkv";"cipv";"ko"] in
  let is_dec tm =
    not(is_forall tm) &&
    can (find_term (fun t -> match t with
           Var(n,_) -> mem n decvars | _ -> false)) tm in
  let goal_points w =
    let apps = find_terms (fun t -> match t with
        Comb(Comb(Var(n,_),_),_) -> mem n ["aeadv";"blkv";"cipv"]
      | _ -> false) w in
    setify(map rand apps) in
  W(fun (asl,w) ->
    let frames =
      filter (fun (_,th) -> s2n_dec_is_aead_frame(concl th)) asl in
    MAP_EVERY (fun a -> MAP_EVERY (fun (_,th) ->
        MP_TAC(SPEC a (MATCH_MP AEAD_FRAME_OTHER th)) THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
        STRIP_TAC) frames) (goal_points w) THEN
    S2N_DEC_RESOLVE_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      not(is_dec(concl th)) || s2n_dec_is_aead_frame(concl th)))) THEN
    ASM_MESON_TAC[]);;

let S2N_DEC_POST_TAC =
  REPEAT(CHANGED_TAC(REPEAT S2N_DEC_EXISTS_TAC THEN ASM_REWRITE_TAC[])) THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) -> if s2n_dec_is_aead_frame w then S2N_DEC_FRAME_GOAL_TAC
                 else S2N_DEC_POINT_TAC);;

(* The end of a path: the postcondition (its existential for the region,    *)
(* its cases, then post_tac) and the frame.                                  *)

let S2N_DEC_END_TAC post_tac =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL
       [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                    UNWIND_THM2] THEN
        REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN post_tac;
        S2N_DEC_FRAME_TAC]
    else S2N_DEC_FRAME_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: HI after a CMP with 15, zero extensions of 32-bit sizes, the size *)
(* of the input less the tag, and the comparison of the length of the output *)
(* of EVP_AEAD_CTX_open with it.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_DEC_HI15 = prove
 (`!a:int32.
     (&(val a) - &15:int = &(val(word_sub a (word 15))) /\
      ~(val(word_sub a (word 15)) = 0)) <=> ~(val a <= 15)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 15:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[NOT_LE]);;

let S2N_DEC_VAL_ZX32 = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_DEC_SUB16 = prove
 (`!x:int32. 16 <= val x
             ==> word_zx(word_sub x (word 16)):int64 = word(val x - 16) /\
                 val(word(val x - 16):int64) = val x - 16`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(val(x:int32) - 16):int64) = val x - 16`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_DEC_SUB16_VAL = prove
 (`!x:int32. 16 <= val x ==> val(word_sub x (word 16)) = val x - 16`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_DEC_WORD_EQ = prove
 (`!l n. l < 2 EXP 32 /\ n < 2 EXP 32
         ==> (word n:int64 = word l <=> n = l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `l MOD 2 EXP 64 = l /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The facts nonoverlapping r stack about the stack region, flipped, so that *)
(* ALLOC_STACK_TAC splits them                                               *)

let S2N_DEC_FLIP_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  W(fun (asl,w) ->
    let flips = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
      | _ -> fail()) asl in
    MAP_EVERY ASSUME_TAC flips);;

let S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run_tac =
    S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                      (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let lemmas = [VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; S2N_DEC_HI15;
                NOCARRY_WORD_SUB] in
  let rec drive_tac n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    let k = s2n_dec_state_number w in
    let l = mk_comb(`read PC`,mk_var("s"^string_of_int k,`:armstate`)) in
    let pcv = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = l) asl))) in
    if pcv = `returnaddress:int64` then ALL_TAC g
    else (S2N_PC_TAC lemmas THEN run_tac THEN drive_tac (n - 1)) g in
  let init_tac =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run_tac THEN drive_tac 10 in
  let end_tac =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) ->
      if is_conj w then
        CONJ_TAC THENL
         [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM;
                      UNWIND_THM1; UNWIND_THM2] THEN ASM_REWRITE_TAC[];
          S2N_DEC_FRAME_TAC]
      else S2N_DEC_FRAME_TAC) in
  let path_tac = init_tac THEN end_tac in
  let nn_tac v =
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,v),`0`)))
     ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] in
  let open_tac =
    W(fun (asl,w) ->
      let k = s2n_dec_state_number w + 1 in
      let ks = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      let outv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                   lhand(concl th) = mk_comb(`read X1`,ks)) asl))) in
      S2N_CALL_TAC "open" ex
       [`actx:int64`; outv; `word_add stackpointer (word 56):int64`;
        `word_zx(osize:int32):int64`; `ivdata:int64`; `word 12:int64`;
        `idata:int64`; `word_zx(isize:int32):int64`;
        `aaddata:int64`; `word_zx(aadsize:int32):int64`; `a:num`;
        `k:byte list`; `ivb:byte list`; `adb:byte list`; `ct:byte list`;
        `m:num`; `read SP s`; `read X30 s`] k) in
  let after_open_tac =
    ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THEN
    S2N_DEC_RESOLVE_TAC THENL
     [(* Success: the length of the output against the size *)
      TRY(FIRST_X_ASSUM(X_CHOOSE_THEN `p:byte list` STRIP_ASSUME_TAC o
        check (is_exists o concl))) THEN
      SUBGOAL_THEN `LENGTH(p:byte list) < 2 EXP 32 /\
                    val(isize:int32) - 16 < 2 EXP 32`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN
        MP_TAC(ISPEC `isize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`LENGTH(p:byte list)`; `val(isize:int32) - 16`]
        S2N_DEC_WORD_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      run_tac THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
       `word_zx(word_sub isize (word 16)):int64 =
        word(val(isize:int32) - 16)`]) THEN
      S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
      ASM_CASES_TAC `val(isize:int32) - 16 = LENGTH(p:byte list)` THEN
      S2N_PC_TAC[] THEN run_tac THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
          concl th = `val(isize:int32) - 16 = LENGTH(p:byte list)`)) THEN
        end_tac;
        end_tac];
      (* Failure: the error report *)
      run_tac THEN drive_tac 10 THEN end_tac] in
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `iv:int64`; `aad:int64`; `inb:int64`; `outb:int64`;
    `actx:int64`; `ivdata:int64`; `ivsize:int32`; `aaddata:int64`;
    `aadsize:int32`; `idata:int64`; `isize:int32`; `odata:int64`;
    `osize:int32`; `a:num`; `k:byte list`; `ivb:byte list`;
    `adb:byte list`; `ct:byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `opf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`;
    `OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let opc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "open" (REWRITE_RULE[evp_aead_ctx_open_contract] opc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* The NULL tests, in the order of the code *)
  ASM_CASES_TAC `inb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; nn_tac `inb:int64`] THEN
  ASM_CASES_TAC `outb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; nn_tac `outb:int64`] THEN
  ASM_CASES_TAC `iv:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; nn_tac `iv:int64`] THEN
  ASM_CASES_TAC `key:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; nn_tac `key:int64`] THEN
  ASM_CASES_TAC `aad:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path_tac; nn_tac `aad:int64`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    not(is_conj(rand(rand(rand(rand(lhand(concl th))))))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ALLOC_STACK_TAC THEN
  (* The size tests *)
  ASM_CASES_TAC `val(isize:int32) < 16` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(isize:int32) <= 15` ASSUME_TAC THENL
     [ASM_ARITH_TAC; path_tac];
    SUBGOAL_THEN `~(val(isize:int32) <= 15)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]] THEN
  MP_TAC(SPEC `isize:int32` S2N_DEC_SUB16_VAL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `val(osize:int32) < val(isize:int32) - 16` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(val(isize:int32) - 16 <= val(osize:int32))` ASSUME_TAC
    THENL [ASM_ARITH_TAC; path_tac];
    SUBGOAL_THEN `val(isize:int32) - 16 <= val(osize:int32)` ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC]] THEN
  ASM_CASES_TAC `ivsize:int32 = word 12` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path_tac] THEN
  (* The call of EVP_AEAD_CTX_open, for an output that is the input or not *)
  SUBGOAL_THEN `16 <= val(isize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `odata:int64 = idata`))) THEN
  S2N_DEC_FLIP_TAC THEN ALLOC_STACK_TAC THEN
  MP_TAC(SPEC `isize:int32` S2N_DEC_SUB16) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASSUME_TAC S2N_DEC_VAL_ZX32 THEN
  init_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `word_zx(word_sub isize (word 16)):int64 =
    word(val(isize:int32) - 16)`]) THEN
  open_tac THEN after_open_tac);;
