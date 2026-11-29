(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_session_key_alloc_spec.ml: the five paths     *)
(* (the error reports for a cipher context already there, a NULL result of  *)
(* EVP_CIPHER_CTX_new and an AEAD context already there, the one of the     *)
(* second joining the code of another; the NULL result of OPENSSL_malloc,    *)
(* with the call of EVP_CIPHER_CTX_free; and the success, with the call of   *)
(* EVP_AEAD_CTX_zero), with the calls through the PLT and their contracts.  *)
(* The stack region has the symbolic size sk + 32, handled as in             *)
(* s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those        *)
(* there). The changes of AWS-LC's objects are shown from the aead_frame     *)
(* facts of the calls, pointwise.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SESSION_KEY_ALLOC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_session_key_alloc"; "plt_tls_get_addr"; "plt_EVP_CIPHER_CTX_new";
    "plt_OPENSSL_malloc"; "plt_EVP_AEAD_CTX_zero"; "plt_EVP_CIPHER_CTX_free"];;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: the number of the current state sN of a goal          *)
(* eventually arm P sN, n more steps, the resolution of the implications     *)
(* among the assumptions whose antecedent an assumption decides (as the case *)
(* splits of the contracts on NULL arguments and results), a call through    *)
(* the PLT (the bl, the stub and the contract labelled l with the arguments  *)
(* args), the term t of the fact read (memory :> bytes(ka,kl)) sN = t, and   *)
(* the facts about the decoders at p from the aead_frame of the last change. *)
(* ------------------------------------------------------------------------- *)

let s2n_ska_state_number w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_ska_state_number";;

let S2N_SKA_STEPS_TAC ex n =
  W(fun (asl,w) -> let k = s2n_ska_state_number w in
    ARM_STEPS_TAC ex ((k+1)--(k+n)));;

let S2N_SKA_RESOLVE_TAC =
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

let S2N_SKA_PLTCALL_TAC ex l args =
  W(fun (asl,w) -> let k = s2n_ska_state_number w + 1 in
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC l ex args (k + 5) THEN S2N_SKA_RESOLVE_TAC);;

let s2n_ska_region (asl,w) =
  let k = s2n_ska_state_number w in
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let l = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_ska_is_aead_frame tm =
  try fst(dest_const(fst(strip_comb tm))) = "aead_frame"
  with Failure _ -> false;;

let S2N_SKA_CARRY_TAC p =
  W(fun (asl,w) ->
    let m' = s2n_ska_region (asl,w) in
    let frames = filter (fun (_,th) -> match concl th with
         Comb(_,v) when v = m' -> s2n_ska_is_aead_frame(concl th)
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

let S2N_SKA_SUBSUMED_TAC =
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

let S2N_SKA_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SKA_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The postconditions about AWS-LC's objects. An existential is witnessed by *)
(* a term t of an equation t = x or x = t of its body; an aead_frame goal is *)
(* shown pointwise at a new address, with the aead_frame facts of the calls *)
(* there, by cases on the addresses in their sets; a fact about the decoders *)
(* at some addresses from those facts there, by MESON on the ground facts.   *)
(* ------------------------------------------------------------------------- *)

let S2N_SKA_EXISTS_TAC =
  W(fun (asl,w) ->
    let v,body = dest_exists w in
    let eqs = find_terms (fun t -> is_eq t &&
      (rand t = v && not(vfree_in v (lhand t)) ||
       lhand t = v && not(vfree_in v (rand t)))) body in
    let t = tryfind (fun e ->
      let l = if rand e = v then lhand e else rand e in
      if subset (frees l) (frees w) then l else fail()) eqs in
    EXISTS_TAC t);;

let s2n_ska_set_elems =
  let rec set_elems s =
    match s with
      Comb(Comb(Const("INSERT",_),a),rest) -> a :: set_elems rest
    | Comb(Comb(Const("UNION",_),x),y) -> set_elems x @ set_elems y
    | _ -> [] in
  set_elems;;

let S2N_SKA_FRAME_GOAL_TAC =
  let q = mk_var("qaf",`:int64`) in
  let sets tm =
    let args = snd(strip_comb tm) in
    flat(map s2n_ska_set_elems [el 5 args; el 6 args; el 7 args]) in
  W(fun (asl,w) ->
    let frames =
      filter (fun (_,th) -> s2n_ska_is_aead_frame(concl th)) asl in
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
    S2N_SKA_RESOLVE_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SKA_POINT_TAC =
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
      filter (fun (_,th) -> s2n_ska_is_aead_frame(concl th)) asl in
    MAP_EVERY (fun a -> MAP_EVERY (fun (_,th) ->
        MP_TAC(SPEC a (MATCH_MP AEAD_FRAME_OTHER th)) THEN
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
        STRIP_TAC) frames) (goal_points w) THEN
    S2N_SKA_RESOLVE_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      not(is_dec(concl th)) || s2n_ska_is_aead_frame(concl th)))) THEN
    ASM_MESON_TAC[]);;

let S2N_SKA_POST_TAC =
  REPEAT(CHANGED_TAC(REPEAT S2N_SKA_EXISTS_TAC THEN ASM_REWRITE_TAC[])) THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) -> if s2n_ska_is_aead_frame w then S2N_SKA_FRAME_GOAL_TAC
                 else S2N_SKA_POINT_TAC);;

(* The end of a path: the postcondition (its existential for the region,    *)
(* its cases, then post_tac) and the frame.                                  *)

let S2N_SKA_END_TAC post_tac =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL
       [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                    UNWIND_THM2] THEN
        REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN post_tac;
        S2N_SKA_FRAME_TAC]
    else S2N_SKA_FRAME_TAC);;

let S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SESSION_KEY_ALLOC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let report_tac =
    W(fun (asl,w) -> let k = s2n_ska_state_number w + 1 in
      S2N_ERROR_REPORT_TAC (ex,cs) k)
  and joined_report_tac =
    W(fun (asl,w) -> let k = s2n_ska_state_number w + 1 in
      S2N_JOINED_ERROR_REPORT_TAC (ex,cs) k) in
  let call_tac l args =
    W(fun (asl,w) -> let mm = s2n_ska_region (asl,w) in
      S2N_SKA_PLTCALL_TAC ex l (args @ [mm; `read SP s`; `read X30 s`])) in
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `cc:int64`; `ac:int64`; `e0:int32`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `mlf:int64`; `zf:int64`;
    `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cnc,rest = CONJ_PAIR rest in
    let mlc,rest = CONJ_PAIR rest in
    let zc,rest = CONJ_PAIR rest in
    let cfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "cnew" (REWRITE_RULE[evp_cipher_ctx_new_contract] cnc) THEN
    LABEL_TAC "malloc" (REWRITE_RULE[openssl_malloc_contract] mlc) THEN
    LABEL_TAC "zero" (REWRITE_RULE[evp_aead_ctx_zero_contract] zc) THEN
    LABEL_TAC "cfree" (REWRITE_RULE[evp_cipher_ctx_free_contract] cfc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The test of the cipher context *)
  ARM_STEPS_TAC ex (1--6) THEN
  ASM_CASES_TAC `cc:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [ALL_TAC;
    report_tac THEN S2N_SKA_STEPS_TAC ex 5 THEN
    S2N_SKA_END_TAC S2N_SKA_POST_TAC] THEN
  (* EVP_CIPHER_CTX_new, its result stored and tested *)
  S2N_SKA_PLTCALL_TAC ex "cnew" [`m:num`; `read SP s`; `read X30 s`] THEN
  S2N_SKA_STEPS_TAC ex 2 THEN
  ASM_CASES_TAC `r:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THEN
  S2N_SKA_RESOLVE_TAC THENL
   [report_tac THEN S2N_SKA_STEPS_TAC ex 5 THEN
    S2N_SKA_END_TAC S2N_SKA_POST_TAC;
    ALL_TAC] THEN
  (* The test of the AEAD context *)
  S2N_SKA_STEPS_TAC ex 2 THEN
  ASM_CASES_TAC `ac:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [ALL_TAC;
    joined_report_tac THEN S2N_SKA_STEPS_TAC ex 5 THEN
    S2N_SKA_END_TAC S2N_SKA_POST_TAC] THEN
  (* OPENSSL_malloc(584), its result stored and tested *)
  S2N_SKA_STEPS_TAC ex 1 THEN
  call_tac "malloc" [`word 584:int64`] THEN
  S2N_SKA_STEPS_TAC ex 2 THEN
  ASM_CASES_TAC `r':int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THEN
  S2N_SKA_RESOLVE_TAC THENL
   [(* No block: EVP_CIPHER_CTX_free and the store of NULL *)
    S2N_SKA_STEPS_TAC ex 1 THEN
    S2N_SKA_CARRY_TAC `r:int64` THEN
    call_tac "cfree" [`r:int64`] THEN
    S2N_SKA_STEPS_TAC ex 6 THEN
    S2N_SKA_END_TAC (DISJ2_TAC THEN DISJ1_TAC THEN S2N_SKA_FRAME_GOAL_TAC);
    (* EVP_AEAD_CTX_zero *)
    call_tac "zero" [`r':int64`; `584`] THEN
    S2N_SKA_STEPS_TAC ex 4 THEN
    S2N_SKA_END_TAC S2N_SKA_POST_TAC]);;
