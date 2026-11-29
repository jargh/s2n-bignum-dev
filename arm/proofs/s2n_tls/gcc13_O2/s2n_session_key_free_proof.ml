(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_session_key_free_spec.ml: the four paths of   *)
(* the NULL tests of the two contexts, with the calls of EVP_CIPHER_CTX_free *)
(* and EVP_AEAD_CTX_free through the PLT and their contracts. The stack      *)
(* region has the symbolic size sk + 32, handled as in                       *)
(* s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those        *)
(* there); the changes of AWS-LC's objects are composed from the definition *)
(* of aead_frame. The helpers that step to the current state and resolve     *)
(* the cases of the contracts are as in s2n_session_key_alloc_proof.ml.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SESSION_KEY_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_session_key_free"; "plt_EVP_CIPHER_CTX_free";
    "plt_EVP_AEAD_CTX_free"];;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: the number of the current state sN of a goal          *)
(* eventually arm P sN, n more steps, a call through the PLT (the bl, the    *)
(* stub and the contract labelled l with the arguments args), the term t of *)
(* the fact read (memory :> bytes(ka,kl)) sN = t, and the resolution of the *)
(* implications among the assumptions whose antecedent an assumption decides *)
(* (as the case splits of the contracts on NULL arguments and results).     *)
(* ------------------------------------------------------------------------- *)

let s2n_session_key_free_state_number w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_session_key_free_state_number";;

let S2N_SESSION_KEY_FREE_STEPS_TAC ex n =
  W(fun (asl,w) -> let k = s2n_session_key_free_state_number w in
    ARM_STEPS_TAC ex ((k+1)--(k+n)));;

let S2N_SESSION_KEY_FREE_RESOLVE_TAC =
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

let S2N_SESSION_KEY_FREE_PLTCALL_TAC ex l args =
  W(fun (asl,w) -> let k = s2n_session_key_free_state_number w + 1 in
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC l ex args (k + 5) THEN S2N_SESSION_KEY_FREE_RESOLVE_TAC);;

let s2n_session_key_free_region (asl,w) =
  let k = s2n_session_key_free_state_number w in
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let l = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

(* The facts about the decoders at p in the region of the current state,    *)
(* from those in the region before, by the aead_frame of the last change    *)

let S2N_SESSION_KEY_FREE_CARRY_TAC p =
  W(fun (asl,w) ->
    let m' = s2n_session_key_free_region (asl,w) in
    let frames = filter (fun (_,th) -> match concl th with
         Comb(_,v) when v = m' ->
           (try fst(dest_const(fst(strip_comb(concl th)))) = "aead_frame"
            with Failure _ -> false)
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

let S2N_SESSION_KEY_FREE_SUBSUMED_TAC =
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

let S2N_SESSION_KEY_FREE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SESSION_KEY_FREE_SUBSUMED_TAC;;

(* The changes of AWS-LC's objects: the facts about the decoders (and the    *)
(* aead_frame facts of the calls) among the assumptions, by the definition   *)
(* of aead_frame.                                                            *)

let S2N_SESSION_KEY_FREE_AEAD_FRAME_TAC =
  let is_dec tm =
    not(is_forall tm) &&
    can (find_term (fun t -> match t with
           Var(("aeadv"|"blkv"|"cipv"|"ko"),_) -> true | _ -> false)) tm in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_dec o concl))) THEN
  REWRITE_TAC[aead_frame; IN_INSERT; NOT_IN_EMPTY; IN_UNION] THEN
  MESON_TAC[];;

(* The end of a path: the postcondition, with its existential, and the      *)
(* frame.                                                                    *)

let S2N_SESSION_KEY_FREE_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_conj w then
      CONJ_TAC THENL
       [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                    UNWIND_THM2] THEN
        ASM_REWRITE_TAC[] THEN S2N_SESSION_KEY_FREE_AEAD_FRAME_TAC;
        S2N_SESSION_KEY_FREE_FRAME_TAC]
    else S2N_SESSION_KEY_FREE_FRAME_TAC);;

let S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SESSION_KEY_FREE_GCC13_O2_EXEC in
  (* From the test of the AEAD context to the return *)
  let second_tac =
    S2N_SESSION_KEY_FREE_STEPS_TAC ex 2 THEN
    ASM_CASES_TAC `ac:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
     [S2N_SESSION_KEY_FREE_STEPS_TAC ex 4 THEN S2N_SESSION_KEY_FREE_END_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(ac:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      S2N_SESSION_KEY_FREE_CARRY_TAC `ac:int64` THEN
      W(fun (asl,w) -> let mm = s2n_session_key_free_region (asl,w) in
        S2N_SESSION_KEY_FREE_PLTCALL_TAC ex "afree"
         [`ac:int64`; mm; `read SP s`; `read X30 s`]) THEN
      S2N_SESSION_KEY_FREE_STEPS_TAC ex 5 THEN
      S2N_SESSION_KEY_FREE_END_TAC] in
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `cc:int64`; `ac:int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `cff:int64`; `aff:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko:num->K`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let cfc,rest = CONJ_PAIR rest in
    let afc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    LABEL_TAC "cfree" (REWRITE_RULE[evp_cipher_ctx_free_contract] cfc) THEN
    LABEL_TAC "afree" (REWRITE_RULE[evp_aead_ctx_free_contract] afc) THEN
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
  ARM_STEPS_TAC ex (1--6) THEN
  ASM_CASES_TAC `cc:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [(* No cipher context *)
    second_tac;
    (* EVP_CIPHER_CTX_free and the store of NULL *)
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(cc:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    S2N_SESSION_KEY_FREE_PLTCALL_TAC ex "cfree"
     [`cc:int64`; `m:num`; `read SP s`; `read X30 s`] THEN
    S2N_SESSION_KEY_FREE_STEPS_TAC ex 1 THEN
    second_tac]);;
