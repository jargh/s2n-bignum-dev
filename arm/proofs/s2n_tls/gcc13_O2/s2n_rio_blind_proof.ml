(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemmas S2N_RIO_BLIND_HEAD, S2N_RIO_BLIND_RDF and            *)
(* S2N_RIO_BLIND_REC of s2n_rio_stmts_spec.ml: the invariants that the       *)
(* segments of the proof of s2n_handshake_read_io carry (the head invariant, *)
(* the outcomes of the read that fail or block, and the state with the       *)
(* record in `in`) hold at every state that a frame with the registers and  *)
(* one window of the stack of the function leads to.                         *)
(*                                                                           *)
(* The argument is the one of the blindness lemmas of the write pass         *)
(* (s2n_imw_env_blind_proof.ml): the frame gives the agreement of the two    *)
(* states outside the window (S2N_RBL_FRAME_AGREE); the window is apart from *)
(* the zone, the part of memory that the invariant reads (the stack window   *)
(* of the environment is apart from the regions of the allocator, the        *)
(* image, the thread-local block, the callbacks' region and AWS-LC's region: *)
(* S2N_NEGW_ZONE_APART2); and every part of the invariant has an agreement   *)
(* lemma and a classification lemma of its read set (s2n_inv_xfer.ml), from  *)
(* which the transfer of the part follows (S2N_XFER_TAC). The heap           *)
(* predicate is kept by the frame property of the allocator model            *)
(* (S2N_NEGW_HEAP_KEEP). The tactics select the parts by the shape of the    *)
(* goal, so that a new conjunct of the head invariant with a transfer lemma  *)
(* in the table needs no change here.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The frame of the lemmas: the registers and one window.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RBL_REGS_KEEP = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC S2N_NEGW_SEQ_KEEP THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_RBL_FRAME_AGREE = prove
 (`!(a:int64) n (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE [memory :> bytes(a,n)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list))) s s'
     ==> s2n_negw_agree [a,n] s s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAP; CONJUNCT1 MAYCHANGE; SEQ_ID] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_negw_agree; ALL] THEN X_GEN_TAC `x:int64` THEN
  DISCH_TAC THEN
  REWRITE_TAC[S2N_NEGW_READ_BYTES8] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`memory :> bytes(x:int64,1)`;
    `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                SP]`;
    `MAYCHANGE (MAP (\r. memory :> bytes r) [(a:int64,n:num)])`]
    S2N_NEGW_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_RBL_REGS_KEEP];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x:int64`; `1`; `[(a:int64,n:num)]`; `s2:armstate`;
                    `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[ALL]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAP] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The window is apart from the zone, and from what the environment names.   *)
(* ------------------------------------------------------------------------- *)

let S2N_RBL_ZF_SUB = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) (a:int64) n
    (w1:int64#num) (W:(int64#num)list).
     s2n_zf pc ka kl io iol conn live h (CONS w1 W) /\ contained (a,n) w1
     ==> s2n_zf pc ka kl io iol conn live h [a,n]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN EXISTS_TAC `w1:int64#num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RBL_CONTAINED_MONO = prove
 (`!(a:int64) n (b:int64) l1 l2.
     contained (a,n) (b,l1) /\ l1 <= l2 ==> contained (a,n) (b,l2)`,
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_RBL_ALL_NONOV_CONN = prove
 (`!(a:int64) n (win:int64#num) (c:int64#num) (W:(int64#num)list).
     ALL (\w. nonoverlapping w c) (CONS win W) /\ contained (a,n) win
     ==> ALL (\w. nonoverlapping w c) [a,n]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `win:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The words that the window does not touch: the agreement of the two states *)
(* on a word, and the words of the frame of the function (the window of the  *)
(* record lemma is the part of the stack below the 112 bytes of the frame).  *)
(* ------------------------------------------------------------------------- *)

let S2N_RBL_AGREE_READ = prove
 (`!(W:(int64#num)list) (x:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (x,8)) W
     ==> read (memory :> bytes64 x) s' = read (memory :> bytes64 x) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES64] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RBL_AGREE32 = prove
 (`!(W:(int64#num)list) (x:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (x,4)) W
     ==> read (memory :> bytes32 x) s' = read (memory :> bytes32 x) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES32] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RBL_AGREE8 = prove
 (`!(W:(int64#num)list) (x:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (x,1)) W
     ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES8] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RBL_WORD_SUB_SPLIT = prove
 (`!(sp:int64) k j. j <= k
     ==> word_sub sp (word j) =
         word_add (word_sub sp (word k)) (word(k - j))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE);;

let S2N_RBL_FRAME_APART = prove
 (`!(sp:int64) sk j m (a:int64) n.
     sk + 130832 <= val sp /\ j <= 112 /\ m <= j /\
     contained (a,n) (word_sub sp (word(sk + 130832)),sk + 130720)
     ==> nonoverlapping (word_sub sp (word j),m) (a,n)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word(sk + 130832)),sk + 130720)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `j <= sk + 130832` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[MP (SPECL [`sp:int64`; `sk + 130832`; `j:num`]
                         S2N_RBL_WORD_SUB_SPLIT)
                      (ASSUME `j <= sk + 130832`)] THEN
  SUBGOAL_THEN
   `word_add (word_sub (sp:int64) (word(sk + 130832))) (word 0) =
    word_sub sp (word(sk + 130832))`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_NONOV_OFFSETS THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tactics: the facts of the environment for the window, the zone, the   *)
(* callbacks' region and the heap predicate.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_rbl_fnd head : (string*thm) list -> thm = fun asl ->
  snd(find (fun (_,th) -> negw_has_head head th) asl);;

(* the assumption contained (a,n) (the stack window of the statement) *)
let s2n_rbl_is_win th =
  negw_has_head "contained" th &&
  (try rand(concl th) = `(word_sub (stackpointer:int64) (word (sk + 130832)),
                          sk + 130832)`
   with Failure _ -> false);;

(* ALL (nonoverlapping (a,n)) of the regions that the environment names *)
let S2N_RBL_APART_TAC : tactic =
  fun (asl,w) ->
    let env = s2n_rbl_fnd "s2n_srv_env_hyp" asl in
    let ct = snd(find (fun (_,th) -> s2n_rbl_is_win th) asl) in
    let envs = CONJUNCTS (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_stack;
                                        s2n_srv_apart_stack] env) in
    let ap = find (fun th -> negw_has_head "ALL" th) envs in
    let th1 = MATCH_MP S2N_NEGW_ALL_NONOV_SUB (CONJ ap ct) in
    let facts = CONJUNCTS (REWRITE_RULE [ALL_APPEND; ALL] th1) in
    MAP_EVERY ASSUME_TAC facts (asl,w);;

(* the window is apart from the zone of the heap hv (ZONE_APART2 for the     *)
(* stack window of the statement, then for the window)                       *)
let S2N_RBL_ZONE_TAC (hv:term) : tactic =
  MP_TAC(INST [`130832`,`n:num`; hv,`h:H`]
              (SPEC_ALL S2N_NEGW_ZONE_APART2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  FIRST_ASSUM(fun zf ->
    if negw_has_head "s2n_zf" zf then
      FIRST_ASSUM(fun ct ->
        if s2n_rbl_is_win ct
        then ASSUME_TAC(MATCH_MP S2N_RBL_ZF_SUB (CONJ zf ct))
        else NO_TAC)
    else NO_TAC) THEN
  FIRST_ASSUM(fun al ->
    if negw_has_head "ALL" al && is_abs(rand(rator(concl al))) then
      FIRST_ASSUM(fun ct ->
        if s2n_rbl_is_win ct
        then ASSUME_TAC(MATCH_MP S2N_RBL_ALL_NONOV_CONN (CONJ al ct))
        else NO_TAC)
    else NO_TAC);;

(* the preface of the lemmas: the apartness facts, the agreement of the two *)
(* states outside the window, the zone for the heap hv (the assumptions     *)
(* heap_repr hv s and MEM (conn,s2n_connection_size) (live hv) are there)    *)
let S2N_RBL_PRE_TAC (hv:term) : tactic =
  S2N_RBL_APART_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_RBL_FRAME_AGREE th)) THEN
  S2N_RBL_ZONE_TAC hv;;

(* read (memory :> bytes(ea,el)) s' = ev *)
let S2N_RBL_EA_TAC : tactic =
  MP_TAC(SPECL [`[a:int64,n:num]`; `ea:int64`; `el:num`; `s:armstate`;
                `s':armstate`] S2N_NEGW_AGREE_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ALL] THEN negw_acc_tac];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC];;

(* heap_repr hv s' *)
let S2N_RBL_HEAP_TAC : tactic =
  fun (asl,w) ->
    let env = s2n_rbl_fnd "s2n_srv_env_hyp" asl in
    let am = find (negw_has_head "allocator_model")
      (CONJUNCTS (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_lib] env)) in
    let (_,args) = strip_comb (concl am) in
    let hv = rand(rator w) in
    let inst = ISPECL (args @ [hv; `s:armstate`; `s':armstate`;
                               `[a:int64,n:num]`]) S2N_NEGW_HEAP_KEEP in
    (MP_TAC inst THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [ACCEPT_TAC am;
         FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[ALL] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_THEN ACCEPT_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_BLIND_HEAD: the head invariant.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_rbl_head_defs =
  [s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core];;

(* the goals after the preface: the callbacks' region, the heap predicate    *)
(* (by the shape of the goal) or a part of the invariant (by the table)      *)
let s2n_rbl_goal_tac : tactic =
  fun (asl,w) ->
    let is_ea = (try w = `read (memory :> bytes(ea,el)) (s':armstate) = ev`
                 with Failure _ -> false) in
    let is_hr = (try is_var(rator(rator w)) &&
                     fst(dest_var(rator(rator w))) = "heap_repr"
                 with Failure _ -> false) in
    (if is_ea then S2N_RBL_EA_TAC
     else if is_hr then S2N_RBL_HEAP_TAC
     else blind_goal_tac) (asl,w);;

let S2N_RBL_HEAD_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_drv_head" s2n_rbl_head_defs THEN
  blind_mem_tac THEN
  S2N_RBL_PRE_TAC `h:H` THEN
  REWRITE_TAC s2n_rbl_head_defs THEN
  REPEAT CONJ_TAC THEN s2n_rbl_goal_tac;;

let S2N_RIO_BLIND_HEAD_PROVED = prove(S2N_RIO_BLIND_HEAD_STMT,
  S2N_RBL_HEAD_TAC);;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_BLIND_RDF: the outcomes of the read that fail or block.           *)
(* ------------------------------------------------------------------------- *)

(* a region inside the container cont (a region named by the environment,    *)
(* apart from the window) is apart from the window                           *)
let s2n_rbl_in_tac (cont:term) : tactic =
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC cont THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    negw_acc_tac];;

(* the equation read (memory :> bytesNN x) s' = read (memory :> bytesNN x) s *)
(* as an assumption, for a word at x (nn its width in bits, nonov proves     *)
(* that the word is apart from the window)                                   *)
let s2n_rbl_add_read (lem:thm) (nn:string) (x:string) (nonov:tactic)
    : tactic =
  let eqt = parse_term ("read (memory :> bytes" ^ nn ^ " (" ^ x ^
                        ")) (s':armstate) = read (memory :> bytes" ^ nn ^
                        " (" ^ x ^ ")) (s:armstate)") in
  let xt = parse_term ("(" ^ x ^ "):int64") in
  SUBGOAL_THEN eqt ASSUME_TAC THENL
   [MP_TAC(ISPECL [`[a:int64,n:num]`; xt; `s:armstate`; `s':armstate`] lem)
    THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ALL] THEN nonov];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the reads of the equations of that kind, in the goal *)
let S2N_RBL_DIRECT_TAC : tactic =
  fun (asl,w) ->
    let is_dir th =
      (try let l = lhs(concl th) in
           let (r1,st) = dest_comb l in
           let (r0,_) = dest_comb r1 in
           fst(dest_const r0) = "read" && st = `s':armstate`
       with Failure _ -> false) in
    let dirs = filter is_dir (map snd asl) in
    (REWRITE_TAC dirs THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

(* the goals of the lemmas: the parts, the heap, the callbacks' region, and  *)
(* the words that the window does not touch                                  *)
let s2n_rbl_goal2_tac : tactic =
  FIRST [s2n_rbl_goal_tac; S2N_RBL_DIRECT_TAC];;

let s2n_rbl_rdf_defs = [s2n_rio_rdf];;

(* the bound of the stack pointer of the environment, and the connection as *)
(* an atomic fact of apartness                                               *)
let S2N_RBL_FACTS_TAC : tactic =
  fun (asl,w) ->
    let env = s2n_rbl_fnd "s2n_srv_env_hyp" asl in
    let fact = find (fun th ->
        concl th = `sk + 130832 <= val (stackpointer:int64)`)
      (CONJUNCTS (REWRITE_RULE [s2n_srv_env_hyp; s2n_srv_env_stack] env)) in
    let alc = snd(find (fun (_,th) ->
        negw_has_head "ALL" th &&
        (try rand(concl th) = `[a:int64,n:num]` with Failure _ -> false) &&
        is_abs(rand(rator(concl th)))) asl) in
    MAP_EVERY ASSUME_TAC [fact; REWRITE_RULE[ALL] alc] (asl,w);;

(* the disjunction of the outcomes: the blocked outcome (with the head       *)
(* invariant at the new state) or the failed outcome (the configuration,     *)
(* with the facts of its structure that the transfer of s2n_cfg_ok needs)    *)
let S2N_RBL_RDF_DISJ_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) then
      DISJ_CASES_THEN2
       (fun c1 -> MAP_EVERY ASSUME_TAC (CONJUNCTS c1) THEN DISJ1_TAC THEN
          negw_fl_unfold "s2n_drv_head" s2n_rbl_head_defs THEN
          REWRITE_TAC s2n_rbl_head_defs THEN
          REPEAT CONJ_TAC THEN s2n_rbl_goal2_tac)
       (fun c2 -> MAP_EVERY ASSUME_TAC (CONJUNCTS c2) THEN DISJ2_TAC THEN
          REPEAT CONJ_TAC THEN s2n_rbl_goal2_tac) th
    else NO_TAC);;

let S2N_RBL_RDF_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_rio_rdf" s2n_rbl_rdf_defs THEN
  S2N_RBL_PRE_TAC `h':H` THEN
  S2N_RBL_FACTS_TAC THEN
  s2n_rbl_add_read S2N_RBL_AGREE32 "32" "word_add tlsb (word tls_s2n_errno)"
    (s2n_rbl_in_tac `(tlsb:int64,libs2n_tls_size)`) THEN
  s2n_rbl_add_read S2N_RBL_AGREE32 "32" "eloc" negw_acc_tac THEN
  s2n_rbl_add_read S2N_RBL_AGREE_READ "64"
    "word_add conn (word s2n_connection__config)"
    (s2n_rbl_in_tac `(conn:int64,s2n_connection_size)`) THEN
  REWRITE_TAC s2n_rbl_rdf_defs THEN
  REPEAT CONJ_TAC THEN
  (fun (asl,w) ->
     if is_disj w then S2N_RBL_RDF_DISJ_TAC (asl,w)
     else s2n_rbl_goal2_tac (asl,w));;

let S2N_RIO_BLIND_RDF_PROVED = prove(S2N_RIO_BLIND_RDF_STMT,
  S2N_RBL_RDF_TAC);;

(* ------------------------------------------------------------------------- *)
(* The agreement and classification lemmas of the parts of the memory part  *)
(* of the invariant inside the call that the transfer table does not have:   *)
(* the record in `in`, the cursors of buffer_in and the shape facts of       *)
(* s2n_rio_recx (the stuffers alert_in and header_in, the protocol version   *)
(* established).                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_rbl_fpl_in_rec = new_definition
 `s2n_rbl_fpl_in_rec (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_pending_in conn s)
           [word_add conn (word s2n_connection__in__alloced),1]`;;

let s2n_rbl_fpl_buf_in = new_definition
 `s2n_rbl_fpl_buf_in (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__buffer_in__read_cursor),4;
     word_add conn (word s2n_connection__buffer_in__write_cursor),4]`;;

let S2N_RBL_AGREE_IN_REC = prove
 (`!(conn:int64) ri d (s:armstate) (s':armstate).
     s2n_agree (s2n_rbl_fpl_in_rec conn s) s s'
     ==> (s2n_drv_in_rec conn ri d s' <=> s2n_drv_in_rec conn ri d s)`,
  S2N_AGREE_CASE_TAC
   `val(read (memory :> bytes32
      (word_add conn (word s2n_connection__header_in__write_cursor)))
      (s:armstate)) = 5`
   [s2n_rbl_fpl_in_rec; s2n_fpl_pending_in] [s2n_drv_in_rec] []);;

let S2N_RBL_AGREE_BUF_IN = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_rbl_fpl_buf_in conn) s s'
     ==> (s2n_drv_buf_in conn s' <=> s2n_drv_buf_in conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_rbl_fpl_buf_in] [s2n_drv_buf_in] []);;

let S2N_RBL_ZC_FPL_IN_REC = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_rbl_fpl_in_rec conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_rbl_fpl_in_rec; S2N_ZC_APPEND; S2N_ZC_CONS; S2N_ZC_NIL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ZC_FPL_PENDING_IN THEN
    MAP_EVERY EXISTS_TAC [`cfg:tls_cfg`; `ms:(byte list)list`] THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RBL_ZC_FPL_BUF_IN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_rbl_fpl_buf_in conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_rbl_fpl_buf_in]);;

let s2n_rbl_fpl_recx = new_definition
 `s2n_rbl_fpl_recx (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__alert_in),8;
     word_add conn (word (s2n_connection__alert_in + 8)),4;
     word_add conn (word (s2n_connection__alert_in + 36)),1;
     word_add conn (word s2n_connection__header_in),8;
     word_add conn (word (s2n_connection__header_in + 8)),4;
     word_add conn
       (word s2n_connection__actual_protocol_version_established),1]`;;

let S2N_RBL_AGREE_RECX = prove
 (`!(conn:int64) (tr:tls_ev list) (s:armstate) (s':armstate).
     s2n_agree (s2n_rbl_fpl_recx conn) s s'
     ==> (s2n_rio_recx conn tr s' <=> s2n_rio_recx conn tr s)`,
  S2N_AGREE_LEAF_TAC [s2n_rbl_fpl_recx] [s2n_rio_recx] []);;

let S2N_RBL_ZC_FPL_RECX = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_rbl_fpl_recx conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_rbl_fpl_recx]);;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_BLIND_REC: the state with the record in `in`.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_rbl_table : (string * thm) list ref = ref [];;

let () = s2n_rbl_table :=
  ["s2n_drv_in_rec",
   s2n_xf_build S2N_RBL_AGREE_IN_REC S2N_RBL_ZC_FPL_IN_REC;
   "s2n_drv_buf_in",
   s2n_xf_build S2N_RBL_AGREE_BUF_IN S2N_RBL_ZC_FPL_BUF_IN;
   "s2n_rio_recx",
   s2n_xf_build S2N_RBL_AGREE_RECX S2N_RBL_ZC_FPL_RECX];;

let S2N_RBL_XFER_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_RBL_XFER_TAC: head") in
    let xf = (try assoc name !s2n_rbl_table
              with Failure _ ->
                failwith ("S2N_RBL_XFER_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

let s2n_rbl_goal3_tac : tactic =
  FIRST [s2n_rbl_goal2_tac; S2N_RBL_XFER_TAC];;

(* the window of the statement is the part below the frame of the function: *)
(* it is inside the stack window of the environment as well                  *)
let S2N_RBL_WIDEN_TAC : tactic =
  FIRST_ASSUM(fun th ->
    if negw_has_head "contained" th &&
       (try rand(concl th) = `(word_sub (stackpointer:int64)
                                 (word (sk + 130832)),sk + 130720)`
        with Failure _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_RBL_CONTAINED_MONO
           (CONJ th (ARITH_RULE `sk + 130720 <= sk + 130832`)))
    else NO_TAC);;

(* the words of the frame of the function: apart from the window            *)
let s2n_rbl_frame_nonov (j:string) (m:string) : tactic =
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`;
                parse_term j; parse_term m; `a:int64`; `n:num`]
           S2N_RBL_FRAME_APART) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC];;

(* an accepted record: the facts of the record, the wire and the internal    *)
(* part of the invariant inside the call (transferred like the head)         *)
let S2N_RBL_ACC_TAC : tactic =
  DISCH_THEN(fun acc ->
    FIRST_X_ASSUM(fun imp ->
      if is_imp(concl imp) && aconv (lhand(concl imp)) (concl acc)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP imp acc))
      else NO_TAC)) THEN
  negw_fl_unfold "s2n_rio_recc" [s2n_rio_recc; s2n_drv_int_core] THEN
  REWRITE_TAC[s2n_rio_recc; s2n_drv_int_core] THEN
  REPEAT CONJ_TAC THEN s2n_rbl_goal3_tac;;

let S2N_RBL_REC_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_rio_rdok" [s2n_rio_rdok] THEN
  negw_fl_unfold "s2n_rio_recm" [s2n_rio_recm] THEN
  negw_fl_unfold "s2n_drv_mem_mid" [s2n_drv_mem_mid] THEN
  S2N_RBL_WIDEN_TAC THEN
  S2N_RBL_PRE_TAC `h':H` THEN
  S2N_RBL_FACTS_TAC THEN
  s2n_rbl_add_read S2N_RBL_AGREE32 "32" "word_sub stackpointer (word 36)"
    (s2n_rbl_frame_nonov "36" "4") THEN
  s2n_rbl_add_read S2N_RBL_AGREE8 "8" "word_sub stackpointer (word 37)"
    (s2n_rbl_frame_nonov "37" "1") THEN
  s2n_rbl_add_read S2N_RBL_AGREE32 "32"
    "word_add conn (word s2n_connection__in__read_cursor)"
    (s2n_rbl_in_tac `(conn:int64,s2n_connection_size)`) THEN
  REWRITE_TAC[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid] THEN
  REPEAT CONJ_TAC THEN
  (fun (asl,w) ->
     if is_imp w then S2N_RBL_ACC_TAC (asl,w)
     else s2n_rbl_goal3_tac (asl,w));;

let S2N_RIO_BLIND_REC_PROVED = prove(S2N_RIO_BLIND_REC_STMT,
  S2N_RBL_REC_TAC);;
