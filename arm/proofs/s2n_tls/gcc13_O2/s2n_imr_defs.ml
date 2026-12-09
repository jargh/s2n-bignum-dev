(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* BUILDERS of the statements of the read pass, the tail, the loop and the   *)
(* entry of s2n_negotiate_impl (the S2N_IMR_ prefix), and the pure facts     *)
(* that they share.                                                          *)
(*                                                                           *)
(* The statements of this family are the statements of                       *)
(* s2n_negotiate_impl_spec.ml with one more conjunct in the precondition,    *)
(* the fact that the bytes sent are all the bytes written (tls_g_S g =       *)
(* tls_g_wire P g, for a head with nothing in flight): the head invariant    *)
(* does not give it (the bytes sent are only a prefix of the bytes written,  *)
(* tls_srv_view), and the read pass and the tail are false without it (the   *)
(* flush at the top of the pass sends what is pending, so that the bytes     *)
(* sent change; the tail returns done without flushing). It is a conjunct of *)
(* the invariant from the definition patch that follows this one, and the    *)
(* statements then follow from these by the conjunct of the head.            *)
(* The builders take a statement and add the conjunct, so that the shapes    *)
(* of the statements are those of the statements of the design.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;

type_invention_warning := false;;

let s2n_imr_name (v:term) : string = fst(dest_var v);;

(* the free variables of a parsed fragment get the types of the binders of   *)
(* the same name                                                             *)
let s2n_imr_fit (bs:term list) (t:term) : term =
  let tyi = itlist (fun v acc ->
      try
        let b = find (fun b -> s2n_imr_name b = s2n_imr_name v) bs in
        type_match (type_of v) (type_of b) acc
      with Failure _ -> acc) (frees t) [] in
  inst tyi t;;

let s2n_imr_replace (old_:term) (new_:term) (tm:term) : term =
  let rec go tm =
    if tm = old_ then new_ else
    match tm with
      Comb(f,x) -> mk_comb(go f,go x)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> tm in
  go tm;;

(* a lift of a callee of the tail: the binders and the hypotheses of the     *)
(* lift of s2n_flush (S2N_IMW_FLUSH_STMT; without ht, mn and sm), the        *)
(* premise wprem on the window in place of its last hypothesis, its frame    *)
(* (the stack window of n bytes, the thread-local block, *blocked, the       *)
(* callbacks' region, errno and the regions of the allocator) and the given  *)
(* precondition and postcondition                                            *)
let s2n_imr_mk_lift (wprem:term) (pre:term) (post:term) : term =
  let (vs,body) = strip_forall S2N_IMW_FLUSH_STMT in
  let vs' = filter (fun v ->
    not (mem (s2n_imr_name v) ["ht";"mn";"sm"])) vs in
  let (hyp,conc) = dest_imp body in
  let hs = conjuncts hyp in
  let wprem' = s2n_imr_fit vs' wprem in
  (* the hypotheses of the lift of s2n_flush besides the environment and P:  *)
  (* the window (128 + cbw <= n) and the premise that the handshake is not   *)
  (* complete (tls_nfin): replaced by the premise on the window              *)
  let is_flush_prem c =
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "tls_nfin")) c ||
    (is_comb c && (try lhand c = s2n_imr_fit vs `128 + cbw` with Failure _ ->
                       false)) in
  let hs' = filter (fun c -> not (is_flush_prem c)) hs @ [wprem'] in
  let (ens,args) = strip_comb conc in
  (match args with
     [arm_t;_;_;frame] ->
       let pre' = s2n_imr_fit vs' pre and post' = s2n_imr_fit vs' post in
       list_mk_forall(vs',
         mk_imp(list_mk_conj hs',list_mk_comb(ens,[arm_t;pre';post';frame])))
   | _ -> failwith "s2n_imr_mk_lift");;

(* the statement st with the stateless conjunct c added to its              *)
(* precondition                                                              *)
let s2n_imr_add_pre (st:term) (c:term) : term =
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let (sv,pb) = dest_abs pre in
      let c' = s2n_imr_fit vs c in
      let pre' = mk_abs(sv,list_mk_conj(conjuncts pb @ [c'])) in
      list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,[arm_t;pre';post;frame])))
  | _ -> failwith "s2n_imr_add_pre";;

(* the statement st with the part old_ of its postcondition replaced        *)
let s2n_imr_repl_post (st:term) (old_:term) (new_:term) : term =
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;pre;post;frame] ->
      let old' = s2n_imr_fit vs old_ and new' = s2n_imr_fit vs new_ in
      let post' = s2n_imr_replace old' new' post in
      if post' = post then failwith "s2n_imr_repl_post: not found" else
      list_mk_forall(vs,mk_imp(hyp,list_mk_comb(ens,[arm_t;pre;post';frame])))
  | _ -> failwith "s2n_imr_repl_post";;

let s2n_imr_check_stmt (n:string) (t:term) =
  if frees t <> [] then failwith ("s2n_imr: " ^ n ^ " has frees");
  let tvs = map dest_vartype (type_vars_in_term t) in
  if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"] <> [] then
    failwith ("s2n_imr: " ^ n ^ " has invented type variables");;

(* ------------------------------------------------------------------------- *)
(* Pure facts of the abstract machine that the proofs of the tail and of the *)
(* entry use.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_TRACE_NIL = prove
 (`!P cfg ss. tls_srv_trace P cfg ss [] S_START`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal] THEN
  EXISTS_TAC `[]:tls_server_record_event list` THEN
  REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
              TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
              tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs;
              tls_srv_ccs_first]);;

(* the end of the handshake is not the state before the first message *)
let S2N_IMR_IN_DONE_NIL = prove
 (`!P cfg (g:tls_ghost). tls_in_done P cfg g ==> ~(tls_g_tr g = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_in_done] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`;
                `tls_g_tr g`; `S_START`; `S_CONNECTED`] TLS_SRV_TRACE_DET) THEN
  ASM_REWRITE_TAC[S2N_IMR_TRACE_NIL; distinctness "tls_server_state"]);;

(* the end of the handshake with everything sent is the step of a call that  *)
(* ends done, with the ghost state unchanged                                 *)
let S2N_IMR_INV_ST_DONE = prove
 (`!P cfg (g:tls_ghost).
     tls_g_fl g = [] /\ tls_inv_abs P cfg g /\ tls_in_done P cfg g
     ==> tls_inv_st P cfg g S_CONNECTED`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_in_done] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC)
       ASSUME_TAC)) THEN
  SUBGOAL_THEN `st = S_CONNECTED` (fun th -> SUBST_ALL_TAC th THEN
                                             ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
  EXISTS_TAC `P:tls_prims` THEN EXISTS_TAC `cfg:tls_cfg` THEN
  EXISTS_TAC `tls_g_ss g` THEN EXISTS_TAC `tls_g_tr g` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_inv_st P cfg g st` THEN
  REWRITE_TAC[tls_inv_st; tls_srv_view] THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMR_STEP_DONE = prove
 (`!P cfg fr fw (g:tls_ghost).
     tls_g_fl g = [] /\ tls_inv_abs P cfg g /\ tls_in_done P cfg g /\
     tls_g_S g = tls_g_wire P g
     ==> tls_step P cfg fr fw g g OcDone`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TLS_STEP_DONE_REFL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IMR_INV_ST_DONE THEN
  ASM_REWRITE_TAC[]);;

(* the end of the handshake is not a state in which the server waits, so     *)
(* that the handshake bytes of the records read that are not in a message    *)
(* of the trace are there only in an exit class                              *)
let S2N_IMR_DONE_NOT_READS = prove
 (`!P cfg (g:tls_ghost). tls_in_done P cfg g ==> ~tls_srv_reads P cfg g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_in_done; tls_srv_reads; tls_in_wait] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st = S_CONNECTED` MP_TAC THENL
   [MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
    MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`;
                          `tls_g_tr g`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `tls_srv_waits S_CONNECTED` THEN
    REWRITE_TAC[tls_srv_waits; distinctness "tls_server_state"]]);;

let S2N_IMR_DONE_HB = prove
 (`!P cfg (g:tls_ghost).
     tls_head_ok P cfg g /\ tls_in_done P cfg g /\
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
     ==> tls_g_hb g = []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
               S2N_IMR_DONE_NOT_READS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  UNDISCH_TAC `tls_head_ok P cfg g` THEN REWRITE_TAC[tls_head_ok] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `tls_hb (tls_g_tr g) (tls_g_ri g) = tls_g_hb g`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tls_hb; tls_g_hb]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Label statements: the binders, the hypotheses and the frame of a base     *)
(* statement, extra binders and hypotheses, and a given precondition and     *)
(* postcondition. The postcondition of a pass is defined by                  *)
(* s2n_imr_def_post from the postcondition of its statement: a predicate of  *)
(* the free variables of the post and the state.                             *)
(* ------------------------------------------------------------------------- *)

let rec s2n_imr_mk_funs (tys:hol_type list) : hol_type =
  match tys with
    [] -> `:bool`
  | t::ts -> mk_type("fun",[t; s2n_imr_mk_funs ts]);;

let s2n_imr_def_post (name:string) (st:term) : thm * term list =
  let (vs,body) = strip_forall st in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [_;_;post;_] ->
      let (sv,pb) = dest_abs post in
      let fv = frees pb in
      let params = filter (fun v -> mem v fv) vs in
      let c = mk_var(name,s2n_imr_mk_funs (map type_of (params @ [sv]))) in
      let th = try new_definition
                 (mk_eq(list_mk_comb(c,params @ [sv]),pb))
               with Failure _ ->
                 find (fun th ->
                   try fst(dest_const(fst(strip_comb
                         (lhand(snd(strip_forall(concl th))))))) = name
                   with Failure _ -> false) (definitions()) in
      (th,params)
  | _ -> failwith "s2n_imr_def_post";;

(* the application of the defined post to the variables of a statement *)
let s2n_imr_post_abs (th:thm) (params:term list) : term =
  let sv = `s:armstate` in
  let lhs = fst(dest_eq(snd(strip_forall(concl th)))) in
  let c = fst(strip_comb lhs) in
  let (cn,_) = dest_const c in
  let tyi = type_match (type_of c)
              (s2n_imr_mk_funs (map type_of (params @ [sv]))) [] in
  ignore cn;
  mk_abs(sv,list_mk_comb(inst tyi c,params @ [sv]));;

let s2n_imr_mk_label (base:term) (xbs:term list) (xhs:term list)
                     (pre:term) (post:term) : term =
  let (vs,body) = strip_forall base in
  let (hyp,conc) = dest_imp body in
  let (ens,args) = strip_comb conc in
  match args with
    [arm_t;_;_;frame] ->
      let bs = vs @ xbs in
      let pre' = s2n_imr_fit bs pre in
      let xhs' = map (s2n_imr_fit bs) xhs in
      list_mk_forall(bs,
        mk_imp(list_mk_conj (conjuncts hyp @ xhs'),
               list_mk_comb(ens,[arm_t;pre';post;frame])))
  | _ -> failwith "s2n_imr_mk_label";;

(* the position of the TLS 1.2 machine is the first one, with an empty trace *)
let S2N_IMR_PROGRESS_NOT2 = prove
 (`!sm t mn tr. s2n_rel_progress sm t mn tr /\ ~(sm = 2) ==> tr = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN
  ASM_CASES_TAC `sm = 2` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_IMR_PROGRESS_NOT2B = prove
 (`!sm t mn tr. s2n_rel_progress sm t mn tr /\ ~(sm = 2)
                ==> mn = 0 /\ tr = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN
  ASM_CASES_TAC `sm = 2` THEN ASM_REWRITE_TAC[]);;
