(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER: *)
(* the proof of S2N_RRS_ANT (s2n_rrs_call_stmts_spec.ml), the hypotheses and *)
(* the precondition of the prefix statement of the callee at the state of    *)
(* the call, from the head invariant and the hypotheses of the driver.       *)
(*                                                                           *)
(* The proof is the one of the other piece of the call                       *)
(* (s2n_rrt_ant_proof.ml, for the streams that are not of the special        *)
(* classes), whose function of the assumptions proves every conjunct of the *)
(* statement and returns the list of them; the conjuncts that the two        *)
(* statements share are proved by the same tactics, found by their terms,    *)
(* and the others are the facts about buffer_in, the cursors of the stuffer *)
(* in and the registers saved by the callee. The case of this piece is that *)
(* fewer than five bytes are pending in the connection: the header is not    *)
(* complete, the stuffer in is empty, and the pending bytes are those of the *)
(* header buffer and of buffer_in.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_ant_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_assumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_env_clock_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_glue_lemmas.ml";;

(* the proof of a goal with assumptions: the lemma of the other piece        *)

let rra_prove = rrt_prove;;

(* the expansions of the ghosts as terms in the reads of the state s         *)

let rra_defined = map fst rrs_tbl_terms;;

let rra_expand (t:term) : term =
  let rec go n t =
    if n = 0 then failwith "rra_expand: no fixpoint" else
    let sub = mapfilter (fun v ->
      let nm = fst(dest_var v) in
      if List.mem nm rra_defined && v = rrs_t2v nm
      then (List.assoc nm rrs_tbl_terms,v) else failwith "no") (frees t) in
    if sub = [] then t else go (n-1) (vsubst sub t) in
  go 40 t;;

let rra_exp_tbl = map (fun (n,t) -> (n,rra_expand t)) rrs_tbl_terms;;

(* the conjunct of the hypotheses of the callee that is an implication with  *)
(* the antecedent p                                                          *)

let rra_my_hyp (p:term) : term =
  find (fun c -> try aconv (lhand c) p with Failure _ -> false) rrs_hyp_cs;;

(* ------------------------------------------------------------------------- *)
(* Tools that do not depend on the goal.                                     *)
(* ------------------------------------------------------------------------- *)

let rra_is_refl c =
  try let (l,r) = dest_eq c in aconv l r with Failure _ -> false;;

let rra_squash (s:string) : string =
  let b = Buffer.create (String.length s) in
  let prev = ref false in
  String.iter (fun c ->
    let c = if c = '\n' || c = '\t' then ' ' else c in
    if c = ' ' then (if not !prev then Buffer.add_char b c; prev := true)
    else (Buffer.add_char b c; prev := false)) s;
  Buffer.contents b;;

let rra_pflat t = rra_squash (string_of_term t);;

let rra_has_sub (sub:string) (str:string) =
  let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i+1)) in
  go 0;;

let rra_has_head n th =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with _ -> false;;

let rra_asl_head n (asl:(string*thm) list) : thm =
  snd(find (fun (_,th) -> rra_has_head n th) asl);;

let rra_norm_th (th:thm) : thm =
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] th);;

let rra_val_rd sz off =
  parse_term ("val (read (memory :> bytes" ^ sz ^ " (word_add conn (word " ^
              string_of_int off ^ "))) s)");;

let rra_rdw sz off =
  parse_term ("read (memory :> bytes" ^ sz ^ " (word_add conn (word " ^
              string_of_int off ^ "))) s");;

let rra_valnum =
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The head invariant and the environment unfolded to their leaves: the      *)
(* table of the definitions by the name of the head constant, and the        *)
(* constants that are unfolded.                                              *)
(* ------------------------------------------------------------------------- *)

let rra_defs_tbl : (string, thm) Hashtbl.t = Hashtbl.create 500;;

let () = List.iter (fun th ->
  try
    let (l,_) = dest_eq (snd (strip_forall (concl th))) in
    let (c,_) = strip_comb l in
    let n = fst (dest_const c) in
    if not (Hashtbl.mem rra_defs_tbl n) then Hashtbl.add rra_defs_tbl n th
  with Failure _ -> ()) (!the_definitions);;

let rra_head_names =
 ["s2n_drv_head"; "s2n_drv_inv"; "s2n_drv_core"; "s2n_drv_mem";
  "s2n_drv_int_core"; "s2n_srv_env"; "s2n_srv_fields_in"; "s2n_srv_in_rel";
  "s2n_srv_cb"; "s2n_cfg_ok"; "s2n_srv_pos_ok"; "s2n_int_bufs";
  "s2n_int_shape"; "s2n_int_blobs"; "s2n_srv_heap"; "s2n_int_heap";
  "s2n_int_stuffer"; "s2n_int_aead"; "s2n_int_suite"; "s2n_int_misc";
  "s2n_srv_io_state"; "s2n_srv_hs_in"; "s2n_int_hio"; "s2n_srv_out";
  "s2n_rel_rec"; "s2n_int_fresh"; "s2n_lib_static"; "s2n_lib_static_ch";
  "s2n_lib_static_tab"; "s2n_lib_init"];;

let rra_env_names =
 ["s2n_srv_env_hyp"; "s2n_srv_env_lib"; "s2n_srv_env_stack";
  "s2n_srv_apart_fixed"; "s2n_srv_apart_stack"; "s2n_lib_prims";
  "s2n_lib_digest"; "s2n_lib_aead"; "s2n_lib_misc"; "s2n_lib_libc";
  "s2n_lib_small"; "s2n_lib_rng"; "s2n_lib_ks"];;

let rec rra_unf_th2 names (th:thm) : thm list =
  let tm = concl th in
  let (c,args) = strip_comb tm in
  match c with
    Const(n,_) when List.mem n names && Hashtbl.mem rra_defs_tbl n ->
      let def = Hashtbl.find rra_defs_tbl n in
      let th' = CONV_RULE
        (REWRITE_CONV[def; LET_DEF; LET_END_DEF; ALL; ALLPAIRS]) th in
      rra_unf_th2 names th'
  | _ ->
    if is_conj tm
    then rra_unf_th2 names (CONJUNCT1 th) @ rra_unf_th2 names (CONJUNCT2 th)
    else [th];;

(* the definitions of the ghosts of the callee among the assumptions are    *)
(* expanded by substitution (rra_unfold defs tm: |- tm = tm' with no ghost  *)
(* left)                                                                    *)

let rec rra_unfold (defs:(term*thm) list) (tm:term) : thm =
  let ths = mapfilter (fun v -> assoc v defs) (frees tm) in
  if ths = [] then REFL tm else
  let th1 = SUBS_CONV ths tm in
  TRANS th1 (rra_unfold defs (rand(concl th1)));;

(* ------------------------------------------------------------------------- *)
(* Closed lemmas of the region facts.                                        *)
(* ------------------------------------------------------------------------- *)

let rra_w01 = prove(`~(word 0:int32 = word 1)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_RRA_NOV_ZERO = prove
 (`!(a:int64) (b:int64) n. nonoverlapping (a,0) (b,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; DIMINDEX_64] THEN
  REWRITE_TAC[nonoverlapping_modulo] THEN ARITH_TAC);;

let S2N_RRA_CONT_ZERO = prove
 (`!(a:int64) (b:int64) m. contained (a,0) (b,m)`,
  REWRITE_TAC[CONTAINED; LT]);;

let S2N_RRA_ALL_TRUE = prove
 (`!l:A list. ALL (\x. T) l`, LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL]);;

let S2N_RRA_NOV_RZ = prove
 (`!(sp:int64). 112 <= val sp
     ==> nonoverlapping (word_sub sp (word 37),1) (word_sub sp (word 36),4)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `37`] S2N_RRS_VAL_SUB) THEN
  MP_TAC(SPECL [`sp:int64`; `36`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ1_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RRA_NOV_NEQ = prove
 (`!(a:int64) n (b:int64) m. nonoverlapping (a,n) (b,m) /\ ~(n = 0) /\
                             ~(m = 0)
     ==> ~(a = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rrt_has_const "nonoverlapping" (concl th))) THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regions of the call by name (in the variables of the callee), the    *)
(* statements of nonoverlapping and contained between two of them, and the  *)
(* block list of the carved model of the allocator.                         *)
(* ------------------------------------------------------------------------- *)

let rra_rg = [
 "Wc", `word_sub (sp2:int64) (word (skh + 4368 + cbw)),skh + 4368 + cbw`;
 "R", `(rt:int64),1`; "Z", `(ssl2:int64),4`; "T", `(tlsb:int64),36`;
 "C", `(conn:int64),s2n_connection_size`;
 "P", `(p:int64),s2n_crypto_parameters_size`;
 "K", `(ka:int64),(kl:num)`; "I", `(io:int64),(iol:num)`;
 "E", `(eloc:int64),4`; "D", `(idata:int64),val (isize:int32)`;
 "F", `(cfgp:int64),s2n_config_size`;
 "CS", `(cs:int64),104`; "RA", `(ra:int64),24`; "CC", `(c:int64),104`;
 "IMG", `(word pc:int64),846976`;
 "DATA", `(word (pc + 1016080):int64),205832`;
 "X", `(ea:int64),(el:num)`; "N0", `(word 0:int64),1`;
 "WF", `word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832`;
 "BI", `(bdata:int64),(if bdata = word 0 then 0 else val (bsize:int32))`];;

let rra_reg_of n = List.assoc n rra_rg;;

let rra_name_of t = fst(find (fun (_,r) -> aconv r t) rra_rg);;

let rra_nov_tm a b =
  mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                  rra_reg_of a),rra_reg_of b);;

let rra_cont_tm a b =
  mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
                  rra_reg_of a),rra_reg_of b);;

let rra_bl_tm =
 `[conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
   (p:int64),s2n_crypto_parameters_size]`;;

(* ------------------------------------------------------------------------- *)
(* The function of the assumptions: every conjunct of the statement, with    *)
(* its proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let rra_ant_leaves (rra_asl:(string*thm) list) : (term * thm) list =

  (* ---- the atoms of the head invariant and of the environment *)
  let rra_headh = rra_asl_head "s2n_drv_head" rra_asl in
  let rra_envh = rra_asl_head "s2n_srv_env_hyp" rra_asl in
  let rra_atom_ths = rra_unf_th2 rra_head_names rra_headh in
  let rra_env_ths = rra_unf_th2 rra_env_names rra_envh in
  let nrm th = try rra_norm_th th with Failure _ -> th in
  let rra_atom_ths_n = map nrm rra_atom_ths in
  let rra_env_ths_n = map nrm rra_env_ths in
  let rra_nat = rra_atom_ths_n @ rra_env_ths_n in
  let rra_all = rra_nat @ rra_atom_ths @ rra_env_ths in
  let rra_atom_c (tm:term) : thm =
    find (fun th -> aconv (concl th) tm) rra_all in
  let rra_atom_tac = FIRST (map ACCEPT_TAC rra_all) in
  let rra_atom_le (lhs:term) : thm =
    find (fun th -> try is_binary "<=" (concl th) &&
                        aconv (lhand (concl th)) lhs with _ -> false)
         rra_nat in
  let rra_atom_for (lhs:term) : thm =
    find (fun th -> try is_eq (concl th) && aconv (lhand (concl th)) lhs
                    with _ -> false) rra_all in
  let rra_nat_strs =
    lazy (map (fun th -> (rra_pflat (concl th),th)) rra_nat) in
  let rra_find_atoms (subs:string list) : thm list =
    let subs = map rra_squash subs in
    map snd (filter (fun (s,_) -> forall (fun sub -> rra_has_sub sub s) subs)
                    (Lazy.force rra_nat_strs)) in

  (* the registered tactics of the conjuncts *)
  let rra_tacs : (term * tactic) list ref = ref [] in
  let rra_resolve (n:string) : term =
    let i = int_of_string (String.sub n 1 (String.length n - 1)) in
    match n.[0] with
      'H' -> el i rrt_hyp_cs
    | 'P' -> el i rrt_pre_cs
    | _ -> el i (conjuncts rrt_side_tm) in
  let rra_reg n tac = rra_tacs := (rra_resolve n,tac) :: !rra_tacs in
  let rra_regt c tac = rra_tacs := (c,tac) :: !rra_tacs in

  (* the definitions of the ghosts, as theorems of the assumptions *)
  let rra_def n =
    snd(find (fun (_,th) ->
                try lhs(concl th) = rrs_t2v n with Failure _ -> false)
             rra_asl) in
  let rra_defs =
    map (fun (n,_) -> (rrs_t2v n,rra_def n)) rrs_tbl_terms in

  (* ---- the facts of S2N_RRS_HEAD_EXTRA, and what the proofs take of them *)
  let rra_xb = snd(find (fun (_,th) -> aconv (concl th) rrt_he_body)
                        rra_asl) in
  let rra_xfl = CONJUNCTS rra_xb in
  let rra_xf_of t = find (fun th -> aconv (concl th) t) rra_xfl in
  let rra_xf_hdr = rra_xf_of rrt_he_hdr in
  let rra_xf_cs = rra_xf_of rrt_he_cs and rra_xf_ra = rra_xf_of rrt_he_ra
  and rra_xf_c = rra_xf_of rrt_he_c in
  let rra_xf_apv = rra_xf_of rrt_he_apv in
  let rra_xf_ctx = rra_xf_of rrt_he_aead_ctx in
  let rra_xf2u = EQ_MP (rra_unfold rra_defs (concl rra_xf_hdr)) rra_xf_hdr in
  let rra_x_c3 = rra_prove rra_asl
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1700))) s) =
        val (read (memory :> bytes32 (word_add conn (word 1696))) s)`
   (MP_TAC rra_xf2u THEN MESON_TAC[]) in
  let rra_x_c3b = rra_prove rra_asl
   `~(val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5) \/
    ~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`
   (MP_TAC rra_xf2u THEN MESON_TAC[]) in

  (* ---- the connection and the configuration are live blocks *)
  let rra_mems = MATCH_MP S2N_RIO_HEAD_MEMS rra_headh in
  let rra_nullr = MATCH_MP S2N_RRT_NULL_REGIONS
    (rra_atom_c `ALL (nonoverlapping (word 0,4096))
                    (regions:(int64#num)list)`) in
  let rra_am = rra_atom_c
   `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) alloc free` in
  let rra_hr = snd(find (fun (_,th) ->
    concl th = `(heap_repr:H->armstate->bool) (h:H) s`) rra_asl) in
  let rra_live_bounds (mem_th:thm) (n:int) : thm =
    let (p,_) = dest_pair (rand(rator(concl mem_th))) in
    let spec = SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; mk_small_numeral n] S2N_RRT_LIVE_BOUNDS in
    MP spec (end_itlist CONJ
      [rra_am; rra_hr; mem_th;
       EQT_ELIM(NUM_REDUCE_CONV
         (mk_binop `(<):num->num->bool` `0` (mk_small_numeral n)));
       rra_nullr]) in
  let rra_conn_b = rra_live_bounds (CONJUNCT1 rra_mems) 4280 in
  let rra_cfg_b = rra_live_bounds (CONJUNCT2 rra_mems) 552 in
  let rra_sk_th = rra_atom_c `sk + 130832 <= val (stackpointer:int64)` in
  let rra_th23a = rra_atom_le (rra_val_rd "32" 1664) in

  let () = rra_reg "H2"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (rra_atom_c `aligned 16 (stackpointer:int64)`) THEN
     SPEC_TAC(`stackpointer:int64`,`sp:int64`) THEN GEN_TAC THEN
     DISCH_TAC THEN ALIGNED_WORD_TAC) in
  let () = rra_reg "H16" (ACCEPT_TAC (CONJUNCT2 rra_conn_b)) in
  let () = rra_reg "H17"
    (ASM_REWRITE_TAC[] THEN ACCEPT_TAC (CONJUNCT1 rra_cfg_b)) in
  let () = rra_reg "H18"
    (ASM_REWRITE_TAC[] THEN ACCEPT_TAC (CONJUNCT2 rra_cfg_b)) in
  let () = rra_reg "H20"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN
     DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
     MP_TAC rra_sk_th THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ARITH_TAC) in
  let () = rra_reg "H23"
    (ASM_REWRITE_TAC[] THEN MP_TAC rra_th23a THEN
     REWRITE_TAC[rra_atom_for (rra_rdw "32" 1640)] THEN rra_valnum THEN
     ARITH_TAC) in

  (* ---- the handshake progress: the message number is below 30 *)
  let rra_prog = rra_atom_c
   `s2n_rel_progress
      (val (read (memory :> bytes32 (word_add conn (word 2060))) s))
      (val (read (memory :> bytes32 (word_add conn (word 2028))) s))
      (val (read (memory :> bytes32 (word_add conn (word 2032))) s))
      (tls_g_tr g)` in
  let rra_t12 = rra_asl_head "s2n_drv_t12" rra_asl in
  let () = rra_reg "H30"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (rra_atom_c
      `val (read (memory :> bytes32 (word_add conn (word 2032))) s) < 30`)
     THEN ARITH_TAC) in
  let rra_t12c = CONJUNCT1 (REWRITE_RULE[s2n_drv_t12] rra_t12) in
  let rra_eq2060 = MP (SPECL
    [`read (memory :> bytes32 (word_add conn (word 2060))) s`; `2`]
    S2N_RRT_WORD_EQ32) (EQT_ELIM(NUM_REDUCE_CONV `2 < 2 EXP 32`)) in
  let () = rra_reg "H31"
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `~(val (read (memory :> bytes32 (word_add conn (word 2060))) s) = 2)`
      ASSUME_TAC THENL
      [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_neg(concl th) &&
         can (find_term (fun t -> t = `word 2:int32`)) (concl th))) THEN
       REWRITE_TAC[rra_eq2060];
       ALL_TAC] THEN
     MP_TAC (rra_atom_c
      `~(val (read (memory :> bytes32 (word_add conn (word 2060))) s) = 2)
       ==> val (read (memory :> bytes32 (word_add conn (word 2028))) s) =
           0`) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC rra_prog THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[s2n_rel_progress] THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN
     ASM_REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
     MP_TAC (SPEC `0` rra_t12c) THEN
     CONV_TAC NUM_REDUCE_CONV THEN
     DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV) in

  (* ---- the pending input: the stream equation *)
  let rra_pend_atom =
    rra_atom_c `s2n_srv_pending_in conn s = tls_g_rest g` in
  let rra_pend_unf = REWRITE_RULE[s2n_srv_pending_in; LET_DEF; LET_END_DEF]
                                  rra_pend_atom in
  let rra_blS = `\(x:int64) (n:num). read (memory :> bytelist(x,n)) s` in
  let rra_u off = parse_term ("val (read (memory :> bytes32 (word_add conn \
                     (word " ^ string_of_int off ^ "))) s)") in
  let rra_stream_inst_b = CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL [rra_blS; `word_add conn (word 1624):int64`;
             rra_rdw "64" 1672; rra_rdw "64" 1712;
             rra_u 1660; rra_u 1696; rra_u 1700; rra_u 1736; rra_u 1740]
            S2N_RRT_STREAM_ABS) in
  let (rra_si_ante,_) = dest_imp (concl rra_stream_inst_b) in
  let rra_si_cs = conjuncts rra_si_ante in

  let rra_hwc_le5 = rra_prove rra_asl
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) <= 5`
   (MP_TAC (rra_atom_le (rra_val_rd "32" 1660)) THEN MP_TAC rra_th23a THEN
    REWRITE_TAC[rra_atom_for (rra_rdw "32" 1640)] THEN rra_valnum THEN
    ARITH_TAC) in
  let rra_ind_th = rra_atom_c
   `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0 \/
    read (memory :> bytes64 (word_add conn (word 1712))) s =
      word_add (read (memory :> bytes64 (word_add conn (word 1672))) s)
               (word 5) /\
    val (read (memory :> bytes32 (word_add conn (word 1720))) s) + 5 <=
    val (read (memory :> bytes32 (word_add conn (word 1680))) s)` in
  let rra_si5 = rra_prove rra_asl (el 5 rra_si_cs)
    (MP_TAC rra_ind_th THEN MESON_TAC[]) in
  let rra_shape_in = rra_atom_c
   `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1720))) s = word 0` in
  let rra_si7 = rra_prove rra_asl (el 7 rra_si_cs)
   (DISCH_TAC THEN
    MP_TAC (MP rra_shape_in (ASSUME
      `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0`)) THEN
    DISCH_TAC THEN
    MP_TAC (rra_atom_le (rra_val_rd "32" 1740)) THEN
    MP_TAC (rra_atom_le (rra_val_rd "32" 1744)) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC) in
  let rra_ante_th = end_itlist CONJ
   [GEN `x:int64` (SPECL [`x:int64`; `s:armstate`] S2N_RRT_BYTELIST0);
    rra_hwc_le5; rra_x_c3;
    rra_prove rra_asl (el 3 rra_si_cs) rra_atom_tac;
    rra_prove rra_asl (el 4 rra_si_cs) rra_atom_tac;
    rra_si5;
    rra_prove rra_asl (el 6 rra_si_cs) rra_atom_tac;
    rra_si7] in
  let rra_hbub0 = MP rra_stream_inst_b rra_ante_th in
  let rra_hbub = TRANS (SYM rra_hbub0) rra_pend_unf in
  let rra_len_rest = rra_prove rra_asl
   `LENGTH (tls_g_rest g) =
    val (read (memory :> bytes32 (word_add conn (word 1660))) s) +
    (val (read (memory :> bytes32 (word_add conn (word 1700))) s) -
     val (read (memory :> bytes32 (word_add conn (word 1696))) s) +
     (val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
      val (read (memory :> bytes32 (word_add conn (word 1736))) s)))`
   (REWRITE_TAC[GSYM rra_hbub; LENGTH_APPEND; S2N_RRS_LENGTH_BYTELIST]) in
  (* fewer than 5 bytes are pending: the header is not complete, and the   *)
  (* cursors of the stuffer in are equal                                    *)
  let rra_case_lt5 = snd(find (fun (_,th) ->
    concl th = `LENGTH (tls_g_rest g) < 5`) rra_asl) in
  let rra_hwc_lt5 = rra_prove rra_asl
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5`
   (MP_TAC rra_len_rest THEN MP_TAC rra_case_lt5 THEN ARITH_TAC) in
  let rra_F1 = rra_atom_c
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1736))) s) =
        val (read (memory :> bytes32 (word_add conn (word 1740))) s)` in
  let rra_irw = REWRITE_RULE[VAL_EQ] (MP rra_F1 rra_hwc_lt5) in
  let rra_iwir0 = rra_prove rra_asl
   `val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
    val (read (memory :> bytes32 (word_add conn (word 1736))) s) = 0`
   (REWRITE_TAC[rra_irw; SUB_REFL]) in
  let rra_hbub_m = REWRITE_RULE[rra_iwir0; SUB_0; ADD_CLAUSES] rra_hbub in
  let rra_inp_th = rra_atom_c
    `inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g` in
  let rra_hbT = assoc "hb" rra_exp_tbl and rra_ubT = assoc "ub" rra_exp_tbl in
  let rra_stream_g_stmt = mk_eq(
    vsubst [rra_hbT,`hb:byte list`; rra_ubT,`ub:byte list`]
     `APPEND (hb:byte list) (APPEND (ub:byte list)
        (inpf (read (memory :> bytes(io,iol)) s)))`,
    `APPEND (tls_g_rest g) (tls_g_inp g)`) in
  let rra_stream_g = rra_prove rra_asl rra_stream_g_stmt
    (REWRITE_TAC[APPEND_ASSOC; rra_hbub_m; rra_inp_th]) in

  let () = rra_reg "H28"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[rra_stream_g] THEN DISCH_TAC THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC (SPEC `APPEND (tls_g_rest g) (tls_g_inp g)` S2N_RRT_FIRST5) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[S2N_RRT_U16_NUM; APPEND]) in

  (* ---- the cursors of the header buffer and of the stuffer in *)
  let rra_F1 = rra_atom_c
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1736))) s) =
        val (read (memory :> bytes32 (word_add conn (word 1740))) s)` in
  let rra_F2 = rra_atom_c
   `~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0) /\
    val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1696))) s) =
        5 + val (read (memory :> bytes32 (word_add conn (word 1740))) s)` in
  let rra_F3 = rra_si7 in
  let rra_F4 = rra_hwc_le5 in
  let () = rra_reg "H54"
    (ASM_REWRITE_TAC[] THEN MP_TAC rra_F1 THEN REWRITE_TAC[VAL_EQ]) in
  let () = rra_reg "H52"
    (ASM_REWRITE_TAC[] THEN MAP_EVERY MP_TAC [rra_F1; rra_F2; rra_F3; rra_F4]
     THEN
     ASM_CASES_TAC
      `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0` THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC) in

  let rra_reads_th = snd(find (fun (_,th) ->
    concl th = `tls_srv_reads P cfg g`) rra_asl) in
  let rra_wire_th = snd(find (fun (_,th) ->
    concl th = `tls_g_S g = tls_g_wire P g`) rra_asl) in
  let rra_invabs_th = rra_atom_c `tls_inv_abs P cfg g` in
  let rra_hd_th = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                            S2N_RRS_HD)
                     (end_itlist CONJ [rra_reads_th; rra_invabs_th;
                                       rra_wire_th]) in
  let rra_rec_inc = rra_prove rra_asl `tls_rec_incomplete (tls_g_rest g)`
    (MP_TAC rra_hd_th THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let () = rra_reg "H53"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[rra_stream_g] THEN
     ASM_CASES_TAC
      `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5` THENL
      [DISJ1_TAC THEN MP_TAC rra_F1 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
       DISJ2_TAC THEN
       SUBGOAL_THEN
        `LENGTH (tls_g_rest g) =
         5 + (val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
              val (read (memory :> bytes32 (word_add conn (word 1736))) s))`
        ASSUME_TAC THENL
        [MP_TAC rra_len_rest THEN MP_TAC rra_x_c3 THEN
         MP_TAC rra_hwc_le5 THEN
         FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
         ARITH_TAC;
         ALL_TAC] THEN
       MP_TAC (SPECL [`tls_g_rest g`; `tls_g_inp g`;
         `val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
          val (read (memory :> bytes32 (word_add conn (word 1736))) s)`]
         S2N_RRT_LEN_BOUND) THEN
       ASM_REWRITE_TAC[rra_rec_inc] THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[]]) in

  (* ---- buffer_in: its block and the view of the stuffer in *)
  let rra_BI1 = hd(rra_find_atoms ["1708"; "1684"; "MEM"]) in
  let rra_BI2 = rra_atom_c
    `bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let rra_BI1m = MP rra_BI1 rra_BI2 in
  let () = rra_reg "H57"
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     DISJ_CASES_THEN2
      (fun th0 -> POP_ASSUM MP_TAC THEN
                  REWRITE_TAC[MP rra_shape_in th0; VAL_WORD_0])
      (fun th1 ->
         let ind_eq = CONJUNCT1 th1 and le_th = CONJUNCT2 th1 in
         REWRITE_TAC[ind_eq] THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
         MP_TAC le_th THEN MP_TAC (CONJUNCT1 rra_BI1m) THEN
         MP_TAC (ISPEC `read (memory :> bytes32
                                (word_add conn (word 1684))) s` VAL_BOUND)
         THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC)
      rra_ind_th) in

  let rra_shape_bd = rra_atom_c
   `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1680))) s = word 0` in
  let rra_bd_nobit2 = rra_atom_c
   `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0
    ==> ~bit 2 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let rra_bd_bit1 = rra_atom_c
   `bit 1 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let () = rra_regt (rra_my_hyp `bdata:int64 = word 0`)
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC rra_shape_bd THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[GSYM VAL_EQ_0] THEN
       MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 rra_BI1m)) THEN
       FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC rra_bd_nobit2 THEN FIRST_ASSUM ACCEPT_TAC;
       ACCEPT_TAC rra_bd_bit1;
       MP_TAC rra_x_c3b THEN ASM_REWRITE_TAC[] THEN MP_TAC rra_hwc_le5 THEN
       ARITH_TAC]) in

  (* ---- the GOT slots and the statics of the environment *)
  let rra_head1 = rra_unf_th2 ["s2n_drv_head"; "s2n_drv_inv"; "s2n_drv_core";
                               "s2n_drv_mem"] rra_headh in
  let rra_srv_env_th = find (fun th -> rra_has_head "s2n_srv_env" th)
                            rra_head1 in
  let rra_gots = CONJUNCTS (MATCH_MP S2N_RRT_ENV_GOTS rra_srv_env_th) @
                 [MATCH_MP S2N_RRT_ENV_GOT_CLOCK rra_srv_env_th] in
  let rra_got_tac = ASM_REWRITE_TAC[] THEN
    FIRST (map (fun th -> ACCEPT_TAC th) rra_gots) in
  let () = List.iter (fun i -> rra_reg (Printf.sprintf "P%d" i) rra_got_tac)
    [73;74;75;76;77;78;79;80;81;82;83;84;85;86;94;95] in
  let () = rra_reg "P98"
    (ASM_REWRITE_TAC[] THEN
     ACCEPT_TAC (MATCH_MP S2N_RRT_ENV_INIT rra_srv_env_th)) in
  let rra_statics = MATCH_MP S2N_RRT_ENV_STATICS rra_srv_env_th in
  let rra_stat_tac = ASM_REWRITE_TAC[] THEN
    FIRST (map (fun th -> ACCEPT_TAC th) (CONJUNCTS rra_statics)) in
  let () = List.iter (fun i -> rra_reg (Printf.sprintf "P%d" i) rra_stat_tac)
    [61;63;69;70;71] in

  (* ---- the contracts of the callbacks *)
  let rra_rctx = rra_atom_c
    `read (memory :> bytes64 (word_add conn (word 72))) s = rctx` in
  let rra_recv_atom = hd (rra_find_atoms ["s2n_recv_contract_of1"]) in
  let () = rra_reg "H7"
    (ASM_REWRITE_TAC[rra_rctx] THEN ACCEPT_TAC rra_recv_atom) in

  (* the small class of the environment at the window 3072 *)
  let rra_ns_atom = hd (rra_find_atoms ["nanosleep_contract"; "3072"]) in
  let rra_rb_atom =
    hd (rra_find_atoms ["rand_public_bytes_contract"; "3072"]) in
  let rra_pr_atom =
    hd (rra_find_atoms ["s2n_public_random_contract_ek_gcc13_O2"; "3072"]) in
  let () = rra_reg "H9"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (SPECL [`imp "nanosleep":int64`; `ea:int64`; `el:num`; `ev:num`;
                    `3072`; `4016`] S2N_RRT_NANOSLEEP_WINDOW) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC; ACCEPT_TAC rra_ns_atom]) in
  let () = rra_reg "H10"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (SPECL [`imp "RAND_public_bytes":int64`; `ea:int64`; `el:num`;
                    `ev:num`; `3072`; `3904`; `ka:int64`; `kl:num`;
                    `rko:num->R`] S2N_RRT_RAND_WINDOW) THEN
     DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC; ACCEPT_TAC rra_rb_atom]) in
  let () = rra_reg "H11"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (INST_TYPE [`:R`,`:K`] S2N_SKM3_PUBLIC_RANDOM_EK_MONO) THEN
     DISCH_THEN(MP_TAC o SPECL [`word(pc + 620656):int64`; `pc:num`;
       `imp "__tls_get_addr":int64`; `imp "RAND_public_bytes":int64`;
       `3072`; `3904`; `ka:int64`; `kl:num`; `rko:num->R`; `tlsb:int64`;
       `ea:int64`; `el:num`; `ev:num`]) THEN
     DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC;
                     CONJ_TAC THENL [ACCEPT_TAC rra_rb_atom;
                                     ACCEPT_TAC rra_pr_atom]]) in
  let () = rra_reg "H12"
    (ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC S2N_RRT_BLINDING_EK) in
  let rra_envclock = MP (SPEC_ALL S2N_RRT_ENV_CLOCK)
    (rra_asl_head "s2n_srv_env_hyp" rra_asl) in
  let rra_clk_atom = hd (rra_find_atoms
    ["word (pc + 348224)";
     "word_add (read (memory :> bytes64 (word_add conn (word 8))) s) \
      (word 88)"]) in
  let () = rra_reg "H8"
    (ASM_REWRITE_TAC[rra_clk_atom] THEN MATCH_ACCEPT_TAC rra_envclock) in

  (* ---- the crypto parameters in use, and the owned blocks *)
  let rra_mode0 = rra_atom_c
    `read (memory :> bytes32 (word_add conn (word 92))) s = word 0` in
  let rra_cp_atom = hd (rra_find_atoms ["conn (word 576)"; "tls_nfin"]) in
  let rra_ini_ne0 = rra_atom_c
    `~(read (memory :> bytes64 (word_add conn (word 168))) s = word 0)` in
  let rra_p_cases = rra_prove rra_asl
   `(p:int64) = read (memory :> bytes64 (word_add conn (word 168))) s \/
    p = read (memory :> bytes64 (word_add conn (word 176))) s`
   (ASM_REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[];
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                      rand(concl th) = `word 1:int32`)) THEN
        ASM_REWRITE_TAC[rra_mode0; rra_w01];
        ASM_REWRITE_TAC[rra_cp_atom] THEN COND_CASES_TAC THEN
        REWRITE_TAC[]]]) in
  let rra_ow_all = hd (rra_find_atoms ["SND b = 0"; "s2n_owned conn s"]) in
  let rra_ow_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL;
                              s2n_fp_blk] rra_ow_all in
  let rra_ow_cs = CONJUNCTS rra_ow_u in
  let rra_sec_ne0 = rra_atom_c
    `~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)` in
  let rra_own_of off ne0 =
    let th = find (fun th ->
      let s = rra_pflat (concl th) in
      rra_has_sub ("word " ^ string_of_int off ^ ")") s &&
      rra_has_sub "952" s) rra_ow_cs in
    REWRITE_RULE[ne0; ARITH_RULE `~(952 = 0)`;
                 ARITH_RULE `952 = 0 <=> F`; ARITH_RULE `0 = 0 <=> T`] th in
  let rra_ini_own = rra_own_of 168 rra_ini_ne0 in
  let rra_sec_own = rra_own_of 176 rra_sec_ne0 in
  let rra_p_mem = rra_prove rra_asl
    `MEM ((p:int64),952) (live (h:H):(int64#num)list)`
   (DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
      FIRST [ACCEPT_TAC rra_ini_own; ACCEPT_TAC rra_sec_own]) rra_p_cases) in
  let rra_p_b = rra_live_bounds rra_p_mem 952 in
  let rra_cok = rra_prove rra_asl
   `s2n_hsee_carves_ok [conn,s2n_connection_size;
      (cfgp:int64),s2n_config_size; (p:int64),s2n_crypto_parameters_size]`
   (REWRITE_TAC[s2n_hsee_carves_ok; rra_def "cfgp"] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rra_conn_b);
      CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rra_cfg_b);
      CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rra_p_b)]) in
  let rra_live_apart (mem_th:thm) (all_th:thm) : thm =
    let (p,n) = dest_pair (rand(rator(concl mem_th))) in
    let y = rand(rand(rator(concl all_th))) in
    MP (SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; n; y] S2N_RIO_LIVE_APART)
     (end_itlist CONJ [rra_am; rra_hr; mem_th; all_th]) in
  let rra_sym th = CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM) th in
  let rra_all_ea = rra_atom_c
    `ALL (nonoverlapping (ea,el)) (regions:(int64#num)list)` in
  let rra_mem_conn = CONJUNCT1 rra_mems
  and rra_mem_cfg = CONJUNCT2 rra_mems in
  let rra_ea_conn = rra_sym (rra_live_apart rra_mem_conn rra_all_ea) in
  let rra_ea_bl = rra_prove rra_asl
   `ALL (nonoverlapping (ea:int64,el))
      [conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
       (p:int64),s2n_crypto_parameters_size]`
   (REWRITE_TAC[ALL; rra_def "cfgp"] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC rra_ea_conn;
      ACCEPT_TAC (rra_sym (rra_live_apart rra_mem_cfg rra_all_ea));
      ACCEPT_TAC (rra_sym (rra_live_apart rra_p_mem rra_all_ea))]) in
  let rra_mal_ib = rra_atom_c
   `malloc_contract_ib (imp "malloc") ea el ev sk (regions:(int64#num)list)
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) alloc` in
  let rra_fre_ib = rra_atom_c
   `free_contract_ib (imp "free") ea el ev sk (regions:(int64#num)list)
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) free` in
  let rra_model_th = MP (SPECL [rra_bl_tm; `imp "malloc":int64`;
     `imp "free":int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
     `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
     `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
     `free:H->int64->H`] S2N_HSEE_CARVES_MODEL)
    (end_itlist CONJ [rra_am; rra_mal_ib; rra_fre_ib; rra_nullr; rra_cok;
                      rra_ea_bl]) in
  let rra_m_am = CONJUNCT1 rra_model_th
  and rra_m_mal = CONJUNCT1 (CONJUNCT2 rra_model_th)
  and rra_m_fre = CONJUNCT2 (CONJUNCT2 rra_model_th) in
  let rra_old_mal = MATCH_MP ALLOC_IB_MALLOC_OLD (CONJ rra_m_am rra_m_mal) in
  let rra_old_fre = MATCH_MP ALLOC_IB_FREE_OLD (CONJ rra_m_am rra_m_fre) in
  let () = rra_reg "H46"
    (REWRITE_TAC[rra_def "regions2"; rra_def "heap_repr2"; rra_def "live2"]
     THEN ACCEPT_TAC rra_m_am) in
  let () = rra_reg "H47"
    (REWRITE_TAC[rra_def "regions2"; rra_def "heap_repr2"; rra_def "live2";
                 rra_def "fm"; rra_def "skh"] THEN
     ACCEPT_TAC rra_old_mal) in
  let () = rra_reg "H48"
    (REWRITE_TAC[rra_def "regions2"; rra_def "heap_repr2"; rra_def "live2";
                 rra_def "ff"; rra_def "skh"] THEN
     ACCEPT_TAC rra_old_fre) in

  (* ---- the blocks of the owned list apart from each other *)
  let rra_ow_pw = hd (rra_find_atoms
    ["PAIRWISE nonoverlapping (s2n_owned conn s)"]) in
  let rra_ow_cfg = hd (rra_find_atoms
    ["SND r = 0"; "(s2n_owned conn s)"; "552"]) in
  let rra_pw_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; PAIRWISE; ALL;
                              s2n_fp_blk] rra_ow_pw in
  let rra_pw_cs = CONJUNCTS rra_pw_u in
  let rra_cfgow_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL;
                                 s2n_fp_blk] rra_ow_cfg in
  let rra_norm_own th =
    REWRITE_RULE[rra_ini_ne0; rra_sec_ne0; ARITH_RULE `~(952 = 0)`;
      ARITH_RULE `952 = 0 <=> F`; ARITH_RULE `4280 = 0 <=> F`;
      ARITH_RULE `552 = 0 <=> F`; ARITH_RULE `0 = 0 <=> T`; COND_CLAUSES] th in
  let rra_pw_find a b =
    find (fun th ->
      let s = rra_pflat (concl th) in
      let pos x =
        let n = String.length x and m = String.length s in
        let rec go k = if k + n > m then -1
                       else if String.sub s k n = x then k else go (k+1) in
        go 0 in
      let i = pos a and j = pos b in
      i >= 0 && j > i) rra_pw_cs in
  let rra_nov_conn_ini = rra_norm_own (el 2 rra_pw_cs) in
  let rra_nov_conn_sec = rra_norm_own (el 3 rra_pw_cs) in
  let rra_nov_conn_cfg = rra_norm_own (el 0 (CONJUNCTS rra_cfgow_u)) in
  let rra_nov_ini_cfg = rra_norm_own (el 3 (CONJUNCTS rra_cfgow_u)) in
  let rra_nov_sec_cfg = rra_norm_own (el 4 (CONJUNCTS rra_cfgow_u)) in

  (* ---- the database of the facts nonoverlapping A B and contained A B   *)
  (* between the regions of the call, by name                              *)
  let rra_db : (string*string, thm) Hashtbl.t = Hashtbl.create 400 in
  let rra_symt th = CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM) th in
  let rra_db_add a b th =
    let want = rra_nov_tm a b in
    if not (aconv (concl th) want) then
      failwith (Printf.sprintf "rra_db_add %s %s" a b);
    Hashtbl.replace rra_db (a,b) th;
    Hashtbl.replace rra_db (b,a) (rra_symt th) in
  let rra_cont_th : (string*(string*thm)) list ref = ref [] in
  let rra_cont_add child parent tac =
    let th = rra_prove rra_asl (rra_cont_tm child parent) tac in
    rra_cont_th := (child,(parent,th)) :: !rra_cont_th in

  (* the fixed regions of the environment against each other *)
  let rra_fx_atoms =
    filter (fun th -> rra_has_head "nonoverlapping" th) rra_nat in
  let rra_nov_atom (a:term) (b:term) : thm =
    try find (fun th -> let (x,y) = (rand(rator(concl th)),rand(concl th)) in
                        aconv x a && aconv y b) rra_fx_atoms
    with Failure _ ->
      CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM)
        (find (fun th -> let (x,y) = (rand(rator(concl th)),rand(concl th)) in
                         aconv x b && aconv y a) rra_fx_atoms) in
  let () = List.iter (fun (a,b) ->
      rra_db_add a b (rra_nov_atom (rra_reg_of a) (rra_reg_of b)))
    ["T","K"; "T","I"; "T","E"; "K","I"; "K","E"; "I","E";
     "T","IMG"; "T","DATA"; "T","X"; "K","IMG"; "K","DATA"; "K","X";
     "I","IMG"; "I","DATA"; "I","X"; "E","IMG"; "E","DATA"; "E","X"] in

  (* the stack window of the function against the fixed regions, and the   *)
  (* stack words of the call inside it                                     *)
  let rra_stack_atom = hd (rra_find_atoms
    ["word_sub stackpointer (word (sk + 130832))"; "APPEND"; "blocked,4"]) in
  let rra_stack_cs =
    CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL] rra_stack_atom) in
  let rra_cbw_le =
    CONJ (snd(find (fun (_,th) -> concl th = `256 <= cbw`) rra_asl))
         (snd(find (fun (_,th) -> concl th = `cbw <= 120000`) rra_asl)) in
  let rra_skle = rra_sk_th in
  let () = rra_cont_add "Wc" "WF"
    (REWRITE_TAC[rra_def "sp2"; rra_def "skh"] THEN
     MATCH_MP_TAC S2N_RRS_WIN_CONT THEN
     MP_TAC rra_cbw_le THEN MP_TAC rra_skle THEN ARITH_TAC) in
  let () = rra_cont_add "R" "WF"
    (REWRITE_TAC[rra_def "rt"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN
     MP_TAC rra_skle THEN ARITH_TAC) in
  let () = rra_cont_add "Z" "WF"
    (REWRITE_TAC[rra_def "ssl2"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN
     MP_TAC rra_skle THEN ARITH_TAC) in
  let () = List.iter (fun (n,i) -> rra_db_add "WF" n (el i rra_stack_cs))
    ["IMG",1; "DATA",2; "X",3; "T",4; "K",5; "I",7; "E",8] in

  (* the heap blocks of the call against the fixed regions *)
  let rra_mem_cfgv = rra_prove rra_asl
    `MEM ((cfgp:int64),552) (live (h:H):(int64#num)list)`
    (REWRITE_TAC[rra_def "cfgp"] THEN ACCEPT_TAC rra_mem_cfg) in
  let rra_bi_own = REWRITE_RULE[rra_BI2; COND_CLAUSES; SND;
                                ARITH_RULE `~(1 = 0)`]
    (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
      (find (fun th -> rra_has_sub "word 1672" (rra_pflat (concl th)))
        (filter (fun th -> rra_has_sub "bit 0" (rra_pflat (concl th)))
                rra_ow_cs))) in
  let rra_bi16k = hd (rra_find_atoms ["16384 <="; "1680"]) in
  let rra_bi_mem = rra_prove rra_asl
   `~((bdata:int64) = word 0)
    ==> MEM (bdata,val (bsize:int32)) (live (h:H):(int64#num)list)`
   (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(val (read (memory :> bytes32 (word_add conn (word 1680))) s) = 0)`
     ASSUME_TAC THENL
     [MP_TAC (MP rra_bi16k (ASSUME
        `~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`))
      THEN ARITH_TAC;
      MP_TAC rra_bi_own THEN ASM_REWRITE_TAC[]]) in
  let rra_allY = [
   "T", rra_atom_c `ALL (nonoverlapping (tlsb,36)) (regions:(int64#num)list)`;
   "K", rra_atom_c `ALL (nonoverlapping (ka,kl)) (regions:(int64#num)list)`;
   "I", rra_atom_c `ALL (nonoverlapping (io,iol)) (regions:(int64#num)list)`;
   "E", rra_atom_c `ALL (nonoverlapping (eloc,4)) (regions:(int64#num)list)`;
   "X", rra_atom_c `ALL (nonoverlapping (ea,el)) (regions:(int64#num)list)`;
   "IMG", rra_atom_c
     `ALL (nonoverlapping (word pc,846976)) (regions:(int64#num)list)`;
   "DATA", rra_atom_c
     `ALL (nonoverlapping (word (pc + 1016080),205832))
          (regions:(int64#num)list)`;
   "WF", el 9 rra_stack_cs;
   "N0", rra_nullr] in
  let () = List.iter (fun (hn,mem) ->
    List.iter (fun (yn,all_th) ->
      rra_db_add hn yn (rra_live_apart mem all_th)) rra_allY)
    ["C",rra_mem_conn; "P",rra_p_mem; "F",rra_mem_cfgv] in
  let () = List.iter (fun (yn,all_th) ->
    let th = rra_prove rra_asl (rra_nov_tm "BI" yn)
      (ASM_CASES_TAC `(bdata:int64) = word 0` THENL
        [FIRST_ASSUM(fun th0 ->
           REWRITE_TAC[th0; COND_CLAUSES; S2N_RRA_NOV_ZERO]);
         FIRST_ASSUM(fun th1 -> REWRITE_TAC[th1; COND_CLAUSES] THEN
           ACCEPT_TAC (rra_live_apart (MP rra_bi_mem th1) all_th))]) in
    rra_db_add "BI" yn th) rra_allY in

  (* the heap blocks against each other (the owned list is pairwise apart) *)
  let () = rra_db_add "C" "P" (rra_prove rra_asl (rra_nov_tm "C" "P")
    (DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC rra_nov_conn_ini; ACCEPT_TAC rra_nov_conn_sec])
      rra_p_cases)) in
  let () = rra_db_add "C" "F" (rra_prove rra_asl (rra_nov_tm "C" "F")
    (REWRITE_TAC[rra_def "cfgp"] THEN ACCEPT_TAC rra_nov_conn_cfg)) in
  let () = rra_db_add "P" "F" (rra_prove rra_asl (rra_nov_tm "P" "F")
    (REWRITE_TAC[rra_def "cfgp"] THEN
     DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC rra_nov_ini_cfg; ACCEPT_TAC rra_nov_sec_cfg])
      rra_p_cases)) in
  let rra_own_simp th =
    REWRITE_RULE[rra_BI2; COND_CLAUSES; SND; ARITH_RULE `~(1 = 0)`;
                 rra_ini_ne0; rra_sec_ne0]
      (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) th) in
  let rra_pw_bi_conn = rra_own_simp (el 5 rra_pw_cs) in
  let rra_pw_ini_bi = rra_own_simp (rra_pw_find "word 168" "word 1672") in
  let rra_pw_sec_bi = rra_own_simp (rra_pw_find "word 176" "word 1672") in
  let rra_cf_bi = rra_own_simp (el 6 (CONJUNCTS rra_cfgow_u)) in
  let () = rra_db_add "BI" "C" (rra_prove rra_asl (rra_nov_tm "BI" "C")
    (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN
     ACCEPT_TAC (rra_symt rra_pw_bi_conn))) in
  let () = rra_db_add "BI" "P" (rra_prove rra_asl (rra_nov_tm "BI" "P")
    (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN
     DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC (rra_symt rra_pw_ini_bi);
              ACCEPT_TAC (rra_symt rra_pw_sec_bi)]) rra_p_cases)) in
  let () = rra_db_add "BI" "F" (rra_prove rra_asl (rra_nov_tm "BI" "F")
    (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"; rra_def "cfgp"] THEN
     ASM_CASES_TAC
      `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0` THENL
      [FIRST_ASSUM(fun th0 ->
         REWRITE_TAC[th0; COND_CLAUSES; S2N_RRA_NOV_ZERO]);
       FIRST_ASSUM(fun th1 ->
         let bsz_ne = rra_prove rra_asl
          `~(val (read (memory :> bytes32 (word_add conn (word 1680))) s) =
             0)` (MP_TAC (MP rra_bi16k th1) THEN ARITH_TAC) in
         let cf = REWRITE_RULE[th1; COND_CLAUSES; bsz_ne] rra_cf_bi in
         REWRITE_TAC[th1; COND_CLAUSES] THEN ACCEPT_TAC cf)])) in

  (* the stack words of the function (rt, ssl2) and of the call (sp2) *)
  let rra_sk112 = rra_prove rra_asl `112 <= val (stackpointer:int64)`
    (MP_TAC rra_skle THEN ARITH_TAC) in
  let () = rra_db_add "R" "Z" (rra_prove rra_asl (rra_nov_tm "R" "Z")
    (REWRITE_TAC[rra_def "rt"; rra_def "ssl2"] THEN
     MATCH_MP_TAC S2N_RRA_NOV_RZ THEN ACCEPT_TAC rra_sk112)) in
  let rra_in_sp2 j n = rra_prove rra_asl
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
       mk_pair(mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                               `stackpointer:int64`),
                       mk_comb(`word:num->int64`,mk_small_numeral j)),
               mk_small_numeral n)), `(sp2:int64),112`))
    (REWRITE_TAC[rra_def "sp2"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT3 THEN
     CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC;
                                                ACCEPT_TAC rra_sk112]]) in
  let rra_wcb = rra_prove rra_asl
    `sk + 4368 + cbw + 112 <= val (stackpointer:int64)`
    (MP_TAC rra_cbw_le THEN MP_TAC rra_skle THEN ARITH_TAC) in
  let rra_vsub112 = MP (SPECL [`stackpointer:int64`; `112`] S2N_RRS_VAL_SUB)
                       rra_sk112 in
  let rra_sp2_nov = rra_prove rra_asl
   `nonoverlapping ((sp2:int64),112)
      (word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw)`
   (REWRITE_TAC[rra_def "sp2"; rra_def "skh"] THEN
    MATCH_MP_TAC S2N_RRS_NOV_ADJ THEN
    REWRITE_TAC[rra_vsub112] THEN
    MP_TAC rra_wcb THEN MP_TAC (ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC) in
  let rra_RinSp2 = rra_in_sp2 37 1 in
  let rra_ZinSp2 = rra_in_sp2 36 4 in
  let () = rra_db_add "R" "Wc" (rra_prove rra_asl (rra_nov_tm "R" "Wc")
    (REWRITE_TAC[rra_def "rt"] THEN MATCH_MP_TAC S2N_RRS_NOV_VIA THEN
     MAP_EVERY EXISTS_TAC [`sp2:int64`; `112`] THEN CONJ_TAC THENL
      [ACCEPT_TAC rra_sp2_nov;
       REWRITE_TAC[rra_def "sp2"] THEN
       ACCEPT_TAC (REWRITE_RULE[rra_def "sp2"] rra_RinSp2)])) in
  let () = rra_db_add "Z" "Wc" (rra_prove rra_asl (rra_nov_tm "Z" "Wc")
    (REWRITE_TAC[rra_def "ssl2"] THEN MATCH_MP_TAC S2N_RRS_NOV_VIA THEN
     MAP_EVERY EXISTS_TAC [`sp2:int64`; `112`] THEN CONJ_TAC THENL
      [ACCEPT_TAC rra_sp2_nov;
       REWRITE_TAC[rra_def "sp2"] THEN
       ACCEPT_TAC (REWRITE_RULE[rra_def "sp2"] rra_ZinSp2)])) in

  (* the data of the stuffer in is inside the block of buffer_in *)
  let () = rra_cont_add "D" "BI"
   (REWRITE_TAC[rra_def "idata"; rra_def "isize"; rra_def "bdata";
                rra_def "bsize"] THEN
    DISJ_CASES_THEN2
     (fun th0 -> REWRITE_TAC[th0] THEN MP_TAC (MP rra_shape_in th0) THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; S2N_RRA_CONT_ZERO])
     (fun th1 ->
        let ind_eq = CONJUNCT1 th1 and le_th = CONJUNCT2 th1 in
        ASM_CASES_TAC
         `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0`
        THENL
         [MP_TAC (MP rra_shape_bd (ASSUME
            `read (memory :> bytes64 (word_add conn (word 1672))) s =
             word 0`)) THEN
          MP_TAC le_th THEN REWRITE_TAC[ind_eq] THEN
          DISCH_TAC THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "<=" (concl th)))
          THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
          REWRITE_TAC[ind_eq] THEN
          FIRST_ASSUM(fun th2 -> REWRITE_TAC[th2; COND_CLAUSES]) THEN
          MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
          MP_TAC le_th THEN
          MP_TAC (ISPEC `read (memory :> bytes32
                               (word_add conn (word 1680))) s` VAL_BOUND) THEN
          REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC])
     rra_ind_th) in

  (* the page at 0 against the stack window; the statics are in the data   *)
  let () = rra_db_add "WF" "N0"
    (MATCH_MP S2N_RRS_NOV_SUB
      (CONJ (el 0 rra_stack_cs)
        (MP (SPECL [`word 0:int64`; `1`; `4096`] S2N_RRS_CONT_PREFIX)
            (EQT_ELIM(NUM_REDUCE_CONV `1 <= 4096`))))) in
  let () = rra_cont_th :=
    ("CS",("DATA",rra_xf_cs)) :: ("RA",("DATA",rra_xf_ra)) ::
    ("CC",("DATA",rra_xf_c)) :: !rra_cont_th in

  (* the fact nonoverlapping A B for any two names: from the database, or  *)
  (* from the parent of a region that is contained in another              *)
  let rec rra_nov_get (a:string) (b:string) : thm =
    try Hashtbl.find rra_db (a,b) with Not_found ->
    let th =
      (try
         let (pa,ca) = List.assoc a !rra_cont_th in
         let base = rra_nov_get pa b in
         MATCH_MP S2N_RRS_NOV_VIA (CONJ base ca)
       with Not_found ->
         (try
            let (pb,cb) = List.assoc b !rra_cont_th in
            let base = rra_nov_get a pb in
            MATCH_MP S2N_RRS_NOV_SUB (CONJ base cb)
          with Not_found ->
            failwith (Printf.sprintf "rra_nov_get %s %s: no fact" a b))) in
    Hashtbl.replace rra_db (a,b) th; th in
  let rra_nov_goal_tac : tactic = fun (asl,w) ->
    let (x,y) = (rand(rator w),rand w) in
    ACCEPT_TAC (rra_nov_get (rra_name_of x) (rra_name_of y)) (asl,w) in
  let rra_pairs_tac =
    REWRITE_TAC[PAIRWISE; ALL; ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    rra_nov_goal_tac in
  let () = List.iter (fun n -> rra_reg n rra_pairs_tac)
    ["H38"; "H39"; "H40"; "H44"; "H45"] in
  let () = List.iter (fun n -> rra_reg n rra_nov_goal_tac)
    ["H41"; "H42"; "H43"] in

  (* the regions of the call against the carved list of the allocator *)
  let rra_allsub y_all cont = MATCH_MP S2N_RRS_ALL_SUB (CONJ y_all cont) in
  let rra_carves_apart (all_th:thm) : thm =
    let y = rand(rator(concl all_th)) in
    let (c,k) = dest_pair (rand y) in
    MP (SPECL [rra_bl_tm; `regions:(int64#num)list`; c; k]
               S2N_HSEE_CARVES_APART)
       (end_itlist CONJ [rra_nullr; rra_cok; all_th]) in
  let rra_all_of_name n =
    try assoc n rra_allY with Failure _ ->
    (match n with
       "Wc" | "R" | "Z" ->
         rra_allsub (assoc "WF" rra_allY) (snd(List.assoc n !rra_cont_th))
     | "CS" | "RA" | "CC" ->
         rra_allsub (assoc "DATA" rra_allY) (snd(List.assoc n !rra_cont_th))
     | _ -> failwith ("rra_all_of_name " ^ n)) in
  let rra_mem_in_bl (b:term) (bn:term) : thm =
    prove(mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                          mk_pair(b,bn)), rra_bl_tm),
          REWRITE_TAC[MEM; PAIR_EQ]) in
  let rra_block_apart n =
    let (b,bn) = dest_pair (rra_reg_of n) in
    MP (SPECL [rra_bl_tm; `regions:(int64#num)list`; b; bn]
               S2N_HSEE_CARVES_BLOCK)
       (end_itlist CONJ [rra_nullr; rra_cok; rra_mem_in_bl b bn]) in
  let rra_reg2_of n =
    match n with
      "C" | "P" | "F" -> rra_block_apart n
    | _ -> rra_carves_apart (rra_all_of_name n) in
  let rra_all_goal_tac : tactic = fun (asl,w) ->
    let x = rand(rand(rator w)) in
    ACCEPT_TAC (rra_reg2_of (rra_name_of x)) (asl,w) in
  let rra_reg2_tac =
    REWRITE_TAC[rra_def "regions2"; ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    rra_all_goal_tac in
  let () = rra_reg "H64" rra_reg2_tac in
  let () = rra_reg "H65" rra_reg2_tac in
  let () = rra_reg "P100"
    (REWRITE_TAC[rra_def "cont"] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC[S2N_RRA_ALL_TRUE]) in

  (* the carved representation of the heap *)
  let rra_neq a b na nb =
    MP (SPECL [fst(dest_pair (rra_reg_of a)); na;
               fst(dest_pair (rra_reg_of b)); nb] S2N_RRA_NOV_NEQ)
       (end_itlist CONJ
         [rra_nov_get a b;
          EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(na,`0`))));
          EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(nb,`0`))))]) in
  let rra_pw_distinct = rra_prove rra_asl
   `PAIRWISE (\x y. ~(x = y))
      (MAP FST ([conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
                 (p:int64),s2n_crypto_parameters_size]:(int64#num)list))`
   (REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (rra_neq "C" "F" `4280` `552`);
      ACCEPT_TAC (rra_neq "C" "P" `4280` `952`);
      ACCEPT_TAC (rra_neq "F" "P" `552` `952`)]) in
  let rra_p98 = rra_prove rra_asl
   `s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
      (live:H->(int64#num)list)
      [conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
       (p:int64),s2n_crypto_parameters_size] (h:H) s`
   (MP_TAC (SPECL [rra_bl_tm; `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `h:H`; `s:armstate`]
                  S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL [ACCEPT_TAC rra_pw_distinct; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [ACCEPT_TAC rra_hr; ALL_TAC] THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC rra_mem_conn; ACCEPT_TAC rra_mem_cfgv;
      ACCEPT_TAC rra_p_mem]) in
  let () = rra_reg "P99"
    (REWRITE_TAC[rra_def "heap_repr2"] THEN ACCEPT_TAC rra_p98) in

  (* the block of buffer_in is apart from the other three, and the live    *)
  (* blocks of the carved model                                            *)
  let rra_bd_nowrap = hd (rra_find_atoms
    ["val (read (memory :> bytes64 (word_add conn (word 1672))) s) + \
      val (read (memory :> bytes32 (word_add conn (word 1680))) s) < \
      2 EXP 64"]) in
  let rra_bsz_ne0 = rra_prove rra_asl
    `~((bdata:int64) = word 0) ==> ~(val (bsize:int32) = 0)`
   (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN DISCH_TAC THEN
    MP_TAC (MP rra_bi16k (ASSUME
      `~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`))
    THEN ARITH_TAC) in
  let rra_bdne_all = rra_prove rra_asl
   `~((bdata:int64) = word 0)
    ==> ~(bdata = conn) /\ ~(bdata = (cfgp:int64)) /\ ~(bdata = (p:int64))`
   (DISCH_THEN(fun th1 ->
      let ne_if = rra_prove rra_asl
       `~((if (bdata:int64) = word 0 then 0 else val (bsize:int32)) = 0)`
       (REWRITE_TAC[th1; COND_CLAUSES] THEN ACCEPT_TAC (MP rra_bsz_ne0 th1)) in
      let n3 a =
        MP (SPECL [fst(dest_pair (rra_reg_of "BI"));
                   snd(dest_pair (rra_reg_of "BI"));
                   fst(dest_pair (rra_reg_of a));
                   snd(dest_pair (rra_reg_of a))] S2N_RRA_NOV_NEQ)
           (end_itlist CONJ
             [rra_nov_get "BI" a; ne_if;
              EQT_ELIM(NUM_REDUCE_CONV
                (mk_neg(mk_eq(snd(dest_pair (rra_reg_of a)),`0`))))]) in
      CONJ_TAC THENL [ACCEPT_TAC (n3 "C");
                      CONJ_TAC THENL [ACCEPT_TAC (n3 "F");
                                      ACCEPT_TAC (n3 "P")]])) in
  let rra_h58a = rra_prove rra_asl
   `~((bdata:int64) = word 0)
    ==> MEM (bdata,val (ball:int32)) (live (h:H):(int64#num)list)`
   (REWRITE_TAC[rra_def "bdata"; rra_def "ball"] THEN
    ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 rra_BI1m))) in
  let rra_h58b = rra_prove rra_asl
   `~((bdata:int64) = word 0) ==> val (bsize:int32) <= val (ball:int32)`
   (REWRITE_TAC[rra_def "bsize"; rra_def "ball"] THEN DISCH_TAC THEN
    ACCEPT_TAC (CONJUNCT1 rra_BI1m)) in
  let rra_h58c = rra_prove rra_asl
   `~((bdata:int64) = word 0) ==> val bdata + val (bsize:int32) < 2 EXP 64`
   (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN DISCH_TAC THEN
    ACCEPT_TAC rra_bd_nowrap) in
  let rra_bi16kv = rra_prove rra_asl
   `~((bdata:int64) = word 0) ==> 16384 <= val (bsize:int32)`
   (REWRITE_TAC[rra_def "bdata"; rra_def "bsize"] THEN ACCEPT_TAC rra_bi16k) in
  let rra_h58d = rra_prove rra_asl
   `~((bdata:int64) = word 0) ==> 5 <= val (bsize:int32)`
   (DISCH_TAC THEN MP_TAC (MP rra_bsz_ne0 (ASSUME
      `~((bdata:int64) = word 0)`)) THEN
    MP_TAC (MP rra_bi16kv (ASSUME `~((bdata:int64) = word 0)`)) THEN
    ARITH_TAC) in
  let () = rra_regt (rra_my_hyp `~(bdata:int64 = word 0)`)
    (DISCH_THEN(fun th1 ->
       let ne3 = MP rra_bdne_all th1 in
       let facts = [MP rra_h58a th1; MP rra_h58b th1; MP rra_h58c th1;
                    MP rra_h58d th1;
                    CONJUNCT1 ne3; CONJUNCT1 (CONJUNCT2 ne3);
                    CONJUNCT2 (CONJUNCT2 ne3)] in
       REWRITE_TAC[rra_def "live2"; S2N_HSEE_CARVES_LIVE; MAP; FST; MEM;
                   DE_MORGAN_THM] THEN
       REPEAT CONJ_TAC THEN FIRST (map ACCEPT_TAC facts))) in

  (* ---- the stuffer in is empty: its cursors are equal *)
  let () = rra_regt (rrs_parse
     "read (memory :> bytes32 (word_add conn (word 1740))) s = ic")
    (REWRITE_TAC[rra_def "ic"; rra_irw]) in

  (* ---- the facts SIDE of the state *)
  let rra_live_region (mem_th:thm) (p:term) (n:term) : thm =
    MP (SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; n] S2N_RIO_LIVE_REGION)
       (end_itlist CONJ [rra_am; rra_hr; mem_th]) in
  let () = rra_reg "S0" (ACCEPT_TAC rra_cok) in
  let () = rra_reg "S1"
    (ACCEPT_TAC (rra_live_region rra_mem_conn `conn:int64` `4280`)) in
  let () = rra_reg "S2"
    (ACCEPT_TAC (rra_live_region rra_p_mem `p:int64` `952`)) in
  let () = rra_reg "S3"
    (REWRITE_TAC[rra_def "seqp"; s2n_record_parse_peer_gcc13_O2] THEN
     COND_CASES_TAC THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     CONV_TAC NUM_REDUCE_CONV) in
  let () = rra_reg "S4"
    (REWRITE_TAC[rra_def "mac"; s2n_record_parse_peer_gcc13_O2] THEN
     COND_CASES_TAC THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     CONV_TAC NUM_REDUCE_CONV) in
  let () = rra_reg "S5" (ACCEPT_TAC rra_mem_conn) in
  let () = rra_reg "S6" (ACCEPT_TAC rra_mem_cfgv) in
  let () = rra_reg "S7" (ACCEPT_TAC rra_p_mem) in

  let () = rra_reg "S8"
    (CONV_TAC(rra_unfold rra_defs) THEN ACCEPT_TAC rra_len_rest) in
  let () = rra_reg "S9"
    (CONV_TAC(rra_unfold rra_defs) THEN ACCEPT_TAC rra_hbub) in

  (* ---- the digest contracts at the decoder sum, and the AEAD contracts *)
  let rra_md_th = hd (rra_find_atoms ["evp_md_ctx_md_contract"; "3072"]) in
  let rra_sz_th = hd (rra_find_atoms ["evp_md_ctx_size_contract"; "3072"]) in
  let rra_fin_th = hd (rra_find_atoms ["evp_digestfinal_ex_contract";
                                       "3072"]) in
  let rra_xof_th = hd (rra_find_atoms ["evp_digestfinalxof_contract";
                                       "3072"]) in
  let rra_cpy_th = hd (rra_find_atoms ["evp_md_ctx_copy_ex_contract";
                                       "3072"]) in
  let rra_upd_th = hd (rra_find_atoms ["evp_digestupdate_contract";
                                       "3072"]) in
  let rra_ko_tie = prove
   (`!m1 m2. (mo:num->K) m1 = mo m2 ==> (INL (mo m1):K+L) = INL (mo m2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let rra_coarse lem th = MATCH_MP lem (CONJ rra_ko_tie th) in
  let rra_h13_facts =
   [rra_md_th; rra_sz_th; rra_coarse S2N_RRT_MD_FINAL_KO rra_fin_th;
    rra_coarse S2N_RRT_MD_XOF_KO rra_xof_th;
    rra_coarse S2N_RRT_MD_COPY_KO rra_cpy_th;
    rra_coarse S2N_RRT_MD_UPDATE_KO rra_upd_th] in
  let () = rra_reg "H13"
    (REWRITE_TAC[rra_def "mdf"; rra_def "szf"; rra_def "fnf"; rra_def "xff";
                 rra_def "cpf"; rra_def "duf"; rra_def "sk3"; rra_def "ko"]
     THEN
     DISCH_THEN(fun th ->
       REWRITE_TAC[th; COND_CLAUSES] THEN
       REPEAT CONJ_TAC THENL
        ((map ACCEPT_TAC rra_h13_facts) @
         [ARITH_TAC; ACCEPT_TAC (MP rra_xf_apv th)]))) in
  let rra_open_th = hd (rra_find_atoms ["evp_aead_ctx_open_contract";
                                        "3072"]) in
  let rra_ko_tie2 = prove
   (`!m1 m2. (ao:num->L) m1 = ao m2 ==> (INR (ao m1):K+L) = INR (ao m2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let rra_open_ko = MATCH_MP S2N_RRT_AEAD_OPEN_KO (CONJ rra_ko_tie2
                                                        rra_open_th) in
  let rra_sk64 = EQT_ELIM(NUM_REDUCE_CONV `3072 + 64 <= 4096`) in
  let rra_gcm = MATCH_MP S2N_RRT_AEAD_AESGCM (CONJ rra_open_ko rra_sk64) in
  let rra_cha = MATCH_MP S2N_RRT_AEAD_CHACHA (CONJ rra_open_ko rra_sk64) in
  let () = rra_reg "H14"
    (REWRITE_TAC[rra_def "opf"; rra_def "ko"] THEN
     DISCH_THEN(fun th ->
       let xf = MP rra_xf_ctx th in
       REWRITE_TAC[th; COND_CLAUSES] THEN
       REPEAT CONJ_TAC THENL
        [DISJ_CASES_THEN (fun d -> REWRITE_TAC[d] THEN
           FIRST [MATCH_ACCEPT_TAC rra_gcm; MATCH_ACCEPT_TAC rra_cha])
           (CONJUNCT1 xf);
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 xf));
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 xf)));
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 xf))));
         ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 xf))))])) in

  (* ---- every conjunct: by its tactic, or from the facts of the head     *)
  (* invariant after the ghosts are expanded                               *)
  let rra_generic (c:term) : thm =
    try find (fun th -> aconv (concl th) c) rra_xfl
    with Failure _ ->
      let th_eq = rra_unfold rra_defs c in
      let e = rand(concl th_eq) in
      let th_e =
        if rra_is_refl e then REFL (lhand e)
        else
          try find (fun th -> aconv (concl th) e) (rra_all @ map snd rra_asl)
          with Failure _ -> EQT_ELIM (REWRITE_CONV[PAIR] e) in
      EQ_MP (SYM th_eq) th_e in
  let rra_leaf (n:string) (c:term) : thm =
    try
      (match (try Some (snd(find (fun (u,_) -> aconv u c) !rra_tacs))
              with Failure _ -> None) with
         Some tac ->
           (try rra_prove rra_asl c tac with Failure _ ->
            (* the tactic of another conjunct: a position that has moved *)
            (try rra_generic c with Failure _ ->
             tryfind (fun (_,tac) -> rra_prove rra_asl c tac) !rra_tacs))
       | None ->
           (try rra_generic c with Failure _ ->
            tryfind (fun (_,tac) -> rra_prove rra_asl c tac) !rra_tacs))
    with Failure m -> failwith ("rra_ant_leaves " ^ n ^ ": " ^ m) in
  let hyp_leaves = List.mapi (fun i c -> (Printf.sprintf "H%d" i,c))
                             rrs_hyp_cs in
  let pre_leaves = List.mapi (fun i c -> (Printf.sprintf "P%d" i,c))
                             rrs_pre_cs in
  let side_leaves = List.mapi (fun i c -> (Printf.sprintf "S%d" i,c))
                              (conjuncts rrs_side_tm) in
  map (fun (n,c) -> (c,rra_leaf n c))
      (hyp_leaves @ side_leaves @ pre_leaves);;

(* ------------------------------------------------------------------------- *)
(* The tactic: choose the witnesses of the extra facts, prove the conjuncts, *)
(* and close the goal conjunct by conjunct.                                  *)
(* ------------------------------------------------------------------------- *)

let rra_ant_vars = fst(strip_forall S2N_RRS_ANT_STMT);;
let rra_he_vars = fst(strip_forall S2N_RRS_HEAD_EXTRA_STMT);;

let rra_ant_tac : tactic =
  MAP_EVERY X_GEN_TAC rra_ant_vars THEN
  DISCH_THEN(fun ant ->
    let he = MP (SPECL rra_he_vars S2N_RRS_HEAD_EXTRA) ant in
    let rec choose th vs = match vs with
        [] -> ASSUME_TAC th
      | v::rest -> X_CHOOSE_THEN v (fun th' -> choose th' rest) th in
    MAP_EVERY ASSUME_TAC (CONJUNCTS ant) THEN
    choose he rrs_ws THEN
    (fun (asl,w) ->
      let leaves = rra_ant_leaves asl in
      (MAP_EVERY EXISTS_TAC rrs_ws THEN REPEAT CONJ_TAC THEN
       (fun (asl',w') ->
          ACCEPT_TAC (snd(find (fun (c,_) -> aconv c w') leaves))
                     (asl',w'))) (asl,w)));;

let S2N_RRS_ANT = prove(S2N_RRS_ANT_STMT, rra_ant_tac);;
