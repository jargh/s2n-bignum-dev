(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the proof of S2N_RRT_ANT     *)
(* (s2n_rrt_stmts_spec.ml), the hypotheses and the precondition of the       *)
(* heap-aware statement of the callee (T2) at the state of the call, from    *)
(* the head invariant and the hypotheses of the driver.                      *)
(*                                                                           *)
(* The statement has 178 conjuncts (the 65 hypotheses and the 103            *)
(* conjuncts of the precondition of T2, and the 10 facts SIDE of the state:  *)
(* S0 to S9, the carved blocks, the live blocks and the pending bytes), in   *)
(* the variables of T2                                                       *)
(* with the equations that define its ghosts in the reads of the state s     *)
(* (the assumptions "defs"). The proof is one function of the assumptions    *)
(* (rrt_ant_leaves) that proves every conjunct and returns the list of       *)
(* them; the tactic at the end splits the goal and closes each conjunct      *)
(* with its theorem:                                                         *)
(*  - most conjuncts (104) are atoms of the head invariant (unfolded to its  *)
(*    leaves) or of the hypotheses of the driver, after the definitions of   *)
(*    the ghosts are expanded (rrt_unfold), or are trivial equations;        *)
(*  - the others have a tactic of their own, registered by their position:   *)
(*    the contracts of the callbacks (H7, H8: the receive callback and the   *)
(*    default clock; H9 to H11: the small class of the environment at the    *)
(*    window 3072; H12: the error blinding; H13: the digest contracts at     *)
(*    the decoder sum; H14: the AEAD decrypt contracts), arithmetic on the   *)
(*    cursors of the connection and the stream equation (H16 to H31, H52 to  *)
(*    H57), the apartness of the regions of the call (a database of          *)
(*    nonoverlapping and contained facts by region name: H38 to H45, H63,    *)
(*    H64), the model of the allocator with the connection, the              *)
(*    configuration and the crypto parameters carved out (H46 to H48, P98,   *)
(*    P99, H58) and the GOT slots and statics (P61 to P94).                  *)
(*  - the facts that the head invariant does not give come from the          *)
(*    statement S2N_RRT_HEAD_EXTRA (with its witnesses, proved from the      *)
(*    head invariant in s2n_rrt_head_extra_proof.ml): the proof chooses the  *)
(*    witnesses and uses its conjuncts.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_head_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_assumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_env_clock_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_glue_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Tools that do not depend on the goal.                                     *)
(* ------------------------------------------------------------------------- *)

let rrt_is_refl c =
  try let (l,r) = dest_eq c in aconv l r with Failure _ -> false;;

let rrt_squash (s:string) : string =
  let b = Buffer.create (String.length s) in
  let prev = ref false in
  String.iter (fun c ->
    let c = if c = '\n' || c = '\t' then ' ' else c in
    if c = ' ' then (if not !prev then Buffer.add_char b c; prev := true)
    else (Buffer.add_char b c; prev := false)) s;
  Buffer.contents b;;

let rrt_pflat t = rrt_squash (string_of_term t);;

let rrt_has_sub (sub:string) (str:string) =
  let n = String.length sub and m = String.length str in
  let rec go i = i + n <= m && (String.sub str i n = sub || go (i+1)) in
  go 0;;

let rrt_has_head n th =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with _ -> false;;

let rrt_asl_head n (asl:(string*thm) list) : thm =
  snd(find (fun (_,th) -> rrt_has_head n th) asl);;

let rrt_norm_th (th:thm) : thm =
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] th);;

let rrt_val_rd sz off =
  parse_term ("val (read (memory :> bytes" ^ sz ^ " (word_add conn (word " ^
              string_of_int off ^ "))) s)");;

let rrt_rdw sz off =
  parse_term ("read (memory :> bytes" ^ sz ^ " (word_add conn (word " ^
              string_of_int off ^ "))) s");;

let rrt_valnum =
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The head invariant and the environment unfolded to their leaves: the      *)
(* table of the definitions by the name of the head constant, and the        *)
(* constants that are unfolded.                                              *)
(* ------------------------------------------------------------------------- *)

let rrt_defs_tbl : (string, thm) Hashtbl.t = Hashtbl.create 500;;

let () = List.iter (fun th ->
  try
    let (l,_) = dest_eq (snd (strip_forall (concl th))) in
    let (c,_) = strip_comb l in
    let n = fst (dest_const c) in
    if not (Hashtbl.mem rrt_defs_tbl n) then Hashtbl.add rrt_defs_tbl n th
  with Failure _ -> ()) (!the_definitions);;

let rrt_head_names =
 ["s2n_drv_head"; "s2n_drv_inv"; "s2n_drv_core"; "s2n_drv_mem";
  "s2n_drv_int_core"; "s2n_srv_env"; "s2n_srv_fields_in"; "s2n_srv_in_rel";
  "s2n_srv_cb"; "s2n_cfg_ok"; "s2n_srv_pos_ok"; "s2n_int_bufs";
  "s2n_int_shape"; "s2n_int_blobs"; "s2n_srv_heap"; "s2n_int_heap";
  "s2n_int_stuffer"; "s2n_int_aead"; "s2n_int_suite"; "s2n_int_misc";
  "s2n_srv_io_state"; "s2n_srv_hs_in"; "s2n_int_hio"; "s2n_srv_out";
  "s2n_rel_rec"; "s2n_int_fresh"; "s2n_lib_static"; "s2n_lib_static_ch";
  "s2n_lib_static_tab"; "s2n_lib_init"];;

let rrt_env_names =
 ["s2n_srv_env_hyp"; "s2n_srv_env_lib"; "s2n_srv_env_stack";
  "s2n_srv_apart_fixed"; "s2n_srv_apart_stack"; "s2n_lib_prims";
  "s2n_lib_digest"; "s2n_lib_aead"; "s2n_lib_misc"; "s2n_lib_libc";
  "s2n_lib_small"; "s2n_lib_rng"; "s2n_lib_ks"];;

let rec rrt_unf_th2 names (th:thm) : thm list =
  let tm = concl th in
  let (c,args) = strip_comb tm in
  match c with
    Const(n,_) when List.mem n names && Hashtbl.mem rrt_defs_tbl n ->
      let def = Hashtbl.find rrt_defs_tbl n in
      let th' = CONV_RULE
        (REWRITE_CONV[def; LET_DEF; LET_END_DEF; ALL; ALLPAIRS]) th in
      rrt_unf_th2 names th'
  | _ ->
    if is_conj tm
    then rrt_unf_th2 names (CONJUNCT1 th) @ rrt_unf_th2 names (CONJUNCT2 th)
    else [th];;

(* the definitions of the ghosts of T2 among the assumptions are expanded   *)
(* by substitution (rrt_unfold defs tm: |- tm = tm' with no ghost left)      *)

let rec rrt_unfold (defs:(term*thm) list) (tm:term) : thm =
  let ths = mapfilter (fun v -> assoc v defs) (frees tm) in
  if ths = [] then REFL tm else
  let th1 = SUBS_CONV ths tm in
  TRANS th1 (rrt_unfold defs (rand(concl th1)));;

(* ------------------------------------------------------------------------- *)
(* Closed lemmas of the region facts.                                        *)
(* ------------------------------------------------------------------------- *)

let rrt_w01 = prove(`~(word 0:int32 = word 1)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_RRT_NOV_ZERO = prove
 (`!(a:int64) (b:int64) n. nonoverlapping (a,0) (b,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; DIMINDEX_64] THEN
  REWRITE_TAC[nonoverlapping_modulo] THEN ARITH_TAC);;

let S2N_RRT_CONT_ZERO = prove
 (`!(a:int64) (b:int64) m. contained (a,0) (b,m)`,
  REWRITE_TAC[CONTAINED; LT]);;

let S2N_RRT_ALL_TRUE = prove
 (`!l:A list. ALL (\x. T) l`, LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL]);;

let S2N_RRT_NOV_RZ = prove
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

let S2N_RRT_NOV_NEQ = prove
 (`!(a:int64) n (b:int64) m. nonoverlapping (a,n) (b,m) /\ ~(n = 0) /\
                             ~(m = 0)
     ==> ~(a = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rrt_has_const "nonoverlapping" (concl th))) THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regions of the call by name (in the variables of T2), the statements  *)
(* of nonoverlapping and contained between two of them, and the block list  *)
(* of the carved model of the allocator.                                     *)
(* ------------------------------------------------------------------------- *)

let rrt_rg = [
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

let rrt_reg_of n = List.assoc n rrt_rg;;

let rrt_name_of t = fst(find (fun (_,r) -> aconv r t) rrt_rg);;

let rrt_nov_tm a b =
  mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                  rrt_reg_of a),rrt_reg_of b);;

let rrt_cont_tm a b =
  mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
                  rrt_reg_of a),rrt_reg_of b);;

let rrt_bl_tm =
 `[conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
   (p:int64),s2n_crypto_parameters_size]`;;

(* ------------------------------------------------------------------------- *)
(* The function of the assumptions: every conjunct of the statement, with    *)
(* its proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let rrt_ant_leaves (rrt_asl:(string*thm) list) : (term * thm) list =

  (* ---- the atoms of the head invariant and of the environment *)
  let rrt_headh = rrt_asl_head "s2n_drv_head" rrt_asl in
  let rrt_envh = rrt_asl_head "s2n_srv_env_hyp" rrt_asl in
  let rrt_atom_ths = rrt_unf_th2 rrt_head_names rrt_headh in
  let rrt_env_ths = rrt_unf_th2 rrt_env_names rrt_envh in
  let nrm th = try rrt_norm_th th with Failure _ -> th in
  let rrt_atom_ths_n = map nrm rrt_atom_ths in
  let rrt_env_ths_n = map nrm rrt_env_ths in
  let rrt_nat = rrt_atom_ths_n @ rrt_env_ths_n in
  let rrt_all = rrt_nat @ rrt_atom_ths @ rrt_env_ths in
  let rrt_atom_c (tm:term) : thm =
    find (fun th -> aconv (concl th) tm) rrt_all in
  let rrt_atom_tac = FIRST (map ACCEPT_TAC rrt_all) in
  let rrt_atom_le (lhs:term) : thm =
    find (fun th -> try is_binary "<=" (concl th) &&
                        aconv (lhand (concl th)) lhs with _ -> false)
         rrt_nat in
  let rrt_atom_for (lhs:term) : thm =
    find (fun th -> try is_eq (concl th) && aconv (lhand (concl th)) lhs
                    with _ -> false) rrt_all in
  let rrt_nat_strs =
    lazy (map (fun th -> (rrt_pflat (concl th),th)) rrt_nat) in
  let rrt_find_atoms (subs:string list) : thm list =
    let subs = map rrt_squash subs in
    map snd (filter (fun (s,_) -> forall (fun sub -> rrt_has_sub sub s) subs)
                    (Lazy.force rrt_nat_strs)) in

  (* the registered tactics of the conjuncts *)
  let rrt_tacs : (string * tactic) list ref = ref [] in
  let rrt_reg n tac = rrt_tacs := (n,tac) :: !rrt_tacs in

  (* the definitions of the ghosts, as theorems of the assumptions *)
  let rrt_def n =
    snd(find (fun (_,th) ->
                try lhs(concl th) = rrt_t2v n with Failure _ -> false)
             rrt_asl) in
  let rrt_defs =
    map (fun (n,_) -> (rrt_t2v n,rrt_def n)) rrt_tbl_terms in

  (* ---- the facts of S2N_RRT_HEAD_EXTRA, and what the proofs take of them *)
  let rrt_xb = snd(find (fun (_,th) -> aconv (concl th) rrt_he_body)
                        rrt_asl) in
  let rrt_xfl = CONJUNCTS rrt_xb in
  let rrt_xf_of t = find (fun th -> aconv (concl th) t) rrt_xfl in
  let rrt_xf_hdr = rrt_xf_of rrt_he_hdr in
  let rrt_xf_cs = rrt_xf_of rrt_he_cs and rrt_xf_ra = rrt_xf_of rrt_he_ra
  and rrt_xf_c = rrt_xf_of rrt_he_c in
  let rrt_xf_apv = rrt_xf_of rrt_he_apv in
  let rrt_xf_ctx = rrt_xf_of rrt_he_aead_ctx in
  let rrt_xf2u = EQ_MP (rrt_unfold rrt_defs (concl rrt_xf_hdr)) rrt_xf_hdr in
  let rrt_x_c3 = rrt_prove rrt_asl
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1700))) s) =
        val (read (memory :> bytes32 (word_add conn (word 1696))) s)`
   (MP_TAC rrt_xf2u THEN MESON_TAC[]) in
  let rrt_x_c3b = rrt_prove rrt_asl
   `~(val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5) \/
    ~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`
   (MP_TAC rrt_xf2u THEN MESON_TAC[]) in

  (* ---- the connection and the configuration are live blocks *)
  let rrt_mems = MATCH_MP S2N_RIO_HEAD_MEMS rrt_headh in
  let rrt_nullr = MATCH_MP S2N_RRT_NULL_REGIONS
    (rrt_atom_c `ALL (nonoverlapping (word 0,4096))
                    (regions:(int64#num)list)`) in
  let rrt_am = rrt_atom_c
   `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) alloc free` in
  let rrt_hr = snd(find (fun (_,th) ->
    concl th = `(heap_repr:H->armstate->bool) (h:H) s`) rrt_asl) in
  let rrt_live_bounds (mem_th:thm) (n:int) : thm =
    let (p,_) = dest_pair (rand(rator(concl mem_th))) in
    let spec = SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; mk_small_numeral n] S2N_RRT_LIVE_BOUNDS in
    MP spec (end_itlist CONJ
      [rrt_am; rrt_hr; mem_th;
       EQT_ELIM(NUM_REDUCE_CONV
         (mk_binop `(<):num->num->bool` `0` (mk_small_numeral n)));
       rrt_nullr]) in
  let rrt_conn_b = rrt_live_bounds (CONJUNCT1 rrt_mems) 4280 in
  let rrt_cfg_b = rrt_live_bounds (CONJUNCT2 rrt_mems) 552 in
  let rrt_sk_th = rrt_atom_c `sk + 130832 <= val (stackpointer:int64)` in
  let rrt_th23a = rrt_atom_le (rrt_val_rd "32" 1664) in

  let () = rrt_reg "H2"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (rrt_atom_c `aligned 16 (stackpointer:int64)`) THEN
     SPEC_TAC(`stackpointer:int64`,`sp:int64`) THEN GEN_TAC THEN
     DISCH_TAC THEN ALIGNED_WORD_TAC) in
  let () = rrt_reg "H16" (ACCEPT_TAC (CONJUNCT2 rrt_conn_b)) in
  let () = rrt_reg "H17"
    (ASM_REWRITE_TAC[] THEN ACCEPT_TAC (CONJUNCT1 rrt_cfg_b)) in
  let () = rrt_reg "H18"
    (ASM_REWRITE_TAC[] THEN ACCEPT_TAC (CONJUNCT2 rrt_cfg_b)) in
  let () = rrt_reg "H20"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_SUB_EQ_0] THEN
     DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
     MP_TAC rrt_sk_th THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
     ARITH_TAC) in
  let () = rrt_reg "H23"
    (ASM_REWRITE_TAC[] THEN MP_TAC rrt_th23a THEN
     REWRITE_TAC[rrt_atom_for (rrt_rdw "32" 1640)] THEN rrt_valnum THEN
     ARITH_TAC) in

  (* ---- the handshake progress: the message number is below 30 *)
  let rrt_prog = rrt_atom_c
   `s2n_rel_progress
      (val (read (memory :> bytes32 (word_add conn (word 2060))) s))
      (val (read (memory :> bytes32 (word_add conn (word 2028))) s))
      (val (read (memory :> bytes32 (word_add conn (word 2032))) s))
      (tls_g_tr g)` in
  let rrt_t12 = rrt_asl_head "s2n_drv_t12" rrt_asl in
  let () = rrt_reg "H30"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (rrt_atom_c
      `val (read (memory :> bytes32 (word_add conn (word 2032))) s) < 30`)
     THEN ARITH_TAC) in
  let rrt_t12c = CONJUNCT1 (REWRITE_RULE[s2n_drv_t12] rrt_t12) in
  let rrt_eq2060 = MP (SPECL
    [`read (memory :> bytes32 (word_add conn (word 2060))) s`; `2`]
    S2N_RRT_WORD_EQ32) (EQT_ELIM(NUM_REDUCE_CONV `2 < 2 EXP 32`)) in
  let () = rrt_reg "H31"
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `~(val (read (memory :> bytes32 (word_add conn (word 2060))) s) = 2)`
      ASSUME_TAC THENL
      [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_neg(concl th) &&
         can (find_term (fun t -> t = `word 2:int32`)) (concl th))) THEN
       REWRITE_TAC[rrt_eq2060];
       ALL_TAC] THEN
     MP_TAC (rrt_atom_c
      `~(val (read (memory :> bytes32 (word_add conn (word 2060))) s) = 2)
       ==> val (read (memory :> bytes32 (word_add conn (word 2028))) s) =
           0`) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC rrt_prog THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[s2n_rel_progress] THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN
     ASM_REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
     MP_TAC (SPEC `0` rrt_t12c) THEN
     CONV_TAC NUM_REDUCE_CONV THEN
     DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV) in

  (* ---- the pending input: the stream equation *)
  let rrt_pend_atom =
    rrt_atom_c `s2n_srv_pending_in conn s = tls_g_rest g` in
  let rrt_pend_unf = REWRITE_RULE[s2n_srv_pending_in; LET_DEF; LET_END_DEF]
                                  rrt_pend_atom in
  let rrt_blS = `\(x:int64) (n:num). read (memory :> bytelist(x,n)) s` in
  let rrt_u off = parse_term ("val (read (memory :> bytes32 (word_add conn \
                     (word " ^ string_of_int off ^ "))) s)") in
  let rrt_stream_inst_b = CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL [rrt_blS; `word_add conn (word 1624):int64`;
             rrt_rdw "64" 1672; rrt_rdw "64" 1712;
             rrt_u 1660; rrt_u 1696; rrt_u 1700; rrt_u 1736; rrt_u 1740]
            S2N_RRT_STREAM_ABS) in
  let (rrt_si_ante,_) = dest_imp (concl rrt_stream_inst_b) in
  let rrt_si_cs = conjuncts rrt_si_ante in

  let rrt_hwc_le5 = rrt_prove rrt_asl
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) <= 5`
   (MP_TAC (rrt_atom_le (rrt_val_rd "32" 1660)) THEN MP_TAC rrt_th23a THEN
    REWRITE_TAC[rrt_atom_for (rrt_rdw "32" 1640)] THEN rrt_valnum THEN
    ARITH_TAC) in
  let rrt_ind_th = rrt_atom_c
   `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0 \/
    read (memory :> bytes64 (word_add conn (word 1712))) s =
      word_add (read (memory :> bytes64 (word_add conn (word 1672))) s)
               (word 5) /\
    val (read (memory :> bytes32 (word_add conn (word 1720))) s) + 5 <=
    val (read (memory :> bytes32 (word_add conn (word 1680))) s)` in
  let rrt_si5 = rrt_prove rrt_asl (el 5 rrt_si_cs)
    (MP_TAC rrt_ind_th THEN MESON_TAC[]) in
  let rrt_shape_in = rrt_atom_c
   `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1720))) s = word 0` in
  let rrt_si7 = rrt_prove rrt_asl (el 7 rrt_si_cs)
   (DISCH_TAC THEN
    MP_TAC (MP rrt_shape_in (ASSUME
      `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0`)) THEN
    DISCH_TAC THEN
    MP_TAC (rrt_atom_le (rrt_val_rd "32" 1740)) THEN
    MP_TAC (rrt_atom_le (rrt_val_rd "32" 1744)) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC) in
  let rrt_ante_th = end_itlist CONJ
   [GEN `x:int64` (SPECL [`x:int64`; `s:armstate`] S2N_RRT_BYTELIST0);
    rrt_hwc_le5; rrt_x_c3;
    rrt_prove rrt_asl (el 3 rrt_si_cs) rrt_atom_tac;
    rrt_prove rrt_asl (el 4 rrt_si_cs) rrt_atom_tac;
    rrt_si5;
    rrt_prove rrt_asl (el 6 rrt_si_cs) rrt_atom_tac;
    rrt_si7] in
  let rrt_hbub0 = MP rrt_stream_inst_b rrt_ante_th in
  let rrt_hbub = TRANS (SYM rrt_hbub0) rrt_pend_unf in
  let rrt_inp_th = rrt_atom_c
    `inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g` in
  let rrt_hbT = assoc "hb" rrt_exp_tbl and rrt_ubT = assoc "ub" rrt_exp_tbl in
  let rrt_stream_g_stmt = mk_eq(
    vsubst [rrt_hbT,`hb:byte list`; rrt_ubT,`ub:byte list`]
     `APPEND (hb:byte list) (APPEND (ub:byte list)
        (inpf (read (memory :> bytes(io,iol)) s)))`,
    `APPEND (tls_g_rest g) (tls_g_inp g)`) in
  let rrt_stream_g = rrt_prove rrt_asl rrt_stream_g_stmt
    (REWRITE_TAC[APPEND_ASSOC; rrt_hbub; rrt_inp_th]) in

  let rrt_ssl2_th = snd(find (fun (_,th) ->
    concl th = `~(s2n_rio_cond_ssl2 g)`) rrt_asl) in
  let rrt_x11_th = snd(find (fun (_,th) ->
    concl th = `~(s2n_rio_cond_x11 g)`) rrt_asl) in
  let rrt_ssl2_u = REWRITE_RULE[s2n_rio_cond_ssl2; s2n_rio_stream;
                                DE_MORGAN_THM; NOT_LE] rrt_ssl2_th in
  let () = rrt_reg "H27"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[rrt_stream_g] THEN
     COND_CASES_TAC THENL
      [REWRITE_TAC[S2N_RRT_BIT7; EL; NOT_LE] THEN
       SUBGOAL_THEN `~(APPEND (tls_g_rest g) (tls_g_inp g) = [])`
         ASSUME_TAC THENL
        [DISCH_TAC THEN
         UNDISCH_TAC `5 <= LENGTH (APPEND (tls_g_rest g) (tls_g_inp g))` THEN
         ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
         MP_TAC rrt_ssl2_u THEN ASM_REWRITE_TAC[]];
       REWRITE_TAC[S2N_RRT_BIT7; VAL_WORD_0] THEN
       CONV_TAC NUM_REDUCE_CONV]) in
  let () = rrt_reg "H28"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[rrt_stream_g] THEN DISCH_TAC THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC (SPEC `APPEND (tls_g_rest g) (tls_g_inp g)` S2N_RRT_FIRST5) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[S2N_RRT_U16_NUM; APPEND]) in

  (* ---- the cursors of the header buffer and of the stuffer in *)
  let rrt_F1 = rrt_atom_c
   `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1736))) s) =
        val (read (memory :> bytes32 (word_add conn (word 1740))) s)` in
  let rrt_F2 = rrt_atom_c
   `~(read (memory :> bytes64 (word_add conn (word 1712))) s = word 0) /\
    val (read (memory :> bytes32 (word_add conn (word 1660))) s) = 5
    ==> val (read (memory :> bytes32 (word_add conn (word 1696))) s) =
        5 + val (read (memory :> bytes32 (word_add conn (word 1740))) s)` in
  let rrt_F3 = rrt_si7 in
  let rrt_F4 = rrt_hwc_le5 in
  let () = rrt_reg "H54"
    (ASM_REWRITE_TAC[] THEN MP_TAC rrt_F1 THEN REWRITE_TAC[VAL_EQ]) in
  let () = rrt_reg "H52"
    (ASM_REWRITE_TAC[] THEN MAP_EVERY MP_TAC [rrt_F1; rrt_F2; rrt_F3; rrt_F4]
     THEN
     ASM_CASES_TAC
      `read (memory :> bytes64 (word_add conn (word 1712))) s = word 0` THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC) in

  let rrt_reads_th = snd(find (fun (_,th) ->
    concl th = `tls_srv_reads P cfg g`) rrt_asl) in
  let rrt_wire_th = snd(find (fun (_,th) ->
    concl th = `tls_g_S g = tls_g_wire P g`) rrt_asl) in
  let rrt_invabs_th = rrt_atom_c `tls_inv_abs P cfg g` in
  let rrt_hd_th = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                            S2N_RRS_HD)
                     (end_itlist CONJ [rrt_reads_th; rrt_invabs_th;
                                       rrt_wire_th]) in
  let rrt_rec_inc = rrt_prove rrt_asl `tls_rec_incomplete (tls_g_rest g)`
    (MP_TAC rrt_hd_th THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let rrt_len_rest = rrt_prove rrt_asl
   `LENGTH (tls_g_rest g) =
    val (read (memory :> bytes32 (word_add conn (word 1660))) s) +
    (val (read (memory :> bytes32 (word_add conn (word 1700))) s) -
     val (read (memory :> bytes32 (word_add conn (word 1696))) s) +
     (val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
      val (read (memory :> bytes32 (word_add conn (word 1736))) s)))`
   (REWRITE_TAC[GSYM rrt_hbub; LENGTH_APPEND; S2N_RRS_LENGTH_BYTELIST]) in
  let () = rrt_reg "H53"
    (ASM_REWRITE_TAC[] THEN REWRITE_TAC[rrt_stream_g] THEN
     ASM_CASES_TAC
      `val (read (memory :> bytes32 (word_add conn (word 1660))) s) < 5` THENL
      [DISJ1_TAC THEN MP_TAC rrt_F1 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
       DISJ2_TAC THEN
       SUBGOAL_THEN
        `LENGTH (tls_g_rest g) =
         5 + (val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
              val (read (memory :> bytes32 (word_add conn (word 1736))) s))`
        ASSUME_TAC THENL
        [MP_TAC rrt_len_rest THEN MP_TAC rrt_x_c3 THEN
         MP_TAC rrt_hwc_le5 THEN
         FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
         ARITH_TAC;
         ALL_TAC] THEN
       MP_TAC (SPECL [`tls_g_rest g`; `tls_g_inp g`;
         `val (read (memory :> bytes32 (word_add conn (word 1740))) s) -
          val (read (memory :> bytes32 (word_add conn (word 1736))) s)`]
         S2N_RRT_LEN_BOUND) THEN
       ASM_REWRITE_TAC[rrt_rec_inc] THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[]]) in

  (* ---- buffer_in: its block and the view of the stuffer in *)
  let rrt_BI1 = hd(rrt_find_atoms ["1708"; "1684"; "MEM"]) in
  let rrt_BI2 = rrt_atom_c
    `bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let rrt_BI1m = MP rrt_BI1 rrt_BI2 in
  let () = rrt_reg "H57"
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     DISJ_CASES_THEN2
      (fun th0 -> POP_ASSUM MP_TAC THEN
                  REWRITE_TAC[MP rrt_shape_in th0; VAL_WORD_0])
      (fun th1 ->
         let ind_eq = CONJUNCT1 th1 and le_th = CONJUNCT2 th1 in
         REWRITE_TAC[ind_eq] THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
         MP_TAC le_th THEN MP_TAC (CONJUNCT1 rrt_BI1m) THEN
         MP_TAC (ISPEC `read (memory :> bytes32
                                (word_add conn (word 1684))) s` VAL_BOUND)
         THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC)
      rrt_ind_th) in

  let rrt_x11_u = REWRITE_RULE[s2n_rio_cond_x11; s2n_rio_stream;
                               DE_MORGAN_THM; NOT_LE; tls_rec_cap]
                               rrt_x11_th in
  let rrt_len_term = assoc "len" rrt_exp_tbl in
  let rrt_len_le = rrt_prove rrt_asl
    (mk_binop `(<=):num->num->bool`
              (mk_icomb(`val:int16->num`,rrt_len_term)) `16384`)
   (REWRITE_TAC[rrt_stream_g] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> is_binary "<=" (concl th))) THEN
      MP_TAC (SPEC `[EL 3 (APPEND (tls_g_rest g) (tls_g_inp g):byte list);
                     EL 4 (APPEND (tls_g_rest g) (tls_g_inp g))]`
                   TLS_NUM_BOUND) THEN
      MP_TAC rrt_x11_u THEN REWRITE_TAC[LENGTH] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC]) in
  let rrt_shape_bd = rrt_atom_c
   `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0
    ==> read (memory :> bytes32 (word_add conn (word 1680))) s = word 0` in
  let rrt_bd_nobit2 = rrt_atom_c
   `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0
    ==> ~bit 2 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let rrt_bd_bit1 = rrt_atom_c
   `bit 1 (read (memory :> bytes8 (word_add conn (word 1708))) s)` in
  let () = rrt_reg "H58"
    (ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC rrt_shape_bd THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[GSYM VAL_EQ_0] THEN
       MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 rrt_BI1m)) THEN
       FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC rrt_bd_nobit2 THEN FIRST_ASSUM ACCEPT_TAC;
       ACCEPT_TAC rrt_bd_bit1;
       MP_TAC rrt_x_c3b THEN ASM_REWRITE_TAC[] THEN MP_TAC rrt_hwc_le5 THEN
       ARITH_TAC;
       ACCEPT_TAC rrt_len_le]) in

  (* ---- the GOT slots and the statics of the environment *)
  let rrt_head1 = rrt_unf_th2 ["s2n_drv_head"; "s2n_drv_inv"; "s2n_drv_core";
                               "s2n_drv_mem"] rrt_headh in
  let rrt_srv_env_th = find (fun th -> rrt_has_head "s2n_srv_env" th)
                            rrt_head1 in
  let rrt_gots = CONJUNCTS (MATCH_MP S2N_RRT_ENV_GOTS rrt_srv_env_th) @
                 [MATCH_MP S2N_RRT_ENV_GOT_CLOCK rrt_srv_env_th] in
  let rrt_got_tac = ASM_REWRITE_TAC[] THEN
    FIRST (map (fun th -> ACCEPT_TAC th) rrt_gots) in
  let () = List.iter (fun i -> rrt_reg (Printf.sprintf "P%d" i) rrt_got_tac)
    [73;74;75;76;77;78;79;80;81;82;83;84;85;86;94;95] in
  let () = rrt_reg "P98"
    (ASM_REWRITE_TAC[] THEN
     ACCEPT_TAC (MATCH_MP S2N_RRT_ENV_INIT rrt_srv_env_th)) in
  let rrt_statics = MATCH_MP S2N_RRT_ENV_STATICS rrt_srv_env_th in
  let rrt_stat_tac = ASM_REWRITE_TAC[] THEN
    FIRST (map (fun th -> ACCEPT_TAC th) (CONJUNCTS rrt_statics)) in
  let () = List.iter (fun i -> rrt_reg (Printf.sprintf "P%d" i) rrt_stat_tac)
    [61;63;69;70;71] in

  (* ---- the contracts of the callbacks *)
  let rrt_rctx = rrt_atom_c
    `read (memory :> bytes64 (word_add conn (word 72))) s = rctx` in
  let rrt_recv_atom = hd (rrt_find_atoms ["s2n_recv_contract_of1"]) in
  let () = rrt_reg "H7"
    (ASM_REWRITE_TAC[rrt_rctx] THEN ACCEPT_TAC rrt_recv_atom) in

  (* the small class of the environment at the window 3072 *)
  let rrt_ns_atom = hd (rrt_find_atoms ["nanosleep_contract"; "3072"]) in
  let rrt_rb_atom =
    hd (rrt_find_atoms ["rand_public_bytes_contract"; "3072"]) in
  let rrt_pr_atom =
    hd (rrt_find_atoms ["s2n_public_random_contract_ek_gcc13_O2"; "3072"]) in
  let () = rrt_reg "H9"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (SPECL [`imp "nanosleep":int64`; `ea:int64`; `el:num`; `ev:num`;
                    `3072`; `4016`] S2N_RRT_NANOSLEEP_WINDOW) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC; ACCEPT_TAC rrt_ns_atom]) in
  let () = rrt_reg "H10"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (SPECL [`imp "RAND_public_bytes":int64`; `ea:int64`; `el:num`;
                    `ev:num`; `3072`; `3904`; `ka:int64`; `kl:num`;
                    `rko:num->R`] S2N_RRT_RAND_WINDOW) THEN
     DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC; ACCEPT_TAC rrt_rb_atom]) in
  let () = rrt_reg "H11"
    (ASM_REWRITE_TAC[] THEN
     MP_TAC (INST_TYPE [`:R`,`:K`] S2N_SKM3_PUBLIC_RANDOM_EK_MONO) THEN
     DISCH_THEN(MP_TAC o SPECL [`word(pc + 620656):int64`; `pc:num`;
       `imp "__tls_get_addr":int64`; `imp "RAND_public_bytes":int64`;
       `3072`; `3904`; `ka:int64`; `kl:num`; `rko:num->R`; `tlsb:int64`;
       `ea:int64`; `el:num`; `ev:num`]) THEN
     DISCH_THEN MATCH_MP_TAC THEN
     CONJ_TAC THENL [ARITH_TAC;
                     CONJ_TAC THENL [ACCEPT_TAC rrt_rb_atom;
                                     ACCEPT_TAC rrt_pr_atom]]) in
  let () = rrt_reg "H12"
    (ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC S2N_RRT_BLINDING_EK) in
  let rrt_envclock = MP (SPEC_ALL S2N_RRT_ENV_CLOCK)
    (rrt_asl_head "s2n_srv_env_hyp" rrt_asl) in
  let rrt_clk_atom = hd (rrt_find_atoms
    ["word (pc + 348224)";
     "word_add (read (memory :> bytes64 (word_add conn (word 8))) s) \
      (word 88)"]) in
  let () = rrt_reg "H8"
    (ASM_REWRITE_TAC[rrt_clk_atom] THEN MATCH_ACCEPT_TAC rrt_envclock) in

  (* ---- the crypto parameters in use, and the owned blocks *)
  let rrt_mode0 = rrt_atom_c
    `read (memory :> bytes32 (word_add conn (word 92))) s = word 0` in
  let rrt_cp_atom = hd (rrt_find_atoms ["conn (word 576)"; "tls_nfin"]) in
  let rrt_ini_ne0 = rrt_atom_c
    `~(read (memory :> bytes64 (word_add conn (word 168))) s = word 0)` in
  let rrt_p_cases = rrt_prove rrt_asl
   `(p:int64) = read (memory :> bytes64 (word_add conn (word 168))) s \/
    p = read (memory :> bytes64 (word_add conn (word 176))) s`
   (ASM_REWRITE_TAC[s2n_record_parse_params_gcc13_O2] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[];
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                      rand(concl th) = `word 1:int32`)) THEN
        ASM_REWRITE_TAC[rrt_mode0; rrt_w01];
        ASM_REWRITE_TAC[rrt_cp_atom] THEN COND_CASES_TAC THEN
        REWRITE_TAC[]]]) in
  let rrt_ow_all = hd (rrt_find_atoms ["SND b = 0"; "s2n_owned conn s"]) in
  let rrt_ow_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL;
                              s2n_fp_blk] rrt_ow_all in
  let rrt_ow_cs = CONJUNCTS rrt_ow_u in
  let rrt_sec_ne0 = rrt_atom_c
    `~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)` in
  let rrt_own_of off ne0 =
    let th = find (fun th ->
      let s = rrt_pflat (concl th) in
      rrt_has_sub ("word " ^ string_of_int off ^ ")") s &&
      rrt_has_sub "952" s) rrt_ow_cs in
    REWRITE_RULE[ne0; ARITH_RULE `~(952 = 0)`;
                 ARITH_RULE `952 = 0 <=> F`; ARITH_RULE `0 = 0 <=> T`] th in
  let rrt_ini_own = rrt_own_of 168 rrt_ini_ne0 in
  let rrt_sec_own = rrt_own_of 176 rrt_sec_ne0 in
  let rrt_p_mem = rrt_prove rrt_asl
    `MEM ((p:int64),952) (live (h:H):(int64#num)list)`
   (DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
      FIRST [ACCEPT_TAC rrt_ini_own; ACCEPT_TAC rrt_sec_own]) rrt_p_cases) in
  let rrt_p_b = rrt_live_bounds rrt_p_mem 952 in
  let rrt_cok = rrt_prove rrt_asl
   `s2n_hsee_carves_ok [conn,s2n_connection_size;
      (cfgp:int64),s2n_config_size; (p:int64),s2n_crypto_parameters_size]`
   (REWRITE_TAC[s2n_hsee_carves_ok; rrt_def "cfgp"] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rrt_conn_b);
      CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rrt_cfg_b);
      CONV_TAC NUM_REDUCE_CONV; ACCEPT_TAC (CONJUNCT2 rrt_p_b)]) in
  let rrt_live_apart (mem_th:thm) (all_th:thm) : thm =
    let (p,n) = dest_pair (rand(rator(concl mem_th))) in
    let y = rand(rand(rator(concl all_th))) in
    MP (SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; n; y] S2N_RIO_LIVE_APART)
     (end_itlist CONJ [rrt_am; rrt_hr; mem_th; all_th]) in
  let rrt_sym th = CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM) th in
  let rrt_all_ea = rrt_atom_c
    `ALL (nonoverlapping (ea,el)) (regions:(int64#num)list)` in
  let rrt_mem_conn = CONJUNCT1 rrt_mems
  and rrt_mem_cfg = CONJUNCT2 rrt_mems in
  let rrt_ea_conn = rrt_sym (rrt_live_apart rrt_mem_conn rrt_all_ea) in
  let rrt_ea_bl = rrt_prove rrt_asl
   `ALL (nonoverlapping (ea:int64,el))
      [conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
       (p:int64),s2n_crypto_parameters_size]`
   (REWRITE_TAC[ALL; rrt_def "cfgp"] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC rrt_ea_conn;
      ACCEPT_TAC (rrt_sym (rrt_live_apart rrt_mem_cfg rrt_all_ea));
      ACCEPT_TAC (rrt_sym (rrt_live_apart rrt_p_mem rrt_all_ea))]) in
  let rrt_mal_ib = rrt_atom_c
   `malloc_contract_ib (imp "malloc") ea el ev sk (regions:(int64#num)list)
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) alloc` in
  let rrt_fre_ib = rrt_atom_c
   `free_contract_ib (imp "free") ea el ev sk (regions:(int64#num)list)
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list) free` in
  let rrt_model_th = MP (SPECL [rrt_bl_tm; `imp "malloc":int64`;
     `imp "free":int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
     `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
     `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
     `free:H->int64->H`] S2N_HSEE_CARVES_MODEL)
    (end_itlist CONJ [rrt_am; rrt_mal_ib; rrt_fre_ib; rrt_nullr; rrt_cok;
                      rrt_ea_bl]) in
  let rrt_m_am = CONJUNCT1 rrt_model_th
  and rrt_m_mal = CONJUNCT1 (CONJUNCT2 rrt_model_th)
  and rrt_m_fre = CONJUNCT2 (CONJUNCT2 rrt_model_th) in
  let rrt_old_mal = MATCH_MP ALLOC_IB_MALLOC_OLD (CONJ rrt_m_am rrt_m_mal) in
  let rrt_old_fre = MATCH_MP ALLOC_IB_FREE_OLD (CONJ rrt_m_am rrt_m_fre) in
  let () = rrt_reg "H46"
    (REWRITE_TAC[rrt_def "regions2"; rrt_def "heap_repr2"; rrt_def "live2"]
     THEN ACCEPT_TAC rrt_m_am) in
  let () = rrt_reg "H47"
    (REWRITE_TAC[rrt_def "regions2"; rrt_def "heap_repr2"; rrt_def "live2";
                 rrt_def "fm"; rrt_def "skh"] THEN
     ACCEPT_TAC rrt_old_mal) in
  let () = rrt_reg "H48"
    (REWRITE_TAC[rrt_def "regions2"; rrt_def "heap_repr2"; rrt_def "live2";
                 rrt_def "ff"; rrt_def "skh"] THEN
     ACCEPT_TAC rrt_old_fre) in

  (* ---- the blocks of the owned list apart from each other *)
  let rrt_ow_pw = hd (rrt_find_atoms
    ["PAIRWISE nonoverlapping (s2n_owned conn s)"]) in
  let rrt_ow_cfg = hd (rrt_find_atoms
    ["SND r = 0"; "(s2n_owned conn s)"; "552"]) in
  let rrt_pw_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; PAIRWISE; ALL;
                              s2n_fp_blk] rrt_ow_pw in
  let rrt_pw_cs = CONJUNCTS rrt_pw_u in
  let rrt_cfgow_u = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL;
                                 s2n_fp_blk] rrt_ow_cfg in
  let rrt_norm_own th =
    REWRITE_RULE[rrt_ini_ne0; rrt_sec_ne0; ARITH_RULE `~(952 = 0)`;
      ARITH_RULE `952 = 0 <=> F`; ARITH_RULE `4280 = 0 <=> F`;
      ARITH_RULE `552 = 0 <=> F`; ARITH_RULE `0 = 0 <=> T`; COND_CLAUSES] th in
  let rrt_pw_find a b =
    find (fun th ->
      let s = rrt_pflat (concl th) in
      let pos x =
        let n = String.length x and m = String.length s in
        let rec go k = if k + n > m then -1
                       else if String.sub s k n = x then k else go (k+1) in
        go 0 in
      let i = pos a and j = pos b in
      i >= 0 && j > i) rrt_pw_cs in
  let rrt_nov_conn_ini = rrt_norm_own (el 2 rrt_pw_cs) in
  let rrt_nov_conn_sec = rrt_norm_own (el 3 rrt_pw_cs) in
  let rrt_nov_conn_cfg = rrt_norm_own (el 0 (CONJUNCTS rrt_cfgow_u)) in
  let rrt_nov_ini_cfg = rrt_norm_own (el 3 (CONJUNCTS rrt_cfgow_u)) in
  let rrt_nov_sec_cfg = rrt_norm_own (el 4 (CONJUNCTS rrt_cfgow_u)) in

  (* ---- the database of the facts nonoverlapping A B and contained A B   *)
  (* between the regions of the call, by name                              *)
  let rrt_db : (string*string, thm) Hashtbl.t = Hashtbl.create 400 in
  let rrt_symt th = CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM) th in
  let rrt_db_add a b th =
    let want = rrt_nov_tm a b in
    if not (aconv (concl th) want) then
      failwith (Printf.sprintf "rrt_db_add %s %s" a b);
    Hashtbl.replace rrt_db (a,b) th;
    Hashtbl.replace rrt_db (b,a) (rrt_symt th) in
  let rrt_cont_th : (string*(string*thm)) list ref = ref [] in
  let rrt_cont_add child parent tac =
    let th = rrt_prove rrt_asl (rrt_cont_tm child parent) tac in
    rrt_cont_th := (child,(parent,th)) :: !rrt_cont_th in

  (* the fixed regions of the environment against each other *)
  let rrt_fx_atoms =
    filter (fun th -> rrt_has_head "nonoverlapping" th) rrt_nat in
  let rrt_nov_atom (a:term) (b:term) : thm =
    try find (fun th -> let (x,y) = (rand(rator(concl th)),rand(concl th)) in
                        aconv x a && aconv y b) rrt_fx_atoms
    with Failure _ ->
      CONV_RULE (REWR_CONV S2N_HSL_NONOV_SYM)
        (find (fun th -> let (x,y) = (rand(rator(concl th)),rand(concl th)) in
                         aconv x b && aconv y a) rrt_fx_atoms) in
  let () = List.iter (fun (a,b) ->
      rrt_db_add a b (rrt_nov_atom (rrt_reg_of a) (rrt_reg_of b)))
    ["T","K"; "T","I"; "T","E"; "K","I"; "K","E"; "I","E";
     "T","IMG"; "T","DATA"; "T","X"; "K","IMG"; "K","DATA"; "K","X";
     "I","IMG"; "I","DATA"; "I","X"; "E","IMG"; "E","DATA"; "E","X"] in

  (* the stack window of the function against the fixed regions, and the   *)
  (* stack words of the call inside it                                     *)
  let rrt_stack_atom = hd (rrt_find_atoms
    ["word_sub stackpointer (word (sk + 130832))"; "APPEND"; "blocked,4"]) in
  let rrt_stack_cs =
    CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL] rrt_stack_atom) in
  let rrt_cbw_le =
    CONJ (snd(find (fun (_,th) -> concl th = `256 <= cbw`) rrt_asl))
         (snd(find (fun (_,th) -> concl th = `cbw <= 120000`) rrt_asl)) in
  let rrt_skle = rrt_sk_th in
  let () = rrt_cont_add "Wc" "WF"
    (REWRITE_TAC[rrt_def "sp2"; rrt_def "skh"] THEN
     MATCH_MP_TAC S2N_RRS_WIN_CONT THEN
     MP_TAC rrt_cbw_le THEN MP_TAC rrt_skle THEN ARITH_TAC) in
  let () = rrt_cont_add "R" "WF"
    (REWRITE_TAC[rrt_def "rt"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN
     MP_TAC rrt_skle THEN ARITH_TAC) in
  let () = rrt_cont_add "Z" "WF"
    (REWRITE_TAC[rrt_def "ssl2"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT1 THEN
     MP_TAC rrt_skle THEN ARITH_TAC) in
  let () = List.iter (fun (n,i) -> rrt_db_add "WF" n (el i rrt_stack_cs))
    ["IMG",1; "DATA",2; "X",3; "T",4; "K",5; "I",7; "E",8] in

  (* the heap blocks of the call against the fixed regions *)
  let rrt_mem_cfgv = rrt_prove rrt_asl
    `MEM ((cfgp:int64),552) (live (h:H):(int64#num)list)`
    (REWRITE_TAC[rrt_def "cfgp"] THEN ACCEPT_TAC rrt_mem_cfg) in
  let rrt_bi_own = REWRITE_RULE[rrt_BI2; COND_CLAUSES; SND;
                                ARITH_RULE `~(1 = 0)`]
    (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
      (find (fun th -> rrt_has_sub "word 1672" (rrt_pflat (concl th)))
        (filter (fun th -> rrt_has_sub "bit 0" (rrt_pflat (concl th)))
                rrt_ow_cs))) in
  let rrt_bi16k = hd (rrt_find_atoms ["16384 <="; "1680"]) in
  let rrt_bi_mem = rrt_prove rrt_asl
   `~((bdata:int64) = word 0)
    ==> MEM (bdata,val (bsize:int32)) (live (h:H):(int64#num)list)`
   (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(val (read (memory :> bytes32 (word_add conn (word 1680))) s) = 0)`
     ASSUME_TAC THENL
     [MP_TAC (MP rrt_bi16k (ASSUME
        `~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`))
      THEN ARITH_TAC;
      MP_TAC rrt_bi_own THEN ASM_REWRITE_TAC[]]) in
  let rrt_allY = [
   "T", rrt_atom_c `ALL (nonoverlapping (tlsb,36)) (regions:(int64#num)list)`;
   "K", rrt_atom_c `ALL (nonoverlapping (ka,kl)) (regions:(int64#num)list)`;
   "I", rrt_atom_c `ALL (nonoverlapping (io,iol)) (regions:(int64#num)list)`;
   "E", rrt_atom_c `ALL (nonoverlapping (eloc,4)) (regions:(int64#num)list)`;
   "X", rrt_atom_c `ALL (nonoverlapping (ea,el)) (regions:(int64#num)list)`;
   "IMG", rrt_atom_c
     `ALL (nonoverlapping (word pc,846976)) (regions:(int64#num)list)`;
   "DATA", rrt_atom_c
     `ALL (nonoverlapping (word (pc + 1016080),205832))
          (regions:(int64#num)list)`;
   "WF", el 9 rrt_stack_cs;
   "N0", rrt_nullr] in
  let () = List.iter (fun (hn,mem) ->
    List.iter (fun (yn,all_th) ->
      rrt_db_add hn yn (rrt_live_apart mem all_th)) rrt_allY)
    ["C",rrt_mem_conn; "P",rrt_p_mem; "F",rrt_mem_cfgv] in
  let () = List.iter (fun (yn,all_th) ->
    let th = rrt_prove rrt_asl (rrt_nov_tm "BI" yn)
      (ASM_CASES_TAC `(bdata:int64) = word 0` THENL
        [FIRST_ASSUM(fun th0 ->
           REWRITE_TAC[th0; COND_CLAUSES; S2N_RRT_NOV_ZERO]);
         FIRST_ASSUM(fun th1 -> REWRITE_TAC[th1; COND_CLAUSES] THEN
           ACCEPT_TAC (rrt_live_apart (MP rrt_bi_mem th1) all_th))]) in
    rrt_db_add "BI" yn th) rrt_allY in

  (* the heap blocks against each other (the owned list is pairwise apart) *)
  let () = rrt_db_add "C" "P" (rrt_prove rrt_asl (rrt_nov_tm "C" "P")
    (DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC rrt_nov_conn_ini; ACCEPT_TAC rrt_nov_conn_sec])
      rrt_p_cases)) in
  let () = rrt_db_add "C" "F" (rrt_prove rrt_asl (rrt_nov_tm "C" "F")
    (REWRITE_TAC[rrt_def "cfgp"] THEN ACCEPT_TAC rrt_nov_conn_cfg)) in
  let () = rrt_db_add "P" "F" (rrt_prove rrt_asl (rrt_nov_tm "P" "F")
    (REWRITE_TAC[rrt_def "cfgp"] THEN
     DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC rrt_nov_ini_cfg; ACCEPT_TAC rrt_nov_sec_cfg])
      rrt_p_cases)) in
  let rrt_own_simp th =
    REWRITE_RULE[rrt_BI2; COND_CLAUSES; SND; ARITH_RULE `~(1 = 0)`;
                 rrt_ini_ne0; rrt_sec_ne0]
      (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) th) in
  let rrt_pw_bi_conn = rrt_own_simp (el 5 rrt_pw_cs) in
  let rrt_pw_ini_bi = rrt_own_simp (rrt_pw_find "word 168" "word 1672") in
  let rrt_pw_sec_bi = rrt_own_simp (rrt_pw_find "word 176" "word 1672") in
  let rrt_cf_bi = rrt_own_simp (el 6 (CONJUNCTS rrt_cfgow_u)) in
  let () = rrt_db_add "BI" "C" (rrt_prove rrt_asl (rrt_nov_tm "BI" "C")
    (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN
     ACCEPT_TAC (rrt_symt rrt_pw_bi_conn))) in
  let () = rrt_db_add "BI" "P" (rrt_prove rrt_asl (rrt_nov_tm "BI" "P")
    (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN
     DISJ_CASES_THEN (fun th -> SUBST1_TAC th THEN
       FIRST [ACCEPT_TAC (rrt_symt rrt_pw_ini_bi);
              ACCEPT_TAC (rrt_symt rrt_pw_sec_bi)]) rrt_p_cases)) in
  let () = rrt_db_add "BI" "F" (rrt_prove rrt_asl (rrt_nov_tm "BI" "F")
    (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"; rrt_def "cfgp"] THEN
     ASM_CASES_TAC
      `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0` THENL
      [FIRST_ASSUM(fun th0 ->
         REWRITE_TAC[th0; COND_CLAUSES; S2N_RRT_NOV_ZERO]);
       FIRST_ASSUM(fun th1 ->
         let bsz_ne = rrt_prove rrt_asl
          `~(val (read (memory :> bytes32 (word_add conn (word 1680))) s) =
             0)` (MP_TAC (MP rrt_bi16k th1) THEN ARITH_TAC) in
         let cf = REWRITE_RULE[th1; COND_CLAUSES; bsz_ne] rrt_cf_bi in
         REWRITE_TAC[th1; COND_CLAUSES] THEN ACCEPT_TAC cf)])) in

  (* the stack words of the function (rt, ssl2) and of the call (sp2) *)
  let rrt_sk112 = rrt_prove rrt_asl `112 <= val (stackpointer:int64)`
    (MP_TAC rrt_skle THEN ARITH_TAC) in
  let () = rrt_db_add "R" "Z" (rrt_prove rrt_asl (rrt_nov_tm "R" "Z")
    (REWRITE_TAC[rrt_def "rt"; rrt_def "ssl2"] THEN
     MATCH_MP_TAC S2N_RRT_NOV_RZ THEN ACCEPT_TAC rrt_sk112)) in
  let rrt_in_sp2 j n = rrt_prove rrt_asl
    (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,
       mk_pair(mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                               `stackpointer:int64`),
                       mk_comb(`word:num->int64`,mk_small_numeral j)),
               mk_small_numeral n)), `(sp2:int64),112`))
    (REWRITE_TAC[rrt_def "sp2"] THEN MATCH_MP_TAC S2N_RRS_WIN_CONT3 THEN
     CONJ_TAC THENL [ARITH_TAC; CONJ_TAC THENL [ARITH_TAC;
                                                ACCEPT_TAC rrt_sk112]]) in
  let rrt_wcb = rrt_prove rrt_asl
    `sk + 4368 + cbw + 112 <= val (stackpointer:int64)`
    (MP_TAC rrt_cbw_le THEN MP_TAC rrt_skle THEN ARITH_TAC) in
  let rrt_vsub112 = MP (SPECL [`stackpointer:int64`; `112`] S2N_RRS_VAL_SUB)
                       rrt_sk112 in
  let rrt_sp2_nov = rrt_prove rrt_asl
   `nonoverlapping ((sp2:int64),112)
      (word_sub sp2 (word (skh + 4368 + cbw)),skh + 4368 + cbw)`
   (REWRITE_TAC[rrt_def "sp2"; rrt_def "skh"] THEN
    MATCH_MP_TAC S2N_RRS_NOV_ADJ THEN
    REWRITE_TAC[rrt_vsub112] THEN
    MP_TAC rrt_wcb THEN MP_TAC (ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC) in
  let rrt_RinSp2 = rrt_in_sp2 37 1 in
  let rrt_ZinSp2 = rrt_in_sp2 36 4 in
  let () = rrt_db_add "R" "Wc" (rrt_prove rrt_asl (rrt_nov_tm "R" "Wc")
    (REWRITE_TAC[rrt_def "rt"] THEN MATCH_MP_TAC S2N_RRS_NOV_VIA THEN
     MAP_EVERY EXISTS_TAC [`sp2:int64`; `112`] THEN CONJ_TAC THENL
      [ACCEPT_TAC rrt_sp2_nov;
       REWRITE_TAC[rrt_def "sp2"] THEN
       ACCEPT_TAC (REWRITE_RULE[rrt_def "sp2"] rrt_RinSp2)])) in
  let () = rrt_db_add "Z" "Wc" (rrt_prove rrt_asl (rrt_nov_tm "Z" "Wc")
    (REWRITE_TAC[rrt_def "ssl2"] THEN MATCH_MP_TAC S2N_RRS_NOV_VIA THEN
     MAP_EVERY EXISTS_TAC [`sp2:int64`; `112`] THEN CONJ_TAC THENL
      [ACCEPT_TAC rrt_sp2_nov;
       REWRITE_TAC[rrt_def "sp2"] THEN
       ACCEPT_TAC (REWRITE_RULE[rrt_def "sp2"] rrt_ZinSp2)])) in

  (* the data of the stuffer in is inside the block of buffer_in *)
  let () = rrt_cont_add "D" "BI"
   (REWRITE_TAC[rrt_def "idata"; rrt_def "isize"; rrt_def "bdata";
                rrt_def "bsize"] THEN
    DISJ_CASES_THEN2
     (fun th0 -> REWRITE_TAC[th0] THEN MP_TAC (MP rrt_shape_in th0) THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; S2N_RRT_CONT_ZERO])
     (fun th1 ->
        let ind_eq = CONJUNCT1 th1 and le_th = CONJUNCT2 th1 in
        ASM_CASES_TAC
         `read (memory :> bytes64 (word_add conn (word 1672))) s = word 0`
        THENL
         [MP_TAC (MP rrt_shape_bd (ASSUME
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
     rrt_ind_th) in

  (* the page at 0 against the stack window; the statics are in the data   *)
  let () = rrt_db_add "WF" "N0"
    (MATCH_MP S2N_RRS_NOV_SUB
      (CONJ (el 0 rrt_stack_cs)
        (MP (SPECL [`word 0:int64`; `1`; `4096`] S2N_RRS_CONT_PREFIX)
            (EQT_ELIM(NUM_REDUCE_CONV `1 <= 4096`))))) in
  let () = rrt_cont_th :=
    ("CS",("DATA",rrt_xf_cs)) :: ("RA",("DATA",rrt_xf_ra)) ::
    ("CC",("DATA",rrt_xf_c)) :: !rrt_cont_th in

  (* the fact nonoverlapping A B for any two names: from the database, or  *)
  (* from the parent of a region that is contained in another              *)
  let rec rrt_nov_get (a:string) (b:string) : thm =
    try Hashtbl.find rrt_db (a,b) with Not_found ->
    let th =
      (try
         let (pa,ca) = List.assoc a !rrt_cont_th in
         let base = rrt_nov_get pa b in
         MATCH_MP S2N_RRS_NOV_VIA (CONJ base ca)
       with Not_found ->
         (try
            let (pb,cb) = List.assoc b !rrt_cont_th in
            let base = rrt_nov_get a pb in
            MATCH_MP S2N_RRS_NOV_SUB (CONJ base cb)
          with Not_found ->
            failwith (Printf.sprintf "rrt_nov_get %s %s: no fact" a b))) in
    Hashtbl.replace rrt_db (a,b) th; th in
  let rrt_nov_goal_tac : tactic = fun (asl,w) ->
    let (x,y) = (rand(rator w),rand w) in
    ACCEPT_TAC (rrt_nov_get (rrt_name_of x) (rrt_name_of y)) (asl,w) in
  let rrt_pairs_tac =
    REWRITE_TAC[PAIRWISE; ALL; ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    rrt_nov_goal_tac in
  let () = List.iter (fun n -> rrt_reg n rrt_pairs_tac)
    ["H38"; "H39"; "H40"; "H44"; "H45"] in
  let () = List.iter (fun n -> rrt_reg n rrt_nov_goal_tac)
    ["H41"; "H42"; "H43"] in

  (* the regions of the call against the carved list of the allocator *)
  let rrt_allsub y_all cont = MATCH_MP S2N_RRS_ALL_SUB (CONJ y_all cont) in
  let rrt_carves_apart (all_th:thm) : thm =
    let y = rand(rator(concl all_th)) in
    let (c,k) = dest_pair (rand y) in
    MP (SPECL [rrt_bl_tm; `regions:(int64#num)list`; c; k]
               S2N_HSEE_CARVES_APART)
       (end_itlist CONJ [rrt_nullr; rrt_cok; all_th]) in
  let rrt_all_of_name n =
    try assoc n rrt_allY with Failure _ ->
    (match n with
       "Wc" | "R" | "Z" ->
         rrt_allsub (assoc "WF" rrt_allY) (snd(List.assoc n !rrt_cont_th))
     | "CS" | "RA" | "CC" ->
         rrt_allsub (assoc "DATA" rrt_allY) (snd(List.assoc n !rrt_cont_th))
     | _ -> failwith ("rrt_all_of_name " ^ n)) in
  let rrt_mem_in_bl (b:term) (bn:term) : thm =
    prove(mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                          mk_pair(b,bn)), rrt_bl_tm),
          REWRITE_TAC[MEM; PAIR_EQ]) in
  let rrt_block_apart n =
    let (b,bn) = dest_pair (rrt_reg_of n) in
    MP (SPECL [rrt_bl_tm; `regions:(int64#num)list`; b; bn]
               S2N_HSEE_CARVES_BLOCK)
       (end_itlist CONJ [rrt_nullr; rrt_cok; rrt_mem_in_bl b bn]) in
  let rrt_reg2_of n =
    match n with
      "C" | "P" | "F" -> rrt_block_apart n
    | _ -> rrt_carves_apart (rrt_all_of_name n) in
  let rrt_all_goal_tac : tactic = fun (asl,w) ->
    let x = rand(rand(rator w)) in
    ACCEPT_TAC (rrt_reg2_of (rrt_name_of x)) (asl,w) in
  let rrt_reg2_tac =
    REWRITE_TAC[rrt_def "regions2"; ALLPAIRS] THEN REPEAT CONJ_TAC THEN
    rrt_all_goal_tac in
  let () = rrt_reg "H64" rrt_reg2_tac in
  let () = rrt_reg "H65" rrt_reg2_tac in
  let () = rrt_reg "P100"
    (REWRITE_TAC[rrt_def "cont"] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC[S2N_RRT_ALL_TRUE]) in

  (* the carved representation of the heap *)
  let rrt_neq a b na nb =
    MP (SPECL [fst(dest_pair (rrt_reg_of a)); na;
               fst(dest_pair (rrt_reg_of b)); nb] S2N_RRT_NOV_NEQ)
       (end_itlist CONJ
         [rrt_nov_get a b;
          EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(na,`0`))));
          EQT_ELIM(NUM_REDUCE_CONV (mk_neg(mk_eq(nb,`0`))))]) in
  let rrt_pw_distinct = rrt_prove rrt_asl
   `PAIRWISE (\x y. ~(x = y))
      (MAP FST ([conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
                 (p:int64),s2n_crypto_parameters_size]:(int64#num)list))`
   (REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (rrt_neq "C" "F" `4280` `552`);
      ACCEPT_TAC (rrt_neq "C" "P" `4280` `952`);
      ACCEPT_TAC (rrt_neq "F" "P" `552` `952`)]) in
  let rrt_p98 = rrt_prove rrt_asl
   `s2n_hsee_carves_repr (heap_repr:H->armstate->bool)
      (live:H->(int64#num)list)
      [conn,s2n_connection_size; (cfgp:int64),s2n_config_size;
       (p:int64),s2n_crypto_parameters_size] (h:H) s`
   (MP_TAC (SPECL [rrt_bl_tm; `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `h:H`; `s:armstate`]
                  S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL [ACCEPT_TAC rrt_pw_distinct; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [ACCEPT_TAC rrt_hr; ALL_TAC] THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC rrt_mem_conn; ACCEPT_TAC rrt_mem_cfgv;
      ACCEPT_TAC rrt_p_mem]) in
  let () = rrt_reg "P99"
    (REWRITE_TAC[rrt_def "heap_repr2"] THEN ACCEPT_TAC rrt_p98) in

  (* the block of buffer_in is apart from the other three, and the live    *)
  (* blocks of the carved model                                            *)
  let rrt_bd_nowrap = hd (rrt_find_atoms
    ["val (read (memory :> bytes64 (word_add conn (word 1672))) s) + \
      val (read (memory :> bytes32 (word_add conn (word 1680))) s) < \
      2 EXP 64"]) in
  let rrt_bsz_ne0 = rrt_prove rrt_asl
    `~((bdata:int64) = word 0) ==> ~(val (bsize:int32) = 0)`
   (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN DISCH_TAC THEN
    MP_TAC (MP rrt_bi16k (ASSUME
      `~(read (memory :> bytes64 (word_add conn (word 1672))) s = word 0)`))
    THEN ARITH_TAC) in
  let rrt_bdne_all = rrt_prove rrt_asl
   `~((bdata:int64) = word 0)
    ==> ~(bdata = conn) /\ ~(bdata = (cfgp:int64)) /\ ~(bdata = (p:int64))`
   (DISCH_THEN(fun th1 ->
      let ne_if = rrt_prove rrt_asl
       `~((if (bdata:int64) = word 0 then 0 else val (bsize:int32)) = 0)`
       (REWRITE_TAC[th1; COND_CLAUSES] THEN ACCEPT_TAC (MP rrt_bsz_ne0 th1)) in
      let n3 a =
        MP (SPECL [fst(dest_pair (rrt_reg_of "BI"));
                   snd(dest_pair (rrt_reg_of "BI"));
                   fst(dest_pair (rrt_reg_of a));
                   snd(dest_pair (rrt_reg_of a))] S2N_RRT_NOV_NEQ)
           (end_itlist CONJ
             [rrt_nov_get "BI" a; ne_if;
              EQT_ELIM(NUM_REDUCE_CONV
                (mk_neg(mk_eq(snd(dest_pair (rrt_reg_of a)),`0`))))]) in
      CONJ_TAC THENL [ACCEPT_TAC (n3 "C");
                      CONJ_TAC THENL [ACCEPT_TAC (n3 "F");
                                      ACCEPT_TAC (n3 "P")]])) in
  let rrt_h58a = rrt_prove rrt_asl
   `~((bdata:int64) = word 0)
    ==> MEM (bdata,val (ball:int32)) (live (h:H):(int64#num)list)`
   (REWRITE_TAC[rrt_def "bdata"; rrt_def "ball"] THEN
    ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 rrt_BI1m))) in
  let rrt_h58b = rrt_prove rrt_asl
   `~((bdata:int64) = word 0) ==> val (bsize:int32) <= val (ball:int32)`
   (REWRITE_TAC[rrt_def "bsize"; rrt_def "ball"] THEN DISCH_TAC THEN
    ACCEPT_TAC (CONJUNCT1 rrt_BI1m)) in
  let rrt_h58c = rrt_prove rrt_asl
   `~((bdata:int64) = word 0) ==> val bdata + val (bsize:int32) < 2 EXP 64`
   (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN DISCH_TAC THEN
    ACCEPT_TAC rrt_bd_nowrap) in
  let rrt_bi16kv = rrt_prove rrt_asl
   `~((bdata:int64) = word 0) ==> 16384 <= val (bsize:int32)`
   (REWRITE_TAC[rrt_def "bdata"; rrt_def "bsize"] THEN ACCEPT_TAC rrt_bi16k) in
  let rrt_h58d = rrt_prove rrt_asl
   `~((bdata:int64) = word 0) ==> 5 <= val (bsize:int32)`
   (DISCH_TAC THEN MP_TAC (MP rrt_bsz_ne0 (ASSUME
      `~((bdata:int64) = word 0)`)) THEN
    MP_TAC (MP rrt_bi16kv (ASSUME `~((bdata:int64) = word 0)`)) THEN
    ARITH_TAC) in
  let rrt_len_le_v = rrt_prove rrt_asl `val (len:int16) <= 16384`
    (ASM_REWRITE_TAC[] THEN ACCEPT_TAC rrt_len_le) in
  let rrt_h58e = rrt_prove rrt_asl
   `~((bdata:int64) = word 0) ==> val (len:int16) <= val (bsize:int32)`
   (DISCH_TAC THEN MP_TAC rrt_len_le_v THEN
    MP_TAC (MP rrt_bi16kv (ASSUME `~((bdata:int64) = word 0)`)) THEN
    ARITH_TAC) in
  let () = rrt_reg "H59"
    (DISCH_THEN(fun th1 ->
       let ne3 = MP rrt_bdne_all th1 in
       let facts = [MP rrt_h58a th1; MP rrt_h58b th1; MP rrt_h58c th1;
                    MP rrt_h58d th1; MP rrt_h58e th1;
                    CONJUNCT1 ne3; CONJUNCT1 (CONJUNCT2 ne3);
                    CONJUNCT2 (CONJUNCT2 ne3)] in
       REWRITE_TAC[rrt_def "live2"; S2N_HSEE_CARVES_LIVE; MAP; FST; MEM;
                   DE_MORGAN_THM] THEN
       REPEAT CONJ_TAC THEN FIRST (map ACCEPT_TAC facts))) in

  (* ---- the facts SIDE of the state *)
  let rrt_live_region (mem_th:thm) (p:term) (n:term) : thm =
    MP (SPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       p; n] S2N_RIO_LIVE_REGION)
       (end_itlist CONJ [rrt_am; rrt_hr; mem_th]) in
  let () = rrt_reg "S0" (ACCEPT_TAC rrt_cok) in
  let () = rrt_reg "S1"
    (ACCEPT_TAC (rrt_live_region rrt_mem_conn `conn:int64` `4280`)) in
  let () = rrt_reg "S2"
    (ACCEPT_TAC (rrt_live_region rrt_p_mem `p:int64` `952`)) in
  let () = rrt_reg "S3"
    (REWRITE_TAC[rrt_def "seqp"; s2n_record_parse_peer_gcc13_O2] THEN
     COND_CASES_TAC THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     CONV_TAC NUM_REDUCE_CONV) in
  let () = rrt_reg "S4"
    (REWRITE_TAC[rrt_def "mac"; s2n_record_parse_peer_gcc13_O2] THEN
     COND_CASES_TAC THEN MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN
     CONV_TAC NUM_REDUCE_CONV) in
  let () = rrt_reg "S5" (ACCEPT_TAC rrt_mem_conn) in
  let () = rrt_reg "S6" (ACCEPT_TAC rrt_mem_cfgv) in
  let () = rrt_reg "S7" (ACCEPT_TAC rrt_p_mem) in

  let () = rrt_reg "S8"
    (CONV_TAC(rrt_unfold rrt_defs) THEN ACCEPT_TAC rrt_len_rest) in
  let () = rrt_reg "S9"
    (CONV_TAC(rrt_unfold rrt_defs) THEN ACCEPT_TAC rrt_hbub) in

  (* ---- the digest contracts at the decoder sum, and the AEAD contracts *)
  let rrt_md_th = hd (rrt_find_atoms ["evp_md_ctx_md_contract"; "3072"]) in
  let rrt_sz_th = hd (rrt_find_atoms ["evp_md_ctx_size_contract"; "3072"]) in
  let rrt_fin_th = hd (rrt_find_atoms ["evp_digestfinal_ex_contract";
                                       "3072"]) in
  let rrt_xof_th = hd (rrt_find_atoms ["evp_digestfinalxof_contract";
                                       "3072"]) in
  let rrt_cpy_th = hd (rrt_find_atoms ["evp_md_ctx_copy_ex_contract";
                                       "3072"]) in
  let rrt_upd_th = hd (rrt_find_atoms ["evp_digestupdate_contract";
                                       "3072"]) in
  let rrt_ko_tie = prove
   (`!m1 m2. (mo:num->K) m1 = mo m2 ==> (INL (mo m1):K+L) = INL (mo m2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let rrt_coarse lem th = MATCH_MP lem (CONJ rrt_ko_tie th) in
  let rrt_h13_facts =
   [rrt_md_th; rrt_sz_th; rrt_coarse S2N_RRT_MD_FINAL_KO rrt_fin_th;
    rrt_coarse S2N_RRT_MD_XOF_KO rrt_xof_th;
    rrt_coarse S2N_RRT_MD_COPY_KO rrt_cpy_th;
    rrt_coarse S2N_RRT_MD_UPDATE_KO rrt_upd_th] in
  let () = rrt_reg "H13"
    (REWRITE_TAC[rrt_def "mdf"; rrt_def "szf"; rrt_def "fnf"; rrt_def "xff";
                 rrt_def "cpf"; rrt_def "duf"; rrt_def "sk3"; rrt_def "ko"]
     THEN
     DISCH_THEN(fun th ->
       REWRITE_TAC[th; COND_CLAUSES] THEN
       REPEAT CONJ_TAC THENL
        ((map ACCEPT_TAC rrt_h13_facts) @
         [ARITH_TAC; ACCEPT_TAC (MP rrt_xf_apv th)]))) in
  let rrt_open_th = hd (rrt_find_atoms ["evp_aead_ctx_open_contract";
                                        "3072"]) in
  let rrt_ko_tie2 = prove
   (`!m1 m2. (ao:num->L) m1 = ao m2 ==> (INR (ao m1):K+L) = INR (ao m2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let rrt_open_ko = MATCH_MP S2N_RRT_AEAD_OPEN_KO (CONJ rrt_ko_tie2
                                                        rrt_open_th) in
  let rrt_sk64 = EQT_ELIM(NUM_REDUCE_CONV `3072 + 64 <= 4096`) in
  let rrt_gcm = MATCH_MP S2N_RRT_AEAD_AESGCM (CONJ rrt_open_ko rrt_sk64) in
  let rrt_cha = MATCH_MP S2N_RRT_AEAD_CHACHA (CONJ rrt_open_ko rrt_sk64) in
  let () = rrt_reg "H14"
    (REWRITE_TAC[rrt_def "opf"; rrt_def "ko"] THEN
     DISCH_THEN(fun th ->
       let xf = MP rrt_xf_ctx th in
       REWRITE_TAC[th; COND_CLAUSES] THEN
       REPEAT CONJ_TAC THENL
        [DISJ_CASES_THEN (fun d -> REWRITE_TAC[d] THEN
           FIRST [MATCH_ACCEPT_TAC rrt_gcm; MATCH_ACCEPT_TAC rrt_cha])
           (CONJUNCT1 xf);
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 xf));
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 xf)));
         ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 xf))));
         ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 xf))))])) in

  (* ---- every conjunct: by its tactic, or from the facts of the head     *)
  (* invariant after the ghosts are expanded                               *)
  let rrt_generic (c:term) : thm =
    try find (fun th -> aconv (concl th) c) rrt_xfl
    with Failure _ ->
      let th_eq = rrt_unfold rrt_defs c in
      let e = rand(concl th_eq) in
      let th_e =
        if rrt_is_refl e then REFL (lhand e)
        else
          try find (fun th -> aconv (concl th) e) (rrt_all @ map snd rrt_asl)
          with Failure _ -> EQT_ELIM (REWRITE_CONV[PAIR] e) in
      EQ_MP (SYM th_eq) th_e in
  let rrt_leaf (n:string) (c:term) : thm =
    try
      (match (try Some (List.assoc n !rrt_tacs) with Not_found -> None) with
         Some tac ->
           (try rrt_prove rrt_asl c tac with Failure _ ->
            (* the tactic of another conjunct: a position that has moved *)
            (try rrt_generic c with Failure _ ->
             tryfind (fun (_,tac) -> rrt_prove rrt_asl c tac) !rrt_tacs))
       | None ->
           (try rrt_generic c with Failure _ ->
            tryfind (fun (_,tac) -> rrt_prove rrt_asl c tac) !rrt_tacs))
    with Failure m -> failwith ("rrt_ant_leaves " ^ n ^ ": " ^ m) in
  let hyp_leaves = List.mapi (fun i c -> (Printf.sprintf "H%d" i,c))
                             rrt_hyp_cs in
  let pre_leaves = List.mapi (fun i c -> (Printf.sprintf "P%d" i,c))
                             rrt_pre_cs in
  let side_leaves = List.mapi (fun i c -> (Printf.sprintf "S%d" i,c))
                              (conjuncts rrt_side_tm) in
  map (fun (n,c) -> (c,rrt_leaf n c))
      (hyp_leaves @ side_leaves @ pre_leaves);;

(* ------------------------------------------------------------------------- *)
(* The tactic: choose the witnesses of the extra facts, prove the conjuncts, *)
(* and close the goal conjunct by conjunct.                                  *)
(* ------------------------------------------------------------------------- *)

let rrt_ant_vars = fst(strip_forall S2N_RRT_ANT_STMT);;
let rrt_he_vars = fst(strip_forall S2N_RRT_HEAD_EXTRA_STMT);;

let rrt_ant_tac : tactic =
  MAP_EVERY X_GEN_TAC rrt_ant_vars THEN
  DISCH_THEN(fun ant ->
    let he = MP (SPECL rrt_he_vars S2N_RRT_HEAD_EXTRA) ant in
    let rec choose th vs = match vs with
        [] -> ASSUME_TAC th
      | v::rest -> X_CHOOSE_THEN v (fun th' -> choose th' rest) th in
    MAP_EVERY ASSUME_TAC (CONJUNCTS ant) THEN
    choose he rrt_ws THEN
    (fun (asl,w) ->
      let leaves = rrt_ant_leaves asl in
      (MAP_EVERY EXISTS_TAC rrt_ws THEN REPEAT CONJ_TAC THEN
       (fun (asl',w') ->
          ACCEPT_TAC (snd(find (fun (c,_) -> aconv c w') leaves))
                     (asl',w'))) (asl,w)));;

let S2N_RRT_ANT = prove(S2N_RRT_ANT_STMT, rrt_ant_tac);;
