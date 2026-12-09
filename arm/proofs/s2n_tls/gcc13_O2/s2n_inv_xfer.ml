(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* TRANSFER OF THE PARTS OF THE INVARIANT TO A STATE THAT AGREES OUTSIDE     *)
(* THE WINDOW OF THE WRAPPER.                                                *)
(*                                                                           *)
(* For a part P with an agreement lemma (the read set R of P: s2n_agree R s  *)
(* s' ==> (P s' <=> P s)) and a classification lemma (facts ==> s2n_zc ..    *)
(* R: the regions of R are in the zone), s2n_xf_build makes the lemma        *)
(*     zf /\ agreeW /\ facts /\ P s ==> P s'                                 *)
(* and S2N_XFER_TAC applies such a lemma to a goal P args s', finding its    *)
(* hypotheses among the assumptions. The table of the parts (s2n_xf_table)   *)
(* is registered at the end of the lemmas; the lemmas that are not           *)
(* instances (the flag of the fields, the ties, the pending input as an      *)
(* equation, the state of handshake.io) are stated by hand. The tactics at   *)
(* the end are those that the proofs of the obligations of the wrapper and   *)
(* of the blindness lemmas of the write pass share.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone2_ch.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone2_hashes.ml";;

let xf_flat_imps tm =
  let rec go tm acc =
    if is_imp tm then
      let (a,c) = dest_imp tm in go c (acc @ conjuncts a)
    else (acc,tm) in
  go tm [];;

let xf_dest_agree tm =
  match tm with
    Comb(Comb(Comb(Const("s2n_agree",_),r),s),s') -> (r,s,s')
  | _ -> failwith "xf_dest_agree";;

let xf_is_agree tm = try ignore(xf_dest_agree tm); true with Failure _ ->
  false;;

let xf_rename_apart suffix th =
  let (vs0,_) = strip_forall (concl th) in
  let vs = map (fun v -> let (n,t) = dest_var v in mk_var(n ^ suffix,t)) vs0 in
  SPECL vs th;;

let rec xf_prove_from facts tm =
  if is_conj tm then
    let (l,r) = dest_conj tm in
    CONJ (xf_prove_from facts l) (xf_prove_from facts r)
  else
    try find (fun th -> aconv (concl th) tm) facts
    with Failure _ -> failwith ("xf_prove_from: " ^ string_of_term tm);;

let s2n_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q,use_eq) =
    (match acon with
       Comb(Comb(Const("=",_),l),rr) -> (l,rr,true)
     | _ -> (acon, last aants, false)) in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_zf" (zargs @ [w]) in
  let agw = list_mk_icomb "s2n_negw_agree" [w; s; s'] in
  let ant = list_mk_conj ([zf; agw] @ zants1 @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agw_th = el 1 facts in
  let zca = ISPECL (zargs @ [w; r; s; s']) S2N_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th agw_th)) in
  let eq_th = MP a ag_th in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

(* apply a transfer lemma to the goal  P args s' : the instance is found by *)
(* matching the conclusion with the goal, the hypotheses by matching them    *)
(* with the facts of the assumptions                                         *)
let xf_is_pat v =
  let (n,_) = dest_var v in
  String.length n > 2 && String.sub n (String.length n - 2) 2 = "_p";;

let s2n_xfer_thm (asl:(string*thm)list) (xf:thm) (w:term) : thm =
  let th0 = xf_rename_apart "_p" xf in
  let (_,con) = dest_imp (concl th0) in
  let lcs = freesl (w :: map (fun (_,th) -> concl th) asl) in
  let inst0 = term_match lcs con w in
  let th1 = INSTANTIATE_ALL inst0 th0 in
  let facts = List.concat (map (fun (_,th) -> CONJUNCTS th) asl) in
  let rec fill th =
    let (ant,_) = dest_imp (concl th) in
    let hs = conjuncts ant in
    match filter (fun h -> exists xf_is_pat (frees h)) hs with
      [] -> MP th (xf_prove_from facts ant)
    | h::_ ->
        let (inst,_) =
          tryfind (fun f -> (term_match lcs h (concl f), f)) facts in
        fill (INSTANTIATE_ALL inst th) in
  fill th1;;

let S2N_XFER_TAC (xf:thm) : tactic =
  fun (asl,w) -> ACCEPT_TAC (s2n_xfer_thm asl xf w) (asl,w);;

(* the ties of the callbacks' region *)
let S2N_AGREE_TIE = prove
 (`!(io:int64) (iol:num) (f:num->byte list) (x:byte list) (s:armstate)
    (s':armstate).
     s2n_agree (s2n_fpl_io io iol) s s'
     ==> (f (read (memory :> bytes(io,iol)) s') = x <=>
          f (read (memory :> bytes(io,iol)) s) = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_fpl_io; S2N_AGREE_CONS; S2N_AGREE_NIL]
    THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the pending input is a function of its read set *)
let S2N_AGREE_PENDING_IN_EQ = prove
 (`!(conn:int64) (rest:byte list) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pending_in conn s) s s'
     ==> (s2n_srv_pending_in conn s' = rest <=>
          s2n_srv_pending_in conn s = rest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_AGREE_PENDING_IN) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* the change_cipher_spec byte in flight: the read set of the callee is the  *)
(* one of io_sending with the message [1]                                    *)
let S2N_ZC_FPL_IO_CCS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s /\ s2n_srv_io_ccs conn s
     ==> s2n_zc pc ka kl io iol conn live h
           (s2n_fpl_io_sending conn [word 1] s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_io_ccs] THEN
  MATCH_ACCEPT_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
    `iol:num`; `conn:int64`; `live:H->(int64#num)list`; `h:H`; `cfg:tls_cfg`;
    `ms:(byte list)list`; `s:armstate`; `[word 1:byte]`]
    S2N_ZC_FPL_IO_SENDING));;

(* the flag of the fields: srv -> drv *)
let S2N_XF_FIELDS_IN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (W:(int64#num)list) (tr:tls_ev list) (s:armstate) (s':armstate).
     s2n_zf pc ka kl io iol conn live h W /\ s2n_negw_agree W s s' /\
     read (memory :> bytes8
       (word_add conn (word s2n_connection__negotiate_in_use))) s' = word 1 /\
     s2n_srv_fields conn tr s
     ==> s2n_srv_fields_in conn tr s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_fields_nf (conn:int64)) (s:armstate) s'`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                   `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                   `W:(int64#num)list`;
                   `s2n_fpl_fields_nf (conn:int64)`; `s:armstate`;
                   `s':armstate`] S2N_ZC_AGREE) THEN
    ASM_REWRITE_TAC[S2N_ZC_FPL_FIELDS_NF];
    MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s:armstate`;
                  `s':armstate`] S2N_FIELDS_FLIP_IN) THEN
    ASM_REWRITE_TAC[]]);;

(* the flag of the fields: drv -> srv *)
let S2N_XF_FIELDS_OUT = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (W:(int64#num)list) (tr:tls_ev list) (s:armstate) (s':armstate).
     s2n_zf pc ka kl io iol conn live h W /\ s2n_negw_agree W s s' /\
     read (memory :> bytes8
       (word_add conn (word s2n_connection__negotiate_in_use))) s' = word 0 /\
     s2n_srv_fields_in conn tr s
     ==> s2n_srv_fields conn tr s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_fields_nf (conn:int64)) (s:armstate) s'`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                   `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                   `W:(int64#num)list`;
                   `s2n_fpl_fields_nf (conn:int64)`; `s:armstate`;
                   `s':armstate`] S2N_ZC_AGREE) THEN
    ASM_REWRITE_TAC[S2N_ZC_FPL_FIELDS_NF];
    MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s:armstate`;
                  `s':armstate`] S2N_FIELDS_FLIP_OUT) THEN
    ASM_REWRITE_TAC[]]);;

(* the table of the transfer lemmas, by the head of the part *)
let s2n_xf_table : (string * thm) list ref = ref [];;

let s2n_xf_add name alem zlem =
  s2n_xf_table := (name, s2n_xf_build alem zlem) :: !s2n_xf_table;;

let s2n_xf_add_thm name th = s2n_xf_table := (name, th) :: !s2n_xf_table;;

let S2N_XFER_ANY_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_XFER_ANY_TAC: head") in
    let xf = (try assoc name !s2n_xf_table
              with Failure _ ->
                failwith ("S2N_XFER_ANY_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

(* registration *)
let () = List.iter (fun (n,a,z) -> s2n_xf_add n a z)
 ["s2n_srv_env", S2N_AGREE_ENV, S2N_ZC_FPL_ENV;
  "s2n_srv_in_rel", S2N_AGREE_IN_REL, S2N_ZC_FPL_PENDING_IN;
  "s2n_srv_cb", S2N_AGREE_CB, S2N_ZC_FPL_CB;
  "s2n_cfg_rel", S2N_AGREE_CFG_REL, S2N_ZC_FPL_CFG_REL;
  "s2n_cfg_ok", S2N_AGREE_CFG_OK, S2N_ZC_FPL_CFG_OK;
  "s2n_srv_pos_ok", S2N_AGREE_POS_OK, S2N_ZC_FPL_POS;
  "s2n_srv_in_status", S2N_AGREE_IN_STATUS, S2N_ZC_FPL_IN_STATUS;
  "s2n_srv_fl_pos", S2N_AGREE_FL_POS, S2N_ZC_FPL_POS;
  "s2n_srv_io_ro", S2N_AGREE_IO_RO, S2N_ZC_FPL_IO_RO;
  "s2n_srv_out", S2N_AGREE_OUT, S2N_ZC_FPL_OUT;
  "s2n_rel_rec", S2N_AGREE_REL_REC, S2N_ZC_FPL_REL_REC;
  "s2n_int_bufs", S2N_AGREE_BUFS, S2N_ZC_FPL_BUFS6;
  "s2n_int_sid", S2N_AGREE_SID, S2N_ZC_FPL_SID;
  "s2n_int_misc", S2N_AGREE_MISC, S2N_ZC_FPL_MISC;
  "s2n_int_secrets", S2N_AGREE_SECRETS, S2N_ZC_FPL_SECRETS;
  "s2n_int_choice", S2N_AGREE_CHOICE, S2N_ZC_FPL_CHOICE;
  "s2n_int_aead", S2N_AGREE_AEAD, S2N_ZC_FPL_AEAD;
  "s2n_int_kex", S2N_AGREE_KEX, S2N_ZC_FPL_KEX;
  "s2n_int_hio", S2N_AGREE_HIO, S2N_ZC_FPL_HIO;
  "s2n_int_suite", S2N_AGREE_SUITE, S2N_ZC_FPL_SUITE;
  "s2n_int_scheme", S2N_AGREE_SCHEME, S2N_ZC_FPL_SCHEME;
  "s2n_int_out", S2N_AGREE_INT_OUT, S2N_ZC_FPL_INT_OUT;
  "s2n_int_map", S2N_AGREE_MAP, S2N_ZC_FPL_MAP;
  "s2n_srv_heap", S2N_AGREE_HEAP, S2N_ZC_FPL_HEAP;
  "s2n_rel_keys", S2N_AGREE_REL_KEYS, S2N_ZC_FPL_REL_KEYS;
  "s2n_srv_hs_in", S2N_AGREE_HS_IN, S2N_ZC_FPL_HS_IN;
  "s2n_srv_io_sending", S2N_AGREE_IO_SENDING, S2N_ZC_FPL_IO_SENDING;
  "s2n_srv_io_ccs", S2N_AGREE_IO_CCS, S2N_ZC_FPL_IO_CCS;
  "s2n_int_fresh", S2N_AGREE_FRESH, S2N_ZC_FPL_FRESH;
  "s2n_int_heap", S2N_AGREE_HEAP_INT, S2N_ZC_FPL_HEAP_INT;
  "s2n_int_ch", S2N_AGREE_CH, S2N_ZC_FPL_CH;
  "s2n_int_hashes", S2N_AGREE_HASHES, S2N_ZC_FPL_HASHES];;

let () = s2n_xf_add_thm "s2n_srv_fields_in" S2N_XF_FIELDS_IN;;
let () = s2n_xf_add_thm "s2n_srv_fields" S2N_XF_FIELDS_OUT;;

(* the ties and the pending input are equations: no head to look up *)
let S2N_XF_TIE = s2n_xf_build S2N_AGREE_TIE S2N_ZC_FPL_IO;;
let S2N_XF_PENDING_IN_EQ =
  s2n_xf_build S2N_AGREE_PENDING_IN_EQ S2N_ZC_FPL_PENDING_IN;;

(* the state of handshake.io: by cases on the message in flight *)
let S2N_XF_IO_STATE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (W:(int64#num)list) cfg ms (fl:tls_ev list) (hb:byte list) (s:armstate)
    (s':armstate).
     s2n_zf pc ka kl io iol conn live h W /\ s2n_negw_agree W s s' /\
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s /\ s2n_srv_io_state conn fl hb s
     ==> s2n_srv_io_state conn fl hb s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_srv_io_state] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `s2n_srv_hs_in (conn:int64) (hb:byte list) (s:armstate)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_io_state"
            with Failure _ -> false)
        then ACCEPT_TAC(MP (CONJUNCT1(REWRITE_RULE[s2n_srv_io_state] th))
                           (ASSUME `fl:tls_ev list = []`))
        else NO_TAC);
      ALL_TAC] THEN
    S2N_XFER_TAC(assoc "s2n_srv_hs_in" !s2n_xf_table);
    X_GEN_TAC `m:byte list` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s2n_srv_io_sending (conn:int64) (m:byte list) (s:armstate)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_io_state"
            with Failure _ -> false)
        then ACCEPT_TAC(MP (SPEC `m:byte list`
                              (CONJUNCT2(REWRITE_RULE[s2n_srv_io_state] th)))
                           (ASSUME `fl:tls_ev list = [EvMsg F m]`))
        else NO_TAC);
      ALL_TAC] THEN
    S2N_XFER_TAC(assoc "s2n_srv_io_sending" !s2n_xf_table)]);;

let () = s2n_xf_add_thm "s2n_srv_io_state" S2N_XF_IO_STATE;;

(* tactics shared by the proofs of the obligations and of the blindness
   lemmas *)

let negw_fl_unfold head defs : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head head th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE defs th))
    else NO_TAC);;

(* a goal A ==> Q s' with the assumption A ==> Q s: the fact Q s *)
let negw_fl_imp_tac : tactic =
  DISCH_TAC THEN
  (fun (asl,w) ->
     let a1 = snd(hd asl) in
     let hw = fst(strip_comb w) in
     let imp_th = snd(find (fun (_,th) ->
         let c = concl th in
         is_imp c && aconv (lhand c) (concl a1) &&
         fst(strip_comb(rand c)) = hw) asl) in
     ASSUME_TAC (MP imp_th a1) (asl,w));;

(* ~(conn = word 0): the geometry of the environment (S2N_NEGW_GEOM_OF_ENV)  *)
(* has it; the heap variable is h or h'                                      *)
let negw_fl_nonnull_tac (hv:term) : tactic =
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL (map (fun v -> if v = negw_V "h" then hv else v) wr_vs
                   @ [`s:armstate`]) S2N_NEGW_GEOM_OF_ENV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
          else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[s2n_negw_geom] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;

let negw_fl_zf_tac : tactic =
  SUBGOAL_THEN
   `MEM (conn:int64,s2n_connection_size) ((live:H->(int64#num)list) (h:H))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_srv_heap" th
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th))
      else NO_TAC);
    ALL_TAC] THEN
  negw_fl_nonnull_tac (negw_V "h") THEN
  SUBGOAL_THEN
   `s2n_zf pc ka kl io iol conn (live:H->(int64#num)list) (h:H)
      (s2n_negw_win stackpointer conn tlsb eloc)` ASSUME_TAC THENL
   [MP_TAC(SPECL (wr_vs @ [`s:armstate`]) S2N_NEGW_ZONE_APART) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
          else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;
