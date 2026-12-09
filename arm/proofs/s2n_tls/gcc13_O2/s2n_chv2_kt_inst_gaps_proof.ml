(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_KT_INST_GAPS of s2n_chv2_kt_inst_gaps_spec.ml from the new   *)
(* conjuncts of the invariant (D1b-x): the last conjunct of s2n_cfg_ok (the  *)
(* ECC preferences of the policy have at most four curves), and the last two *)
(* conjuncts of s2n_int_fresh (the count of the signature schemes of the     *)
(* client, the byte at 1412, is at most 128; the last byte of the server     *)
(* name, at 2383, is 0). The tactics that introduce the invariant at the     *)
(* entry of the handler are copies of those of the extraction of the ghosts  *)
(* (s2n_hsl_ch_ghosts_proof.ml), so that this file loads in seconds.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_gaps_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The tactics that introduce the invariant and the ghost equations.         *)
(* ------------------------------------------------------------------------- *)

(* introduce the hypotheses without splitting disjunctions *)
let S2N_KT_G_STRIP_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_KT_G_INTRO2 defs =
  REPEAT GEN_TAC THEN
  REWRITE_TAC([S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
               s2n_srv_env_stack] @ defs) THEN
  S2N_KT_G_STRIP_TAC;;

(* normalise the assumptions with the scalar ghost equations read C s = v   *)
let s2n_kt_g_scalar_gh th =
  let c = concl th in
  is_eq c &&
  (let l,r = dest_eq c in
   is_var r && not(free_in r l) &&
   (match l with
      Comb(Comb(Const("read",_),_),sv) -> sv = `s:armstate`
    | _ -> false));;

let S2N_KT_G_GHNORM_TAC : tactic =
  fun (asl,w) ->
    let done_ = ref [] in
    let rec step (asl,w) =
      let eqs = filter (fun (_,th) -> s2n_kt_g_scalar_gh th) asl in
      let pend = filter (fun v -> not(mem v !done_))
                   (map (fun (_,th) -> rand(concl th)) eqs) in
      let ready (_,th) =
        let v = rand(concl th) in
        not(mem v !done_) &&
        forall (fun u -> u = v || not(mem u pend)) (frees(lhand(concl th))) in
      match filter ready eqs with
        [] -> ALL_TAC (asl,w)
      | (_,th)::_ ->
          let v = rand(concl th) in
          done_ := v :: !done_;
          (FIRST_X_ASSUM(fun t -> if concl t = concl th
                                  then SUBST_ALL_TAC t THEN ASSUME_TAC t
                                  else NO_TAC) THEN
           (fun g -> step g)) (asl,w) in
    step (asl,w);;

(* resolve the guard ~(conn = word 0) of the assumptions *)
let S2N_KT_G_RESOLVE_CONN : tactic =
  FIRST_ASSUM(fun cth ->
    if concl cth = `~((conn:int64) = word 0)` then
      RULE_ASSUM_TAC(fun th ->
        match concl th with
          Comb(Comb(Const("==>",_),p),_) when p = concl cth -> MP th cth
        | _ -> th)
    else NO_TAC);;



let S2N_KT_G_START defs =
  S2N_KT_G_INTRO2 defs THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_KT_G_RESOLVE_CONN THEN S2N_KT_G_GHNORM_TAC;;

(* ------------------------------------------------------------------------- *)
(* Reads of a byte of the connection as bytes of its contents.               *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_G_VAL_BYTE8 = prove
 (`!(a:int64) s. val(read (memory :> bytes8 a) s) =
                 read (memory :> bytes(a,1)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_KT_G_BYTES_SUB = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (n:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + n <= nn
     ==> read (memory :> bytes(word_add a (word k),n)) s =
         s2n_elp_bytes_gcc13_O2 d k n`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (nn - k) n = n` SUBST1_TAC THENL
   [UNDISCH_TAC `k + n <= nn` THEN ARITH_TAC; REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The three facts.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_GAPS_TAC =
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  s2n_srv_int_core; s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [(* the curves of the policy *)
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th = `s2n_pol_ecc_le4 conn s` then
      MP_TAC(REWRITE_RULE[s2n_pol_ecc_le4; s2n_pol_ep; s2n_policy_of;
                          LET_DEF; LET_END_DEF] th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if is_imp(concl th) &&
                            lhand(concl th) = `~(eccp:int64 = word 0)` then
      MP_TAC(CONJUNCT1(MP th (ASSUME `~(eccp:int64 = word 0)`))) else NO_TAC)
    THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    (* the count of the signature schemes *)
    FIRST_ASSUM(fun th -> if concl th = `val (read (memory :> bytes8
        (word_add conn (word 1412))) s) <= 128` then MP_TAC th
        else NO_TAC) THEN
    REWRITE_TAC[S2N_KT_G_VAL_BYTE8] THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `1412`; `1`; `s:armstate`]
      S2N_KT_G_BYTES_SUB) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    (* the last byte of the server name *)
    FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes8
        (word_add conn (word (2128 + 255)))) s = word 0` then MP_TAC th
        else NO_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
    REWRITE_TAC[S2N_KT_G_VAL_BYTE8; VAL_WORD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `2383`; `1`; `s:armstate`]
      S2N_KT_G_BYTES_SUB) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];;

let S2N_KT_INST_GAPS =
  let th = prove(S2N_KT_INST_GAPS_STMT, S2N_KT_INST_GAPS_TAC) in
  fun () -> th;;
