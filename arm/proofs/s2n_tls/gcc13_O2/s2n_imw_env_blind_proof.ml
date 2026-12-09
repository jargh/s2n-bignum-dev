(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemmas S2N_IMW_ENV_BLIND_INV, _SINV, _BPOST and _ENV of     *)
(* s2n_negotiate_impl_write_spec.ml: the invariant of the driver (and its    *)
(* variants inside the write pass) holds at every state whose memory agrees  *)
(* with that of a state of the invariant outside the window of the callees   *)
(* of the write pass (the stack window of the call, the thread-local block,  *)
(* *blocked and errno). By the transfer lemmas of the parts of the           *)
(* invariant (s2n_inv_xfer.ml); the window is apart from the zone            *)
(* (S2N_NEGW_ZONE_APART2: the stack window of the callees is a part of the   *)
(* stack window of the environment).                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_xfer.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;

(* ======== the window of the callees of the write pass is apart from the
   zone ======== *)

(* a connection that is apart from the first page is not NULL *)
let S2N_NEGW_NONNULL_OF_NONOV = prove
 (`!(conn:int64).
     nonoverlapping (word 0:int64,4096) (conn,s2n_connection_size)
     ==> ~(conn = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`(word 0:int64,4096)`; `(word 0:int64,s2n_connection_size)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[SND] THEN ARITH_TAC];
    ASM_REWRITE_TAC[]]);;

(* the statement, from the one of S2N_IMW_ENV_BLIND_INV: the same variables *)
let S2N_NEGW_ZONE_APART2_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,con) = dest_imp body in
  let env = hd (conjuncts ant) in
  let w' = el 1 (snd(strip_comb con)) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let wv = `W':(int64#num)list` in
  let concl_ = vsubst [w',wv]
    `s2n_zf pc ka kl io iol conn (live:H->(int64#num)list) (h:H) W' /\
     ALL (\w. nonoverlapping w (conn:int64,s2n_connection_size)) W' /\
     ~(conn = word 0)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_NEGW_ZONE_APART2 = prove(S2N_NEGW_ZONE_APART2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_env_facts_tac THEN
  (SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
     ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
     MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `EX (contained (conn:int64,s2n_connection_size))
                    (regions:(int64#num)list)` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       `(conn:int64,s2n_connection_size)`] S2N_NEGW_LIVE_CONTAINED) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
                  (s2n_negw_known pc ka kl io iol)` ASSUME_TAC THENL
    [REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
     MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
     EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_NONNULL_OF_NONOV THEN
     MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
     EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_zf; ALL] THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    NO_TAC;
    MATCH_MP_TAC S2N_ZONE_APART_X THEN
    EXISTS_TAC `regions:(int64#num)list` THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
           negw_acc_tac;
           MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
           EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]]);;

(* the fields of the abstract state when the flag is as it was: the window   *)
(* is apart from the whole connection, so the flag byte is kept              *)
let S2N_XF_FIELDS_IN_SAME = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (W:(int64#num)list) (tr:tls_ev list) (s:armstate) (s':armstate).
     s2n_zf pc ka kl io iol conn live h W /\ s2n_negw_agree W s s' /\
     ALL (\w. nonoverlapping w (conn,s2n_connection_size)) W /\
     s2n_srv_fields_in conn tr s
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
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_agree [word_add (conn:int64)
                 (word s2n_connection__negotiate_in_use),1]
              (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN EXISTS_TAC `W:(int64#num)list` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        ACCEPT_TAC(REWRITE_RULE[s2n_negw_agree] th));
      MP_TAC(ISPECL [`W:(int64#num)list`;
        `[(conn:int64,s2n_connection_size)]`;
        `[word_add (conn:int64) (word s2n_connection__negotiate_in_use),1]`]
        S2N_ZONE_ALL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `ALL (\w. nonoverlapping w
           (conn:int64,s2n_connection_size)) (W:(int64#num)list)` THEN
          SPEC_TAC(`W:(int64#num)list`,`W:(int64#num)list`) THEN
          LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[ALL; EX; SND] THEN
          FIRST [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
                 CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
                 DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
                 CONV_TAC NUM_REDUCE_CONV]];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s:armstate`; `s':armstate`]
               S2N_AGREE_FIELDS_IN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_fpl_fields; S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_fpl_fields_nf; S2N_AGREE_CONS;
                                S2N_AGREE_NIL]) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* the transfer lemmas of the parts for the blindness lemmas: the fields of  *)
(* the abstract state without the flag change, the secrets of the driver and *)
(* the pending input in the form of the handlers                             *)
let s2n_xf_table_b : (string * thm) list ref = ref [];;

let () =
  s2n_xf_table_b :=
    ("s2n_srv_fields_in", S2N_XF_FIELDS_IN_SAME) ::
    ("s2n_drv_secrets",
     s2n_xf_build S2N_AGREE_DRV_SECRETS S2N_ZC_FPL_SECRETS) ::
    ("s2n_srv_pending_in_h",
     s2n_xf_build S2N_AGREE_PENDING_IN_H S2N_ZC_FPL_PENDING_IN) ::
    filter (fun (n,_) -> not(n = "s2n_srv_fields_in")) !s2n_xf_table;;

let S2N_XFER_ANY_B_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_XFER_ANY_B_TAC: head") in
    let xf = (try assoc name !s2n_xf_table_b
              with Failure _ ->
                failwith ("S2N_XFER_ANY_B_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;

(* the goals of the blindness lemmas *)
let blind_goal_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_XFER_TAC S2N_XF_TIE;
    S2N_XFER_TAC S2N_XF_PENDING_IN_EQ;
    S2N_XFER_ANY_B_TAC;
    negw_fl_imp_tac THEN S2N_XFER_ANY_B_TAC];;

(* the preface: the agreement outside the window as s2n_negw_agree, the      *)
(* window apart from the zone and from the connection (the proof of the      *)
(* connection being a live block is the argument)                            *)
let blind_pre_tac (mem_tac:tactic) : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,w) ->
     let args = snd(strip_comb w) in
     let w' = el 1 args and s = el 2 args in
     let sv' = `s':armstate` in
     let agr = list_mk_icomb "s2n_negw_agree" [w'; s; sv'] in
     (REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC sv' THEN DISCH_TAC THEN
      (SUBGOAL_THEN agr ASSUME_TAC THENL
        [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC;
         ALL_TAC]) THEN
      mem_tac THEN
      MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(fun th ->
            if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
            else NO_TAC);
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        STRIP_TAC]) (asl,w));;

let blind_mem_tac : tactic =
  SUBGOAL_THEN
   `MEM (conn:int64,s2n_connection_size) ((live:H->(int64#num)list) (h:H))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_srv_heap" th
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th))
      else NO_TAC);
    ALL_TAC];;

(* the invariant of the drivers *)
let S2N_IMW_ENV_BLIND_INV_PROVED = prove(S2N_IMW_ENV_BLIND_INV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_drv_inv" [s2n_drv_inv] THEN
  negw_fl_unfold "s2n_drv_core" [s2n_drv_core] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_drv_int_core" [s2n_drv_int_core] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,libs2n_tls_size; blocked:int64,4;
                    eloc:int64,4] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core] THEN
  REPEAT CONJ_TAC THEN blind_goal_tac);;

(* the other forms of the invariant: inside a handler, the postcondition of *)
(* the blocked outcome, the environment                                      *)

let blind_tac (asm_unfolds:(string * thm list) list) (goal_defs:thm list)
    : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY (map (fun (hd_,defs) -> negw_fl_unfold hd_ defs) asm_unfolds) THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,libs2n_tls_size; blocked:int64,4;
                    eloc:int64,4] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC goal_defs THEN
  REPEAT CONJ_TAC THEN blind_goal_tac;;

let S2N_IMW_ENV_BLIND_SINV_PROVED = prove(S2N_IMW_ENV_BLIND_SINV_STMT,
  blind_tac
   [("s2n_srv_inv_send_in",[s2n_srv_inv_send_in]);
    ("s2n_srv_mem_in",[s2n_srv_mem_in]);
    ("s2n_srv_int_core",[s2n_srv_int_core])]
   [s2n_srv_inv_send_in; s2n_srv_mem_in; s2n_srv_int_core]);;

let S2N_IMW_ENV_BLIND_BPOST_PROVED = prove(S2N_IMW_ENV_BLIND_BPOST_STMT,
  blind_tac
   [("s2n_imw_bpost",[s2n_imw_bpost]);
    ("s2n_drv_mem",[s2n_drv_mem]);
    ("s2n_srv_int2",[s2n_srv_int2]);
    ("s2n_srv_int_core",[s2n_srv_int_core])]
   [s2n_imw_bpost; s2n_drv_mem; s2n_srv_int2; s2n_srv_int_core]);;

(* the environment of the image: the data of the image is apart from the    *)
(* window and from all the regions of the iteration                          *)
let S2N_ALL_NONOV_FLIP = prove
 (`!(l:(int64#num)list) (x:int64#num).
     ALL (nonoverlapping x) l ==> ALL (\w. nonoverlapping w x) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMW_ENV_BLIND_ENV_PROVED = prove(S2N_IMW_ENV_BLIND_ENV_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  negw_env_facts_tac THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_env pc) (s:armstate) (s':armstate)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN
    EXISTS_TAC `APPEND [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                        tlsb:int64,libs2n_tls_size; blocked:int64,4;
                        ka:int64,kl; io:int64,iol; eloc:int64,4]
                       (regions:(int64#num)list)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_fpl_env; ALL_APPEND; ALL] THEN
      REPEAT CONJ_TAC THEN
      FIRST [negw_acc_tac;
             MP_TAC(ISPECL [`regions:(int64#num)list`;
               `(word(pc + libs2n_data):int64,libs2n_data_size)`]
               S2N_ALL_NONOV_FLIP) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s:armstate`; `s':armstate`] S2N_AGREE_ENV) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env" th then
      MP_TAC th THEN CONV_TAC TAUT else NO_TAC));;
