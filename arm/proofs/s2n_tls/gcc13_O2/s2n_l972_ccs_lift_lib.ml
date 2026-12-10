(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR A               *)
(* change_cipher_spec RECORD OF THE SERVER (the case B of s2n_l972_cases.ml):*)
(* THE TACTICS OF THE LIFT OF THE GLUE S2N_L972CC_GLUE                       *)
(* (s2n_l972_ccs_glue_spec.ml) TO THE INVARIANT OF THE DRIVERS.              *)
(*                                                                           *)
(* The glue theorem says what the calls of the tail do relative to the       *)
(* theorems of their callees, for the facts of the state that it has as      *)
(* hypotheses. The lift (s2n_l972_ccs_lift.ml) instantiates it at the ghost  *)
(* values of the entry state and has two goals:                              *)
(*                                                                           *)
(*  - ENTRY: the hypotheses and the precondition of the glue from the        *)
(*    invariant at the entry (the record is in flight: the entry of the      *)
(*    table at the position of the message number is the state 14,           *)
(*    SERVER_CHANGE_CIPHER_SPEC, so that the secrets of the type 0 are       *)
(*    derived and the key schedule has no keys; the blocks of the            *)
(*    connection are carved out of the model of the allocator; the key       *)
(*    schedule contract has the instance of the server key schedule for no   *)
(*    keys);                                                                 *)
(*  - AFTER: the postcondition and the frame of the lemma from those of the  *)
(*    glue: the invariant at the state in which the record is absorbed into  *)
(*    the trace (s2n_imw_done), whose parts are, from the blindness lemmas   *)
(*    of the regions of the tail (S2N_L972CC_BLIND, S2N_L972_KBLIND0_CFG),   *)
(*    those of the entry state for the same ghost state, and the parts that  *)
(*    the tail writes (out and handshake.io wiped, the message number        *)
(*    advanced) from the postcondition of the glue.                          *)
(*                                                                           *)
(* This file has the lemmas and the tactics. The helpers copied from the     *)
(* lifts of the other cases (the carving of the six blocks, the closers of   *)
(* the disjointness of regions and of the kept predicates, the facts of      *)
(* the invariant at the entry) have the prefixes l972cc_, l972ccx_ and       *)
(* S2N_L972CC_ here.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_glue_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_blind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ent_class_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_cases.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_after.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate_impl"; "s2n_connection__out"; "s2n_connection__out__alloced";
   "s2n_connection__handshake__io"; "s2n_connection__handshake__io__alloced";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine"];;

(* ------------------------------------------------------------------------- *)
(* Helpers copied from the lifts of the other cases of the tail.             *)
(* ------------------------------------------------------------------------- *)

let l972cc_blocks_list =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

(* the carve lemma for the six blocks of the tail: the five blocks of     *)
(* S2N_HFR_CARVE and the blob of out                                       *)
let l972cc_blk_sizes = hfr_blk_sizes @ [`osz:num`];;

let l972cc_blk_ptrs = hfr_blk_ptrs @ [`obdata:int64`];;

let l972cc_blk_list6 =
  mk_list(map2 (fun p n -> mk_pair(p,n)) l972cc_blk_ptrs l972cc_blk_sizes,
          `:int64#num`);;

let S2N_L972CC_CARVE_STMT =
  let vs,body = strip_forall S2N_HFR_CARVE_STMT in
  let ant,conc = dest_imp body in
  let sub = subst [l972cc_blk_list6, hfr_blk_list] in
  let n = length vs in
  let v1,v2 = chop_list (n - 2) vs in
  let vs' = v1 @ [`obdata:int64`; `osz:num`] @ v2 in
  let pw =
    mk_comb(mk_comb(`PAIRWISE:(int64#num->int64#num->bool)->
                              (int64#num)list->bool`,
    `nonoverlapping:int64#num->int64#num->bool`), l972cc_blk_list6) in
  let ant' = mk_conj(mk_conj(mk_conj(sub ant,
    `MEM (obdata:int64,osz:num) ((live:H->(int64#num)list) h)`),
    `22 <= osz`), pw) in
  let cs = conjuncts (sub conc) in
  let carved = sub (list_mk_icomb "s2n_hsee_carves"
    [hfr_blk_list; `regions:(int64#num)list`]) in
  let mkall = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `nonoverlapping (obdata:int64,osz:num)`), carved) in
  let ex6 = `EX (contained (obdata:int64,osz:num)) (regions:(int64#num)list)`
    in
  let c1,c2 = chop_list 14 cs in
  let cs' = c1 @ [mkall] @ c2 @ [ex6] in
  list_mk_forall(vs', mk_imp(ant', list_mk_conj cs'));;

let S2N_L972CC_NOV_NE = prove
 (`!c cn b bn. 0 < cn /\ 0 < bn /\ nonoverlapping (c:int64,cn) (b,bn)
               ==> ~(c = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `nonoverlapping (b:int64,cn) (b,bn)` THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_ARITH_TAC);;

let l972cc_carve_env =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`];;

let l972cc_carve_pairs =
  let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
  pairs (zip l972cc_blk_ptrs l972cc_blk_sizes);;

let l972cc_blk_nov (b,bn) =
  MP_TAC(SPECL [l972cc_blk_list6; `regions:(int64#num)list`; b; bn]
          S2N_HSEE_CARVES_BLOCK) THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];;

let S2N_L972CC_CARVE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the facts of each live block *)
  MAP_EVERY (fun (b,bn) ->
    MP_TAC(SPECL (l972cc_carve_env @ [`h:H`; `s:armstate`; b; bn])
                 ALLOC_IB_LIVE_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC) (zip l972cc_blk_ptrs l972cc_blk_sizes) THEN
  (* the blocks are apart (hypothesis), hence different *)
  (FIRST_X_ASSUM(fun th ->
     if hfr_is_app "PAIRWISE" (concl th) then
       MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[PAIRWISE; ALL] th))
     else NO_TAC)) THEN
  MAP_EVERY (fun ((c,cn),(b,bn)) ->
    MP_TAC(SPECL [c; cn; b; bn] S2N_L972CC_NOV_NE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_neg(mk_eq(c,b)) then
        ASSUME_TAC(MATCH_MP S2N_HFR_NE_SYM th) else NO_TAC)) l972cc_carve_pairs
          THEN
  SUBGOAL_THEN
   (subst [l972cc_blk_list6,`bl:(int64#num)list`] `s2n_hsee_carves_ok bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [l972cc_blk_list6,`bl:(int64#num)list`]
      `ALL (nonoverlapping (ea:int64,el:num)) bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL ([l972cc_blk_list6; `f:int64`; `g:int64`; `ea:int64`; `el:num`;
                 `ev:num`; `sk:num`; `regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`])
         S2N_HSEE_CARVES_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   ([ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972cc_blk_list6; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ALL]];
    MP_TAC(SPECL [l972cc_blk_list6; `regions:(int64#num)list`]
            S2N_HSEE_CARVES_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `a:int64`; `l:num`]
            S2N_HFR_EX_BOUND) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972cc_blk_list6; `regions:(int64#num)list`; `word 0:int64`;
                  `1`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972cc_blk_list6; `regions:(int64#num)list`; `ea:int64`;
                  `el:num`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[]] @
    map l972cc_blk_nov (zip l972cc_blk_ptrs l972cc_blk_sizes) @
   [REWRITE_TAC[PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[]] @
    [REWRITE_TAC[GSYM VAL_EQ_0] THEN
     FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `0 < val (config:int64)`)) THEN ARITH_TAC] @
    map (fun _ -> ASM_REWRITE_TAC[]) (1--7));;

let S2N_L972CC_CARVE = prove(S2N_L972CC_CARVE_STMT, S2N_L972CC_CARVE_TAC);;

let l972cc_intro_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC `gS:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]);;

let l972cc_env_unfold_tac =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

let l972cc_ghost_pairs =
  hfr_ghost_pairs @
  [`obdata:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__out)))`;
   `ohwm:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__high_water_mark)))`;
   `ofl:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__out__alloced)))`;
   `osize:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__blob__size)))`];;

let l972cc_ghost_tac : tactic =
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) l972cc_ghost_pairs;;

let l972cc_blocks =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

let l972cc_carve_regions =
  list_mk_icomb "s2n_hsee_carves" [l972cc_blocks; `regions:(int64#num)list`];;

let l972cc_carve_repr =
  list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; l972cc_blocks];;

let l972cc_carve_live =
  list_mk_icomb "s2n_hsee_carves_live"
    [`live:H->(int64#num)list`; l972cc_blocks];;

let l972cc_inv_defs =
  [s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core;
   s2n_srv_io_state; s2n_srv_io_sending; s2n_srv_io_ro; s2n_srv_fl_pos;
   s2n_srv_pos_ok; s2n_srv_in_status; s2n_srv_in_rel; s2n_srv_pending_in;
   s2n_cfg_rel; ALL] @ hfr_inv_defs;;

let l972cc_facts_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let inv = snd (find (fun (_,th) -> hsl_is_app "s2n_drv_inv" th) asl) in
    let th1 = REWRITE_RULE l972cc_inv_defs inv in
    let th2 = REWRITE_RULE (geqs @ [WORD_ADD_0]) th1 in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th2) (asl,w);;

let S2N_L972CC_SLOT_WIN = prove
 (`!(sp:int64) k sk. 8 <= k /\ k <= 128 /\ sk <= 24576
     ==> nonoverlapping (word_sub sp (word k),8)
           (word_sub (word_sub sp (word 96)) (word (sk + 2080)), sk + 2048)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let l972ccx_blk_inst = l972cc_blocks_list;;

let S2N_L972CC_SUBSUB = prove
 (`!(sp:int64) a b. word_sub (word_sub sp (word a)) (word b) =
                   word_sub sp (word (a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB; WORD_ADD] THEN CONV_TAC
    WORD_RULE);;

let l972ccx_big_win = `(word_sub stackpointer (word (sk + 130960)),sk +
  130960):int64#num`;;

(* a window below the stack pointer with numeral offsets nested *)
let rec l972ccx_is_stackwin (x:term) =
  x = `stackpointer:int64` ||
  (match x with
     Comb(Comb(Const("word_sub",_),y),Comb(Const("word",_),_)) ->
       l972ccx_is_stackwin y
   | _ -> false);;

let l972ccx_container (a:term) : (term * tactic) =
  if (match a with
        Comb(Comb(Const(",",_),(Comb(Comb(Const("word_sub",_),y),_) as w)),_)
          ->
          l972ccx_is_stackwin y && w <> `word_sub stackpointer (word (sk +
            130960)):int64`
      | _ -> false) then
    (l972ccx_big_win,
     REWRITE_TAC[S2N_L972CC_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_win_small then
    (hfr_win_big,
     MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
  else if a = hfr_w01 then
    (hfr_w4096, MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC)
  else if a = hfr_cs_prf then
    (hfr_data,
     MATCH_MP_TAC CONTAINED_TRANS THEN
     MAP_EVERY EXISTS_TAC [`cs:int64`; `104`] THEN CONJ_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THEN ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if (match a with
       Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),spv),
             Comb(Const("word",_),d))),_) -> spv = `sp:int64` && is_numeral d
     | _ -> false) then
    (`(word_sub sp (word (sk + 1888)),sk + 1888):int64#num`,
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_ksw then
    (hfr_win_big,
     REWRITE_TAC[S2N_HFR_SUB_SUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN THEN REPEAT CONJ_TAC THENL
      [ARITH_TAC;
       FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `2080 <= n`)) THEN
       ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if a <> hfr_data && (match a with
       Comb(Comb(Const(",",_),Comb(Const("word",_),
         Comb(Comb(Const("+",_),pcv),c))),_) -> pcv = `pc:num` && is_numeral c
     | _ -> false) then
    (hfr_data,
     MATCH_MP_TAC S2N_HFR_CONT_PCDATA THEN REPEAT CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_iodata_hwm then (hfr_iodata_blk, hfr_cont_leaf)
  else if a = `(obdata:int64,val(ohwm:int32))` then
    (`(obdata:int64,val(osize:int32))`, hfr_cont_leaf)
  else if a = hfr_cs104 || a = hfr_ra24 || a = hfr_ciph104 then
    (hfr_data, FIRST_ASSUM ACCEPT_TAC)
  else
    let (b,l) = dest_pair a in
    let base = (match b with
        Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
          when is_numeral k -> x
      | _ -> b) in
    (try
      let sz = (try assoc base hfr_blk_sz
                with Failure _ -> assoc base !hfr_blk_extra) in
      (mk_pair(base,sz), hfr_cont_leaf)
     with Failure _ -> (a, MATCH_ACCEPT_TAC CONTAINED_REFL));;

let rec l972ccx_nov_close : tactic =
  fun (asl,w) ->
    let (f,b) = dest_comb w in
    let a = rand f in
    (FIRST
      [FIRST_ASSUM ACCEPT_TAC;
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC);
       hfr_samebase;
       (MATCH_MP_TAC S2N_L972CC_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
        MATCH_MP_TAC S2N_L972CC_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (fun g ->
          let (ca,ta) = l972ccx_container a and (cb,tb) = l972ccx_container b
            in
          if ca = a && cb = b then failwith "l972x_nov_close" else
          let (ba,la) = dest_pair ca and (bb,lb) = dest_pair cb in
          (MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
           MAP_EVERY EXISTS_TAC [ba; la; bb; lb] THEN
           REPEAT CONJ_TAC THENL
            [FIRST [FIRST_ASSUM ACCEPT_TAC;
                    (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                     FIRST_ASSUM ACCEPT_TAC);
                    l972ccx_nov_close];
             ta; tb]) g);
       NONOVERLAPPING_TAC]) (asl,w);;

let rec l972ccx_all_carves_for (a:term) : tactic =
  let (ba,la) = dest_pair a in
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (if la = `0` then MATCH_ACCEPT_TAC S2N_HFR_ALL_EMPTY else NO_TAC);
    (MP_TAC(SPECL [l972ccx_blk_inst; `regions:(int64#num)list`; ba; la]
             S2N_HSEE_CARVES_APART) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (fun g ->
       let (cb,tb) = l972ccx_container a in
       if cb = a then failwith "l972x_all_carves_for" else
       let (bb,lb) = dest_pair cb in
       (MATCH_MP_TAC S2N_HFR_ALL_CONT THEN
        MAP_EVERY EXISTS_TAC [bb; lb] THEN CONJ_TAC THENL
         [tb; l972ccx_all_carves_for cb]) g)];;

let l972ccx_all_carves_close : tactic =
  fun (asl,w) ->
    let (f,l) = dest_comb w in
    let a = rand (rand f) in
    l972ccx_all_carves_for a (asl,w);;

let l972ccx_nov_one : tactic =
  fun (asl,w) ->
    if hfr_is_app "ALL" w then l972ccx_all_carves_close (asl,w)
    else l972ccx_nov_close (asl,w);;

(* the goals ALL (nonoverlapping x) l, ALLPAIRS, and the lists of regions *)

let l972ccx_nov_all : tactic =
  REWRITE_TAC[ALL; ALLPAIRS; ALL_APPEND; MAP; s2n_tls13_secret_slot_gcc13_O2;
              VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN l972ccx_nov_one;;

(* the same, leaving the goals that fail *)

let l972ccx_bounds_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\(a:int64,n:num). val a + n <= 2 EXP 64`), l972ccx_blk_inst);;

(* the hash state of the suite is the one updated *)

let l972ccx_entry_close_base : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC;
    hfr_cl_stack_arith;
    ARITH_TAC;
    hfr_cl_mn32;
    hfr_cl_zx;
    hfr_cl_sctx;
    hfr_cl_version;
    hfr_cl_nz;
    hfr_cl_len;
    hfr_cl_bss58;
    hfr_cl_bss34;
    hfr_cl_cs;
    hfr_cl_est;
    hfr_cl_stype;
    hfr_cl_fips;
    hfr_cl_xcontract;
    hfr_cl_hashes;
    hfr_cl_io;
    hfr_cl_lambda;
    hfr_cl_cont;
    hfr_cl_conj;
    hfr_rw [`scb = word 0:int64`];
    hfr_rw [`kcb = word 0:int64`];
    l972ccx_nov_all]);;

(* ------------------------------------------------------------------------- *)
(* Predicates of the bytes outside the frames are kept: the frames of the    *)
(* secrets update and of the advance of the message (the registers x18,      *)
(* x19, x20, x29, x30, sp and a list of regions), and of the key schedule *)
(* update (sp, x19, x29, x30 and the 32 bytes of its frame). *)
(* ------------------------------------------------------------------------- *)

let l972ccx_agree_eq (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) :
  thm =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let w = hfr_frame_regions fr in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nov = TAC_PROOF((hfr_nov_asl asl,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)),
                      l972ccx_nov_all) in
  let nov0 = if a = a0 then nov else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov) in
  let inst = SPECL [w; a0; k; sv; sv'] flem in
  let inst' = REWRITE_RULE [MAP] inst in
  let agree = (try MP inst (CONJ nov0 fr)
               with Failure _ -> MP inst' (CONJ nov0 fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  (* an address with reads of memory is rewritten by the unfolding of bytes64
     and the composition of components too: so are the agreement equations *)
  let agree1 = REWRITE_RULE[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE] agree in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree; agree1]);;

(* the frame fact between the two states of the frame (u0 and u1, or s and
   s' when the postcondition of a lift is shown) *)

let l972ccx_keep_rw_tac (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = setify (find_terms (hfr_is_mem_read sv') w) in
    if !hfr_debug then Printf.printf "@@ keep: %d reads\n%!" (length reads);
    let eqs = map (fun r ->
      let t1 = Sys.time() in
      if !hfr_debug then Printf.printf "@@ keep read: %s\n%!" (string_of_term
        r);
      let e = l972ccx_agree_eq flem fr asl r in
      if !hfr_debug then Printf.printf "@@ keep read %.1fs\n%!" (Sys.time() -.
        t1);
      e) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

let l972ccx_keep_tac (flem:thm) : tactic =
  l972ccx_keep_rw_tac flem THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The closers of the conjuncts about the key schedule: PA, the kept         *)
(* predicates.                                                               *)
(* ------------------------------------------------------------------------- *)

let l972ccx_cl_kept (flem:thm) : tactic =
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972ccx_keep_tac flem;;

(* the kept conjuncts stated for the frames of the first three steps:
   !s s'. J s /\ frame s s' ==> J s', with a conditional frame *)

let l972ccx_cl_kept2 (flem:thm) : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  TRY(FIRST
   [hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 13`];
    hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 0`]]) THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let (vs,_) = strip_forall w in
    (match vs with
       [_;_] -> MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`]
     | [_;_;_] -> MAP_EVERY X_GEN_TAC [`rr:int32`; `u0:armstate`;
                                       `u1:armstate`]
     | _ -> failwith "l972x_cl_kept2: variables") (asl,w)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972ccx_keep_tac flem;;

let l972ccx_cl_kept3 (flem:thm) : tactic =
  GEN_TAC THEN l972ccx_cl_kept flem;;

(* The repaired terms of the glue instance: the key schedule contract
   needs the handshake hashes struct apart from its window (nl) and from the
   regions that it writes (a pure conjunct of Ik), the empty ws for the
   message types without keys, and the postcondition Q with the region state
   at the call as a witness. *)

let l972ccx_cipher_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972x_cipher_tac: no assumption " ^ name) in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let exsu = fnd "exsu" (fun c -> is_comb c &&
      hfr_is_app "EX" c &&
      can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) c &&
      can (find_term (fun t -> t = `cs:int64`)) c) in
    let r1 = fnd "r1" (fun c -> c = `read (memory :> bytes64 (word_add cs (word
      48))) s = ra`) in
    let r2 = fnd "r2" (fun c -> c = `contained (ra:int64,24) (word (pc +
      1016080),205832)`) in
    let r4 = fnd "r4" (fun c -> c = `read (memory :> bytes64 (word_add ra (word
      0))) s = ciph`) in
    let nov0 = TAC_PROOF((hfr_nov_asl asl, `nonoverlapping (word 0:int64,1)
      (word (pc + 1016080),205832)`),
                         l972ccx_nov_close) in
    let th = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                    `s:armstate`; `cs:int64`; `ra:int64`; `ciph:int64`]
                   S2N_HFR_RA_CIPHER in
    ASSUME_TAC (MP th (end_itlist CONJ [env; exsu; r1; r2; nov0; r4]))
      (asl,w);;

(* the messages of a trace and the handshake events of its run *)
let S2N_L972CC_MSGS_LEN = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> LENGTH (tls_ev_msgs tr) =
               LENGTH (tls_server_handshake_events rs)`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; tls_server_handshake_events;
                ITLIST; LENGTH];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `tls_ev_event (EvMsg r m) = SOME h'` THEN
      REWRITE_TAC[tls_ev_event] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP TLS_OPT_MAP_SOME (ASSUME
        `tls_opt_map HandshakeEvent (tls_server_event_of r m) = SOME h'`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC) THEN
      UNDISCH_TAC `tls_opt_map HandshakeEvent (tls_server_event_of r m) =
                   SOME h'` THEN
      ASM_REWRITE_TAC[tls_opt_map; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND; LENGTH] THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND] THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_L972CC_HEVS_NO_RCCS = prove
 (`!rs. tls_server_handshake_events
          (FILTER (\e. ~(e = RecvChangeCipherSpec)) rs) =
        tls_server_handshake_events rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FILTER];
    REWRITE_TAC[FILTER] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[TLS_HEVS_CONS] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[]) THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND] THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_L972CC_NO_RCCS_MAP = prove
 (`!rs. tls_no_rccs (MAP SOME rs) =
        MAP SOME (FILTER (\e. ~(e = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; option_INJ] THEN
  ASM_CASES_TAC `h = RecvChangeCipherSpec` THEN ASM_REWRITE_TAC[MAP]);;

let S2N_L972CC_MAP_SOME_INJ = prove
 (`!(l1:A list) l2. MAP SOME l1 = MAP SOME l2 ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972CC_HEVS_OF_PROG = prove
 (`!tr rs0 rc0.
     MAP tls_ev_event tr = MAP SOME rs0 /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0)
     ==> tls_server_handshake_events rs0 = tls_server_handshake_events rc0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
  REWRITE_TAC[S2N_L972CC_NO_RCCS_MAP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_L972CC_MAP_SOME_INJ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `tls_server_handshake_events` th) THEN
    REWRITE_TAC[S2N_L972CC_HEVS_NO_RCCS]));;

(* ------------------------------------------------------------------------- *)
(* The positions of the rows of the handshake types 35 and 51 at which the   *)
(* server sends a message: evaluation of the rows and of the records of the  *)
(* RFC machine up to an entry.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_L972CC_ROW_CONV =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   ([ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL; EL; LET_END_DEF;
     NOT_CONS_NIL;
     tls13_handshake_gcc13_O2; tls13_handshake_row_gcc13_O2;
     tls13_handshake_types_gcc13_O2; tls13_sm_entry_gcc13_O2;
     tls13_sm_types_gcc13_O2; tls13_sm_record_type_gcc13_O2;
     tls13_sm_message_type_gcc13_O2; tls13_sm_writer_gcc13_O2;
     s2n_advance_message_next_gcc13_O2;
     s2n_advance_message_own_writer_gcc13_O2]) cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`(=):int32->int32->bool`,2,WORD_RED_CONV) cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs;;

let S2N_L972CC_LEN_35 = S2N_L972CC_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  35)`;;

let S2N_L972CC_LEN_51 = S2N_L972CC_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  51)`;;

(* the records of the row t of the RFC machine up to the entry mn *)
let s2n_l972cc_rfc t mn =
  TLS13_RFC_CONV_GCC13_O2
   (subst [mk_small_numeral t,`t:num`; mk_small_numeral mn,`mn:num`]
     `tls13_rfc_records_of_gcc13_O2 t 0
        (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t))`);;

let s2n_l972cc_hev_conv =
  REWRITE_CONV[tls_server_handshake_events; ITLIST; MAP;
               tls_server_record_handshake; APPEND; LENGTH; tls_nfin_ev;
               FILTER; TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
               TLS_SERVER_RECORD_EVENT_DISTINCT;
               injectivity "tls_server_record_event"; ARITH; NOT_CLAUSES;
               OR_CLAUSES];;

let S2N_L972CC_EV_RECV_CH = prove
 (`!b m. tls_server_event_of b m = SOME RecvClientHello
         ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `bd:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of b (tls_handshake (t:byte,bd:byte list)) =
               SOME RecvClientHello` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD] THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_certificate bd` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:byte list#(byte list#tls_exts)list` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
      MP_TAC(ISPEC `x:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:byte list` (X_CHOOSE_THEN `cs0:(byte
        list#tls_exts)list` SUBST_ALL_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_INJ;
                      TLS_SERVER_EVENT_DISTINCT]) THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_server_hello bd` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
      STRUCT_CASES_TAC(SPEC `sh:tls_server_hello` (cases "tls_server_hello"))
        THEN
      REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
      COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]) THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_encrypted_extensions bd` (cases
    "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `es:tls_exts` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ;
                      TLS_SERVER_EVENT_DISTINCT]));;

let S2N_L972CC_CH_TRACE = prove
 (`!tr rs l. MAP tls_ev_event tr = MAP SOME rs /\
             tls_server_handshake_events rs = CONS RecvClientHello l
             ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                     (tls_ev_msgs tr) = [])`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_server_handshake_events; ITLIST;
                APPEND; CONS_11; TLS_SERVER_EVENT_DISTINCT];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `tls_ev_event (EvMsg r m) = SOME h'` THEN
      REWRITE_TAC[tls_ev_event] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP TLS_OPT_MAP_SOME (ASSUME
        `tls_opt_map HandshakeEvent (tls_server_event_of r m) = SOME h'`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC) THEN
      UNDISCH_TAC `tls_opt_map HandshakeEvent (tls_server_event_of r m) =
                   SOME h'` THEN
      ASM_REWRITE_TAC[tls_opt_map; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `tls_server_handshake_events
        (CONS (HandshakeEvent e) t') = CONS RecvClientHello l` THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND;
                  CONS_11] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`r:bool`; `m:byte list`] S2N_L972CC_EV_RECV_CH) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[tls_ev_msgs; APPEND; FILTER] THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun x -> x = `tls_server_handshake_events`))
          (concl th))) THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND] THEN
      DISCH_TAC THEN
      REWRITE_TAC[tls_ev_msgs; APPEND] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_server_record_event list`;
        `l:tls_server_event list`]) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[tls_ev_msgs; APPEND]]]);;

let S2N_L972CC_RO_OK_NE = prove
 (`!(items:tls_item list) (ro:tls_rec list).
     ~(items = []) /\ tls_ro_ok F items ro ==> ~(ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `items:tls_item list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_item` (cases "tls_item")) THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL]);;

let S2N_L972CC_WIRE_NE = prove
 (`!P (tr:tls_ev list) ss (ro:tls_rec list).
     ~(ro = []) ==> ~(tls_srv_wire P tr ss ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_srv_wire; tls_wire_out] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_protect; tls_plain; tls_record; APPEND; NOT_CONS_NIL]);;

let S2N_L972CC_VAL2 = prove
 (`!sm:int32. sm = word 2 ==> val sm = 2`,
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972CC_BIT8 = prove
 (`!(conn:int64) s.
     bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s) <=>
     bit 8 (read (memory :> bytes32 conn) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `read (bytes(word_add conn (word 1),1)) (read memory s) =
                (read (bytes(conn,4)) (read memory s) DIV 2 EXP 8) MOD 2 EXP 8`
    SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_DIV;
                READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1] THEN
  SPEC_TAC(`read (bytes(conn:int64,4)) (read memory (s:armstate)) DIV 256`,
           `z:num`) THEN
  GEN_TAC THEN
  SUBGOAL_THEN `(z MOD 256) MOD 2 = z MOD 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`z:num`; `2`; `8`; `1`] MOD_MOD_EXP_MIN) THEN
    REWRITE_TAC[MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[]]);;

let l972cc_abs_unfold_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "tls_inv_abs" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[tls_inv_abs; tls_inv_st; tls_srv_view;
        tls_srv_trace; tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro;
        tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] th)
    else NO_TAC);;

let l972cc_regs_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_imw_regs" th then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_imw_regs] th))
    else NO_TAC);;

let l972cc_obnz_tac : tactic =
  SUBGOAL_THEN `~(obdata = word 0:int64)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun imp ->
      if is_imp(concl imp) && lhand(concl imp) = `obdata = word 0:int64` then
        (let cs = CONJUNCTS(MP imp (ASSUME `obdata = word 0:int64`)) in
         let seq = find (fun th -> concl th = `S = []:byte list`) cs in
         FIRST_ASSUM(fun sne ->
           if concl sne = `~(S = []:byte list)` then CONTR_TAC(MP (NOT_ELIM
             sne) seq)
           else NO_TAC))
      else NO_TAC);
    ALL_TAC];;

let l972cc_has_nest (th:thm) =
  can (find_term (fun t -> match t with
    Comb(Comb(Const("word_add",_),Comb(Comb(Const("word_add",_),c),
      Comb(Const("word",_),a))),Comb(Const("word",_),b)) -> is_numeral a &&
        is_numeral b
  | _ -> false)) (concl th);;

let l972cc_nest_norm_tac : tactic =
  RULE_ASSUM_TAC(fun th ->
    if l972cc_has_nest th then
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[S2N_WORD_ADD_NEST] th)
    else th);;

let l972cc_owned_facts (asl:(string*thm) list) (extra:thm list) : thm list *
  thm list =
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsnz = fnd "hs" (fun c -> c = `~(hs = word 0:int64)`)
  and secnz = fnd "sec" (fun c -> c = `~(sec = word 0:int64)`)
  and ionz = fnd "iodata" (fun c -> c = `~(iodata = word 0:int64)`)
  and obnz = fnd "obdata" (fun c -> c = `~(obdata = word 0:int64)`)
  and ofl3 = fnd "ofl" (fun c -> c = `ofl = word 3:byte`) in
  let bit0 = EQT_INTRO(CONV_RULE (RAND_CONV (REWRITE_CONV[BIT_WORD; DIMINDEX_8]
    THENC NUM_REDUCE_CONV))
      (REFL `bit 0 (word 3:byte)`)) in
  ignore bit0;
  let b0 = prove(`bit 0 (word 3:byte)`,
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV) in
  let b0' = REWRITE_RULE[GSYM ofl3] b0 in
  let owned = fnd "owned" (fun c -> try fst(dest_const(rator(rator c))) =
    "PAIRWISE" &&
    can (find_term (fun t -> t = `s2n_owned`)) c with _ -> false) in
  let cfgo = fnd "cfgowned" (fun c -> try fst(dest_const(rator(rator c))) =
    "ALL" &&
    can (find_term (fun t -> t = `s2n_owned`)) c &&
    can (find_term (fun t -> t = `config:int64`)) c with _ -> false) in
  let rw = geqs @ extra @ [hsnz; secnz; ionz; obnz; b0'; WORD_ADD_0] in
  let defs = [s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk; PAIRWISE; ALL;
              COND_CLAUSES; NOT_CLAUSES] in
  let cvt th =
    let th1 = REWRITE_RULE (rw @ defs) th in
    let th2 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                (REWRITE_RULE [S2N_WORD_ADD_NEST] th1) in
    REWRITE_RULE (rw @ [COND_CLAUSES]) th2 in
  (CONJUNCTS (cvt owned), CONJUNCTS (cvt cfgo));;

let l972cc_blocks_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsz17 = fnd "17413" (fun c -> c = `17413 <= val (hsize:int32)`) in
  let hszne = MP (SPEC `val (hsize:int32)`
    (ARITH_RULE `!x. 17413 <= x ==> ~(x = 0)`)) hsz17 in
  let minf = fnd "MIN" (fun c -> is_comb c &&
    can (find_term (fun t -> t = `MIN`)) c && can (find_term (fun t -> t =
      `22`)) c) in
  let osz22 = MP (SPECL [`val (read (memory :> bytes16 (word_add conn
      (word 2064))) (s:armstate))`; `16384`; `val (osize:int32)`]
    (ARITH_RULE `!a b c. MIN a b + 22 <= c ==> 22 <= c`))
    (REWRITE_RULE geqs minf) in
  let oszne = MP (SPEC `val (osize:int32)`
    (ARITH_RULE `!x. 22 <= x ==> ~(x = 0)`)) osz22 in
  let (own,cfg) = l972cc_owned_facts asl [hszne; oszne] in
  let cfg' = map (REWRITE_RULE[ARITH_EQ]) cfg in
  let memob = REWRITE_RULE (geqs @ [fnd "alc=size" (fun c -> is_eq c &&
      is_comb (lhs c) && can (find_term (fun t -> t = `1764`)) c)])
     (fnd "MEM out" (fun c -> try fst(dest_pair(rand(rator c))) =
       `obdata:int64` &&
       fst(dest_const(rator(rator c))) = "MEM" with _ -> false)) in
  let g6 = `PAIRWISE nonoverlapping [conn:int64,s2n_connection_size;
    hs:int64,s2n_handshake_hashes_size; sec:int64,s2n_crypto_parameters_size;
    config:int64,s2n_config_size; iodata:int64,val(hsize:int32);
    obdata:int64,val(osize:int32)]` in
  let asl2 = map (fun th -> ("",th)) (own @ cfg') @ asl in
  let pw = TAC_PROOF((asl2, g6),
    REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC)]) in
  MAP_EVERY ASSUME_TAC [osz22; memob; pw] (asl,w);;

let l972cc_carve_tac : tactic =
  hfr_have `ALL (nonoverlapping (word 0:int64,1)) regions`
    (FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions`)) THEN
     MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN MATCH_ACCEPT_TAC S2N_HFR_W01) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `imp "malloc":int64`; `imp "free":int64`; `ea:int64`;
                `el:num`; `ev:num`; `sk:num`; `conn:int64`; `hs:int64`;
                `sec:int64`; `config:int64`; `iodata:int64`;
                `val(hsize:int32)`; `obdata:int64`; `val(osize:int32)`;
                `h1:H`; `s:armstate`] S2N_L972CC_CARVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* extra preparation of the entry, part 1: the stuffers and the bounds *)
let l972cc_stuffer_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let sts = filter (fun (_,th) -> hfr_is_app "s2n_int_stuffer" (concl th))
      asl in
    let ths = map (fun (_,th) ->
      REWRITE_RULE geqs (hsl_norm_stuffer_rule th)) sts in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths)) (asl,w);;

let l972cc_bounds_tac : tactic =
  fun (asl,w) ->
    let bnd = snd (find (fun (_,t) -> concl t = l972ccx_bounds_tm) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
      (REWRITE_RULE [ALL] bnd))) (asl,w);;

(* F4: the bit 8 of the flags *)
let l972cc_bit8_tac : tactic = fun (asl,w) ->
  let b0 = snd (find (fun (_,t) -> concl t =
    `~bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s)`) asl) in
  let th = REWRITE_RULE[S2N_L972CC_BIT8] b0 in
  ASSUME_TAC (REWRITE_RULE (hfr_geqs asl) th) (asl,w);;

let l972cc_cl_aligned : tactic =
  MATCH_MP_TAC ALIGNED_WORD_SUB THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[aligned; WORD_VAL] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_DIVIDES_CONV];;

let l972cc_has_head (name:string) (w:term) =
  try fst(dest_const(fst(strip_comb(snd(strip_forall w))))) = name
  with Failure _ -> false;;

(* the extract secret type is at most 3 *)
let l972cc_cl_est : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let sent = `tls_sent_sh (tls_ev_msgs (tr:tls_ev list))` in
    let nf = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0` in
    let nfin0 = fnd (fun c -> c = nf) in
    let i1 = fnd (fun c -> c = mk_imp(mk_neg sent, `val (est:int32) = 0`)) in
    let i2 = fnd (fun c -> is_imp c && lhand c = mk_conj(sent, nf)) in
    (ASM_CASES_TAC sent THENL
      [MP_TAC (CONJUNCT1 (MP i2 (CONJ (ASSUME sent) nfin0))) THEN ARITH_TAC;
       MP_TAC (MP i1 (ASSUME (mk_neg sent))) THEN ARITH_TAC]) (asl,w);;

let l972cc_cl_sp : tactic =
  FIRST_ASSUM(fun th ->
    if (try lhs(concl th) = `read SP s` with Failure _ -> false)
    then REWRITE_TAC[th] THEN CONV_TAC WORD_RULE THEN NO_TAC else NO_TAC);;

let l972cc_cl_sk : tactic =
  hfr_mp_asm `sk <= 24576` THEN ARITH_TAC;;

let l972cc_cl_bit8 : tactic =
  hfr_mp_asm `~bit 8 (cfl:int32)` THEN CONV_TAC TAUT;;


(* ----------------------------------------------------------------------- *)
(* B1: the trace and the position of the record                            *)
(* ----------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The facts about the trace at the positions of the server's                *)
(* change_cipher_spec record.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_L972CC_PROG_FACTS = prove
 (`!tr rs rc0.
     MAP tls_ev_event (APPEND tr [EvCcs F]) = MAP SOME rs /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvCcs F])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [SendChangeCipherSpec])) /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0)
     ==> LENGTH (tls_ev_msgs tr) =
           LENGTH (tls_server_handshake_events rc0) /\
         tls_nfin (tls_ev_msgs tr) =
           tls_nfin_ev (tls_server_handshake_events rc0) /\
         (!l. tls_server_handshake_events rc0 = CONS RecvClientHello l
              ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                      (tls_ev_msgs tr) = []))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvCcs F`;
                 `rs:tls_server_record_event list`; `SendChangeCipherSpec`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[tls_ev_event] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972CC_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
           S2N_L972CC_MSGS_LEN) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
           TLS_NFIN_OF_EVENTS) THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                         `l:tls_server_event list`] S2N_L972CC_CH_TRACE) THEN
    ASM_REWRITE_TAC[]]);;

let s2n_l972cc_pos_facts t mn =
  let th0 = s2n_l972cc_rfc t mn and th1 = s2n_l972cc_rfc t (mn+1) in
  let rc0 = rand(rand(concl th0)) in
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hl = s2n_l972cc_hev_conv (mk_comb(`tls_server_handshake_events`, rc0)) in
  let hl_tm = rhs (concl hl) in
  let lc = s2n_l972cc_hev_conv
    (mk_comb(`LENGTH:tls_server_event list->num`, hl_tm)) in
  let nc = s2n_l972cc_hev_conv (mk_comb(`tls_nfin_ev`, hl_tm)) in
  let tl_tm = rand hl_tm in
  let stmt = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`;
                    rhs(concl lc),`kk:num`; rhs(concl nc),`nn:num`]
   `!tr rs. MAP tls_ev_event (APPEND tr [EvCcs F]) = MAP SOME rs /\
      s2n_rel_progress 2 t mn0 tr /\
      s2n_rel_progress 2 t mn1 (APPEND tr [EvCcs F])
      ==> LENGTH (tls_ev_msgs tr) = kk /\ tls_nfin (tls_ev_msgs tr) = nn /\
          ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
              (tls_ev_msgs tr) = [])` in
  let pg = REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`;
              `rs:tls_server_record_event list`; rc0] S2N_L972CC_PROG_FACTS) in
  prove(stmt,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_rel_progress; th0; th1; tls_opt_all] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC pg THEN ASM_REWRITE_TAC[hl] THEN
    REWRITE_TAC[hl; lc; nc] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC tl_tm) THEN REWRITE_TAC[]);;

let S2N_L972CC_POSITIONS = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          EL mn (tls13_handshake_row_gcc13_O2 t) = 14
          ==> mn = 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (CONJUNCT1 th)) THENL
   [REWRITE_TAC[S2N_L972CC_LEN_35; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972CC_ROW_CONV);
    REWRITE_TAC[S2N_L972CC_LEN_51; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972CC_ROW_CONV)]);;

let s2n_l972cc_next t mn mn' =
  EQT_ELIM(S2N_L972CC_ROW_CONV
   (subst [mk_small_numeral t,`t:num`; mk_small_numeral mn,`mn0:num`;
           mk_small_numeral mn',`mn1:num`]
     `mn1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
      s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn0 = mn1`));;

(* the progress at the entry after the one of the change_cipher_spec record:
   the entry that the image skips (the client's change_cipher_spec record
   has no event once those are filtered) *)
let s2n_l972cc_prog_next t m1 m2 =
  let th1 = s2n_l972cc_rfc t m1 and th2 = s2n_l972cc_rfc t m2 in
  prove(subst [mk_small_numeral t,`t:num`; mk_small_numeral m1,`m1:num`;
               mk_small_numeral m2,`m2:num`]
    `!tr':tls_ev list. s2n_rel_progress 2 t m1 tr'
                       ==> s2n_rel_progress 2 t m2 tr'`,
    GEN_TAC THEN REWRITE_TAC[s2n_rel_progress; th1; th2; tls_opt_all] THEN
    REWRITE_TAC[tls_no_rccs; MAP; FILTER; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT; TLS_SERVER_EVENT_DISTINCT;
                injectivity "tls_server_record_event"] THEN
    CONV_TAC(DEPTH_CONV (fun tm -> if is_eq tm && lhand tm = rand tm then
                          EQT_INTRO(REFL (lhand tm)) else failwith "")) THEN
    REWRITE_TAC[]);;

let S2N_L972CC_FACTS_STMT =
 `!t mn (tr:tls_ev list) (rs:tls_server_record_event list).
    (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
    EL mn (tls13_handshake_row_gcc13_O2 t) = 14 /\
    MAP tls_ev_event (APPEND tr [EvCcs F]) = MAP SOME rs /\
    s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvCcs F])
    ==> LENGTH (tls_ev_msgs tr) = 2 /\ tls_nfin (tls_ev_msgs tr) = 0 /\
        ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
            (tls_ev_msgs tr) = []) /\
        (?mn'. mn' < LENGTH (tls13_handshake_gcc13_O2 t) /\ mn' < 30 /\
               1 <= mn' /\
               s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn =
                 mn' /\
               s2n_rel_progress 2 t mn' (APPEND tr [EvCcs F]))`;;

let S2N_L972CC_FACTS = prove(S2N_L972CC_FACTS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `mn = 2` MP_TAC THENL
   [MATCH_MP_TAC(SPECL [`t:num`; `mn:num`] S2N_L972CC_POSITIONS) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> concl th = `t = 35 \/ t = 51`)) THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`]
             (s2n_l972cc_pos_facts 35 2)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `3` THEN
    STRIP_ASSUME_TAC (s2n_l972cc_next 35 2 3) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`]
             (s2n_l972cc_pos_facts 51 2)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `4` THEN
    STRIP_ASSUME_TAC (s2n_l972cc_next 51 2 4) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC(SPEC `APPEND (tr:tls_ev list) [EvCcs F]`
                   (s2n_l972cc_prog_next 51 3 4)) THEN
    ASM_REWRITE_TAC[]]);;


(* ----------------------------------------------------------------------- *)
(* B2: the invariant at the state that absorbs the record                  *)
(* ----------------------------------------------------------------------- *)

(* the record in flight is a change_cipher_spec record of the server: the   *)
(* parts of the invariant that depend on the trace through its messages and *)
(* on the event in flight                                                    *)
let S2N_L972CC_REL_REC = prove
 (`!P (conn:int64) (tr:tls_ev list) ri ro ss (s:armstate).
     s2n_rel_rec P conn (APPEND tr [EvCcs F]) ri ro ss s <=>
     s2n_rel_rec P conn tr ri ro ss s`,
  REWRITE_TAC[s2n_rel_rec; TLS_EV_MSGS_APPEND_CCS]);;

(* the part of the invariant on the record layer and the flags: the       *)
(* record adds no message to the trace, so the conjunct s2n_int_noprot    *)
(* (no protected record is read before the server's Finished, D1b-xv)     *)
(* and the other conjuncts are those of the ghost state before the record *)
(* joins the trace                                                        *)
let S2N_L972CC_MISC = prove
 (`!(conn:int64) ss (tr:tls_ev list) ri ro R rest S inp (s:armstate).
     s2n_int_misc conn (TlsGhost ss (APPEND tr [EvCcs F]) [] ri ro R rest S
       inp)
       s <=>
     s2n_int_misc conn (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) s`,
  REWRITE_TAC[s2n_int_misc; s2n_int_noprot; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              TLS_EV_MSGS_APPEND_CCS; tls_ev_msgs; APPEND_NIL]);;

let S2N_L972CC_HASHES = prove
 (`!pc mds mdr ka kl P (conn:int64) ms (s:armstate).
     s2n_int_hashes pc mds mdr ka kl P conn ms [] s <=>
     s2n_int_hashes pc mds mdr ka kl P conn ms [EvCcs F] s`,
  REWRITE_TAC[s2n_int_hashes; s2n_rel_hash_fl; S2N_ABSORBED_CCS;
              S2N_ABSORBED_NIL; tls_ev_msgs; s2n_fl_msg; APPEND_NIL]);;

let S2N_L972CC_KEX = prove
 (`!P ka kl kv (conn:int64) ms ss (s:armstate).
     s2n_int_kex P ka kl kv conn ms [] ss s <=>
     s2n_int_kex P ka kl kv conn ms [EvCcs F] ss s`,
  REWRITE_TAC[s2n_int_kex; tls_ev_msgs; s2n_fl_msg; APPEND_NIL]);;

let S2N_L972CC_HEAD_DONE = prove
 (`!P cfg (g:tls_ghost).
     tls_g_fl g = [EvCcs F] /\ tls_g_hb g = []
     ==> tls_head_ok P cfg (s2n_imw_done g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_HEAD_OK_NIL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_hb]) THEN
  ASM_REWRITE_TAC[S2N_IMW_DONE_FIELDS; tls_hb; TLS_EV_RECV_MSGS_APPEND_CCS]);;

(* nothing is left to send once the bytes sent are the wire *)
let S2N_L972CC_OUT_NIL = prove
 (`!P (g:tls_ghost). tls_g_S g = tls_g_wire P g ==> tls_g_out P g = []`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_g_out] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUB_REFL; SUB_LIST_CLAUSES]);;

let S2N_L972CC_ITEMS_NE = prove
 (`!(tr:tls_ev list) b d. ~(tls_items b d (APPEND tr [EvCcs F]) = [])`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[APPEND; tls_items; tls_flush; APPEND_EQ_NIL; NOT_CONS_NIL];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[APPEND; tls_items] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; tls_flush]]);;

let S2N_L972CC_S_NE = prove
 (`!P (tr:tls_ev list) ss ro.
     tls_ro_ok F (tls_items T [] (APPEND tr [EvCcs F])) ro
     ==> ~(tls_srv_wire P (APPEND tr [EvCcs F]) ss ro = [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_L972CC_WIRE_NE THEN
  MATCH_MP_TAC S2N_L972CC_RO_OK_NE THEN
  EXISTS_TAC `tls_items T [] (APPEND (tr:tls_ev list) [EvCcs F])` THEN
  ASM_REWRITE_TAC[S2N_L972CC_ITEMS_NE]);;

let S2N_L972CC_NEXT_GT = prove
 (`!sm mode t k. k < s2n_advance_message_next_gcc13_O2 sm mode t k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_advance_message_next_gcc13_O2] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let S2N_L972CC_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s <=>
     s2n_l972_int_bufs_keep conn live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
       live h s`,
  REWRITE_TAC[s2n_int_bufs; s2n_l972_int_bufs_keep; ALL] THEN
  CONV_TAC TAUT);;

let S2N_L972CC_STUFFER = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_int_stuffer st live h s /\
     read (memory :> bytes64 st) s' = read (memory :> bytes64 st) s /\
     read (memory :> bytes32 (word_add st (word 8))) s' =
       read (memory :> bytes32 (word_add st (word 8))) s /\
     read (memory :> bytes32 (word_add st (word 24))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 28))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 32))) s' = word 0 /\
     (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add st (word 36))) s))
     ==> s2n_int_stuffer st live h s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0] THEN
  ASM_MESON_TAC[]);;

let S2N_L972CC_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate) (s':armstate).
     s2n_int_hio conn live h ms s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)) /\
     (bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s))
     ==> s2n_int_hio conn live h ms s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972CC_INT_OUT = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h:H) g g' (s:armstate)
    (s':armstate).
     s2n_int_out pc conn live h g s /\
     ~(read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s = word 0) /\
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s' =
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s' =
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s /\
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s' =
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s /\
     read (memory :> bytes64 (word_add (read (memory :> bytes64
        (word_add conn (word s2n_connection__initial))) s')
        (word s2n_crypto_parameters__cipher_suite))) s' =
     word(pc + data_s2n_null_cipher_suite) /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 36))) s' = word 3
     ==> s2n_int_out pc conn live h g' s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th)) &&
       can (find_term (fun u -> u = `word 0:int64`)) (lhand(concl th))
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972CC_LOADED = prove
 (`!(s:armstate) (s':armstate) (pc:int64) (l:byte list).
     read (memory :> bytes(pc,LENGTH l)) s' =
     read (memory :> bytes(pc,LENGTH l)) s /\
     aligned_bytes_loaded s pc l
     ==> aligned_bytes_loaded s' pc l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded; bytes_loaded] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN MESON_TAC[]);;

let S2N_L972CC_VAL_SUB = prove
 (`!(sp:int64) k. k <= val sp ==> val(word_sub sp (word k)) = val sp - k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972CC_SLOT_APART = prove
 (`!(sp:int64) sk k.
     sk + 2176 <= val sp /\ 48 <= k /\ k <= 128
     ==> nonoverlapping (word_sub sp (word k),8)
           (word_sub (word_sub sp (word 96)) (word (sk + 2080)),sk + 2048)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_L972CC_SUBSUB; ARITH_RULE `96 + (sk + 2080) = sk + 2176`]
    THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `k:num`] S2N_L972CC_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`sp:int64`; `sk + 2176`] S2N_L972CC_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let l972cc_bits = prove
 (`!f:byte. (bit 0 (word_and f (word 251)) <=> bit 0 f) /\
            (bit 1 (word_and f (word 251)) <=> bit 1 f) /\
            ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN BITBLAST_TAC);;


(* ----------------------------------------------------------------------- *)
(* C: the instance of the glue and the preparation of the goals            *)
(* ----------------------------------------------------------------------- *)

(* the instance of the glue of the change_cipher_spec record *)
let l972cc_nl = hfr_nl false;;

let l972cc_q = `\(r:int32) (s:armstate). r = word 0`;;

let l972cc_inst_terms (ik:term) (q:term) (nl:term) (wsl:term) =
  [`conn:int64`; `actual:byte`; `cmode:int32`; `cv:byte`; `sv:byte`;
   `word 0:int32`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
   `hs:int64`; `sb:byte list`;
   `tls_ev_msgs (tr:tls_ev list)`;
   `ctx:num->int64`;
   `\a. if a = val(alg:int32) /\ ~(tls_ev_msgs (tr:tls_ev list) = [])
        then s2n_absorbed ((H:tls_hashf) a) (tls_ev_msgs tr) [EvCcs F]
        else []`;
   `val(wa32:int32)`; `~(wrb:byte = word 0)`;
   `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `sm12:num`;
   `flen:byte`; `fips:byte`; `mds:num->int64`; `H:tls_hashf`;
   `HL:num->num`; `mreg:num`; `pc:num`;
   `word_sub (stackpointer:int64) (word 96)`;
   `imp "__tls_get_addr":int64`; `imp "EVP_MD_CTX_new":int64`;
   `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
   `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
   `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
   `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
   `imp "memmove":int64`; `imp "memset":int64`;
   `sk:num`; `sk + 1888`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `qflags:byte`; `scb:int64`;
   `scbctx:int64`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
   `kctx:int64`; `cr:byte list`; `h1:H`; `cont:int64#num->num`;
   l972cc_carve_regions; `align:num`;
   l972cc_carve_repr;
   l972cc_carve_live;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `imp "malloc":int64`; `imp "free":int64`; `word 0:int64`; `0`;
   `eds:int32`; `iodata:int64`; `hwm:int32`; `flb:byte`;
   `obdata:int64`; `ohwm:int32`; `ofl:byte`;
   nl; wsl; ik; q; `cfl:int32`;
   `sendf:int64`; `sctx:int64`; `rctx:int64`;
   `imp "setsockopt":int64`; `eloc:int64`];;

let l972cc_gth () =
  let args = l972cc_inst_terms (hfr_ik false) l972cc_q l972cc_nl
                (hfr_ws2 false) in
  SPECL args S2N_L972CC_GLUE;;

let l972cc_case_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_l972_case_b")) (concl th)
    then MP_TAC (REWRITE_RULE[s2n_l972_case_b] th) else NO_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try is_eq(concl th) && lhs(concl th) = `fl:tls_ev list` with _ -> false));;

let l972cc_derive_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972cc_derive: no assumption " ^ name) in
  let step name f = try f () with Failure s ->
    failwith ("l972cc_derive " ^ name ^ ": " ^ s) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let sm2 = MP (SPEC `sm:int32` S2N_L972CC_VAL2) smw in
  let fields = step "fields" (fun () ->
    CONJUNCTS (MP (fnd "fields" (fun c -> is_imp c &&
         lhand c = `val (sm:int32) = 2` &&
         can (find_term (fun x -> x = `35`)) c)) sm2)) in
  let tdisj = el 0 fields and lt = el 4 fields in
  let prog0 = step "prog0" (fun () ->
    REWRITE_RULE [sm2]
      (fnd "prog0" (fun c -> c = `s2n_rel_progress (val (sm:int32))
         (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`))) in
  (* s2n_srv_fl_nc of the position (D1b-xv) is T for a record *)
  let flpos = step "flpos" (fun () ->
    REWRITE_RULE [NOT_CONS_NIL; sm2; s2n_srv_fl_nc]
      (fnd "flpos" (fun c -> is_imp c &&
         lhand c = `~([EvCcs F] = [])`))) in
  let mapev = fnd "mapev" (fun c -> c = `MAP tls_ev_event (APPEND tr
     [EvCcs F]) = MAP SOME (rs:tls_server_record_event list)`) in
  let ent = step "ENT_CLASS" (fun () ->
    MP (SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
               `EvCcs F`] S2N_L972_ENT_CLASS)
       (CONJ tdisj (CONJ lt (CONJ prog0 (CONJ flpos
          (DISJ2 `?m. EvCcs F = EvMsg F m` (REFL `EvCcs F`))))))) in
  let entry14 = step "entry14" (fun () ->
    TAC_PROOF(([],
      `EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2 (val (htype:int32)))
       = 14`),
      MP_TAC ent THEN
      REWRITE_TAC[distinctness "tls_ev"; injectivity "tls_ev"; NOT_EXISTS_THM]
      THEN CONV_TAC TAUT)) in
  let facts = step "FACTS" (fun () ->
    MP (SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
               `rs:tls_server_record_event list`] S2N_L972CC_FACTS)
       (CONJ tdisj (CONJ lt (CONJ entry14 (CONJ mapev
          (CONJ prog0 flpos)))))) in
  MAP_EVERY ASSUME_TAC (sm2 :: fields @ [entry14; prog0; flpos] @
                        CONJUNCTS facts) (asl,w);;

let l972cc_msgs_tac : tactic =
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_EV_MSGS_APPEND_CCS; tls_ev_msgs;
                              APPEND_NIL]);;

let l972cc_len2_tac : tactic = fun (asl,w) ->
  let l2 = snd (find (fun (_,t) -> concl t =
    `LENGTH (tls_ev_msgs (tr:tls_ev list)) = 2`) asl) in
  let ne = prove(`!l:(byte list)list. LENGTH l = 2 ==> ~(l = [])`,
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `LENGTH (l:(byte list)list) = 2` THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC) in
  let nf0 = snd (find (fun (_,t) -> concl t =
    `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) asl) in
  let nf2 = MP (SPEC `tls_nfin (tls_ev_msgs (tr:tls_ev list))`
                  (ARITH_RULE `!x:num. x = 0 ==> ~(x = 2)`)) nf0 in
  MAP_EVERY ASSUME_TAC [MP (SPEC `tls_ev_msgs (tr:tls_ev list)` ne) l2; nf2]
    (asl,w);;

(* the facts of handshake.io with the change_cipher_spec record in flight *)
let l972cc_io_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972cc_io: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let ccs = fnd "io_ccs" (fun c -> c = `s2n_srv_io_ccs conn s`) in
  let sg = CONJUNCTS (REWRITE_RULE (geqs @ [s2n_srv_io_ccs; s2n_srv_io_sending;
             LET_DEF; LET_END_DEF; LENGTH; ARITH]) ccs) in
  MAP_EVERY ASSUME_TAC sg (asl,w);;

let l972cc_sne_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972cc_sne: no assumption " ^ name) in
  let ro = fnd "ro_ok" (fun c -> c = `tls_ro_ok F (tls_items T []
     (if val (wc:int32) = 0 then tr else APPEND tr [EvCcs F])) ro`) in
  let wc1 = fnd "wc1" (fun c -> c = `val (wc:int32) = 1`) in
  let ro' = REWRITE_RULE [wc1; ARITH_EQ; COND_CLAUSES] ro in
  let sne = MATCH_MP S2N_L972CC_S_NE ro' in
  let wire = fnd "wire" (fun c -> is_eq c && lhs c = `S:byte list` &&
    has_const_named "tls_g_wire" c) in
  let wire' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
                wire in
  let sne' = REWRITE_RULE[GSYM wire'] (SPECL [`P:tls_prims`; `ss:byte list`]
    sne) in
  ASSUME_TAC sne' (asl,w);;

let l972cc_mt_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972cc_mt: no assumption " ^ name) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let entry = fnd "entry14" (fun c -> c = `EL (val (mn:int32))
     (tls13_handshake_row_gcc13_O2 (val (htype:int32))) = 14`) in
  let mty = `s2n_conn_message_type_gcc13_O2` in
  let mk smt = TAC_PROOF((asl,
    mk_eq(mk_comb(mk_comb(mk_comb(mk_comb(mty,smt),
      `hs12:num`),`val (htype:int32)`),`val (mn:int32)`), `14`)),
    REWRITE_TAC[s2n_conn_message_type_gcc13_O2; smw] THEN ACCEPT_TAC entry) in
  MAP_EVERY ASSUME_TAC [mk `sm:int32`; mk `word 2:int32`] (asl,w);;

let l972cc_secrets_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972cc_secrets: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let ds = fnd "drv_secrets" (fun c -> try fst(dest_const(fst(strip_comb c)))
    = "s2n_drv_secrets" with _ -> false) in
  let nf2 = fnd "nfin2" (fun c -> c = `~(tls_nfin (tls_ev_msgs (tr:tls_ev
    list)) = 2)`) in
  let th1 = REWRITE_RULE [s2n_drv_secrets; EQF_INTRO nf2] ds in
  let th2 = REWRITE_RULE (geqs @ [s2n_int_secrets; LET_DEF; LET_END_DEF]) th1
    in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th2) (asl,w);;


(* ----------------------------------------------------------------------- *)
(* D: the closers of the entry goal                                        *)
(* ----------------------------------------------------------------------- *)

let l972cc_cl_stype : tactic =
  FIRST_ASSUM(fun mt ->
    if concl mt = `s2n_conn_message_type_gcc13_O2 sm hs12 (val (htype:int32))
                    (val (mn:int32)) = 14` then
      REWRITE_TAC[mt; s2n_tsu_stype_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV
    else NO_TAC);;

let l972cc_cl_mt13 : tactic =
  FIRST_ASSUM(fun mt ->
    if concl mt = `s2n_conn_message_type_gcc13_O2 sm hs12 (val (htype:int32))
                    (val (mn:int32)) = 14` then
      REWRITE_TAC[mt] THEN CONV_TAC NUM_REDUCE_CONV
    else NO_TAC);;

let l972cc_cl_bss : tactic =
  fun (asl,w) ->
    let msgsne = snd (find (fun (_,t) -> concl t =
      `~(tls_ev_msgs (tr:tls_ev list) = [])`) asl) in
    (REWRITE_TAC[msgsne; S2N_ABSORBED_CCS; S2N_ABSORBED_NIL]) (asl,w);;

let l972cc_entry_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972cc_cl_aligned THEN NO_TAC;
         l972cc_cl_sp;
         l972cc_cl_stype THEN NO_TAC;
         l972cc_cl_mt13 THEN NO_TAC;
         l972cc_cl_bss THEN NO_TAC;
         l972cc_cl_est THEN NO_TAC;
         l972cc_cl_bit8 THEN NO_TAC;
         l972cc_cl_sk THEN NO_TAC;
         l972ccx_entry_close_base];;

let l972cc_ks_keys_tac : tactic =
  FIRST_ASSUM(fun mt ->
    if concl mt = `s2n_conn_message_type_gcc13_O2 sm hs12 (val (htype:int32))
                    (val (mn:int32)) = 14` then
      REWRITE_TAC[mt; s2n_server_key_schedule_keys_gcc13_O2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]
    else NO_TAC);;

let l972cc_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; l972cc_ks_keys_tac; hfr_cl_cmode;
      l972ccx_entry_close_base]);;

let l972cc_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  l972cc_ks_close;;

let l972cc_ch_post : tactic =
  X_GEN_TAC `u0:armstate` THEN X_GEN_TAC `u1:armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

let l972cc_cl_ks : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN l972cc_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [l972cc_ch_post; hfr_ch_frame];;

let l972cc_entry_close2 : tactic = fun (asl,w) ->
  let (vs,b) = strip_forall w in
  let hd = (try hfr_head_name b with Failure _ -> "") in
  let has_mc = can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "MAYCHANGE")) b in
  if hd = "s2n_key_schedule_contract_gcc13_O2" then l972cc_cl_ks (asl,w)
  else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
    (if vs = [] then l972ccx_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
     else l972ccx_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
  else if vs <> [] && is_imp b && has_mc then
    l972ccx_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
  else l972cc_entry_close (asl,w);;

let l972cc_entry_run : tactic =
  REPEAT CONJ_TAC THEN l972cc_entry_close2;;


(* ----------------------------------------------------------------------- *)
(* E: the facts of the final state                                         *)
(* ----------------------------------------------------------------------- *)

let S2N_L972CC_FRAME_BYTES = hfr_mk_frame_bytes `[X18; X30]`;;

(* the frame of the glue without the empty list of regions (ws = []) *)
let l972cc_after_frame_tac : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame_ss asl in
    let fr' = REWRITE_RULE[MAP; CONJUNCT1 MAYCHANGE; SEQ_ID] fr in
    (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
     ASSUME_TAC fr') (asl,w);;

let l972cc_orth_leaf : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  (fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w));;

(* a register kept by the frame: a theorem !s s'. frame s s' ==> read c s' =
   read c s *)
let l972cc_reg_keep_thm (frm:term) (c:term) : thm =
  let (f,s') = dest_comb frm in
  let (fr,s) = dest_comb f in
  let rd t st =
    mk_comb(mk_comb(`read:((armstate,int64)component)->armstate->int64`,t),st)
    in
  let stm = mk_forall(`s:armstate`, mk_forall(`s':armstate`,
    mk_imp(list_mk_comb(fr,[`s:armstate`;`s':armstate`]),
           mk_eq(rd c `s':armstate`, rd c `s:armstate`)))) in
  prove(stm,
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT(MATCH_MP_TAC SEQ_PRESERVES THEN CONJ_TAC) THEN
    l972cc_orth_leaf);;

let l972cc_regs = [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`;
                   `X27`; `X28`; `X29`; `SP`];;

let l972cc_reg_facts_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame_ss asl in
  let frm = concl fr in
  let (f,_) = dest_comb frm in
  let (frt,_) = dest_comb f in
  let ths = map (fun c ->
    MP (SPECL [`s:armstate`; `s':armstate`] (l972cc_reg_keep_thm frm c)) fr)
    (map (fun r -> r) (map (fun t -> t) (map (fun c -> c) l972cc_regs))) in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

let l972cc_fnd (asl:(string*thm) list) (c:term) : thm =
  try snd (find (fun (_,t) -> concl t = c) asl)
  with Failure _ -> failwith ("l972cc_fnd: " ^ string_of_term c);;

let l972cc_blind_args =
  [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`; `sk:num`;
   `130960`; `stackpointer:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ka:int64`; `kl:num`; `blocked:int64`; `io:int64`; `iol:num`;
   `eloc:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pkv:num->int64->num option`; `mds:num->int64`;
   `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
   `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
   `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
   `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`;
   `inpf:num->byte list`; `outpf:num->byte list`; `h1:H`;
   `TlsGhost ss tr [EvCcs F] ri ro R rest S inp`;
   `s:armstate`; `s':armstate`];;

let l972cc_ag_thm (asl:(string*thm) list) : thm =
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let tm = hfr_ag_term wl in
  TAC_PROOF((asl, tm),
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun nv ->
      let ag = MP (REWRITE_RULE [MAP]
                    (ISPECL [wl; `a:int64`; `1`; `s:armstate`; `s':armstate`]
                       S2N_L972CC_FRAME_BYTES))
                  (CONJ nv fr) in
      REWRITE_TAC[bytes8; COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; ag;
                  REWRITE_RULE [READ_COMPONENT_COMPOSE] ag]));;

(* the instance of a blindness lemma at the final state: the premises *)
let l972cc_kblind_tac2 (lem:thm) (wc:term) (wdef:thm) : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972cc_kblind: no assumption " ^ name) in
    let kb = REWRITE_RULE[tls_g_ri] (SPECL l972cc_blind_args lem) in
    let (ant,_) = dest_imp (concl kb) in
    let cs = conjuncts ant in
    let ag_kind = l972cc_ag_thm asl in
    let geqs = hfr_geqs asl in
    let prove_premise i c =
      try snd (find (fun (_,t) -> concl t = c) asl)
      with Failure _ ->
        if is_forall c then
          (* the agreement outside the written regions *)
          TAC_PROOF((asl,c),
            X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
            MP_TAC(SPEC `a:int64` ag_kind) THEN
            ANTS_TAC THENL
             [FIRST_ASSUM(fun th ->
                if hfr_is_app "ALL" (concl th) &&
                   can (find_term (fun t -> t = wc)) (concl th) then
                  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                          (REWRITE_RULE (geqs @ [wdef; ALL]) th))
                else NO_TAC) THEN
              REWRITE_TAC[ALL] THEN
              REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC;
                     (* the window of the glue is in that of the contract *)
                     (FIRST_ASSUM(fun th ->
                        if hfr_is_app "nonoverlapping" (concl th) &&
                           can (find_term (fun t -> t = `sk + 130960`))
                             (concl th)
                        then
                          (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                           MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                           EXISTS_TAC (rand(concl th)) THEN
                           CONJ_TAC THENL
                            [REWRITE_TAC[S2N_L972CC_SUBSUB] THEN
                             CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
                             MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN
                             CONJ_TAC THEN ARITH_TAC;
                             ACCEPT_TAC th])
                        else NO_TAC))];
              DISCH_THEN ACCEPT_TAC])
        else if is_eq c && hfr_has_sub "pkv" (string_of_term c) then
          TAC_PROOF((asl,c), l972ccx_keep_rw_tac S2N_L972CC_FRAME_BYTES THEN
                             REFL_TAC)
        else if hfr_is_app "s2n_l972k_oflags" c then
          TAC_PROOF((asl,c),
            REWRITE_TAC[s2n_l972k_oflags; LET_DEF; LET_END_DEF] THEN
            CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
            REWRITE_TAC(geqs) THEN
            FIRST_ASSUM(fun th ->
              if concl th = `read (memory :> bytes8 (word_add conn
                   (word 1788))) s' = word_and ofl (word 251)`
              then REWRITE_TAC[th; l972cc_bits] else NO_TAC) THEN
            REWRITE_TAC[l972cc_bits])
        else
          TAC_PROOF((asl,c),
            REWRITE_TAC[s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
                        ALL; ALL_APPEND] THEN
            REPEAT CONJ_TAC THEN
            FIRST [FIRST_ASSUM ACCEPT_TAC; l972ccx_nov_close; l972ccx_nov_all])
              in
    let ths = mapi (fun i c ->
      let t0 = Sys.time() in
      let r = (try prove_premise i c
      with Failure m ->
        failwith ("l972cc_kblind: premise " ^ string_of_int i ^ ": " ^ m)) in
      Printf.printf "@@ premise %d ok %.1fs\n%!" i (Sys.time() -. t0); r) cs in
    let arr = Array.of_list ths in
    let k = ref 0 in
    let rec mkc t = if is_conj t then
        (let l = mkc (lhand t) in let r = mkc (rand t) in CONJ l r)
      else (let th = arr.(!k) in incr k; th) in
    ASSUME_TAC (MP kb (mkc ant)) (asl,w);;

let l972cc_kblind_tac (lem:thm) = l972cc_kblind_tac2 lem `s2n_l972cc_W`
  s2n_l972cc_W;;

let l972cc_pos_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_exists(concl th) &&
       can (find_term (fun t -> t = `s2n_advance_message_next_gcc13_O2`))
         (concl th)
    then X_CHOOSE_THEN `mn1:num` STRIP_ASSUME_TAC th else NO_TAC) THEN
  (fun (asl,w) ->
    let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972cc_pos: no assumption " ^ name) in
    let post = fnd "mn post" (fun c -> c = `read (memory :> bytes32
      (word_add conn (word 2032))) s' = word (s2n_advance_message_next_gcc13_O2
      sm cmode (val (htype:int32)) (val (mn:int32)))`) in
    let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
    let cmw = fnd "cmode" (fun c -> c = `cmode = word 0:int32`) in
    let nxt = fnd "next" (fun c -> c = `s2n_advance_message_next_gcc13_O2
      (word 2) (word 0) (val (htype:int32)) (val (mn:int32)) = mn1`) in
    let post' = REWRITE_RULE[smw; cmw; nxt] post in
    let lt = fnd "mn1<30" (fun c -> c = `mn1 < 30`) in
    let v = prove(`!x:num. x < 30 ==> val(word x:int32) = x`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC) in
    let vm = MP (SPEC `mn1:num` v) lt in
    let vpost2 = AP_TERM `val:int32->num` post' in
    let vpost3 = REWRITE_RULE[vm] vpost2 in
    MAP_EVERY ASSUME_TAC [post'; vpost3] (asl,w));;

(* the kept parts and the parts of the record layer as facts *)
let l972cc_kept_facts_tac : tactic = fun (asl,w) ->
  let kp = snd (find (fun (_,th) -> hfr_has_head "s2n_l972cc_kept2" th) asl) in
  let kp' = REWRITE_RULE[s2n_l972cc_kept2; s2n_l972k_kept1; tls_g_ss; tls_g_tr;
    tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
    TLS_EV_MSGS_APPEND_CCS; tls_ev_msgs; APPEND_NIL] kp in
  MAP_EVERY ASSUME_TAC (CONJUNCTS kp') (asl,w);;

let l972cc_gd = `TlsGhost ss (APPEND tr [EvCcs F]) [] ri ro R rest S inp`;;

(* facts about the ghost state of the final state *)
let l972cc_ghost_facts_tac : tactic = fun (asl,w) ->
  let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
  let wr = fnd (fun c -> c = `S = tls_g_wire P (TlsGhost ss tr [EvCcs F] ri ro
     R rest S inp)`) in
  let wr' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
              wr in
  let wireD2 = TAC_PROOF((asl,
    `S = tls_g_wire P (TlsGhost ss (APPEND tr [EvCcs F]) [] ri ro R rest S
      inp)`),
    REWRITE_TAC[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro; APPEND_NIL]
    THEN ACCEPT_TAC wr') in
  let lem = SPECL [`P:tls_prims`; l972cc_gd] S2N_L972CC_OUT_NIL in
  let ant = TAC_PROOF((asl, fst(dest_imp(concl lem))),
    REWRITE_TAC[tls_g_S] THEN ACCEPT_TAC wireD2) in
  let outD = MP lem ant in
  let hb = fnd (fun c -> c = `tls_g_hb (TlsGhost ss tr [EvCcs F] ri ro R rest S
     inp) = []`) in
  let hbD = TAC_PROOF((asl,
    `tls_g_hb (TlsGhost ss (APPEND tr [EvCcs F]) [] ri ro R rest S inp) = []`),
    UNDISCH_TAC `tls_g_hb (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) = []`
      THEN
    REWRITE_TAC[tls_g_hb; tls_g_tr; tls_g_ri; TLS_EV_RECV_MSGS_APPEND_CCS]) in
  ignore hb;
  MAP_EVERY ASSUME_TAC [wireD2; outD; hbD] (asl,w);;

let l972cc_pos_prep : tactic = fun (asl,w) ->
  let v = prove(`!x:num. x < 30 ==> val(word x:int32) = x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC) in
  let lt = l972cc_fnd asl `mn1 < 30` in
  let smw = l972cc_fnd asl `sm = word 2:int32` in
  let v2 = prove(`val(word 2:int32) = 2`,
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV) in
  ignore smw;
  MAP_EVERY ASSUME_TAC [MP (SPEC `mn1:num` v) lt; v2] (asl,w);;

let l972cc_slot_facts_tac : tactic = fun (asl,w) ->
  let a1 = snd (find (fun (_,t) -> concl t = `sk + 130960 <= val
    (stackpointer:int64)`) asl) in
  let a2 = snd (find (fun (_,t) -> concl t = `sk <= 24576`) asl) in
  let ths = map (fun k ->
    let t1 = Sys.time() in
    let kt = mk_small_numeral k in
    let lem = SPECL [`stackpointer:int64`; `sk:num`; kt] S2N_L972CC_SLOT_APART
      in
    let ant = fst(dest_imp(concl lem)) in
    let pr = TAC_PROOF(([],mk_imp(concl a1, mk_imp(concl a2, ant))),
      REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC) in
    let r = MP lem (MP (MP pr a1) a2) in
    Printf.printf "@@ slot %d %.2f\n%!" k (Sys.time() -. t1); r)
      [48;56;64;72;80;88;96;104;112;120;128] in
  MAP_EVERY ASSUME_TAC ths (asl,w);;


(* ----------------------------------------------------------------------- *)
(* F: the closers of the atoms of the invariant at the final state         *)
(* ----------------------------------------------------------------------- *)

let l972cc_gs = `TlsGhost ss tr [EvCcs F] ri ro R rest S inp`;;

let l972cc_proj = [s2n_imw_done; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
  tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp];;

let l972cc_rook (asl:(string*thm) list) : thm =
  let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
  let ro = fnd (fun c -> c = `tls_ro_ok F (tls_items T []
     (if val (wc:int32) = 0 then tr else APPEND tr [EvCcs F])) ro`) in
  let wc1 = fnd (fun c -> c = `val (wc:int32) = 1`) in
  REWRITE_RULE [wc1; ARITH_EQ; COND_CLAUSES] ro;;

let l972cc_cl_inv_abs : tactic = fun (asl,w) ->
  (ASSUME_TAC (l972cc_rook asl) THEN
   REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; tls_srv_trace;
               tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
               tls_g_rest; tls_g_S; tls_g_inp; APPEND_NIL;
               TLS_EV_MSGS_APPEND_CCS; tls_ev_msgs; NOT_CONS_NIL] THEN
   EXISTS_TAC `st:tls_server_state` THEN CONJ_TAC THENL
    [MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
     REPEAT CONJ_TAC THEN
     TRY(EXISTS_TAC `rs:tls_server_record_event list` THEN REPEAT CONJ_TAC)
       THEN
     FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC]) (asl,w);;

let l972cc_cl_head : tactic = fun (asl,w) ->
  let hb = snd (find (fun (_,t) -> concl t =
    `tls_g_hb (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) = []`) asl) in
  let lem = REWRITE_RULE l972cc_proj
    (SPECL [`P:tls_prims`; `cfg:tls_cfg`; l972cc_gs] S2N_L972CC_HEAD_DONE) in
  ACCEPT_TAC (MP lem hb) (asl,w);;

let l972cc_cl_wire : tactic = fun (asl,w) ->
  let wr = snd (find (fun (_,t) -> concl t =
    `S = tls_g_wire P (TlsGhost ss tr [EvCcs F] ri ro R rest S inp)`) asl) in
  let wr' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
              wr in
  (REWRITE_TAC[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro; APPEND_NIL]
   THEN ACCEPT_TAC wr') (asl,w);;

let l972cc_post_ths (asl:(string*thm) list) : thm list =
  map (fun c -> l972cc_fnd asl c)
   [`read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1784))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1896))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1900))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1904))) s' = word 0:int32`];;

let l972cc_cl_out : tactic = fun (asl,w) ->
  let outD = l972cc_fnd asl `tls_g_out P (TlsGhost ss (APPEND tr [EvCcs F]) []
     ri ro R rest S inp) = []` in
  (REWRITE_TAC[s2n_srv_out; LET_DEF; LET_END_DEF] THEN
   REWRITE_TAC (outD :: l972cc_post_ths asl @
     [VAL_WORD_0; SUB_REFL; LE_REFL; S2N_RDLIST; bytelist_of_num])) (asl,w);;

let l972cc_cl_iost : tactic = fun (asl,w) ->
  let hbD = l972cc_fnd asl `tls_g_hb (TlsGhost ss (APPEND tr [EvCcs F]) [] ri
     ro R rest S inp) = []` in
  (REWRITE_TAC[s2n_srv_io_state; s2n_srv_hs_in; LET_DEF; LET_END_DEF;
               distinctness "list"] THEN
   REWRITE_TAC (hbD :: l972cc_post_ths asl @
     [VAL_WORD_0; SUB_REFL; LE_REFL; S2N_RDLIST; bytelist_of_num])) (asl,w);;

let l972cc_stuffer_closer (st:term) : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let fl_post = (if st = `word_add conn (word 1752):int64` then
    l972cc_fnd asl `read (memory :> bytes8 (word_add conn (word 1788))) s' =
      word_and ofl (word 251)`
   else l972cc_fnd asl `read (memory :> bytes8 (word_add conn (word 1908))) s'
      = word_and flb (word 251)`) in
  let inst = ISPECL [st; `live:H->(int64#num)list`; `h1:H`; `s:armstate`;
                     `s':armstate`] S2N_L972CC_STUFFER in
  (MP_TAC inst THEN ANTS_TAC THENL
    [REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            (REWRITE_TAC geqs THEN REWRITE_TAC[fl_post; l972cc_bits] THEN
             NO_TAC);
            l972ccx_keep_tac S2N_L972CC_FRAME_BYTES];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972cc_cl_bufs : tactic =
  REWRITE_TAC[S2N_L972CC_BUFS] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [l972cc_stuffer_closer `word_add conn (word 1752):int64`;
    l972cc_stuffer_closer `word_add conn (word 1872):int64`];;

(* the folded atoms of handshake.io and of out at the entry state *)
let l972cc_hio_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISJ1_TAC THEN REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC)])]) (asl,w);;

let l972cc_cl_hio : tactic = fun (asl,w) ->
  let hio_s = TAC_PROOF((asl, `s2n_int_hio conn (live:H->(int64#num)list)
    (h1:H) (tls_ev_msgs (tr:tls_ev list)) s`), l972cc_hio_s) in
  let inst = ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`;
    `tls_ev_msgs (tr:tls_ev list)`; `s:armstate`; `s':armstate`]
    S2N_L972CC_HIO in
  let fl_post = l972cc_fnd asl `read (memory :> bytes8 (word_add conn
     (word 1908))) s' = word_and flb (word 251)` in
  let geqs = hfr_geqs asl in
  (MP_TAC inst THEN ANTS_TAC THENL
    [CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC hio_s;
            (REWRITE_TAC geqs THEN REWRITE_TAC[fl_post; l972cc_bits] THEN
             NO_TAC);
            l972ccx_keep_tac S2N_L972CC_FRAME_BYTES];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972cc_int_out_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF; tls_g_S; WORD_ADD_0] THEN
   REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
          (DISCH_TAC THEN
           FIRST_ASSUM(MP_TAC o check (fun th ->
             concl th = `~(obdata = word 0:int64)`)) THEN
           ASM_REWRITE_TAC[])]) (asl,w);;

let l972cc_cl_int_out : tactic = fun (asl,w) ->
  let ios = TAC_PROOF((asl, `s2n_int_out pc conn (live:H->(int64#num)list)
    (h1:H) (TlsGhost ss tr [EvCcs F] ri ro R rest S inp) s`),
    l972cc_int_out_s) in
  let inst = ISPECL [`pc:num`; `conn:int64`; `live:H->(int64#num)list`;
    `h1:H`; `TlsGhost ss tr [EvCcs F] ri ro R rest S inp`;
    `TlsGhost ss (APPEND tr [EvCcs F]) [] ri ro R rest S inp`;
    `s:armstate`; `s':armstate`] S2N_L972CC_INT_OUT in
  let suite = snd (find (fun (_,t) -> hfr_has_head "s2n_int_suite" t) asl) in
  let suite' = CONJUNCTS (REWRITE_RULE[s2n_int_suite; LET_DEF; LET_END_DEF;
    WORD_ADD_0] suite) in
  (MP_TAC inst THEN ANTS_TAC THENL
    [REWRITE_TAC[S2N_WORD_ADD_NEST; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC ios;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun th -> if exists (fun t -> concl t = concl th) []
              then NO_TAC else NO_TAC);
            FIRST (map ACCEPT_TAC suite');
            (REWRITE_TAC[l972cc_fnd asl `read (memory :> bytes8 (word_add conn
               (word 1788))) s' = word_and ofl (word 251)`;
                         l972cc_fnd asl `ofl = word 3:byte`] THEN
             CONV_TAC WORD_REDUCE_CONV THEN NO_TAC);
            l972ccx_keep_tac S2N_L972CC_FRAME_BYTES];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972cc_keep_round (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let reads = hfr_inner_reads `s':armstate` w in
    let eqs = mapfilter (fun r -> l972ccx_agree_eq flem fr asl r) reads in
    if eqs = [] then failwith "l972cc_keep_round: no progress" else
    GEN_REWRITE_TAC DEPTH_CONV (eqs @ hfr_geqs asl) (asl,w);;

(* the post facts that give the reads of the frame, with mn1 *)
let l972cc_post_rw_tac : tactic =
  fun (asl,w) ->
    let post = map snd (filter (fun (_,th) -> hfr_is_post_eq th &&
      concl th <> `read (memory :> bytes32 (word_add conn (word 2032))) s' =
        word (s2n_advance_message_next_gcc13_O2 sm cmode (val (htype:int32))
          (val (mn:int32)))`) asl) in
    GEN_REWRITE_TAC DEPTH_CONV post (asl,w);;

let l972cc_keep_iter_tac (flem:thm) : tactic =
  TRY l972cc_post_rw_tac THEN REPEAT (l972cc_keep_round flem);;

let l972cc_cl_pos : tactic = fun (asl,w) ->
  let flem = S2N_L972CC_FRAME_BYTES in
  let geqs = hfr_geqs asl in
  let v2 = l972cc_fnd asl `val(word 2:int32) = 2` in
  let vm = l972cc_fnd asl `val(word mn1:int32) = mn1` in
  let smw = l972cc_fnd asl `sm = word 2:int32` in
  (REWRITE_TAC[s2n_srv_pos_ok; LET_DEF; LET_END_DEF] THEN
   l972cc_keep_iter_tac flem THEN
   REWRITE_TAC geqs THEN REWRITE_TAC[smw; v2; vm] THEN
   TRY DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

let l972cc_cl_fields : tactic = fun (asl,w) ->
  let flem = S2N_L972CC_FRAME_BYTES in
  let geqs = hfr_geqs asl in
  let v2 = l972cc_fnd asl `val(word 2:int32) = 2` in
  let vm = l972cc_fnd asl `val(word mn1:int32) = mn1` in
  let smw = l972cc_fnd asl `sm = word 2:int32` in
  (REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
   l972cc_keep_iter_tac flem THEN
   REWRITE_TAC geqs THEN REWRITE_TAC[smw; v2; vm; TLS_EV_MSGS_APPEND_CCS] THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

let l972cc_done_defs =
  [s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core;
   s2n_imw_done; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R;
   tls_g_rest; tls_g_S; tls_g_inp; TLS_EV_MSGS_APPEND_CCS; tls_ev_msgs;
   APPEND_NIL];;

let l972cc_atom_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972cc_cl_inv_abs THEN NO_TAC;
         l972cc_cl_head THEN NO_TAC;
         l972cc_cl_wire THEN NO_TAC;
         l972cc_cl_out THEN NO_TAC;
         l972cc_cl_iost THEN NO_TAC;
         l972cc_cl_pos THEN NO_TAC;
         l972cc_cl_fields THEN NO_TAC;
         l972cc_cl_bufs THEN NO_TAC;
         l972cc_cl_hio THEN NO_TAC;
         l972cc_cl_int_out THEN NO_TAC;
         (REWRITE_TAC[S2N_L972CC_REL_REC] THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[S2N_L972CC_MISC] THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[S2N_L972CC_HASHES] THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[S2N_L972CC_KEX] THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[distinctness "list"] THEN NO_TAC);
         (REWRITE_TAC[S2N_SRV_FL_POS_NIL] THEN NO_TAC);
         (REWRITE_TAC[s2n_srv_io_ro; tls_g_fl; LET_DEF; LET_END_DEF;
                      distinctness "list"] THEN NO_TAC)];;

let l972cc_inv_tac : tactic =
  REWRITE_TAC l972cc_done_defs THEN REPEAT CONJ_TAC THEN l972cc_atom_close;;


(* ----------------------------------------------------------------------- *)
(* G: the rest of the postcondition                                        *)
(* ----------------------------------------------------------------------- *)

let l972cc_reg_goal : tactic = fun (asl,w) ->
  let l = lhs w in
  let r1 = snd (find (fun (_,t) -> let c = concl t in is_eq c && lhs c = l &&
    (rand (rhs c) = rand l ||  true) && (try rator (rhs c) = rator l with
      Failure _ -> false)) asl) in
  let l2 = rhs (concl r1) in
  let r2 = snd (find (fun (_,t) -> let c = concl t in is_eq c && lhs c = l2)
    asl) in
  (REWRITE_TAC[r1; r2]) (asl,w);;

let l972cc_cl_regs : tactic = fun (asl,w) ->
  let flem = S2N_L972CC_FRAME_BYTES in
  (REWRITE_TAC[s2n_imw_regs] THEN REPEAT CONJ_TAC THEN
   FIRST
    [(MP_TAC(SPECL [`s:armstate`; `s':armstate`; `word pc:int64`;
        `s2n_tls_libs2n_gcc13_O2_mc`] S2N_L972CC_LOADED) THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] THEN
          l972ccx_keep_tac flem;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC]);
     (l972cc_reg_goal THEN NO_TAC);
     (l972cc_keep_iter_tac flem THEN FIRST [REFL_TAC; FIRST_ASSUM
       ACCEPT_TAC])]) (asl,w);;

let l972cc_live_facts_tac : tactic = fun (asl,w) ->
  let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
  let live_blk blk = (try snd (find (fun (_,t) -> concl t =
      mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`, blk),
              `(live:H->(int64#num)list) h1`)) asl)
    with Failure _ -> failwith ("live_facts: no MEM " ^ string_of_term blk)) in
  let mk blk contained_th =
    MATCH_MP S2N_HFR_EX_SUB (CONJ (MATCH_MP S2N_HFR_MEM_EX (live_blk blk))
                                  contained_th) in
  let c1 = ctac `contained (word_add (conn:int64) (word 1776),13) (conn,4280)`
    hfr_cont_leaf in
  let c2 = ctac `contained (word_add (conn:int64) (word 1896),13) (conn,4280)`
    hfr_cont_leaf in
  let c3 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
    hfr_cont_leaf in
  let c4 = ctac `contained (iodata:int64,val(hwm:int32))
    (iodata,val(hsize:int32))` hfr_cont_leaf in
  let c5 = ctac `contained (obdata:int64,val(ohwm:int32))
    (obdata,val(osize:int32))` hfr_cont_leaf in
  MAP_EVERY ASSUME_TAC
    [mk `(conn:int64,4280)` c1; mk `(conn:int64,4280)` c2;
     mk `(conn:int64,4280)` c3;
     mk `(iodata:int64,val(hsize:int32))` c4;
     mk `(obdata:int64,val(osize:int32))` c5] (asl,w);;

let l972cc_heap_keep_tac : tactic =
  fun (asl,w) ->
    let am = l972cc_fnd asl `allocator_model (regions:(int64#num)list) align
        (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
        (alloc:H->num->int64#H) (free:H->int64->H)` in
    let hr = l972cc_fnd asl `(heap_repr:H->armstate->bool) h1 s` in
    let ag = l972cc_ag_thm asl in
    let fr = hfr_find_frame asl in
    let wl = hfr_frame_regions fr in
    let win = TAC_PROOF((asl,
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        `\w:int64#num. ALL (nonoverlapping w) (regions:(int64#num)list) \/
                       EX (contained w) ((live:H->(int64#num)list) h1)`), wl)),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
             DISJ1_TAC THEN l972ccx_nov_all]) in
    ACCEPT_TAC (MATCH_MP S2N_HSL_HEAP_KEEP (CONJ am (CONJ hr (CONJ win ag))))
      (asl,w);;

let l972cc_measure_tac : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let me = l972cc_fnd asl `s2n_drv_measure conn (TlsGhost ss tr [EvCcs F] ri
     ro R rest S inp) s = n` in
  let me' = REWRITE_RULE (geqs @ [s2n_drv_measure; tls_g_inp]) me in
  let v1 = l972cc_fnd asl `val (read (memory :> bytes32 (word_add conn
     (word 2032))) s') = mn1` in
  let nx = l972cc_fnd asl `s2n_advance_message_next_gcc13_O2 (word 2) (word 0)
     (val (htype:int32)) (val (mn:int32)) = mn1` in
  let lt = REWRITE_RULE[nx] (SPECL [`word 2:int32`; `word 0:int32`;
     `val (htype:int32)`; `val (mn:int32)`] S2N_L972CC_NEXT_GT) in
  let lt30 = l972cc_fnd asl `mn1 < 30` in
  (REWRITE_TAC[s2n_drv_measure; s2n_imw_done; tls_g_inp; v1] THEN
   MP_TAC me' THEN MP_TAC lt THEN MP_TAC lt30 THEN ARITH_TAC) (asl,w);;

let l972cc_ex_facts_tac : tactic = fun (asl,w) ->
  let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
  let ex_blk blk = (try snd (find (fun (_,t) -> concl t =
      mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`contained:int64#num->int64#num->bool`, blk)),
        `regions:(int64#num)list`)) asl)
    with Failure _ -> failwith ("ex_facts: no EX " ^ string_of_term blk)) in
  let mk blk contained_th =
    MATCH_MP S2N_HFR_EX_SUB (CONJ (ex_blk blk) contained_th) in
  let c1 = ctac `contained (word_add (conn:int64) (word 1776),13) (conn,4280)`
    hfr_cont_leaf in
  let c2 = ctac `contained (word_add (conn:int64) (word 1896),13) (conn,4280)`
    hfr_cont_leaf in
  let c3 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
    hfr_cont_leaf in
  let c4 = ctac `contained (iodata:int64,val(hwm:int32))
    (iodata,val(hsize:int32))` hfr_cont_leaf in
  let c5 = ctac `contained (obdata:int64,val(ohwm:int32))
    (obdata,val(osize:int32))` hfr_cont_leaf in
  MAP_EVERY ASSUME_TAC
    [mk `(conn:int64,4280)` c1; mk `(conn:int64,4280)` c2;
     mk `(conn:int64,4280)` c3;
     mk `(iodata:int64,val(hsize:int32))` c4;
     mk `(obdata:int64,val(osize:int32))` c5] (asl,w);;

let l972cc_cont_win : tactic =
  REWRITE_TAC[S2N_L972CC_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[ARITH_RULE `96 + (sk + 2080) = sk + 2176`] THEN
  MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC;;

let l972cc_sub_leaf_tac =
  let cont_tac =
    ALLOC_CONTAINED_TAC ORELSE l972cc_cont_win in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let l972cc_sub_tac idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> l972cc_sub_leaf_tac g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let l972cc_frame_goal_tac : tactic =
  fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let tr = snd(find (is_frame_between s s' o snd) asl) in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    (MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; l972cc_sub_tac idem]) (asl,w);;

let l972cc_cl_ht : tactic =
  l972cc_keep_iter_tac S2N_L972CC_FRAME_BYTES THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

let l972cc_cl_mn : tactic = fun (asl,w) ->
  let p = l972cc_fnd asl `read (memory :> bytes32 (word_add conn (word 2032)))
    s' =
        word (s2n_advance_message_next_gcc13_O2 sm cmode (val (htype:int32))
          (val (mn:int32)))` in
  let smw = l972cc_fnd asl `sm = word 2:int32` in
  let cmw = l972cc_fnd asl `cmode = word 0:int32` in
  let htw = l972cc_fnd asl `htype = word t0:int32` in
  let mnw = l972cc_fnd asl `mn = word m0:int32` in
  (REWRITE_TAC[p; smw; cmw; htw; mnw]) (asl,w);;

let l972cc_after_post : tactic =
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [l972ccx_keep_tac S2N_L972CC_FRAME_BYTES;
      DISJ1_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [l972cc_cl_regs; ALL_TAC] THEN
      EXISTS_TAC `h1:H` THEN
      CONJ_TAC THENL [l972cc_heap_keep_tac; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [l972cc_cl_ht; ALL_TAC] THEN
      CONJ_TAC THENL [l972cc_cl_mn; ALL_TAC] THEN
      CONJ_TAC THENL [l972cc_cl_ht; ALL_TAC] THEN
      CONJ_TAC THENL [l972cc_inv_tac; l972cc_measure_tac]];
    l972cc_frame_goal_tac];;
