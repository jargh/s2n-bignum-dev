(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE HEAD INVARIANT THAT READ THE HEAP, AFTER A READ THAT     *)
(* RETURNS BEFORE THE HEADER OF THE RECORD IS COMPLETE: the proof of         *)
(* S2N_RRS_KX5 (s2n_rrs_kx5_spec.ml), from the transfer lemmas of            *)
(* s2n_rrs_kx5_lemmas.ml. The context is the one of the proofs of the        *)
(* blindness lemmas of s2n_rio_kblind_proof.ml: the head invariant at s is   *)
(* split into its parts, the facts of the zone of the read (the window is    *)
(* apart from it, the zone is in live blocks or apart from the allocator's   *)
(* regions, the package of the facts about the blocks) are derived, and the  *)
(* three parts at s' are the transfers of the parts at s. The proof is one   *)
(* run for the two cases of the block of buffer_in (the one that the read    *)
(* allocates, or the old one).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_kx5_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_kx5_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The tactics of the zone: the block of buffer_in, the facts of the         *)
(* environment and of the package, the window against the zone               *)
(* (the tactics of s2n_rio_kblind_proof.ml, which has the part Kx            *)
(* out of its split).                                                        *)
(* ------------------------------------------------------------------------- *)

(* a name for the value of a term, without rewriting the assumptions *)
let rrs_kx_name_tac (t:term) (v:term) : tactic =
  SUBGOAL_THEN (mk_exists(v, mk_eq(t,v))) (X_CHOOSE_THEN v ASSUME_TAC) THENL
   [EXISTS_TAC t THEN REFL_TAC; ALL_TAC];;

let rrs_kx_t_dt =
  parse_term "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
                   (s:armstate)";;
let rrs_kx_t_sz =
  parse_term "val(read (memory :> bytes32
                (word_add (conn:int64) (word 1680))) (s:armstate))";;
let rrs_kx_t_msg =
  parse_term "tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))";;

(* the block of buffer_in, the facts of the environment, the heap facts *)
let rrs_kx_prep1 : tactic =
  rrs_kx_name_tac rrs_kx_t_dt `hd:int64` THEN
  rrs_kx_name_tac rrs_kx_t_sz `hs:num` THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then ASSUME_TAC(MATCH_MP S2N_RKZ_HEAP_CONN th) else NO_TAC) THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKZ_ENV_FACTS2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the facts about buffer_in (a block or none) and the package of facts *)
let rrs_kx_prep2 : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; rrs_kx_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`;
                `hd:int64`; `hs:num`] S2N_RKZ_BB_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; rrs_kx_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKZ_PKG_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the window is apart from the zone, the zone is in a live block or apart  *)
(* from the allocator's regions                                              *)
let rrs_kx_t_sw =
  parse_term "(word_sub (stackpointer:int64) (word (sk + 130832)),
               sk + 130832)";;
let rrs_kx_t_tl = parse_term "(tlsb:int64,libs2n_tls_size)";;
let rrs_kx_t_el = parse_term "(eloc:int64,4)";;
let rrs_kx_t_iw = parse_term "(io:int64,iol:num)";;
let rrs_kx_t_L =
  parse_term "FILTER (\\b. ~(b = (hd:int64,hs:num)))
                     ((live:H->(int64#num)list) (h:H))";;

let rrs_kx_prep3 : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                rrs_kx_t_sw; rrs_kx_t_tl; rrs_kx_t_el; rrs_kx_t_iw;
                `s:armstate`] S2N_RKZ_ZF_F) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; rrs_kx_t_L] S2N_RKZ_ZOK_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;


let rrs_kx_k_split_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head "s2n_mp_K" th
    then MAP_EVERY ASSUME_TAC
      (CONJUNCTS (REWRITE_RULE[S2N_RIO_K_SPLIT; s2n_rio_Kn; s2n_rio_Ka;
                               s2n_rio_Kr; s2n_rio_Kx] th))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts that the transfer lemmas ask of the context.                    *)
(* ------------------------------------------------------------------------- *)

(* a fact of the goal by its term *)
let rrs_asm_term (asl:(string*thm) list) (t:term) : thm =
  snd(find (fun (_,th) -> aconv (concl th) t) asl);;

let rrs_asm_head (n:string) (asl:(string*thm) list) : thm =
  snd(find (fun (_,th) -> rrs_has_head n th) asl);;

(* the facts that the transfer lemmas ask of the context *)
let rrs_kx5_facts : tactic = fun (asl,w) ->
  let zf = rrs_asm_head "s2n_rkz_zf" asl in
  let zfargs = snd(strip_comb(concl zf)) in
  let bigl = el 6 zfargs and bigw = el 7 zfargs in
  let zok = rrs_asm_head "s2n_rkz_zok" asl in
  let regions = el 7 (snd(strip_comb(concl zok))) in
  let live = `live:H->(int64#num)list` and h = `h:H` in
  let mk_agr = list_mk_icomb "s2n_rkz_agr" [bigw; regions; live; h;
    `s:armstate`; `s':armstate`] in
  let agr_th = rrs_pq_prove asl mk_agr
    (REWRITE_TAC[s2n_rkz_agr] THEN FIRST_ASSUM ACCEPT_TAC) in
  (* the three kept regions *)
  let kept = rrs_asm_head "ALL" asl in
  ignore kept;
  let kept3 = snd(find (fun (_,th) -> aconv (concl th) rrs_kx5_kept3) asl) in
  let kept_ths = CONJUNCTS (REWRITE_RULE[ALL] kept3) in
  (* the members of the list of the zone are live blocks *)
  let memt = `MEM:int64#num->(int64#num)list->bool` in
  let b = `b:int64#num` in
  let l_live = rrs_pq_prove asl
    (mk_forall(b, mk_imp(mk_comb(mk_comb(memt,b),bigl),
                         mk_comb(mk_comb(memt,b),mk_comb(live,h)))))
    (REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]) in
  let refl_th = REFL bigl in
  MAP_EVERY ASSUME_TAC ([agr_th; l_live; refl_th] @ kept_ths) (asl,w);;

let rrs_kx5_facts2 : tactic = fun (asl,w) ->
  let ih = rrs_asm_head "s2n_int_heap" asl in
  let shape = find (rrs_has_head "s2n_int_shape")
                (CONJUNCTS (REWRITE_RULE[S2N_MP_INT_HEAP_SPLIT] ih)) in
  let shf = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF;
                            S2N_WORD_ADD_NEST] shape)) in
  let bf = rrs_asm_head "s2n_int_bufs" asl in
  let bfs = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF;
                            LET_END_DEF; S2N_WORD_ADD_NEST] bf)) in
  let hk = find (fun th -> aconv (concl th)
    `s2n_mp_heap_k pc cfg (conn:int64) (live:H->(int64#num)list) (h:H)
       (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
    (map snd asl) in
  let hks = CONJUNCTS (REWRITE_RULE[S2N_RRS_HEAPK_SPLIT] hk) in
  let all1 = find (fun th -> rrs_has_head "ALL" th &&
    aconv (concl th) `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list)
      (h:H))) (s2n_owned (conn:int64) (s:armstate))`) hks in
  let pw = find (rrs_has_head "PAIRWISE") hks in
  let bit0 = find (fun th -> aconv (concl th) `bit 0 (read (memory :> bytes8
    (word_add (conn:int64) (word 1708))) (s:armstate))`) shf in
  let c22 = rrs_asm_term asl `read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate) = hd` in
  let c21 = rrs_asm_term asl `val(read (memory :> bytes32 (word_add
    (conn:int64) (word 1680))) (s:armstate)) = hs` in
  let c5 = rrs_asm_term asl `hd:int64 = word 0 ==> hs = 0` in
  let hioblk = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `hd:int64`; `hs:num`; `s:armstate`] S2N_RRS_HIO_BLK)
                  (end_itlist CONJ [all1; pw; bit0; c22; c21; c5]) in
  let wc_le_size = rrs_pq_prove (map (fun th -> ("",th)) bfs @ asl)
    `val(read (memory :> bytes32 (word_add (conn:int64) (word 1900)))
      (s:armstate)) <=
     val(read (memory :> bytes32 (word_add conn (word 1880))) s)`
    (MP_TAC(find (fun th -> aconv (concl th) `val (read (memory :> bytes32
      (word_add (conn:int64) (word 1900))) (s:armstate)) <= val (read (memory
      :> bytes32 (word_add conn (word 1904))) s)`) bfs) THEN
     MP_TAC(find (fun th -> aconv (concl th) `val (read (memory :> bytes32
       (word_add (conn:int64) (word 1904))) (s:armstate)) <= val (read (memory
       :> bytes32 (word_add conn (word 1880))) s)`) bfs) THEN
     ARITH_TAC) in
  let pkgf = S2N_RKZ_PKG_FACTS (rrs_asm_head "s2n_rkz_pkg" asl) in
  MAP_EVERY ASSUME_TAC (shf @ bfs @ hks @ pkgf @ [hioblk; wc_le_size])
    (asl,w);;
let rrs_kx5_tac0 =
  REPEAT GEN_TAC THEN STRIP_TAC THEN rrs_kx_k_split_tac THEN
  rrs_kx_prep1 THEN rrs_kx_prep2 THEN rrs_kx_prep3 THEN
  rrs_kx5_facts THEN rrs_kx5_facts2;;

(* ------------------------------------------------------------------------- *)
(* The ties of the ghost states, and the proof.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_HB_TIE = prove
 (`!(g:tls_ghost) (g':tls_ghost).
     tls_g_tr g' = tls_g_tr g /\ tls_g_ri g' = tls_g_ri g
     ==> tls_g_hb g' = tls_g_hb g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_g_hb] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let rrs_kx5_ties : tactic = fun (asl,w) ->
  let t1 = rrs_asm_term asl `tls_g_tr (g':tls_ghost) = tls_g_tr (g:tls_ghost)`
    in
  let t2 = rrs_asm_term asl `tls_g_ri (g':tls_ghost) = tls_g_ri (g:tls_ghost)`
    in
  let t3 = rrs_asm_term asl `tls_g_fl (g':tls_ghost) = tls_g_fl (g:tls_ghost)`
    in
  let hbt = MP (SPECL [`g:tls_ghost`; `g':tls_ghost`] S2N_RRS_HB_TIE) (CONJ t1
    t2) in
  REWRITE_TAC [t1; t3; hbt] (asl,w);;

let rrs_hd0 : tactic = fun (asl,w) ->
  let c22 = rrs_asm_term asl `read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate) = hd` in
  let c60 = rrs_asm_term asl `read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate) = word 0` in
  ASSUME_TAC (TRANS (SYM c22) c60) (asl,w);;
let rrs_kx5_tac =
  rrs_kx5_tac0 THEN rrs_kx5_ties THEN
  (CONJ_TAC THENL
   [S2N_XFER_TAC S2N_RRS_CH_XFER;
    (CONJ_TAC THENL
     [TRY rrs_hd0 THEN
      FIRST [S2N_XFER_TAC S2N_RRS_HEAPK_A; S2N_XFER_TAC S2N_RRS_HEAPK_B];
      S2N_XFER_TAC S2N_RRS_IO_XFER])]);;

let S2N_RRS_KX5 = prove(S2N_RRS_KX5_STMT, rrs_kx5_tac);;
