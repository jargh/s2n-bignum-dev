(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RIO_KBLIND_N of s2n_rio_kblind_spec.ml: the part  *)
(* Kn of the invariant of the call of s2n_read_full_record in                *)
(* s2n_handshake_read_io holds at every state that agrees with the state     *)
(* before the call outside the regions that the call writes, the client's    *)
(* record MAC and sequence number of the two blocks of crypto parameters     *)
(* and the region of AWS-LC, except on the free bytes of the allocator, for  *)
(* every outcome of the call. The proof is that of S2N_RIO_KBLIND_F         *)
(* (s2n_rio_kblind_proof.ml) in the zone of s2n_rio_kzone_n.ml, where the    *)
(* blocks of crypto parameters are replaced by their pieces that the read    *)
(* does not write.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_n.ml";;

(* ------------------------------------------------------------------------- *)
(* The tactics, as those of F: the facts of the environment, the package of  *)
(* facts of the zone, the window apart from the zone, the parts.             *)
(* ------------------------------------------------------------------------- *)

let s2n_rkn_prep1 : tactic =
  s2n_rkz_f_prep1 THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKN_ENV_FACTS)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  (fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      try ASSUME_TAC(MATCH_MP S2N_RKN_WIN_KNOWN0 th) with Failure _ -> ALL_TAC)
      asl (asl,w));;
let s2n_rkn_prep2 : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; s2n_rkz_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`;
                `hd:int64`; `hs:num`] S2N_RKZ_BB_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; s2n_rkz_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKN_PKG_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; s2n_rkz_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`]
               S2N_RKN_HEAP_CP) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;
let s2n_rkn_t_L1 = parse_term
  "FILTER (\\b. ~(b = (hd:int64,hs:num))) ((live:H->(int64#num)list) (h:H))";;
let s2n_rkn_t_kaw = parse_term "(ka:int64,kl:num)";;
let s2n_rkn_t_LN = parse_term
  "s2n_rkn_list (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
                (hs:num) (s:armstate)";;

let s2n_rkn_prep3 : tactic =
  (* the zone of the live blocks is in order *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKN_ZOK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the window of F, apart from the zone of F (without the region of    *)
  (* AWS-LC)                                                               *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `0`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                s2n_rkz_t_sw; s2n_rkz_t_tl; s2n_rkz_t_el; s2n_rkz_t_iw;
                `s:armstate`] S2N_RKZ_ZF_F) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the region of AWS-LC, apart from the zone of F *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `0`; `io:int64`; `iol:num`;
                `conn:int64`; s2n_rkn_t_L1; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; s2n_rkn_t_kaw]
               S2N_RKZ_ZF_WIN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;
let s2n_rkn_ini_t = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 168))) (s:armstate)";;
let s2n_rkn_sec_t = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 176))) (s:armstate)";;

let s2n_rkn_wcp_tac (p:term) (q:term) (off:int) (n:int) (first:bool) : tactic =
  let tm x = mk_small_numeral x in
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`; p; q; tm off; tm n] S2N_RKN_ZF_WCP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      (if off = 40 then DISJ1_TAC THEN CONJ_TAC THEN REFL_TAC
       else DISJ2_TAC THEN CONJ_TAC THEN REFL_TAC);
      (if first then DISJ1_TAC THEN CONJ_TAC THEN REFL_TAC
       else DISJ2_TAC THEN CONJ_TAC THEN REFL_TAC)];
    DISCH_TAC];;

let s2n_rkn_prep4 : tactic =
  FIRST_ASSUM(fun th ->
    if rkz_head_is "s2n_rkz_pkgc" (concl th)
    then ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[s2n_rkz_pkgc; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKN_ZONE_SUB) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the windows of F and the region of AWS-LC, apart from the zone of N *)
  FIRST_ASSUM(fun th ->
    if rkz_head_is "s2n_rkz_zf" (concl th)
    then FIRST_ASSUM(fun sub ->
           if rkz_head_is "ALL" (concl sub) &&
              rkz_has_const "EX" (concl sub) && rkz_has_const "contained"
                (concl sub) && rkz_has_const "s2n_rkn_list" (concl sub)
           then ASSUME_TAC(MATCH_MP S2N_RKN_ZF_SUB
                  (CONJ (REWRITE_RULE[s2n_rkz_zf] th) sub))
           else NO_TAC)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if rkz_head_is "ALL" (concl th) &&
       can (find_term (fun t -> t = s2n_rkn_t_kaw)) (concl th) &&
       rkz_has_const "s2n_rkz_zone" (concl th)
    then FIRST_ASSUM(fun sub ->
           if rkz_head_is "ALL" (concl sub) &&
              rkz_has_const "EX" (concl sub) && rkz_has_const "contained"
                (concl sub) && rkz_has_const "s2n_rkn_list" (concl sub)
           then ASSUME_TAC(MATCH_MP S2N_RKN_ZONE_SUB1 (CONJ th sub))
           else NO_TAC)
    else NO_TAC) THEN
  (* the windows in the crypto parameter blocks *)
  s2n_rkn_wcp_tac s2n_rkn_ini_t s2n_rkn_sec_t 40 432 true THEN
  s2n_rkn_wcp_tac s2n_rkn_ini_t s2n_rkn_sec_t 936 8 true THEN
  s2n_rkn_wcp_tac s2n_rkn_sec_t s2n_rkn_ini_t 40 432 false THEN
  s2n_rkn_wcp_tac s2n_rkn_sec_t s2n_rkn_ini_t 936 8 false;;
let s2n_rkn_zf_stmt = parse_term
 "s2n_rkz_zf pc ka 0 io iol (conn:int64)
    (s2n_rkn_list conn (live:H->(int64#num)list) (h:H) (hd:int64) (hs:num)
       (s:armstate))
    (APPEND (s2n_rio_wrd conn s)
       (APPEND (s2n_rio_wcp conn s)
          [(word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832);
           (tlsb:int64,libs2n_tls_size); (eloc:int64,4); (io:int64,iol:num);
           (ka:int64,kl:num)]))";;
let s2n_rkn_prep5 : tactic =
  FIRST_ASSUM(fun th ->
    if rkz_head_is "ALL" (concl th) &&
       rkz_has_const "s2n_rio_wrd" (concl th) &&
       rkz_has_const "s2n_rkn_list" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL] th))
    else NO_TAC) THEN
  SUBGOAL_THEN s2n_rkn_zf_stmt ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rkz_zf; s2n_rio_wcp; ALL_APPEND; ALL] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;
let s2n_rkn_prep6 : tactic =
  MP_TAC(SPECL [`P:tls_prims`; `g:tls_ghost`; `g':tls_ghost`]
                S2N_RKZ_G_OUT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_RKZ_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_rio_Kn] THEN DISCH_TAC THEN
  REWRITE_TAC[ASSUME s2n_rkz_t_gtr; ASSUME s2n_rkz_t_gfl;
              ASSUME s2n_rkz_t_gss; ASSUME s2n_rkz_t_gro] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rkz_head_is "tls_g_out" (lhs(concl th))
    then REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC;;
let S2N_RKN_PART_TAC : tactic = fun (asl,w) ->
  let name = (try fst(dest_const(fst(strip_comb w))) with Failure _ -> "") in
  (match name with
     "s2n_int_hio" ->
       s2n_rkz_mono_tac S2N_RKZ_MONO_HIO THEN S2N_RKN_XFER_ANY_TAC
   | "s2n_srv_heap" ->
       s2n_rkz_mono_tac S2N_RKZ_MONO_HEAP THEN S2N_RKN_XFER_ANY_TAC
   | "s2n_int_out" ->
       MATCH_MP_TAC S2N_RKZ_INT_OUT_G THEN EXISTS_TAC `g:tls_ghost` THEN
       CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         s2n_rkz_mono_tac S2N_RKZ_MONO_OUT THEN S2N_RKN_XFER_ANY_TAC]
   | "s2n_rio_misc_rest" ->
       MATCH_MP_TAC S2N_RKZ_MISC_REST_G THEN EXISTS_TAC `g:tls_ghost` THEN
       REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC; S2N_RKN_XFER_ANY_TAC]
   | _ -> S2N_RKN_XFER_ANY_TAC) (asl,w);;
(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_N: every outcome.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_N_PROVED = prove(S2N_RIO_KBLIND_N_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkz_k_split_tac THEN
  s2n_rkn_prep1 THEN s2n_rkn_prep2 THEN s2n_rkn_prep3 THEN s2n_rkn_prep4 THEN
  s2n_rkn_prep5 THEN s2n_rkn_prep6 THEN
  S2N_RKN_PART_TAC);;
