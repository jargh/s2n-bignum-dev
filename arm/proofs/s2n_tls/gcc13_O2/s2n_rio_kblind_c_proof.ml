(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RIO_KBLIND_C of s2n_rio_kblind_c_spec.ml: the     *)
(* environment of the image, the configuration and the heap pointers of the  *)
(* connection hold at every state that agrees with the state before the call *)
(* outside the regions of N and the pointers client and server of the        *)
(* connection. The proof is that of S2N_RIO_KBLIND_N in the zone of          *)
(* s2n_rio_kzone_c.ml, which has the pointers cut out of the pieces of the   *)
(* connection; the heap part goes from the new heap model to the old one     *)
(* first.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_c_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_c.ml";;

(* a name for the value of a term, without rewriting the assumptions *)
let s2n_rkc_name_tac (t:term) (v:term) : tactic =
  SUBGOAL_THEN (mk_exists(v, mk_eq(t,v))) (X_CHOOSE_THEN v ASSUME_TAC) THENL
   [EXISTS_TAC t THEN REFL_TAC; ALL_TAC];;

(* the parts of K that the lemma is about, as assumptions *)
let s2n_rkc_k_split_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head "s2n_mp_K" th
    then MAP_EVERY ASSUME_TAC
      (filter (fun c -> not (negw_has_head "s2n_rio_Kx" c))
        (CONJUNCTS (REWRITE_RULE[S2N_RIO_K_SPLIT; s2n_rio_Kn; s2n_rio_Ka;
                                 s2n_rio_Kr] th)))
    else NO_TAC);;

let s2n_rkc_t_dt =
  parse_term "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
                   (s:armstate)";;
let s2n_rkc_t_sz =
  parse_term "val(read (memory :> bytes32
                (word_add (conn:int64) (word 1680))) (s:armstate))";;
let s2n_rkc_t_msg =
  parse_term "tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))";;

(* the block of buffer_in, the facts of the environment, the heap facts *)
let s2n_rkc_f_prep1 : tactic =
  s2n_rkc_name_tac s2n_rkc_t_dt `hd:int64` THEN
  s2n_rkc_name_tac s2n_rkc_t_sz `hs:num` THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then ASSUME_TAC(MATCH_MP S2N_RKC_HEAP_CONN th) else NO_TAC) THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKC_ENV_FACTS2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

let s2n_rkc_t_sw =
  parse_term "(word_sub (stackpointer:int64) (word (sk + 130832)),
               sk + 130832)";;
let s2n_rkc_t_tl = parse_term "(tlsb:int64,libs2n_tls_size)";;
let s2n_rkc_t_el = parse_term "(eloc:int64,4)";;
let s2n_rkc_t_iw = parse_term "(io:int64,iol:num)";;
let s2n_rkd_prep1 : tactic =
  s2n_rkc_f_prep1 THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKD_ENV_FACTS)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  (fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      try ASSUME_TAC(MATCH_MP S2N_RKD_WIN_KNOWN0 th) with Failure _ -> ALL_TAC)
      asl (asl,w));;
let s2n_rkd_prep2 : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; s2n_rkc_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`;
                `hd:int64`; `hs:num`] S2N_RKC_BB_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; s2n_rkc_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKD_PKG_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; s2n_rkc_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`]
               S2N_RKD_HEAP_CP) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;
let s2n_rkd_t_L1 = parse_term
  "FILTER (\\b. ~(b = (hd:int64,hs:num))) ((live:H->(int64#num)list) (h:H))";;
let s2n_rkd_t_kaw = parse_term "(ka:int64,kl:num)";;
let s2n_rkd_t_LN = parse_term
  "s2n_rkd_list (conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64)
                (hs:num) (s:armstate)";;

let s2n_rkd_prep3 : tactic =
  (* the zone of the live blocks is in order *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKD_ZOK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the window of F, apart from the zone of F (without the region of    *)
  (* AWS-LC)                                                               *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `0`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                s2n_rkc_t_sw; s2n_rkc_t_tl; s2n_rkc_t_el; s2n_rkc_t_iw;
                `s:armstate`] S2N_RKC_ZF_F) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the region of AWS-LC, apart from the zone of F *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `0`; `io:int64`; `iol:num`;
                `conn:int64`; s2n_rkd_t_L1; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; s2n_rkd_t_kaw]
               S2N_RKC_ZF_WIN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;
let s2n_rkd_ini_t = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 168))) (s:armstate)";;
let s2n_rkd_sec_t = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 176))) (s:armstate)";;

let s2n_rkd_wcp_tac (p:term) (q:term) (off:int) (n:int) (first:bool) : tactic =
  let tm x = mk_small_numeral x in
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`; p; q; tm off; tm n] S2N_RKD_ZF_WCP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      (if off = 40 then DISJ1_TAC THEN CONJ_TAC THEN REFL_TAC
       else DISJ2_TAC THEN CONJ_TAC THEN REFL_TAC);
      (if first then DISJ1_TAC THEN CONJ_TAC THEN REFL_TAC
       else DISJ2_TAC THEN CONJ_TAC THEN REFL_TAC)];
    DISCH_TAC];;

let s2n_rkd_prep4 : tactic =
  FIRST_ASSUM(fun th ->
    if rkc_head_is "s2n_rkc_pkgc" (concl th)
    then ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[s2n_rkc_pkgc; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `io:int64`; `iol:num`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKD_ZONE_SUB) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the windows of F and the region of AWS-LC, apart from the zone of N *)
  FIRST_ASSUM(fun th ->
    if rkc_head_is "s2n_rkc_zf" (concl th)
    then FIRST_ASSUM(fun sub ->
           if rkc_head_is "ALL" (concl sub) &&
              rkc_has_const "EX" (concl sub) && rkc_has_const "contained"
                (concl sub) && rkc_has_const "s2n_rkd_list" (concl sub)
           then ASSUME_TAC(MATCH_MP S2N_RKD_ZF_SUB
                  (CONJ (REWRITE_RULE[s2n_rkc_zf] th) sub))
           else NO_TAC)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if rkc_head_is "ALL" (concl th) &&
       can (find_term (fun t -> t = s2n_rkd_t_kaw)) (concl th) &&
       rkc_has_const "s2n_rkc_zone" (concl th)
    then FIRST_ASSUM(fun sub ->
           if rkc_head_is "ALL" (concl sub) &&
              rkc_has_const "EX" (concl sub) && rkc_has_const "contained"
                (concl sub) && rkc_has_const "s2n_rkd_list" (concl sub)
           then ASSUME_TAC(MATCH_MP S2N_RKD_ZONE_SUB1 (CONJ th sub))
           else NO_TAC)
    else NO_TAC) THEN
  (* the windows in the crypto parameter blocks *)
  s2n_rkd_wcp_tac s2n_rkd_ini_t s2n_rkd_sec_t 40 432 true THEN
  s2n_rkd_wcp_tac s2n_rkd_ini_t s2n_rkd_sec_t 936 8 true THEN
  s2n_rkd_wcp_tac s2n_rkd_sec_t s2n_rkd_ini_t 40 432 false THEN
  s2n_rkd_wcp_tac s2n_rkd_sec_t s2n_rkd_ini_t 936 8 false;;
let s2n_rkd_zf_stmt = parse_term
 "s2n_rkc_zf pc ka 0 io iol (conn:int64)
    (s2n_rkd_list conn (live:H->(int64#num)list) (h:H) (hd:int64) (hs:num)
       (s:armstate))
    (APPEND (s2n_rio_wrd conn s)
       (APPEND (s2n_rio_wcp conn s)
          [(word_sub (stackpointer:int64) (word (sk + 130832)),sk + 130832);
           (tlsb:int64,libs2n_tls_size); (eloc:int64,4); (io:int64,iol:num);
           (ka:int64,kl:num);
           (word_add (conn:int64) (word s2n_connection__client),8);
           (word_add (conn:int64) (word s2n_connection__server),8)]))";;
let s2n_rkd_prep5 : tactic =
  FIRST_ASSUM(fun th ->
    if rkc_head_is "ALL" (concl th) &&
       rkc_has_const "s2n_rio_wrd" (concl th) &&
       rkc_has_const "s2n_rkd_list" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL] th))
    else NO_TAC) THEN
  SUBGOAL_THEN s2n_rkd_zf_stmt ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rkc_zf; s2n_rio_wcp; ALL_APPEND; ALL] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;
let s2n_rkd_prep6 : tactic =
  REWRITE_TAC[S2N_RKC_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN REPEAT CONJ_TAC;;

(* a part of the invariant at s': the heap part goes from h' to h first   *)
let s2n_rkc_part_tac : tactic = fun (asl,w) ->
  let name = (try fst(dest_const(fst(strip_comb w))) with Failure _ -> "") in
  (if name = "s2n_srv_heap"
   then MATCH_MP_TAC S2N_RKC_MONO_HEAP THEN EXISTS_TAC `h:H` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        S2N_RKD_XFER_ANY_TAC
   else S2N_RKD_XFER_ANY_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_C.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_C_PROVED = prove(S2N_RIO_KBLIND_C_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkc_k_split_tac THEN
  s2n_rkd_prep1 THEN s2n_rkd_prep2 THEN s2n_rkd_prep3 THEN s2n_rkd_prep4 THEN
  s2n_rkd_prep5 THEN s2n_rkd_prep6 THEN
  s2n_rkc_part_tac);;
