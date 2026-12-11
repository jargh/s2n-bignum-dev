(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 4 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_03.ml";;

(* ------------------------------------------------------------------------- *)
(* S2N_MP_PEND: the invariant of a receive handler at its call, and the      *)
(* facts of the contract about handshake.io, from the invariant inside the   *)
(* function and what the code wrote up to the call.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_BYTELIST_0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist (a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_MP_NORM_CONV =
  DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV;;

let S2N_MP_UNF_TAC defs =
  REWRITE_TAC (defs @ [LET_DEF; LET_END_DEF; ALL]) THEN
  CONV_TAC S2N_MP_NORM_CONV;;

let S2N_MP_KEEP_RW_TAC =
  W(fun (asl,w) ->
    let eqs = s2n_mp_keep_eqs asl `s:armstate` `s':armstate` w
        [("bytes32",1896);("bytes32",1900);("bytes32",1904);
         ("bytes32",1736)] in
    REWRITE_TAC eqs);;

let S2N_MP_CALL_RW_TAC =
  W(fun (asl,w) ->
    let ths = map snd (filter (fun (_,th) ->
       let c = concl th in
       is_eq c &&
       (match s2n_mp_conn_read (lhs c) with
          Some("bytes32",k,st) ->
            st = `s':armstate` && mem k [1896;1900;1904;1736]
        | _ -> false)) asl) in
    REWRITE_TAC ths);;

(* the facts of the assumption of a given head at s as conjuncts *)
let S2N_MP_CONJ_FACTS hd defs =
  FIRST_ASSUM(fun th ->
    if s2n_mp_hd (concl th) = hd && rand(concl th) = `s:armstate` then
      let th' = CONV_RULE S2N_MP_NORM_CONV
        (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF; ALL]) th) in
      MAP_EVERY ASSUME_TAC (CONJUNCTS th')
    else NO_TAC);;

let rec s2n_mp_deep_conjs th =
  if is_conj (concl th) then
    flat (map s2n_mp_deep_conjs (CONJUNCTS th))
  else [th];;

(* the deep conjuncts of the assumption of a given head at s, unfolded *)
let S2N_MP_DEEP_FACTS hd defs =
  FIRST_ASSUM(fun th ->
    if s2n_mp_hd (concl th) = hd && rand(concl th) = `s:armstate` then
      let th' = CONV_RULE S2N_MP_NORM_CONV
        (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF; ALL]) th) in
      MAP_EVERY ASSUME_TAC (s2n_mp_deep_conjs th')
    else NO_TAC);;

(* a predicate of the connection that the call does not change *)
let S2N_MP_SAME_TAC hd defs =
  S2N_MP_UNF_TAC defs THEN S2N_MP_KEEP_RW_TAC THEN
  S2N_MP_DEEP_FACTS hd defs THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_MP_MOD32 = prove
 (`!n. n <= 17413 ==> n MOD 4294967296 = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_MP_HIO_SIZE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate).
     s2n_int_hio conn live h ms s /\ ~(tls_nfin ms = 2)
     ==> 17413 <= val(read (memory :> bytes32
                    (word_add conn (word 1880))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;


let S2N_MP_KEEP8_TAC k =
  SUBGOAL_THEN (mk_eq(parse_term (Printf.sprintf "read (memory :> bytes8 \
    (word_add conn (word %d))) s'" k),
                      parse_term (Printf.sprintf "read (memory :> bytes8 \
                        (word_add conn (word %d))) s" k)))
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun ag ->
      if (match concl ag with Comb(Const("!",_),_) -> true | _ -> false) &&
         can (find_term (fun t -> try fst(dest_const t) = "s2n_mp_wcall" with
           Failure _ -> false)) (concl ag)
      then MP_TAC(SPEC (parse_term (Printf.sprintf "word_add conn (word \
        %d):int64" k)) ag)
      else NO_TAC) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL; s2n_mp_wcall] THEN REPEAT CONJ_TAC THEN
      FIRST [S2N_MP_APART_CONN_TAC; NONOVERLAPPING_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_MP_PEND_IN_TAC =
  W(fun (asl,w) ->
    let nfin = snd(find (fun (_,th) ->
      concl th = `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2)`) asl)
        in
    REWRITE_TAC[MATCH_MP S2N_MP_PEND_SPLIT nfin] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      (FIRST_ASSUM(fun th ->
         if concl th = `tls_g_rest (g:tls_ghost) = []`
         then REWRITE_TAC[th] else NO_TAC) THEN
       ACCEPT_TAC S2N_MP_REC_INCOMPLETE_NIL);
      FIRST_ASSUM(fun th ->
        match concl th with
          Comb(Const("?",_),Abs(v,b)) when s2n_mp_hd b = "tls_view_mid" ->
            X_CHOOSE_THEN v (fun vth ->
              EXISTS_TAC v THEN ACCEPT_TAC (MATCH_MP S2N_MP_VIEW_OF_MID vth))
                th
        | _ -> NO_TAC);
      (REWRITE_TAC[s2n_srv_pending_in_h] THEN DISJ2_TAC THEN CONJ_TAC THENL
        [S2N_MP_UNF_TAC [s2n_srv_record_consumed] THEN S2N_MP_KEEP_RW_TAC THEN
         S2N_MP_CALL_RW_TAC THEN
         S2N_MP_CONJ_FACTS "s2n_drv_in_rec" [s2n_drv_in_rec] THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC])]);;


let S2N_MP_PE_INTRO_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_drv_inv_mid" (concl th) then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[S2N_MP_MID_SPLIT] th))
    else NO_TAC);;

let S2N_MP_PE_AGREE_TAC =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1)) (s2n_mp_wcall conn stackpointer sk w
     tlsb s)
             ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s2n_mp_wcall conn stackpointer sk w tlsb s`; `a:int64`;
      `s:armstate`; `s':armstate`]
            (CONJUNCT2(CONJUNCT2 S2N_MP_FRAME_KEEP))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_MP_PE_NOTBIT_TAC =
  SUBGOAL_THEN `~bit 0 (read (memory :> bytes8
              (word_add conn (word s2n_connection__in__alloced))) s)`
                ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_drv_in_rec" then
        MP_TAC(REWRITE_RULE[s2n_drv_in_rec; LET_DEF; LET_END_DEF] th)
      else NO_TAC) THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_PE_KBL_TAC =
W(fun (asl,w) ->
  let kbl = REWRITE_RULE[s2n_hsl_blind]
    (MP (SPEC_ALL S2N_MP_KBLIND2)
       (end_itlist CONJ
         [s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_srv_env_hyp");
          s2n_mp_asm asl `(heap_repr:H->armstate->bool) (h:H) (s:armstate)`;
          s2n_mp_asm_p asl (fun c -> is_neg c && s2n_mp_hd (rand c) = "bit");
          s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_int_bufs" &&
                                     rand c = `s:armstate`);
          s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_int_shape" &&
                                     rand c = `s:armstate`);
          s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_int_blobs" &&
                                     rand c = `s:armstate`);
          s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_mp_K")])) in
  ASSUME_TAC (SPEC `s':armstate` kbl));;

let S2N_MP_PE_APART_TAC =
  FIRST_ASSUM(fun th ->
    if (match concl th with
          Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                Comb(Comb(Const(",",_),c),_))),_) -> c = `conn:int64`
        | _ -> false)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL] th))
    else NO_TAC);;

let S2N_MP_PE_KEEP8_TAC =
  S2N_MP_KEEP8_TAC 1668 THEN S2N_MP_KEEP8_TAC 1708 THEN S2N_MP_KEEP8_TAC 1748;;

let S2N_MP_PE_BITS_TAC =
  SUBGOAL_THEN `s2n_mp_bits conn s s'` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_mp_bits] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_MP_PE_WK_TAC =
  SUBGOAL_THEN
   `!a:int64. ALL (nonoverlapping (a,1))
        (APPEND (s2n_mp_wbuf conn s)
                [word_sub stackpointer (word(sk + w)),sk + w;
                 tlsb,libs2n_tls_size])
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun ag ->
      if (match concl ag with Comb(Const("!",_),_) -> true | _ -> false) &&
         can (find_term (fun t -> try fst(dest_const t) = "s2n_mp_wcall" with
           Failure _ -> false)) (concl ag)
      then MP_TAC(SPEC `a:int64` ag) else NO_TAC) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC S2N_MP_WK_WCALL THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_MP_PE_KS_TAC =
W(fun (asl,w) ->
  let kfact = snd(find (fun (_,th) ->
      let c = concl th in
      (match c with Comb(Comb(Const("==>",_),_),_) -> true | _ -> false) &&
      can (find_term (fun t -> try fst(dest_const t) = "s2n_mp_bits" with
        Failure _ -> false)) c) asl) in
  let kc = snd(dest_imp(snd(dest_imp(concl kfact)))) in
  SUBGOAL_THEN kc ASSUME_TAC THENL
   [MP_TAC kfact THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC th) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]);;

let S2N_MP_PE_CALLFACTS_TAC =
  FIRST_ASSUM(fun th ->
    if s2n_mp_hd (concl th) = "s2n_mp_call" then
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_mp_call] th))
    else NO_TAC);;

let S2N_MP_PE_LENGTH_TAC =
  SUBGOAL_THEN `4 <= LENGTH (APPEND (hb:byte list) d)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_hs_complete (APPEND (hb:byte list) d)`
      then ACCEPT_TAC(MATCH_MP S2N_MP_COMPLETE_LEN4 th) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (TL(TL(TL(TL(APPEND (hb:byte list) d))))) =
                LENGTH (APPEND hb d) - 4` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_LENGTH_TL4 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_MP_PE_HIOSIZE_TAC =
  SUBGOAL_THEN `17413 <= val(read (memory :> bytes32 (word_add (conn:int64)
    (word 1880))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_mp_K" && rand(concl th) = `s:armstate`
        then
        let cs = CONJUNCTS(REWRITE_RULE[s2n_mp_K] th) in
        let hio = find (fun c -> s2n_mp_hd (concl c) = "s2n_int_hio") cs in
        FIRST_ASSUM(fun nf ->
          if concl nf = `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) =
            2)`
          then ACCEPT_TAC(MATCH_MP S2N_MP_HIO_SIZE (CONJ hio nf)) else NO_TAC)
      else NO_TAC);
    ALL_TAC];;

let S2N_MP_PE_IOBODY_TAC =
W(fun (asl,w) ->
  let goal = `s2n_srv_io_body conn (TL(TL(TL(TL(APPEND (hb:byte list) d)))))
    s'` in
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [REWRITE_TAC[s2n_srv_io_body; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    W(fun (asl,w) ->
      let eqs = s2n_mp_keep_eqs asl `s:armstate` `s':armstate` w
        [("bytes32",1896);("bytes32",1900);("bytes32",1904);("bytes32",1736)]
        in
      REWRITE_TAC eqs) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [AP_TERM_TAC THEN S2N_MP_ARITH_WITH [`4 <= LENGTH (APPEND (hb:byte list)
       d)`];
      MP_TAC(SPECL [`read (memory :> bytes64 (word_add conn (word 1872))) s`;
                    `APPEND (hb:byte list) d`; `s':armstate`]
                   S2N_MP_BYTELIST_TL4) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      S2N_MP_ARITH_WITH [`LENGTH (APPEND (hb:byte list) d) <= 17413`];
      S2N_MP_ARITH_WITH
       [`17413 <= val(read (memory :> bytes32 (word_add (conn:int64) (word
         1880))) (s:armstate))`;
        `LENGTH (APPEND (hb:byte list) d) <= 17413`;
        `4 <= LENGTH (APPEND (hb:byte list) d)`]];
    ALL_TAC]);;

let S2N_MP_PE_BUFIN_TAC =
  SUBGOAL_THEN `s2n_drv_buf_in conn s'` ASSUME_TAC THENL
   [S2N_MP_UNF_TAC [s2n_drv_buf_in] THEN S2N_MP_KEEP_RW_TAC THEN
    FIRST_ASSUM(fun th ->
      if s2n_mp_hd (concl th) = "s2n_drv_buf_in" &&
         rand(concl th) = `s:armstate`
      then ACCEPT_TAC(CONV_RULE S2N_MP_NORM_CONV
             (REWRITE_RULE[s2n_drv_buf_in] th)) else NO_TAC);
    ALL_TAC];;

let S2N_MP_PE_INREC_TAC =
  SUBGOAL_THEN `s2n_drv_in_rec conn (tls_g_ri g) [] s'` ASSUME_TAC THENL
   [S2N_MP_UNF_TAC [s2n_drv_in_rec] THEN S2N_MP_KEEP_RW_TAC THEN
    S2N_MP_CALL_RW_TAC THEN
    REWRITE_TAC[SUB_REFL; S2N_MP_BYTELIST_0; LE_REFL] THEN
    S2N_MP_CONJ_FACTS "s2n_drv_in_rec" [s2n_drv_in_rec] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let S2N_MP_PE_IOSEND_TAC =
  SUBGOAL_THEN `s2n_srv_io_sending conn (APPEND (hb:byte list) d) s'`
    ASSUME_TAC THENL
   [S2N_MP_UNF_TAC [s2n_srv_io_sending] THEN S2N_MP_KEEP_RW_TAC THEN
    S2N_MP_CALL_RW_TAC THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) <= 17413`
      then REWRITE_TAC[MATCH_MP S2N_MP_MOD32 th] else NO_TAC) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `4 <= LENGTH (APPEND (hb:byte list) d)`
        then ACCEPT_TAC th else NO_TAC);
      FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytelist
             (read (memory :> bytes64 (word_add conn (word 1872))) s,
              LENGTH (APPEND (hb:byte list) d))) s' = APPEND hb d`
        then ACCEPT_TAC th else NO_TAC)];
    ALL_TAC];;

let S2N_MP_PE_HIOOK_TAC =
  SUBGOAL_THEN `s2n_hsl_hio_ok (conn:int64) (live:H->(int64#num)list) (h:H)
                  (tls_g_tr (g:tls_ghost)) (s':armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_HIO_OK_OF_INT_HIO THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if s2n_mp_hd (concl th) = "s2n_mp_K" && rand(concl th) = `s':armstate`
        then
          let cs = CONJUNCTS(REWRITE_RULE[s2n_mp_K] th) in
          ACCEPT_TAC(find (fun c -> s2n_mp_hd (concl c) = "s2n_int_hio") cs)
        else NO_TAC);
      FIRST_ASSUM(fun th ->
        if concl th = `~(tls_nfin (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = 2)`
        then ACCEPT_TAC th else NO_TAC)];
    ALL_TAC];;

let S2N_MP_PE_SHAPE_TAC =
  SUBGOAL_THEN `s2n_int_shape (conn:int64) (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_SAME_TAC "s2n_int_shape" [s2n_int_shape]; ALL_TAC];;

let S2N_MP_PE_BLOBS_TAC =
  SUBGOAL_THEN `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h:H)
    (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_SAME_TAC "s2n_int_blobs" [s2n_int_blobs]; ALL_TAC];;

let S2N_MP_PE_BUFS_TAC =
  SUBGOAL_THEN `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
    (s':armstate)` ASSUME_TAC THENL
   [S2N_MP_UNF_TAC [s2n_int_bufs; s2n_int_stuffer] THEN S2N_MP_KEEP_RW_TAC THEN
    S2N_MP_CALL_RW_TAC THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) <= 17413`
      then REWRITE_TAC[MATCH_MP S2N_MP_MOD32 th] else NO_TAC) THEN
    S2N_MP_DEEP_FACTS "s2n_int_bufs" [s2n_int_bufs; s2n_int_stuffer] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[LE_REFL] THEN NO_TAC;
           S2N_MP_ARITH_WITH
             [`17413 <= val(read (memory :> bytes32 (word_add (conn:int64)
               (word 1880))) (s:armstate))`;
              `LENGTH (APPEND (hb:byte list) d) <= 17413`]];
    ALL_TAC];;

let S2N_MP_PE_PENDIN_TAC =
W(fun (asl,w) ->
  SUBGOAL_THEN (lhand w) ASSUME_TAC THENL
   [S2N_MP_PEND_IN_TAC; ALL_TAC]);;

let S2N_MP_PE_FINAL_TAC =
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_MP_PEND = prove
 (S2N_MP_PEND_STMT,
  S2N_MP_PE_INTRO_TAC THEN
  S2N_MP_PE_AGREE_TAC THEN
  S2N_MP_PE_NOTBIT_TAC THEN
  S2N_MP_PE_KBL_TAC THEN
  S2N_MP_PE_APART_TAC THEN
  S2N_MP_PE_KEEP8_TAC THEN
  S2N_MP_PE_BITS_TAC THEN
  S2N_MP_PE_WK_TAC THEN
  S2N_MP_PE_KS_TAC THEN
  S2N_MP_PE_CALLFACTS_TAC THEN
  S2N_MP_PE_LENGTH_TAC THEN
  S2N_MP_PE_HIOSIZE_TAC THEN
  S2N_MP_PE_IOBODY_TAC THEN
  S2N_MP_PE_BUFIN_TAC THEN
  S2N_MP_PE_INREC_TAC THEN
  S2N_MP_PE_IOSEND_TAC THEN
  S2N_MP_PE_HIOOK_TAC THEN
  S2N_MP_PE_SHAPE_TAC THEN
  S2N_MP_PE_BLOBS_TAC THEN
  S2N_MP_PE_BUFS_TAC THEN
  S2N_MP_PE_PENDIN_TAC THEN
  S2N_MP_PE_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of the handler of the message (continued) *)
(* ------------------------------------------------------------------------- *)

(* the frame accumulated by the simulation up to the current state, as the   *)
(* frame of the list of regions w (a term) *)

let S2N_MP_FRAME_MID_TAC w =
  let fr1,fr2,eqth = s2n_mp_frames w in
  W(fun (asl,g) ->
    let s' = s2n_mp_cur_s g in
    let tr = snd(find (fun (_,th) ->
      maychange_term (concl th) && rand (concl th) = s') asl) in
    let s = rand(rator(concl tr)) in
    SUBGOAL_THEN (mk_comb(mk_comb(fr1,s),s')) ASSUME_TAC THENL
     [RULE_ASSUM_TAC(fun th ->
        let c = concl th in
        if maychange_term c && rand c = s'
        then BETA_RULE(PURE_REWRITE_RULE[MAP] th) else th) THEN
      GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [GSYM eqth] THEN
      ALLOC_MONOTONE_MAYCHANGE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE fr2);
      ALL_TAC]);;

(* the regions written up to the call of a handler: the stack window, the    *)
(* TLS block, the read cursor of `in`, the cursors of handshake.io and its   *)
(* blob *)

let s2n_mp_wcall_w =
 `[word_sub stackpointer (word (sk + 130720)),sk + 130720; tlsb:int64,36;
   word_add conn (word 1736),4; word_add conn (word 1896),12;
   iodata:int64,val(iosz:int32)]`;;

(* the ghost equations of the entry state, as theorems *)

let s2n_mp_gh_rules asl =
  let th = snd(find (fun (_,th) -> s2n_mp_hd (concl th) = "s2n_mp_ghp") asl) in
  CONJUNCTS(REWRITE_RULE[s2n_mp_ghp] th);;

(* ------------------------------------------------------------------------- *)
(* The entry of the table at the position of the connection: the handler is *)
(* that of the ClientHello or that of the Finished of the client, and the *)
(* event of the message can come next (S2N_MP_ENTRY_EVENT). The goals are *)
(* the two cases. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ENTRY_TAC =
  W(fun (asl,w) ->
    let e = s2n_mp_e in
    let sm2 = (REWRITE_CONV[s2n_mp_asm asl `sm32:int32 = word 2`; VAL_WORD;
                            DIMINDEX_32] THENC NUM_REDUCE_CONV)
                `val (sm32:int32)` in
    let reads = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads") in
    let in_wait = CONJUNCT1(CONJUNCT2(REWRITE_RULE[tls_srv_reads] reads)) in
    let pos = s2n_mp_asm_p asl (fun c ->
      is_imp c && lhand c = `val (sm32:int32) = 2`) in
    let t35,nonnil,odd2,odd32,lt =
      match CONJUNCTS (MP pos sm2) with
        [t;a;b;c;d] -> t,a,b,c,d | _ -> failwith "S2N_MP_ENTRY_TAC: position"
          in
    let prog = REWRITE_RULE[sm2]
      (s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_rel_progress")) in
    let rt22 = s2n_mp_asm asl
      `tls13_sm_record_type_gcc13_O2
         (EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2
                                   (val (ht32:int32)))) = 22` in
    let e21 = s2n_mp_asm asl
      `EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))
       < 21` in
    let wr = `tls13_sm_writer_gcc13_O2
                (EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2
                                          (val (ht32:int32))))` in
    let n83 = s2n_mp_asm asl (mk_neg(mk_eq(wr,`83`))) in
    let d = MP (CONJUNCT2 (MP (SPEC e S2N_MP_T13_SM_FACTS) e21)) rt22 in
    let wr67 = DISJ_CASES d (ASSUME (mk_eq(wr,`67`)))
                 (CONTR (mk_eq(wr,`67`)) (MP (NOT_ELIM n83) (ASSUME
                   (mk_eq(wr,`83`))))) in
    let ee = SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                    `val (ht32:int32)`; `val (mn32:int32)`] S2N_MP_ENTRY_EVENT
                      in
    STRIP_ASSUME_TAC
      (MP ee (end_itlist CONJ [in_wait; t35; nonnil; odd2; odd32; lt; prog;
        rt22;
                               wr67])));;

(* in a case: the pointer of the handler, the event and the wire type of the *)
(* message with the message type of the case                                 *)

let S2N_MP_DISPATCH_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let x1 = mk_comb(`read X1:armstate->int64`,s) in
    let x1th = s2n_mp_asm_p asl (fun c -> is_eq c && lhand c = x1) in
    let offth = s2n_mp_asm_p asl (fun c -> is_eq c &&
      s2n_mp_hd (lhand c) = "tls13_sm_handler_offset_gcc13_O2") in
    let mtth = s2n_mp_asm_p asl (fun c -> is_eq c &&
      s2n_mp_hd (lhand c) = "tls13_sm_message_type_gcc13_O2" &&
      (rand c = `1` || rand c = `20`)) in
    let x1th' = REWRITE_RULE[tls13_sm_handler_gcc13_O2; offth; ARITH_EQ;
                             COND_CLAUSES] x1th in
    let nxt = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_next_event") in
    let nxt' = REWRITE_RULE[mtth] nxt in
    let hdth = s2n_mp_asm_p asl (fun c -> is_eq c &&
      rand c = s2n_mp_hd_hh () &&
      (match lhand c with Comb(Const("word",_),_) -> true | _ -> false)) in
    let hdth' = REWRITE_RULE[mtth] hdth in
    MAP_EVERY (fun (old,nw) ->
      FIRST_X_ASSUM(fun t -> if concl t = concl old then ASSUME_TAC nw
                             else NO_TAC))
      [x1th,x1th'; nxt,nxt'; hdth,hdth']);;

(* ------------------------------------------------------------------------- *)
(* The state at the call of the handler (the current state, the entry state *)
(* of the callee): the heap kept, the facts of s2n_mp_call, and the facts of *)
(* the invariant of the call from S2N_MP_PEND (the frame of the regions *)
(* written so far). *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_rd32 k sc =
  vsubst [sc,`s:armstate`]
    (parse_term (Printf.sprintf
      "read (memory :> bytes32 (word_add conn (word %d))) s" k));;

let s2n_mp_rd8 k sc =
  vsubst [sc,`s:armstate`]
    (parse_term (Printf.sprintf
      "read (memory :> bytes8 (word_add conn (word %d))) s" k));;

let s2n_mp_fact_of asl lhs =
  try snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = lhs) asl)
  with Failure _ -> failwith ("s2n_mp_fact_of: " ^ string_of_term lhs);;

(* the facts of s2n_mp_call at the current state sc from the cursors that    *)
(* the callees left (the copies and the parse of the header)                 *)

let S2N_MP_CALL_FACTS_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let f1896 = s2n_mp_fact_of asl (s2n_mp_rd32 1896 sc)
    and f1900 = s2n_mp_fact_of asl (s2n_mp_rd32 1900 sc)
    and f1904 = s2n_mp_fact_of asl (s2n_mp_rd32 1904 sc)
    and f1736 = s2n_mp_fact_of asl (s2n_mp_rd32 1736 sc) in
    let fcont = s2n_mp_asm asl
      (vsubst [sc,`s:armstate`]
        `read (memory :> bytelist (iodata:int64,LENGTH (APPEND (hb:byte list)
          d))) s =
         APPEND hb d`) in
    let ghr = s2n_mp_gh_rules asl in
    let arith = MP (SPECL [`iowc:int32`; `iwc:int32`; `irc:int32`;
                           `iohwm:int32`; `iorc:int32`; `hb:byte list`;
                           `d:byte list`] S2N_MP_CALL_ARITH)
      (end_itlist CONJ
        (map (s2n_mp_asm asl)
         [`LENGTH (hb:byte list) = val (iowc:int32) - val (iorc:int32)`;
          `val (iorc:int32) = 0`;
          `LENGTH (d:byte list) = val (iwc:int32) - val (irc:int32)`;
          `val (irc:int32) = 0`;
          `val (iohwm:int32) = val (iowc:int32)`;
          `val (iowc:int32) + val (word_sub (iwc:int32) (irc:int32)) < 2 EXP
            32`])) in
    let tm = vsubst [sc,`s':armstate`; `s0:armstate`,`s:armstate`]
      `s2n_mp_call conn (APPEND (hb:byte list) d) s s'` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[s2n_mp_call] THEN
      REWRITE_TAC ghr THEN
      REWRITE_TAC(fcont :: f1896 :: f1900 :: f1904 :: f1736 ::
                  CONJUNCTS arith) THEN
      REWRITE_TAC[WORD_ADD_0];
      ALL_TAC]);;

(* the facts of the call from S2N_MP_PEND, for the frame of the call: at the *)
(* current state sc the six facts of its conclusion are assumptions          *)

let S2N_MP_PEND_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let s0 = `s0:armstate` in
    let wc_eq = REWRITE_RULE (s2n_mp_gh_rules asl)
      (REWRITE_CONV[s2n_mp_wcall]
        `s2n_mp_wcall conn stackpointer sk 130720 tlsb s0`) in
    let () = if not (rhs(concl wc_eq) = s2n_mp_wcall_w) then
      failwith ("S2N_MP_PEND_TAC: the regions are " ^
                string_of_term (rhs(concl wc_eq))) in
    let pend0 = INST [s2n_mp_prims,`P:tls_prims`; `130720`,`w:num`;
                      s0,`s:armstate`; sc,`s':armstate`]
                     (SPEC_ALL S2N_MP_PEND) in
    let pend1 = REWRITE_RULE[wc_eq] pend0 in
    let ant,_ = dest_imp(concl pend1) in
    let fr1,_,_ = s2n_mp_frames s2n_mp_wcall_w in
    let len = prove(`!(hb:byte list) (d:byte list).
                       tls_hs_complete (APPEND hb d) /\ s2n_mp_room hb d
                       ==> LENGTH (APPEND hb d) <= 17413`,
      REPEAT GEN_TAC THEN REWRITE_TAC[tls_hs_complete; s2n_mp_room] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `4 <= LENGTH(APPEND (hb:byte
        list) d)`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
    let lenth = MP (SPECL [`hb:byte list`; `d:byte list`] len)
      (CONJ (s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)`)
            (s2n_mp_asm asl `s2n_mp_room (hb:byte list) d`)) in
    let get c =
      try s2n_mp_asm asl c with Failure _ ->
      if c = concl lenth then lenth else
      failwith ("S2N_MP_PEND_TAC: antecedent " ^ string_of_term c) in
    let pth = MP pend1 (end_itlist CONJ (map get (conjuncts ant))) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS pth));;

(* the call of the handler through the contract of the bundle: i = 0 for the *)
(* ClientHello (message type 1), 1 for the Finished of the client (20). The *)
(* current state sc is the entry state of the handler.                       *)

let S2N_MP_CALL_ENS (execth) th k =
  let sname' = "s"^string_of_int k in
  MP_TAC(TWEAK_PC_OFFSET th) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname';;

(* small lemmas for the message of the handler *)

let S2N_MP_COMPLETE_NE = prove
 (`!u:byte list. tls_hs_complete u ==> ~(u = [])`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_complete] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `u:byte list = []` THEN ASM_REWRITE_TAC[LENGTH] THEN
  ARITH_TAC);;

let S2N_MP_HD_APPEND = prove
 (`!(hb:byte list) (d:byte list). ~(hb = []) ==> HD (APPEND hb d) = HD hb`,
  GEN_TAC THEN GEN_TAC THEN
  STRIP_ASSUME_TAC(ISPEC `hb:byte list` list_CASES) THEN
  ASM_REWRITE_TAC[APPEND; HD; NOT_CONS_NIL]);;

(* the call of the handler through the contract of the bundle: i = 0 for the *)
(* ClientHello (message type 1), 1 for the Finished of the client (20). The *)
(* current state sc is the entry state of the handler.                       *)

let S2N_MP_HCALL i k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let s0 = `s0:armstate` in
    let mtv = if i = 0 then `word 1:byte` else `word 20:byte` in
    let mtn = if i = 0 then `1` else `20` in
    let bundle = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_drv_hyps_mp") in
    let rep,foot =
      match CONJUNCTS (REWRITE_RULE[s2n_drv_hyps_mp] bundle) with
        [r1;f1;r20;f20] ->
          if i = 0 then r1,f1
          else MP r20 (EQT_ELIM(NUM_REDUCE_CONV `1280 <= 130624`)),f20
      | _ -> failwith "S2N_MP_HCALL: the bundle" in
    let ch_th = REWRITE_RULE[s2n_hs_recv_contract_rep] rep in
    let ft_th = REWRITE_RULE[s2n_drv_footok_recv] foot in
    let u = `APPEND (hb:byte list) d` in
    let body = `TL(TL(TL(TL(APPEND (hb:byte list) d)))):byte list` in
    let hs = mk_comb(mk_comb(`tls_handshake`,
                       mk_pair(mtv,body)),sc) in
    ignore hs; ignore u; ignore mtn; ignore s0; ignore ch_th; ignore ft_th;
    ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* ALLOC_REBASE_TAC (the calls of the handlers) takes the idempotence of the *)
(* frame of the goal from the cache that S2N_HSL_FRAME_IDEMPOT_RULE fills;   *)
(* the rule of alloc_call.ml fails with Failure "TRANS" on this frame
   (several *)
(* memory components) unless the cache has it. The cache is filled by the    *)
(* end of a path (S2N_MP_FRAME_TAC) in a session that has closed one, so a   *)
(* path whose first call is a handler needs it filled before the rebase.     *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FRAME_CACHE_TAC =
  W(fun (asl,w) ->
    let (_,_,_,f,_) = goal_frame_of w in
    ignore(S2N_HSL_FRAME_IDEMPOT_RULE f);
    ALL_TAC);;

let S2N_MP_REBASE_TAC sv sv' =
  S2N_MP_FRAME_CACHE_TAC THEN ALLOC_REBASE_TAC sv sv';;

(* ------------------------------------------------------------------------- *)
(* Lemmas and the application of the glue lemma at the call of a handler     *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_LEN_17413 = prove
 (`!(hb:byte list) (d:byte list).
     tls_hs_complete (APPEND hb d) /\ s2n_mp_room hb d
     ==> LENGTH (APPEND hb d) <= 17413`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_hs_complete; s2n_mp_room] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th)
    then MP_TAC(MP th (ASSUME `4 <= LENGTH (APPEND (hb:byte list) d)`))
    else NO_TAC) THEN
  ASM_ARITH_TAC);;

let S2N_MP_PEND_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let s0 = `s0:armstate` in
    let ghr = s2n_mp_gh_rules asl in
    let wc_eq = REWRITE_RULE ghr
      (REWRITE_CONV[s2n_mp_wcall]
        `s2n_mp_wcall conn stackpointer sk 130720 tlsb s0`) in
    let () = if not (rhs(concl wc_eq) = s2n_mp_wcall_w) then
      failwith ("S2N_MP_PEND_TAC: the regions are " ^
                string_of_term (rhs(concl wc_eq))) in
    let pend0 = INST [s2n_mp_prims,`P:tls_prims`; `130720`,`w:num`;
                      s0,`s:armstate`; sc,`s':armstate`]
                     (SPEC_ALL S2N_MP_PEND) in
    let pend1 = REWRITE_RULE (wc_eq::ghr) pend0 in
    let ant,_ = dest_imp(concl pend1) in
    let lenth = MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_LEN_17413)
      (CONJ (s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)`)
            (s2n_mp_asm asl `s2n_mp_room (hb:byte list) d`)) in
    let get c =
      try s2n_mp_asm asl c with Failure _ ->
      if c = concl lenth then lenth else
      if s2n_mp_hd c = "ALL" then
        TAC_PROOF((asl,c),
          REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
      else failwith ("S2N_MP_PEND_TAC: antecedent " ^ string_of_term c) in
    let pth = MP pend1 (end_itlist CONJ (map get (conjuncts ant))) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS pth));;

(* small lemmas *)

let S2N_MP_LEN4_NE = prove
 (`!l:byte list. 4 <= LENGTH l ==> ~(l = [])`,
  GEN_TAC THEN ASM_CASES_TAC `l:byte list = []` THEN
  ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let S2N_MP_NE_APPEND = prove
 (`!(hb:byte list) (d:byte list). ~(hb = []) ==> ~(APPEND hb d = [])`,
  REWRITE_TAC[APPEND_EQ_NIL] THEN MESON_TAC[]);;

(* HD (hb ++ d) = HD hh, and hb ++ d <> [], from the assumptions: for the *)
(* header in hb itself (T1) and for the header completed by d1 (T2b)         *)

let s2n_mp_hdapp asl =
  if !s2n_mp_hh = `hb:byte list` then
    MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_HD_APPEND)
       (MP (ISPEC `hb:byte list` S2N_MP_LEN4_NE)
           (s2n_mp_asm asl `4 <= LENGTH (hb:byte list)`))
  else s2n_mp_asm asl `HD (APPEND (hb:byte list) d) = HD (APPEND hb d1)`;;

let s2n_mp_ne_u asl =
  if !s2n_mp_hh = `hb:byte list` then
    MP (SPECL [`hb:byte list`; `d:byte list`] S2N_MP_NE_APPEND)
       (MP (ISPEC `hb:byte list` S2N_MP_LEN4_NE)
           (s2n_mp_asm asl `4 <= LENGTH (hb:byte list)`))
  else
    MP (ISPEC `APPEND (hb:byte list) d` S2N_MP_LEN4_NE)
       (s2n_mp_asm asl `4 <= LENGTH (APPEND (hb:byte list) d)`);;

(* the theorem of the call of the handler through the contract of the        *)
(* bundle at the current state sc (the entry state of the handler): i = 0 *)
(* for the ClientHello, 1 for the Finished of the client; the facts of the *)
(* call (S2N_MP_PEND_TAC) are among the assumptions. Result: the theorem *)
(* ensures arm (pre) (post) frame of the call, and the foot fact. *)

let s2n_mp_hcall_ens i asl sc =
  let mtv = if i = 0 then `word 1:byte` else `word 20:byte` in
  let bundle = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_drv_hyps_mp") in
  let rep,foot =
    match CONJUNCTS (REWRITE_RULE[s2n_drv_hyps_mp] bundle) with
      [r1;f1;r20;f20] ->
        if i = 0 then
          (if is_imp(concl r1)
           then MP r1 (ARITH_RULE (fst(dest_imp(concl r1)))) else r1),f1
        else MP r20 (EQT_ELIM(NUM_REDUCE_CONV `1280 <= 130624`)),f20
    | _ -> failwith "s2n_mp_hcall_ens: the bundle" in
  let ch_th = REWRITE_RULE[s2n_hs_recv_contract_rep] rep in
  let ft_th = REWRITE_RULE[s2n_drv_footok_recv] foot in
  let body = `TL(TL(TL(TL(APPEND (hb:byte list) d)))):byte list` in
  let kept = vsubst [sc,`s:armstate`] `s2n_hsl_keepv conn s` in
  let ra = vsubst [sc,`s:armstate`] `read X30 s` in
  let sp' = `word_sub stackpointer (word 96):int64` in
  (* the message is tls_handshake of its type and body *)
  let complete = s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)` in
  let hdth = s2n_mp_asm asl (mk_eq(mtv,s2n_mp_hd_hh ())) in
  let hdapp = s2n_mp_hdapp asl in
  let eq_hs = REWRITE_RULE[hdapp; SYM hdth]
    (MP (SPEC `APPEND (hb:byte list) d` S2N_MP_HS_OF_COMPLETE) complete) in
  let sym_hs = SYM eq_hs in
  (* the invariant of the call, the body, the heap of handshake.io *)
  let pend_in = ONCE_REWRITE_RULE[sym_hs]
    (s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_srv_inv_pend_in")) in
  let io_body = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_srv_io_body") in
  let hio_ok = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_hsl_hio_ok") in
  (* the environment of the callee *)
  let envsub =
    let th = INST [`130720`,`w:num`] (SPEC_ALL S2N_MP_ENV_SUB) in
    let get c =
      if c = `96 <= 130720` then EQT_ELIM(NUM_REDUCE_CONV c)
      else if c = `cbw <= 130720 - 96` then
        MP (SPEC `cbw:num` (ARITH_RULE `!c. c <= 120000 ==> c <= 130720 - 96`))
           (s2n_mp_asm asl `cbw <= 120000`)
      else if c = `96 <= val (stackpointer:int64)` then
        MP (SPECL [`sk:num`; `val (stackpointer:int64)`]
              (ARITH_RULE `!a b. a + 130720 <= b ==> 96 <= b`))
           (s2n_mp_asm asl `sk + 130720 <= val (stackpointer:int64)`)
      else s2n_mp_asm asl c in
    CONV_RULE(DEPTH_CONV NUM_SUB_CONV)
      (MP th (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl th)))))))
        in
  (* no exit class for the message *)
  let noexit =
    let reads = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads") in
    let fl = CONJUNCT1(REWRITE_RULE[tls_srv_reads] reads) in
    let facts =
     [s2n_mp_asm_p asl (fun c -> is_neg c &&
        s2n_mp_hd (rand c) = "tls_srv_exit");
      reads;
      s2n_mp_asm_p asl (fun c -> is_eq c && s2n_mp_hd (rand c) = "tls_g_wire");
      fl;
      s2n_mp_asm_p asl (fun c -> is_exists c &&
        has_const_named "tls_view_mid" c);
      MP (ISPEC `APPEND (hb:byte list) d` S2N_MP_COMPLETE_NE) complete] in
    ONCE_REWRITE_RULE[sym_hs]
      (MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                  `hb:byte list`; `d:byte list`] S2N_MP_NOEXIT)
          (end_itlist CONJ facts)) in
  let nxt = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_next_event") in
  let known = [envsub; noexit; nxt; pend_in; io_body; hio_ok] in
  let get c =
    try find (fun th -> concl th = c) known with Failure _ ->
    try s2n_mp_asm asl c with Failure _ ->
    if is_eq c && lhand c = rand c then REFL (lhand c)
    else failwith ("s2n_mp_hcall_ens: missing " ^ string_of_term c) in
  let ilist = [sp'; ra; `h:H`; `g:tls_ghost`; body; kept] in
  let ch_inst = SPECL ilist ch_th in
  let ens = MP ch_inst
    (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl ch_inst)))))) in
  let ft_inst = SPECL [sp'; ra; `h:H`; `g:tls_ghost`; body; sc] ft_th in
  let ft = MP ft_inst
    (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl ft_inst)))))) in
  ens,ft,pend_in;;

(* the call of a contract with the regions of the allocator in its frame: as *)
(* ALLOC_CALL_TAC of alloc_call.ml without the snapshot of the heap. The *)
(* frame of the goal is rebased on the state after the call (the facts about *)
(* the earlier states are those of the contract), and the facts about the *)
(* state before the call are carried across it. *)

(* the window of the callee (130624 bytes below the stack pointer of the     *)
(* function less its frame) starts where the window of the function starts   *)

let s2n_mp_window_eq = prove
 (`word_sub (word_sub stackpointer (word 96)) (word (sk + 130624)) =
   word_sub stackpointer (word (sk + 130720)):int64`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_MP_CALL_HEAP execth ens k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  W(fun (asl,w) ->
    MP_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
            (REWRITE_RULE(filter (not o is_contract) (map snd asl) @
               [C_ARGUMENTS; C_RETURN; SOME_FLAGS; FST; SND;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                MODIFIABLE_UPPER_SIMD_REGS; fst execth]) ens)) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      FAIL_TAC "S2N_MP_CALL_HEAP: could not prove the precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    RULE_ASSUM_TAC(fun th ->
      if is_frame_between sv sv' th then PURE_REWRITE_RULE[s2n_mp_window_eq] th
      else th) THEN
    S2N_MP_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))));;

(* the call of the handler i (0: ClientHello, 1: Finished of the client) at *)
(* the state sc that is the entry state of the handler, state number k - 1 *)

let S2N_MP_HCALL_RUN i k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let mtv = if i = 0 then `word 1:byte` else `word 20:byte` in
    let ens,ft,pend_in = s2n_mp_hcall_ens i asl sc in
    let hdth = s2n_mp_asm asl (mk_eq(mtv,s2n_mp_hd_hh ())) in
    FIRST_X_ASSUM(fun th -> if concl th = concl hdth
                            then ASSUME_TAC (SYM hdth) else NO_TAC) THEN
    MAP_EVERY ASSUME_TAC [ft; pend_in] THEN
    S2N_MP_CALL_HEAP S2N_MP_EXEC ens k);;

(* the end of a path after a call whose frame was rebased: the frame holds   *)
(* trivially between the state and itself                                    *)

let S2N_MP_FINAL_HEAP_TAC sv =
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* the leaf at the failure of a handler or of s2n_finish_read: the state is *)
(* at a site of s2n_drv_ufail, with g' = g *)

let S2N_MP_BIT31 = prove
 (`bit 31 (word 4294967295:int64)`,
  CONV_TAC(RAND_CONV(REWRITE_CONV[]) THENC
           (REWRITE_CONV[BIT_WORD; DIMINDEX_64] THENC NUM_REDUCE_CONV)) THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[bit; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the pieces of the invariant inside the function at the entry state s0: *)
(* fl = [], rest = [], hb incomplete, the view, K, in_rec, buf_in, hs_in, *)
(* bufs, shape, blobs *)

let s2n_mp_mid_facts asl =
  let th = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "s2n_drv_inv_mid") in
  CONJUNCTS(REWRITE_RULE[S2N_MP_MID_SPLIT] th);;

(* the failed step from the entry ghost state, at a state where the facts of *)
(* the entry are assumptions (the exists of the view is an assumption) *)

let S2N_MP_FAILED_STEP_TAC =
  W(fun (asl,w) ->
    let facts = s2n_mp_mid_facts asl in
    let fl = el 0 facts and rest = el 1 facts in
    MATCH_MP_TAC S2N_MP_FAILED_STEP THEN
    EXISTS_TAC `APPEND (hb:byte list) (d:byte list)` THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC fl; ACCEPT_TAC rest; ACCEPT_TAC (el 3 facts)]);;

(* the call of s2n_connection_apply_error_blinding with the guard of the *)
(* slot of the frame, which holds NULL after a successful handler *)

let S2N_MP_BL k =
  S2N_MP_SIM S2N_MP_BLIND0 [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`]
    k;;

let S2N_MP_SUBS_POST =
  S2N_MP_SUBS @ [layout "s2n_connection_apply_error_blinding", S2N_MP_BL];;

(* ------------------------------------------------------------------------- *)
(* The bytes of the frame of s2n_handshake_message_process (the 96 bytes     *)
(* below the stack pointer of the caller) are kept by the call of a contract *)
(* whose frame is the stack window of the callee, the thread-local block,    *)
(* AWS-LC's region, errno and the regions of the allocator: the callee       *)
(* window is below the frame and the other regions are apart from the stack  *)
(* window of the function.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_MAYCHANGE_APPEND = prove
 (`!(l1:((armstate,num)component)list) l2.
     MAYCHANGE (APPEND l1 l2) = MAYCHANGE l1 ,, MAYCHANGE l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[SEQ_ASSOC]);;

(* the frame of a contract (the stack window of the callee, the TLS block,   *)
(* AWS-LC's region, errno, the regions of the allocator) keeps the bytes of  *)
(* a region (a,k) that is apart from all of them *)

let S2N_MP_CALLEE_KEEP = prove
 (`!(win:int64#num) (tlsb:int64) (ka:int64) kl (eloc:int64)
    (regions:(int64#num)list) (a:int64) k (s:armstate) (s':armstate).
     ALL (nonoverlapping (a,k))
         (APPEND [win; tlsb,36; ka,kl; eloc,4] regions) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [memory :> bytes win; memory :> bytes(tlsb,36);
                 memory :> bytes(ka,kl); memory :> bytes(eloc,4)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND [win; tlsb,36; ka,kl; eloc,4]
    (regions:(int64#num)list)`;
                 `a:int64`; `k:num`; `s:armstate`; `s':armstate`]
          S2N_HSL_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MAP_APPEND; S2N_MP_MAYCHANGE_APPEND; MAP; SEQ_ASSOC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_comb(concl th) && not(is_binary "/\\" (concl th)) &&
         not(has_const_named "ALL" (concl th))
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[SEQ_ASSOC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_MP_ALL_CONTAINED = prove
 (`!(x:int64#num) z (l:(int64#num)list).
     contained x z /\ ALL (nonoverlapping z) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `z:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;


let S2N_MP_NONOV_NUM = prove
 (`!pos1 len1 pos2 len2.
        pos1 + len1 <= 2 EXP 64 /\ pos2 + len2 <= 2 EXP 64
        ==> (nonoverlapping_modulo (2 EXP 64) (pos1,len1) (pos2,len2) <=>
             len1 = 0 \/ len2 = 0 \/
              pos1 + len1 <= pos2 \/ pos2 + len2 <= pos1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping_modulo; CONG] THEN
  MATCH_MP_TAC(SET_RULE
   `((!i. P i ==> (f i) MOD p = f i) /\ (!j. Q j ==> (g j) MOD p = g j)) /\
    (DISJOINT (IMAGE f {i | P i}) (IMAGE g {j | Q j}) <=> R)
    ==> (~(?i j. P i /\ Q j /\ (f i) MOD p = (g j) MOD p) <=> R)`) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `len1 = 0` THEN
  ASM_SIMP_TAC[CONJUNCT1 LT; EMPTY_GSPEC; DISJOINT_EMPTY; IMAGE_CLAUSES] THEN
  ASM_CASES_TAC `len2 = 0` THEN
  ASM_SIMP_TAC[CONJUNCT1 LT; EMPTY_GSPEC; DISJOINT_EMPTY; IMAGE_CLAUSES] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l = 0) ==> (i < l <=> 0 <= i /\ i <= l - 1)`] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[GSYM numseg; GSYM NUMSEG_OFFSET_IMAGE] THEN
  REWRITE_TAC[DISJOINT_NUMSEG] THEN ASM_ARITH_TAC);;

(* a region (b + j, k) inside the frame of the function (the 96 bytes below  *)
(* the stack pointer) is apart from the window of the callee (the sk +      *)
(* 130624 bytes below the frame) and, being in the window of the function,   *)
(* from everything that is apart from that window *)

let S2N_MP_FRAME_APART = prove
 (`!(sp:int64) sk j k tlsb ka kl eloc (regions:(int64#num)list).
     sk + 130720 <= val sp /\ j + k <= 96 /\
     ALL (nonoverlapping (word_sub sp (word (sk + 130720)),sk + 130720))
         (APPEND [tlsb,36; ka,kl; eloc,4] regions)
     ==> ALL (nonoverlapping (word_add (word_sub sp (word 96)) (word j),k))
          (APPEND [word_sub (word_sub sp (word 96)) (word (sk + 130624)),
                   sk + 130624; tlsb,36; ka,kl; eloc,4] regions)`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN
  UNDISCH_TAC `ALL (nonoverlapping (word_sub (sp:int64) (word (sk + 130720)),
                                    sk + 130720))
                   (APPEND [tlsb,36; ka,kl; eloc,4] (regions:(int64#num)list))`
                     THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (sp:int64) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (word_sub (sp:int64) (word 96)) (word j),k)
                          (word_sub sp (word (sk + 130720)),sk + 130720)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN `word_sub (word_add (word_sub (sp:int64) (word 96)) (word j))
                    (word_sub sp (word (sk + 130720))) =
                  word (sk + 130624 + j)` SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `(sk + 130624 + j) MOD 2 EXP 64 = sk + 130624 + j`
        SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the window of the callee *)
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    SUBGOAL_THEN `val (word_sub (sp:int64) (word 96)) = val sp - 96`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_MP_VAL_SUB64 THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val (word_add (word_sub (sp:int64) (word 96)) (word j)) =
                  val sp - 96 + j` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val (word_sub (word_sub (sp:int64) (word 96))
                              (word (sk + 130624))) =
                  val sp - 96 - (sk + 130624)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_sub (sp:int64) (word 96)`; `sk + 130624`]
                   S2N_MP_VAL_SUB64) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`val (sp:int64) - 96 + j`; `k:num`;
                  `val (sp:int64) - 96 - (sk + 130624)`; `sk + 130624`]
                 S2N_MP_NONOV_NUM) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[S2N_HSL_NONOV_SYM; CONTAINED_NONOVERLAPPING];
    ASM_MESON_TAC[S2N_HSL_NONOV_SYM; CONTAINED_NONOVERLAPPING];
    ASM_MESON_TAC[S2N_HSL_NONOV_SYM; CONTAINED_NONOVERLAPPING];
    MATCH_MP_TAC S2N_MP_ALL_CONTAINED THEN
    EXISTS_TAC `(word_sub (sp:int64) (word (sk + 130720)),sk + 130720)` THEN
    ASM_REWRITE_TAC[]]);;

(* the GOT slot of clock_gettime, from the relocated slots of the
   environment *)

let S2N_MP_ENV_GOT_CLOCK = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_clock_gettime))) s =
         imp "clock_gettime"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xff6d0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* the facts of the entry state about the GOT slot of clock_gettime *)

let S2N_MP_GOT_CLOCK_TAC =
  W(fun (asl,w) ->
    let envth = snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("s2n_srv_env",_),_),_),_),_),_) -> true
      | _ -> false) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_MP_ENV_GOT_CLOCK envth));;

(* ------------------------------------------------------------------------- *)
(* The data pointer and the write cursor of handshake.io at a state, as an   *)
(* opaque predicate: a fact about the state that the steps of the simulation *)
(* over calls do not drop (facts "read c s = v" about the old states are).   *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_hio_ptr = new_definition
 `s2n_mp_hio_ptr (conn:int64) (d:int64) (n:num) (s:armstate) <=>
    read (memory :> bytes64 (word_add conn (word 1872))) s = d /\
    read (memory :> bytes32 (word_add conn (word 1900))) s = word n`;;

(* what a handler keeps carries it: the data pointer and the write cursor    *)

let S2N_MP_HIO_PTR_KEEPV = prove
 (`!(conn:int64) (d:int64) n (s:armstate) (s':armstate).
     s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s /\
     s2n_mp_hio_ptr conn d n s
     ==> s2n_mp_hio_ptr conn d n s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; s2n_mp_hio_ptr; LET_DEF; LET_END_DEF; PAIR_EQ;
              CONS_11; VAL_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* After a handler that succeeded: the data pointer of handshake.io and its  *)
(* write cursor at the state after, from the facts of the call and the       *)
(* equality of the values that the handler keeps (s2n_mp_hio_ptr).           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_HIOPTR_FACTS_TAC sv sv' =
  W(fun (asl,w) ->
    let look name tm =
      try s2n_mp_asm asl tm with Failure m ->
        Printf.printf "HIOPTR: missing %s: %s\n%!" name (string_of_term tm);
        List.iter (fun (_,th) ->
          let s = string_of_term (concl th) in
          let n = String.length "keepv" in
          let rec h i = i + n <= String.length s &&
                        (String.sub s i n = "keepv" || h (i+1)) in
          if h 0 then
            Printf.printf "  KEEPV FACT: %s\n%!"
              (String.sub s 0 (min 200 (String.length s)))) asl;
        failwith m in
    let keq = look "keq"
      (mk_eq(vsubst [sv',`s:armstate`] `s2n_hsl_keepv conn s`,
             vsubst [sv,`s:armstate`] `s2n_hsl_keepv conn s`)) in
    let f1 = look "f1"
      (mk_eq(vsubst [sv,`s:armstate`]
               `read (memory :> bytes64 (word_add conn (word 1872))) s`,
             `iodata:int64`)) in
    let f2 = look "f2"
      (mk_eq(vsubst [sv,`s:armstate`]
               `read (memory :> bytes32 (word_add conn (word 1900))) s`,
             `word (LENGTH (APPEND (hb:byte list) d)):int32`)) in
    let hp_tm s = vsubst [s,`s:armstate`]
      `s2n_mp_hio_ptr (conn:int64) (iodata:int64)
         (LENGTH (APPEND (hb:byte list) d)) (s:armstate)` in
    let hp = TAC_PROOF((asl,hp_tm sv),
      REWRITE_TAC[s2n_mp_hio_ptr] THEN CONJ_TAC THENL
       [ACCEPT_TAC f1; ACCEPT_TAC f2]) in
    ASSUME_TAC (MP (SPECL [`conn:int64`; `iodata:int64`;
                           `LENGTH (APPEND (hb:byte list) d)`; sv; sv']
                          S2N_MP_HIO_PTR_KEEPV)
                   (CONJ keq hp)));;

(* before the call of a handler (the frame between the head of the pass and  *)
(* the call is at hand): the data pointer of handshake.io is that of the     *)
(* head                                                                      *)

let S2N_MP_HIO_F1_TAC =
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    let rd s = vsubst [s,`s:armstate`]
      `read (memory :> bytes64 (word_add conn (word 1872))) s` in
    let k = TAC_PROOF((asl,mk_eq(rd sc,rd `s0:armstate`)), S2N_MP_KEEP_TAC) in
    ASSUME_TAC (REWRITE_RULE (s2n_mp_gh_rules asl) k));;

(* before the call of a handler: the write cursor of handshake.io is the     *)
(* length of the message (from the numbers of the copies) *)

let S2N_MP_WORD_SUB4 = prove
 (`!x y:int32. word_sub x (word 4) = y ==> x = word_add y (word 4)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  CONV_TAC WORD_RULE);;

let S2N_MP_HIO_F2_TAC sv =
  W(fun (asl,w) ->
    let rd1900 = vsubst [sv,`s:armstate`]
      `read (memory :> bytes32 (word_add conn (word 1900))) s` in
    let tn = s2n_mp_tn_hh () in
    let cur = s2n_mp_asm asl
      (mk_eq(rd1900,`word_add iowc (word_sub iwc irc):int32`)) in
    let subf = s2n_mp_asm asl
      (mk_eq(`word_sub (word_add iowc (word_sub iwc irc)) (word 4):int32`,
             mk_comb(`word:num->int32`,tn))) in
    let lenf = s2n_mp_asm asl
      (mk_eq(`LENGTH (APPEND (hb:byte list) d)`,
             mk_binop `(+):num->num->num` `4` tn)) in
    let x_eq = MATCH_MP S2N_MP_WORD_SUB4 subf in
    SUBGOAL_THEN (mk_eq(rd1900,
                        `word (LENGTH (APPEND (hb:byte list) d)):int32`))
      ASSUME_TAC THENL
     [REWRITE_TAC[cur; lenf; x_eq] THEN CONV_TAC WORD_RULE; ALL_TAC]);;
