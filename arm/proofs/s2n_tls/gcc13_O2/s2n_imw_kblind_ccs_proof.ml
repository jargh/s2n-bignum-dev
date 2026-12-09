(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_IMW_KBLIND_CCS of the spec file of the write      *)
(* pass, s2n_negotiate_impl_write_spec.ml (the foot of the contract of the   *)
(* handler of the change_cipher_spec record): at a state of the invariant    *)
(* inside a call of a handler, with                                          *)
(* handshake.io empty and owning a blob, the part of the invariant that the  *)
(* handler does not describe (s2n_hsl_rest) holds at every state whose       *)
(* memory agrees with that of the state outside the stack window, the        *)
(* thread-local block, the first byte of the blob of handshake.io and the    *)
(* write cursor and high water mark of that stuffer.                         *)
(*                                                                           *)
(* The lemma is proved for the first m bytes of the blob (m up to the        *)
(* smallest size 17413 of the blob while the handshake is not complete):     *)
(* S2N_IKC_BLIND; the instance m = 1 is the statement of the spec file, and  *)
(* the instance m = 4 (the four bytes of the header of a message) is the     *)
(* lemma S2N_IWH_BLIND of s2n_imw_wh_lift_spec.ml (s2n_imw_wh_blind_proof.ml *)
(* proves it). No part of s2n_hsl_rest reads these regions: the parts read   *)
(* fields of the connection at explicit offsets (none from 1900 to 1907),    *)
(* the blocks that the connection owns other than the blob of handshake.io,  *)
(* the regions behind its pointers (apart from all the owned blocks) and the *)
(* known regions. The zone that says so, and the classification of the       *)
(* parts, are in s2n_ikc_zone.ml; the transfer of each part to a state that  *)
(* agrees with s outside the window is by the agreement lemmas of the parts  *)
(* (s2n_inv_foot*.ml).                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikc_zone.ml";;

let S2N_IKC_BLIND_STMT =
  let (vs,body) = strip_forall S2N_IMW_KBLIND_CCS_STMT in
  let (ant,con) = dest_imp body in
  let mv = `m:num` in
  if mem mv vs then failwith "S2N_IKC_BLIND_STMT: m" else
  let con' = subst [mv,`1`] con in
  list_mk_forall(vs @ [mv], mk_imp(`m <= 17413`, mk_imp(ant,con')));;

let () = if frees S2N_IKC_BLIND_STMT <> []
         then failwith "S2N_IKC_BLIND_STMT: free variables";;

let S2N_IKC_BLIND = prove(S2N_IKC_BLIND_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  (* the parts of the invariant, and the facts about handshake.io *)
  negw_fl_unfold "s2n_srv_inv_send_in" [S2N_HSL_INV_SPLIT] THEN
  negw_fl_unfold "s2n_hsl_rest" [s2n_hsl_rest] THEN
  negw_fl_unfold "s2n_srv_mem_in" [s2n_srv_mem_in] THEN
  negw_fl_unfold "s2n_hsl_int_core_nohio" [s2n_hsl_int_core_nohio] THEN
  negw_fl_unfold "s2n_hsl_hio_ok" [s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] THEN
  negw_fl_unfold "s2n_int_hio" [s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(fun th ->
     if is_disj(concl th) && ikc_has_const "tls_nfin" (concl th)
     then DISJ_CASES_THEN2 (fun d1 -> MAP_EVERY ASSUME_TAC (CONJUNCTS d1))
            (fun d2 -> CONTR_TAC(MP (NOT_ELIM (ASSUME
              `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`))
              (CONJUNCT1 d2))) th
     else NO_TAC) THEN
  ABBREV_TAC `hd:int64 = read (memory :> bytes64
                (word_add conn (word 1872))) s` THEN
  ABBREV_TAC `hs:num = val(read (memory :> bytes32
                (word_add conn (word 1880))) s)` THEN
  (* the geometry of the environment *)
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKC_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  (* the window is apart from the zone of the second kind *)
  SUBGOAL_THEN `hs < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1880)`; `s:armstate`]
                 S2N_RD32_LT) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m <= hs` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m <= 17413`; `17413 <= hs`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
    `conn:int64`; `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
    `m:num`; `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
               tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKC_ZF_CORE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_zf" th
        then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
             REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        else NO_TAC);
      FIRST_ASSUM(fun th ->
        if is_comb(concl th) && ikc_head_is "ALL" (concl th) &&
           can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
           ikc_has_const "nonoverlapping" (concl th)
        then MP_TAC(REWRITE_RULE[ALL] th) THEN
             REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[APPEND])] THEN
  (* the blocks of the invariant that are apart from handshake.io *)
  SUBGOAL_THEN `~(hs = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `17413 <= hs` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun hp ->
    if negw_has_head "s2n_int_heap" hp
    then ASSUME_TAC(SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
           (MATCH_MP S2N_IKC_PKG_OF
             (CONJ hp (CONJ (ASSUME `read (memory :> bytes64
                   (word_add conn (word 1872))) (s:armstate) = hd`)
               (CONJ (ASSUME `val(read (memory :> bytes32
                   (word_add conn (word 1880))) (s:armstate)) = hs`)
               (CONJ (ASSUME `~(hd:int64 = word 0)`)
                     (ASSUME `~(hs = 0)`)))))))
    else NO_TAC) THEN
  (* the state s' that agrees with s outside the window *)
  REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,(libs2n_tls_size:num); hd:int64,m;
                    word_add (conn:int64) (word 1900),8]
      (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun nohio ->
    if negw_has_head "s2n_hsl_int_bufs_nohio" nohio
    then FIRST_ASSUM(fun st ->
           if negw_has_head "s2n_int_stuffer" st
           then ASSUME_TAC(EQ_MP (SYM (SPECL [`conn:int64`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
                  S2N_HSL_INT_BUFS_SPLIT)) (CONJ nohio st))
           else NO_TAC)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_hsl_rest; s2n_hsl_int_core_nohio; s2n_srv_mem_in] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_IKC_XFER_ANY_TAC; S2N_XFER_TAC S2N_IKC_XF_TIE]);;

(* the lemma of the spec file: the first byte of the blob *)
let S2N_IMW_KBLIND_CCS_PROVED =
  let vs = fst(strip_forall S2N_IMW_KBLIND_CCS_STMT) in
  let th = MP (SPECL (vs @ [`1`]) S2N_IKC_BLIND) (ARITH_RULE `1 <= 17413`) in
  if aconv (concl (GENL vs th)) S2N_IMW_KBLIND_CCS_STMT
  then GENL vs th else failwith "S2N_IMW_KBLIND_CCS_PROVED";;

let S2N_IMW_KBLIND_CCS = S2N_IMW_KBLIND_CCS_PROVED;;
