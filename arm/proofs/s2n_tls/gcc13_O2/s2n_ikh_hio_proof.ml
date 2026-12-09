(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF s2n_hsl_rest TO A FOOTPRINT INSIDE THE STUFFER           *)
(* handshake.io OF THE CONNECTION (S2N_IKH_BLIND_HIO).                       *)
(*                                                                           *)
(* The handlers of the write pass write bytes of the blob of handshake.io    *)
(* (the change_cipher_spec record: one byte, the header of a message: four   *)
(* bytes, the completion of the header: three bytes at offset 1) and some of *)
(* its cursor fields (the write cursor and the high water mark, the three    *)
(* 4-byte fields from the read cursor). S2N_IKH_BLIND_HIO is the lemma for   *)
(* any such footprint: for off + m <= 17413 (the least size that s2n_int_hio *)
(* gives the blob), 1896 <= ck and ck + cn <= 1908, at a state with the      *)
(* invariant inside a call of a handler (s2n_srv_inv_send_in) and            *)
(* s2n_hsl_hio_ok, the part s2n_hsl_rest of the invariant is blind to the    *)
(* window [stack window; tlsb; (hdata+off,m); (conn+ck,cn)], hdata being the *)
(* data pointer of the blob at s. The statement is built from                *)
(* S2N_IMW_KBLIND_CCS_STMT (s2n_negotiate_impl_write_spec.ml) with the       *)
(* hypothesis that handshake.io is empty dropped (no part of s2n_hsl_rest    *)
(* reads the bytes of the blob, whatever they are) and the window            *)
(* generalised.                                                              *)
(*                                                                           *)
(* Instances: S2N_IMW_KBLIND_CCS (off 0, m 1, ck 1900, cn 8, the             *)
(* change_cipher_spec record), S2N_IWH_BLIND (0, 4, 1900, 8, the header of a *)
(* message), S2N_IFH_BLIND (1, 3, 1896, 12, the completion of the header);   *)
(* ikh_hio_inst gives the instance as a theorem and ikh_hio_inst_tac proves  *)
(* a statement of the form of the three from it (s2n_imw_fh_blind_proof.ml). *)
(*                                                                           *)
(* The zone: the pieces (0,1896) and (1908,2372) of the connection (the      *)
(* fields 1896 to 1907 are the holes, and the flag and the event are outside *)
(* as in the coarse zone), the five known regions, and the live blocks other *)
(* than the connection and the blob of handshake.io. Every part of           *)
(* s2n_hsl_rest is covered (ikh_hio_unc is empty): none reads the cursors of *)
(* handshake.io or its blob.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_gen.ml";;

(* ========================================================================= *)
(* The statement                                                             *)
(* ========================================================================= *)

(* the general statement: from that of the lemma of the spec file of the *)
(* write pass: the hypothesis that handshake.io is empty is dropped, the  *)
(* footprint is off, m (in the blob) and ck, cn (in the cursors)          *)
let S2N_IKH_BLIND_HIO_STMT =
  let (vs,body) = strip_forall S2N_IMW_KBLIND_CCS_STMT in
  let (ant,con) = dest_imp body in
  let conjs = conjuncts ant in
  let conjs' = filter (fun t -> not (can (find_term (fun u ->
      try fst(dest_const u) = "s2n_srv_io_msg" with Failure _ -> false)) t))
    conjs in
  if length conjs' <> length conjs - 1 then failwith "S2N_IKH_BLIND_HIO_STMT"
  else
  let (jc,wl) = (match strip_comb con with
      (_,[j;w;_]) -> (j,w) | _ -> failwith "S2N_IKH_BLIND_HIO_STMT: con") in
  let ws = (try dest_list wl with Failure _ -> failwith "window") in
  let hdr = fst(dest_pair(el 2 ws)) in
  let w3 = mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,hdr),
                           `word off:int64`), `m:num`) in
  let w4 = mk_pair(`word_add (conn:int64) (word ck)`, `cn:num`) in
  let wl' = mk_list([el 0 ws; el 1 ws; w3; w4], type_of(el 0 ws)) in
  let con'' = list_mk_comb(fst(strip_comb con), [jc; wl'; rand con]) in
  let cond = `off + m <= 17413 /\ 1896 <= ck /\ ck + cn <= 1908` in
  list_mk_forall([`off:num`;`m:num`;`ck:num`;`cn:num`],
    mk_imp(cond, list_mk_forall(vs, mk_imp(list_mk_conj conjs', con''))));;

(* ========================================================================= *)
(* The zone and the transfer lemmas of its parts                             *)
(* ========================================================================= *)

let ikh_hio_cp = `[(0,1896); (1908,2372)]:(num#num)list`;;
let ikh_hio_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;
let ikh_hio_sel = `[1632;1672;1712;1752;1816]:num list`;;

let (ikh_hio_tbl, ikh_hio_tie, ikh_hio_unc) =
  ikh_build_table ikh_hio_cp ikh_hio_k ikh_hio_sel;;
let () = if ikh_hio_unc <> [] || ikh_hio_tie = None
         then failwith "the zone of the handshake.io windows: uncovered";;

let ikh_hio_z = vsubst [ikh_hio_cp,`CP:(num#num)list`;
                        ikh_hio_k,`K:(int64#num)list`];;

let S2N_IKH_BLIND_HIO = prove(S2N_IKH_BLIND_HIO_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the parts of the invariant, and the facts about handshake.io *)
  negw_fl_unfold "s2n_srv_inv_send_in" [S2N_HSL_INV_SPLIT] THEN
  negw_fl_unfold "s2n_hsl_rest" [s2n_hsl_rest] THEN
  negw_fl_unfold "s2n_srv_mem_in" [s2n_srv_mem_in] THEN
  negw_fl_unfold "s2n_hsl_int_core_nohio" [s2n_hsl_int_core_nohio] THEN
  negw_fl_unfold "s2n_hsl_hio_ok" [s2n_hsl_hio_ok; LET_DEF; LET_END_DEF] THEN
  negw_fl_unfold "s2n_int_hio" [s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(fun th ->
     if is_disj(concl th) && ikh_has_const "tls_nfin" (concl th)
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
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `hs < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word 1880)`; `s:armstate`]
                 S2N_RD32_LT) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `off + m <= hs` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`off + m <= 17413`; `17413 <= hs`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(hs = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `17413 <= hs` THEN ARITH_TAC; ALL_TAC] THEN
  (* the window is apart from the zone *)
  SUBGOAL_THEN
    (ikh_hio_z `s2n_ikh_zf conn CP K
       (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
          ((live:H->(int64#num)list) h))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num)]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
       `conn:int64`; ikh_hio_cp; ikh_hio_k; `live:H->(int64#num)list`;
       `h:H`; `[(hd:int64,hs:num)]`;
       `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th
          then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
               REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th ->
          if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
             can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
             ikh_has_const "nonoverlapping" (concl th)
          then MP_TAC(REWRITE_RULE[ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (ikh_hio_z `ALL (nonoverlapping (word_add (hd:int64) (word off),m:num))
       (s2n_ikh_zone conn CP K
          (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
             ((live:H->(int64#num)list) h)))`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; ikh_hio_cp; ikh_hio_k;
       `live:H->(int64#num)list`; `h:H`; `[(hd:int64,hs:num)]`;
       `(hd:int64,hs:num)`; `(word_add (hd:int64) (word off),m:num)`]
       S2N_IKH_ZF_HOLE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[MEM];
        MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[PAIR_EQ] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
          check (fun th -> match concl th with
            Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("ALL",_),_),_))),_)
              -> true | _ -> false)) THEN
        DISCH_THEN(MP_TAC o SPEC `(hd:int64,hs:num)`) THEN
        ASM_REWRITE_TAC[s2n_negw_known] THEN REWRITE_TAC[ALL_MEM];
        REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (ikh_hio_z `ALL (nonoverlapping (word_add (conn:int64) (word ck),cn:num))
       (s2n_ikh_zone conn CP K
          (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
             ((live:H->(int64#num)list) h)))`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; ikh_hio_cp; ikh_hio_k;
       `live:H->(int64#num)list`; `h:H`; `[(hd:int64,hs:num)]`;
       `ck:num`; `cn:num`] S2N_IKH_ZF_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ALL; FST; SND] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
            Comb(Comb(Const("ALL",_),
                 Abs(_,Comb(Comb(Const("nonoverlapping",_),_),_))),_)
              -> true | _ -> false)) THEN
        REWRITE_TAC[s2n_negw_known]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (ikh_hio_z `s2n_ikh_zf conn CP K
       (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
          ((live:H->(int64#num)list) h))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num);
        (word_add (hd:int64) (word off),m:num);
        word_add (conn:int64) (word ck),cn:num]`) ASSUME_TAC THENL
   [REWRITE_TAC[s2n_ikh_zf; ALL] THEN
    FIRST_ASSUM(fun th -> if negw_has_head "s2n_ikh_zf" th
                then MP_TAC(REWRITE_RULE[s2n_ikh_zf; ALL] th) else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the blocks of the invariant that are apart from handshake.io *)
  SUBGOAL_THEN
   `s2n_ikh_apart (conn:int64) [(hd:int64,hs:num)] [1632;1672;1712;1752;1816]
      (s:armstate)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hp ->
      if negw_has_head "s2n_int_heap" hp then
        let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF]
                              hp) in
        let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
        let cfgap = find (fun t -> ikh_is_all (concl t) &&
           ikh_has_const "s2n_owned" (concl t) &&
           ikh_has_const "nonoverlapping" (concl t) &&
           not (ikh_has_const "MEM" (concl t)) &&
           not (ikh_has_const "s2n_fp_foreign" (concl t))) cs in
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (MATCH_MP S2N_IKH_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw)) @
           CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                        cfgap))
      else NO_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    SUBGOAL_THEN
      `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                     (s:armstate))
                  (val (read (memory :> bytes32 (word_add conn (word 1880)))
                          s)) = (hd:int64,hs:num)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872)))
                    (s:armstate))
                 (val (read (memory :> bytes32 (word_add conn (word 1880)))
                         s)) = (hd:int64,hs:num)`]) THEN
    SUBGOAL_THEN
     `nonoverlapping (hd:int64,hs:num)
        (read (memory :> bytes64 (word_add conn (word 8))) (s:armstate),552)`
     ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_disj(concl th) &&
           (try aconv (lhand(concl th)) `hs:num = 0` with Failure _ -> false)
        then DISJ_CASES_THEN2 (fun h0 -> CONTR_TAC(MP (NOT_ELIM(ASSUME
               `~(hs:num = 0)`)) h0)) ACCEPT_TAC th
        else NO_TAC);
      ALL_TAC] THEN
    REWRITE_TAC[s2n_ikh_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
    CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
    REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                        RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                  FIRST_ASSUM ACCEPT_TAC];
           ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
    (ikh_hio_z `s2n_ikh_pkg conn CP K
       (FILTER (\b. ~(MEM b [(hd:int64,hs:num)]))
          ((live:H->(int64#num)list) h))
       [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
       (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        ikh_hio_cp; ikh_hio_k; `live:H->(int64#num)list`; `h:H`;
        `[(hd:int64,hs:num)]`; `[1632;1672;1712;1752;1816]`; `s:armstate`]
        S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL; s2n_owned; LET_DEF; LET_END_DEF; MEM] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
        ASM_REWRITE_TAC[s2n_fp_blk];
        FIRST_ASSUM(fun th -> if negw_has_head "s2n_ikh_apart" th
                    then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\hb. ~(FST hb = word 0)) [(hd:int64,hs:num)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the state s' that agrees with s outside the window *)
  REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,(libs2n_tls_size:num);
                    (word_add (hd:int64) (word off),m:num);
                    word_add (conn:int64) (word ck),cn:num]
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
  FIRST [S2N_IKH_XFER_TAC ikh_hio_tbl;
         S2N_XFER_TAC (match ikh_hio_tie with Some t -> t
                       | None -> failwith "tie")]);;

(* ------------------------------------------------------------------------- *)
(* The instances.                                                            *)
(* ------------------------------------------------------------------------- *)

(* the lemma at the numerals off, m, ck, cn, in the form of the statements *)
(* whose window has the pointer itself when off is 0                       *)
let ikh_hio_inst (off:term) (m:term) (ck:term) (cn:term) : thm =
  let th = SPECL [off;m;ck;cn] S2N_IKH_BLIND_HIO in
  let th' = MP th (ARITH_RULE (fst(dest_imp(concl th)))) in
  REWRITE_RULE[WORD_ADD_0] th';;

(* a statement with the antecedent of the lemma (and more) and the window  *)
(* of the instance th follows from it                                       *)
let ikh_hio_inst_tac (th:thm) : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
  REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
  ASM_REWRITE_TAC[];;
