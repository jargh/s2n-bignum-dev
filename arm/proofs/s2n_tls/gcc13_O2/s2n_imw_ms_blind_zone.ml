(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE OF THE BLINDNESS LEMMAS OF THE MESSAGE SEND: the zone of         *)
(* s2n_ikh_zone.ml with two partial holes. The call of the message send      *)
(* writes the sequence numbers of the blocks of the crypto parameters (the   *)
(* bytes 936 to 951 of the block through which the record is written: the    *)
(* initial parameters for a record in the clear, the secure ones for a       *)
(* protected record), so the blocks that the connection owns for the two     *)
(* crypto parameters are not pieces of the zone: their bytes 0 to 935, which *)
(* the parts of the invariant read (the cipher suite, the keyed HMAC of the  *)
(* record MAC) are two more known regions of the zone, the prefixes of the   *)
(* blocks (the pointers are NULL or the blocks are live, as the package says *)
(* for the other blocks).                                                    *)
(*                                                                           *)
(* s2n_imb_apart and s2n_imb_pkg are the apartness and the package of facts  *)
(* of s2n_ikh_zone.ml without the two clauses about the crypto parameter     *)
(* blocks (which are holes: S2N_IMB_PKG_OF derives the package from the heap *)
(* part of the invariant for the holes of a list HB of owned blocks, as      *)
(* S2N_IKH_PKG_OF). The tactics S2N_IMB_* and the templates                  *)
(* imb_zone_templates are those of s2n_ikh_gen.ml with the package           *)
(* s2n_imb_pkg, and the two prefixes among the known regions that the atoms  *)
(* of a read set can be in (S2N_IMB_KNOWN_ATOM_TAC). The text of the         *)
(* definitions and of the proofs is that of s2n_ikh_zone.ml and              *)
(* s2n_ikh_gen.ml, changed in these places only.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_gen.ml";;

let s2n_imb_apart = new_definition
 `s2n_imb_apart (conn:int64) (HB:(int64#num)list) (SEL:num list)
    (s:armstate) <=>
    ALL (nonoverlapping (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
         s2n_config_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__prf_space))) s)
         s2n_prf_working_space_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s)
         s2n_handshake_hashes_size)) HB /\
    ALL (\off. MEM off SEL
               ==> bit 0 (read (memory :> bytes8
                     (word_add conn (word (off + 36)))) s)
                   ==> ALL (nonoverlapping
                         (s2n_fp_blk (read (memory :> bytes64
                            (word_add conn (word off))) s)
                            (val(read (memory :> bytes32
                              (word_add conn (word (off + 8)))) s)))) HB)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s)
         (val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s))))
        HB`;;

let s2n_imb_pkg = new_definition
 `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
    (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
    (cfg:tls_cfg) (ms:(byte list)list) (s:armstate) <=>
    MEM (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
         s2n_config_size) L /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__prf_space))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__prf_space))) s,
          s2n_prf_working_space_size) L) /\
    (read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__hashes))) s =
     word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__hashes))) s,
          s2n_handshake_hashes_size) L) /\
    ALL (\off. MEM off SEL
               ==> bit 0 (read (memory :> bytes8
                     (word_add conn (word (off + 36)))) s)
                   ==> s2n_ikh_blk_ok conn L
                         (read (memory :> bytes64
                           (word_add conn (word off))) s)
                         (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s)))
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    s2n_ikh_blk_ok conn L
      (read (memory :> bytes64 (word_add conn
        (word s2n_connection__client_hello__raw_message__data))) s)
      (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__client_hello__raw_message__size))) s)) /\
    s2n_ikh_zc conn CP K L (s2n_fp_config conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_cfg_rel cfg conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_cfg_ok conn s) /\
    s2n_ikh_zc conn CP K L (s2n_pol_regions conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_suite conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_kex conn s) /\
    s2n_ikh_zc conn CP K L (s2n_fp_choice ms conn s)`;;

let S2N_IMB_PKG_FACTS =
  fun th ->
    CONJUNCTS (REWRITE_RULE[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES;
                            AND_CLAUSES]
      (CONV_RULE(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV))
       (REWRITE_RULE[s2n_imb_pkg; ALL; S2N_WORD_ADD_NEST; MEM] th)));;

let S2N_IMB_PKG_TAC : tactic =
  FIRST [(* the configuration *)
         MATCH_MP_TAC S2N_IKH_MEM_OK THEN ASM_REWRITE_TAC[SND] THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         (* the pointers to the blocks that the connection owns *)
         MATCH_MP_TAC S2N_IKH_PTR_OK THEN EXISTS_TAC `conn:int64` THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         (* the blobs of the stuffers *)
         DISCH_THEN(fun mem -> DISCH_THEN(fun bit0 ->
           ASSUME_TAC mem THEN ASSUME_TAC bit0 THEN
           RULE_ASSUM_TAC(REWRITE_RULE[mem; bit0]))) THEN
         MATCH_MP_TAC S2N_IKH_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         (* the stored ClientHello *)
         MATCH_MP_TAC S2N_IKH_BLK_OK_OF THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC];;

let S2N_IMB_PKG_OF = prove
 (`!pc ka kl cfg ms (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (HB:(int64#num)list) (SEL:num list) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     MEM (word 0:int64,4096) K /\ MEM (word pc:int64,846976) K /\
     MEM (word(pc + 1016080):int64,205832) K /\
     ALL (\hb. MEM hb (s2n_owned conn s)) HB /\
     s2n_imb_apart conn HB SEL s
     ==> s2n_imb_pkg conn CP K (FILTER (\b. ~(MEM b HB)) (live h)) SEL
           pc ka kl cfg ms s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `CP:(num#num)list` (MATCH_MP S2N_IKH_ZC_FOREIGN
      (CONJ (CONJUNCT1 th) (CONJ (el 1 (CONJUNCTS th))
        (CONJ (el 2 (CONJUNCTS th)) (CONJ (el 3 (CONJUNCTS th))
          (el 4 (CONJUNCTS th)))))))) THEN
    STRIP_ASSUME_TAC th) THEN
  S2N_IKH_HEAP_FACTS_TAC THEN
  (* the pairwise facts: the connection is apart from the other blocks *)
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "PAIRWISE" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_IKH_PW12
           (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_is_all (concl th) && ikh_has_const "s2n_owned" (concl th) &&
       ikh_has_const "MEM" (concl th) && ikh_has_const "SND" (concl th) &&
       not (ikh_has_const "nonoverlapping" (concl th))
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                           LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_imb_apart" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_imb_apart; ALL; S2N_WORD_ADD_NEST] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_ikh_zc" (concl th) &&
       ikh_has_const "s2n_fp_foreign" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign;
                                          S2N_IKH_ZC_APPEND] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REWRITE_TAC[s2n_imb_pkg; ALL; S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_IMB_PKG_TAC);;

let S2N_IMB_ZC_CURVE_PTR = prove
 (`!conn CP K L SEL pc ka kl cfg ms0 (s:armstate) (p:int64) (j:num).
     s2n_imb_pkg conn CP K L SEL pc ka kl cfg ms0 s /\
     MEM (word 0:int64,4096) K /\
     (p = word 0 \/
      j < LENGTH (s2n_pol_curve_list conn s) /\
      p = EL j (s2n_pol_curve_list conn s))
     ==> 2 = 0 \/ EX (contained (p,2)) (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_IKH_ZC_NULL_REGION THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC S2N_IKH_ZC_NULL_REGION THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_IMB_PKG_FACTS o
        check (fun th -> ikh_head_is "s2n_imb_pkg" (concl th))) THEN
      SUBGOAL_THEN `MEM (p:int64) (s2n_pol_curve_list (conn:int64)
                                                    (s:armstate))`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if (try lhs(concl th) = `p:int64` with Failure _ -> false)
        then ALL_TAC else NO_TAC) THEN
      SUBGOAL_THEN `MEM (p:int64,8) (s2n_pol_regions (conn:int64)
                                                      (s:armstate))`
        ASSUME_TAC THENL
       [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `p:int64`]
                     S2N_POL_CURVE_MEM_REGIONS) THEN
        ASM_REWRITE_TAC[s2n_fp_blk];
        ALL_TAC] THEN
      MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
      EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC `8` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`p:int64`; `0`; `2`; `8`] S2N_NEGW_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]]]]);;

let S2N_IMB_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC;
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`;
     `(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
         (s:armstate),936)`;
     `(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
         (s:armstate),936)`]);;

let S2N_IMB_PKG_ASM_TAC : thm -> tactic =
  fun th -> MAP_EVERY ASSUME_TAC (S2N_IMB_PKG_FACTS th);;

let S2N_IMB_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
         S2N_IKH_CONN_SIDE_TAC;
         S2N_IKH_PTR_TAC;
         S2N_IMB_KNOWN_ATOM_TAC];;

let S2N_IMB_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_IMB_ATOM_TAC;;

let S2N_IMB_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o S2N_IMB_PKG_FACTS) THEN
  REWRITE_TAC (defs @ [S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];;

let S2N_IMB_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,pk) = (match CONJUNCTS th with
      hp::bf::pk::_ -> (hp,bf,pk) | _ -> failwith "S2N_IMB_FACTS_TAC") in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let pkf = S2N_IMB_PKG_FACTS pk in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ pkf @ bfs)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

let S2N_IMB_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
          S2N_IKH_CONN_SIDE2_TAC) THEN NO_TAC;
         S2N_IKH_PTR_TAC THEN NO_TAC;
         S2N_IMB_KNOWN_ATOM_TAC THEN NO_TAC];;

let imb_pkg_asm : thm -> tactic = S2N_IMB_PKG_ASM_TAC;;

let imb_pkg_args (asl:(string*thm)list) : term list =
  snd(strip_comb(concl(snd(find (fun (_,th) ->
    ikh_head_is "s2n_imb_pkg" (concl th)) asl))));;

let imb_fresh_curve_tac : tactic =
  fun (asl,w) ->
    let args = imb_pkg_args asl in
    let sel = el 4 args and pc = el 5 args and ka = el 6 args
    and kl = el 7 args and cfg = el 8 args and ms0 = el 9 args
    and s = el 10 args in
    FIRST (map (fun j ->
      MATCH_MP_TAC S2N_IMB_ZC_CURVE_PTR THEN
      MAP_EVERY EXISTS_TAC [sel; pc; ka; kl; cfg; ms0; s; mk_small_numeral j]
      THEN ASM_REWRITE_TAC[MEM; PAIR_EQ] THEN NO_TAC) [0;1;2;3]) (asl,w);;

let imb_zone_templates : (string * term * tactic) list = [
 "MAP",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_map conn s)`,
  DISCH_THEN S2N_IMB_PKG_ASM_TAC THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
              S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_IMB_ATOM_TAC;
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];

 "SUITE",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_suite conn s)`,
  S2N_IMB_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase];

 "CHOICE",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_choice ms conn s)`,
  S2N_IMB_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs;
                    MAP];

 "PENDING_IN",
  `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
     (ms:(byte list)list) (s:armstate) /\
   s2n_int_bufs conn live h s /\
   s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) ms s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_pending_in conn s)`,
  S2N_IMB_FACTS_TAC THEN
  (SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1660)))
                     (s:armstate)) <= 5` ASSUME_TAC THENL
    [MAP_EVERY UNDISCH_TAC
      [`val(read (memory :> bytes32 (word_add conn (word 1660))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1664))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1664))) (s:armstate))
        <= val(read (memory :> bytes32 (word_add conn (word 1640))) s)`;
       `val(read (memory :> bytes32 (word_add conn (word 1640))) (s:armstate))
        = 5`] THEN ARITH_TAC;
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_fpl_pending_in; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_IMB_ATOM2_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THENL
     [MATCH_MP_TAC S2N_IKH_ZC_IN_RANGE THEN
      MAP_EVERY EXISTS_TAC
       [`read (memory :> bytes64 (word_add conn (word 1672))) s`;
        `val(read (memory :> bytes32 (word_add conn (word 1680))) s)`;
        `val(read (memory :> bytes32 (word_add conn (word 1720))) s)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1744)))
                          (s:armstate))` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[S2N_RD32_LT];
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                     FIRST_ASSUM ACCEPT_TAC)]];
      S2N_IKH_RANGE_ATOM_TAC]];

 "CFG_OK",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_imb_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_ok pc conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_imb_pkg" (concl pk) then
      let facts = S2N_IMB_PKG_FACTS pk in
      let zcrel = find (fun t -> ikh_head_is "s2n_ikh_zc" (concl t) &&
                                 ikh_has_const "s2n_fp_cfg_rel" (concl t))
                       facts in
      FIRST_ASSUM(fun cr ->
        if negw_has_head "s2n_cfg_rel" cr then
          MAP_EVERY ASSUME_TAC
            (MATCH_MP S2N_IKH_ZC_CFGOK_CERTS (CONJ cr zcrel) :: facts)
        else NO_TAC)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_APPEND; S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];

 "FRESH",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_int_fresh conn (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_fresh conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_imb_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IMB_PKG_FACTS pk) else NO_TAC) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS; S2N_IKH_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; imb_fresh_curve_tac; S2N_IMB_ATOM_TAC];

 "CH",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (FILTER (\b. ~(MEM b (HB:(int64#num)list)))
        ((live:H->(int64#num)list) (h:H)))
     (SEL:num list) (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
     (ms0:(byte list)list) (s:armstate) /\
   s2n_int_ch conn live h (ms:(byte list)list) s /\ ~(conn = word 0) /\
   ALL (\hb. ~(FST hb = word 0)) HB
   ==> s2n_ikh_zc conn CP K (FILTER (\b. ~(MEM b HB)) (live h))
         (s2n_fpl_ch conn ms s)`,
  STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_ch; S2N_IKH_ZC_APPEND; S2N_IKH_ZC_CONS;
              S2N_IKH_ZC_NIL; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_IMB_ATOM_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_ch" th then
       MAP_EVERY ASSUME_TAC
         (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
                       th))
       else NO_TAC) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if ikh_head_is "s2n_imb_pkg" (concl th) then
    ASSUME_TAC(find (fun t -> ikh_head_is "s2n_ikh_blk_ok" (concl t))
                 (S2N_IMB_PKG_FACTS th)) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if ikh_head_is "s2n_ikh_blk_ok" (concl th) then
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val (read (memory :> bytes32
                 (word_add conn (word 2760))) (s:armstate)) =
               LENGTH (LAST (FILTER (\m. ~(m = []) /\
                 HD m = tls_msg_client_hello) (ms:(byte list)list))) - 4`]
      th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_IKH_ZC_BLOCK2 THEN ASM_REWRITE_TAC[];];;
