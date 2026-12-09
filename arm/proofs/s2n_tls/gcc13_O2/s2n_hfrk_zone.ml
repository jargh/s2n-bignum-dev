(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE OF THE CALL OF s2n_finish_read: THE KEPT PARTS OF THE INVARIANT  *)
(* ARE BLIND TO THE REGIONS THAT THE CALL WRITES (s2n_hfr_W).                *)
(*                                                                           *)
(* The call writes, besides the stack window, the thread-local block, the    *)
(* region of AWS-LC and errno, fields of the connection (the resumption      *)
(* secret, the pointers client and server, the cursors and the flags byte of *)
(* handshake.io, the message number) and parts of three blocks that the      *)
(* connection owns: the handshake hashes, the secure crypto parameters (the  *)
(* implicit IVs and the sequence numbers, the last 48 bytes) and the blob of *)
(* handshake.io. The zone is built as in s2n_ikh_zone.ml (the zone with      *)
(* holes: the connection without the written fields, the known regions, the  *)
(* live blocks other than the holes), with two differences:                  *)
(*  - the hole blocks are the hashes, the secure crypto parameters and the   *)
(*    blob of handshake.io (s2n_hfrk_hb; the blob only if it is not NULL),   *)
(*    so that the package of facts about the blocks (s2n_hfrk_pkg) has no    *)
(*    fact about the hashes and the secure parameters, which no kept part    *)
(*    reads, except the pointer to the cipher suite (8 bytes at the offset 0 *)
(*    of the secure parameters, a root of the read sets of the suite, the    *)
(*    choices and the heap part: s2n_fpl_roots);                             *)
(*  - that region, (secure,8), is a known region of the zone (the last of    *)
(*    the five), apart from the written bytes of the block by arithmetic.    *)
(* The facts about the environment (S2N_HFRK_ENV) are those of the           *)
(* hypotheses of the statements (the allocator model and the apartness of    *)
(* the stack window and the other regions), and S2N_HFRK_ZF says that the    *)
(* thirteen regions of s2n_hfr_W are apart from the zone.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The package of facts about the blocks (the one of s2n_ikh_zone.ml without *)
(* the hashes and the secure crypto parameters), derived from the heap part  *)
(* of the invariant.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_hfrk_apart = new_definition
 `s2n_hfrk_apart (conn:int64) (HB:(int64#num)list) (SEL:num list)
    (s:armstate) <=>
    ALL (nonoverlapping (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s,
         s2n_config_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__prf_space))) s)
         s2n_prf_working_space_size)) HB /\
    ALL (nonoverlapping (s2n_fp_blk (read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s)
         s2n_crypto_parameters_size)) HB /\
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

let s2n_hfrk_pkg = new_definition
 `s2n_hfrk_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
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
       (word_add conn (word s2n_connection__initial))) s = word 0 \/
     MEM (read (memory :> bytes64
           (word_add conn (word s2n_connection__initial))) s,
          s2n_crypto_parameters_size) L) /\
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

(* the facts of the package, as a list of theorems; for a concrete list of *)
(* the selected stuffers the membership of the offsets is decided          *)
let S2N_HFRK_PKG_FACTS =
  fun th ->
    CONJUNCTS (REWRITE_RULE[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES;
                            AND_CLAUSES]
      (CONV_RULE(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV))
       (REWRITE_RULE[s2n_hfrk_pkg; ALL; S2N_WORD_ADD_NEST; MEM] th)));;


let S2N_HFRK_PKG_TAC : tactic =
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

let S2N_HFRK_PKG_OF = prove
 (`!pc ka kl cfg ms (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (HB:(int64#num)list) (SEL:num list) (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     MEM (word 0:int64,4096) K /\ MEM (word pc:int64,846976) K /\
     MEM (word(pc + 1016080):int64,205832) K /\
     ALL (\hb. MEM hb (s2n_owned conn s)) HB /\
     s2n_hfrk_apart conn HB SEL s
     ==> s2n_hfrk_pkg conn CP K (FILTER (\b. ~(MEM b HB)) (live h)) SEL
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
    if ikh_head_is "s2n_hfrk_apart" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_hfrk_apart; ALL;
                                    S2N_WORD_ADD_NEST] th))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_head_is "s2n_ikh_zc" (concl th) &&
       ikh_has_const "s2n_fp_foreign" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign;
                                          S2N_IKH_ZC_APPEND] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  REWRITE_TAC[s2n_hfrk_pkg; ALL; S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN S2N_HFRK_PKG_TAC);;

(* ========================================================================= *)
(* Generic classification lemmas used by the templates                       *)
(* ========================================================================= *)


(* a pointer to a curve of the policy, or NULL: the region of its code *)
let S2N_HFRK_ZC_CURVE_PTR = prove
 (`!conn CP K L SEL pc ka kl cfg ms0 (s:armstate) (p:int64) (j:num).
     s2n_hfrk_pkg conn CP K L SEL pc ka kl cfg ms0 s /\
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
      FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_HFRK_PKG_FACTS o
        check (fun th -> ikh_head_is "s2n_hfrk_pkg" (concl th))) THEN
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

(* ------------------------------------------------------------------------- *)
(* The hole blocks: the hashes (496 bytes), the secure crypto parameters     *)
(* (952 bytes) and the blob of handshake.io, when they are not NULL, and the *)
(* apartness of the other blocks that the connection owns from them, which   *)
(* follows from the heap part of the invariant (the twelve owned regions are *)
(* pairwise apart).                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_hfrk_hb = new_definition
 `s2n_hfrk_hb (conn:int64) (s:armstate) : (int64#num)list =
    let hs = read (memory :> bytes64
               (word_add conn (word s2n_connection__handshake__hashes))) s
    and sec = read (memory :> bytes64
               (word_add conn (word s2n_connection__secure))) s
    and iod = read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__handshake__io__blob__data))) s
    and ios = val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__handshake__io__blob__size))) s) in
    FILTER (\b. ~(FST b = word 0))
      [s2n_fp_blk hs s2n_handshake_hashes_size;
       s2n_fp_blk sec s2n_crypto_parameters_size;
       s2n_fp_blk iod ios]`;;

let S2N_HFRK_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num)
    (x4:int64#num) (x5:int64#num) (x6:int64#num) (x7:int64#num)
    (x8:int64#num) (x9:int64#num) (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> ALL (\q. ALL (nonoverlapping q) [x2;x4;x10])
             [x1;x3;x5;x6;x7;x8;x9;x11] /\
         ALL (nonoverlapping x0) [x2;x4;x10]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]);;

let S2N_HFRK_ALL_FILTER = prove
 (`!(P:A->bool) (Q:A->bool) l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HFRK_APART_FILTER = prove
 (`!conn (HB:(int64#num)list) SEL (s:armstate) (Q:int64#num->bool).
     s2n_hfrk_apart conn HB SEL s ==> s2n_hfrk_apart conn (FILTER Q HB) SEL s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hfrk_apart] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN FIRST_ASSUM ACCEPT_TAC THEN
      NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if ikh_is_all (concl th) && ikh_has_const "MEM" (concl th)
    then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN
  ASM_MESON_TAC[]);;

let hfrk_close_tac : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         (* a possibly empty blob: SND r = 0 \/ nonoverlapping r b *)
         FIRST_ASSUM(fun th ->
           if is_disj(concl th) then
             DISJ_CASES_THEN2
              (fun h0 -> FIRST [MATCH_MP_TAC S2N_NONOV_EMPTY_R THEN
                                  ACCEPT_TAC h0;
                                ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
                                MATCH_MP_TAC S2N_NONOV_EMPTY_R THEN
                                ACCEPT_TAC h0])
              (fun h1 -> FIRST [ACCEPT_TAC h1;
                                ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
                                ACCEPT_TAC h1]) th
           else NO_TAC)];;

let S2N_HFRK_APART0 = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s /\
   ~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0) /\
   ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
   ==> s2n_hfrk_apart conn
        [s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 1912))) s) 496;
         s2n_fp_blk (read (memory :> bytes64
           (word_add conn (word 176))) s) 952;
         s2n_fp_blk (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val (read (memory :> bytes32 (word_add conn (word 1880))) s))]
        [1632;1672;1712;1752;1816] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun hp ->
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
          (CONJUNCTS (REWRITE_RULE[ALL] (MATCH_MP S2N_HFRK_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] pw))) @
           CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
                        cfgap))
      else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  SUBGOAL_THEN `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 1912))) (s:armstate)) 496) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk; SND] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 176))) (s:armstate)) 952) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_blk; SND] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 1912))) (s:armstate)) 496) = 0)`;
    ASSUME `~(SND (s2n_fp_blk (read (memory :> bytes64
        (word_add conn (word 176))) (s:armstate)) 952) = 0)`]) THEN
  REWRITE_TAC[s2n_hfrk_apart; ALL; S2N_WORD_ADD_NEST; MEM] THEN
  CONV_TAC(DEPTH_CONV (NUM_EQ_CONV ORELSEC NUM_ADD_CONV)) THEN
  REWRITE_TAC[IMP_CLAUSES; NOT_CLAUSES; OR_CLAUSES; AND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_close_tac;
         DISCH_THEN(fun bit0 -> ASSUME_TAC bit0 THEN
                      RULE_ASSUM_TAC(REWRITE_RULE[bit0])) THEN
         REPEAT CONJ_TAC THEN hfrk_close_tac]);;

let S2N_HFRK_APART_OF = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
   s2n_int_heap pc cfg conn live h ms s /\
   ~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0) /\
   ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
   ==> s2n_hfrk_apart conn (s2n_hfrk_hb conn s) [1632;1672;1712;1752;1816] s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_hfrk_hb; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC S2N_HFRK_APART_FILTER THEN
  MP_TAC(SPEC_ALL S2N_HFRK_APART0) THEN ASM_REWRITE_TAC[]);;

let S2N_HFRK_HB_OWNED = prove
 (`!conn (s:armstate).
     ALL (\hb. MEM hb (s2n_owned conn s)) (s2n_hfrk_hb conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hfrk_hb; s2n_owned; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  MATCH_MP_TAC S2N_HFRK_ALL_FILTER THEN
  REWRITE_TAC[ALL; MEM]);;

let S2N_HFRK_HB_NONNULL = prove
 (`!conn (s:armstate). ALL (\hb. ~(FST hb = word 0)) (s2n_hfrk_hb conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hfrk_hb; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_HFRK_HB_MEM = prove
 (`!conn (s:armstate).
     (~(read (memory :> bytes64 (word_add conn (word 1912))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1912))) s,496)
              (s2n_hfrk_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 176))) s,952)
              (s2n_hfrk_hb conn s)) /\
     (~(read (memory :> bytes64 (word_add conn (word 1872))) s = word 0)
      ==> MEM (read (memory :> bytes64 (word_add conn (word 1872))) s,
               val(read (memory :> bytes32 (word_add conn (word 1880))) s))
              (s2n_hfrk_hb conn s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hfrk_hb; LET_DEF; LET_END_DEF; MEM_FILTER; MEM; FST;
              s2n_fp_blk] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The environment: the known regions (the first page, the image, its data   *)
(* and the region of the callbacks), the blocks of the allocator and the     *)
(* windows of the call.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_hfrk_kn = new_definition
 `s2n_hfrk_kn (pc:num) (io:int64) (iol:num) : (int64#num)list =
    [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol]`;;

let S2N_HFRK_ENV = prove
 (`!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s
     ==> PAIRWISE nonoverlapping (live h) /\
         ALL (\b. EX (contained b) regions) (live h) /\
         ALL (\b. ALL (\x. nonoverlapping x b) (s2n_hfrk_kn pc io iol))
             (live h) /\
         (ALL (nonoverlapping (word_sub stackpointer (word (sk + n)),sk + n))
              regions /\
          ALL (nonoverlapping (word_sub stackpointer (word (sk + n)),sk + n))
              (s2n_hfrk_kn pc io iol)) /\
         (ALL (nonoverlapping (tlsb:int64,36)) regions /\
          ALL (nonoverlapping (tlsb:int64,36)) (s2n_hfrk_kn pc io iol)) /\
         (ALL (nonoverlapping (ka:int64,kl)) regions /\
          ALL (nonoverlapping (ka:int64,kl)) (s2n_hfrk_kn pc io iol)) /\
         (ALL (nonoverlapping (eloc:int64,4)) regions /\
          ALL (nonoverlapping (eloc:int64,4)) (s2n_hfrk_kn pc io iol))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_fixed" th then
      MP_TAC(REWRITE_RULE[s2n_srv_apart_fixed; ALLPAIRS; ALL; ALL_APPEND] th)
      else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_stack" th then
      MP_TAC(REWRITE_RULE[s2n_srv_apart_stack; ALLPAIRS; ALL; ALL_APPEND] th)
      else NO_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hfrk_kn; ALL] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `EX (contained (b:int64#num)) (regions:(int64#num)list)`
      ASSUME_TAC THENL
     [UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HFRK_ZF_ENV = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (regions:(int64#num)list) (w:int64#num).
     ALL (nonoverlapping w) regions /\
     ALL (\b. EX (contained b) regions) (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     ALL (nonoverlapping w) K
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKH_ZONE_APART THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_CONN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                   ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(conn:int64,s2n_connection_size)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                   ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
    ASM_REWRITE_TAC[]]);;

(* a region of a hole block, with the known regions given for the window *)
let S2N_HFRK_ZF_HOLE = prove
 (`!conn CP K (live:H->(int64#num)list) (h:H) (HB:(int64#num)list)
    (hb:int64#num) (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM hb (live h) /\ MEM hb HB /\
     contained w hb /\ ~(hb = (conn,s2n_connection_size)) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (nonoverlapping w) K /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_IKH_ZONE_APART THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_PIECES_APART_CONN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `hb:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_FILTER_HOLE_APART THEN
    MAP_EVERY EXISTS_TAC [`hb:int64#num`] THEN ASM_REWRITE_TAC[]]);;

let S2N_HFRK_K1_APART = prove
 (`!pc io iol (sec:int64) (live:H->(int64#num)list) (h:H) (b:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM (sec,952) (live h) /\
     MEM b (live h) /\ ~(b = (sec,952)) /\
     ALL (\x. nonoverlapping x b) (s2n_hfrk_kn pc io iol)
     ==> ALL (\x. nonoverlapping x b)
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol;
            sec,8]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hfrk_kn; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sec:int64,952)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[]]);;

let S2N_HFRK_K1_WIN = prove
 (`!pc io iol (sec:int64) (regions:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (w:int64#num).
     ALL (nonoverlapping w) regions /\
     ALL (\b. EX (contained b) regions) (live h) /\
     MEM (sec,952) (live h) /\
     ALL (nonoverlapping w) (s2n_hfrk_kn pc io iol)
     ==> ALL (nonoverlapping w)
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol;
            sec,8]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hfrk_kn; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
  EXISTS_TAC `(sec:int64,952)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\b. EX (contained b) (regions:(int64#num)list))
                   ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(sec:int64,952)`) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_HFRK_K1_SEC = prove
 (`!pc io iol (sec:int64) (live:H->(int64#num)list) (h:H).
     MEM (sec,952) (live h) /\
     ALL (\x. nonoverlapping x (sec,952)) (s2n_hfrk_kn pc io iol)
     ==> ALL (nonoverlapping (word_add sec (word 904),48))
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol;
            sec,8]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hfrk_kn] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`[word 0:int64,4096; word pc,846976;
                   word(pc + 1016080),205832; io:int64,iol]`;
                 `(sec:int64,952)`; `(word_add (sec:int64) (word 904),48)`]
         S2N_IKH_ALL_APART_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sec:int64`; `904`; `48`; `0`; `8`] S2N_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]);;

let S2N_HFRK_NONOV_EMPTY_ALL = prove
 (`!(w:int64#num) (l:(int64#num)list). SND w = 0 ==> ALL (nonoverlapping w) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NONOV_EMPTY_R THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HFRK_KB_AT = prove
 (`!(live:H->(int64#num)list) (h:H) (b:int64#num) (KN:(int64#num)list).
     ALL (\b. ALL (\x. nonoverlapping x b) KN) (live h) /\ MEM b (live h)
     ==> ALL (\x. nonoverlapping x b) KN`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let hfrk_kn_at (b:term) : tactic =
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; b;
                 `s2n_hfrk_kn pc io iol`] S2N_HFRK_KB_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* the windows in the environment *)
let hfrk_env_win_tac : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_ENV THEN EXISTS_TAC `regions:(int64#num)list` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_HFRK_K1_WIN THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_HFRK_ZF_STMT =
 `!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (conn:int64) (hs:int64) (sec:int64) (iod:int64) ios hwm
    (HB:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (hs,496) (live h) /\ MEM (hs,496) HB /\
     MEM (sec,952) (live h) /\ MEM (sec,952) HB /\
     hwm <= ios /\ ios < 2 EXP 64 /\
     (iod = word 0 ==> hwm = 0) /\
     (~(iod = word 0)
      ==> MEM (iod,ios) (live h) /\ MEM (iod,ios) HB /\ ~(iod = conn) /\
          17413 <= ios)
     ==> s2n_ikh_zf conn [(0,472); (520,56); (592,1304); (1909,123);
                          (2036,2244)]
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol;
            sec,8]
           (FILTER (\b. ~(MEM b HB)) (live h))
           (s2n_hfr_W stackpointer sk n tlsb ka kl eloc conn hs sec iod hwm)`;;


(* a window inside the hashes block *)
let hfrk_hole_tac (hb:term) (cont:tactic) : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC hb THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    cont;
    REWRITE_TAC[PAIR_EQ] THEN
    FIRST [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN EXISTS_TAC hb THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; cont];
    FIRST_ASSUM ACCEPT_TAC];;

let hfrk_hs_tac : tactic =
  hfrk_hole_tac `(hs:int64,496)`
    (FIRST [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
            CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
            MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
            CONV_TAC NUM_REDUCE_CONV]);;

let hfrk_field_tac : tactic =
  MATCH_MP_TAC S2N_IKH_ZF_FIELD THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let hfrk_sec_tac : tactic =
  MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC `(sec:int64,952)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HFRK_K1_SEC THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC];;

(* the blob of handshake.io, or nothing *)
let hfrk_io_tac : tactic =
  ASM_CASES_TAC `iod:int64 = word 0` THENL
   [MATCH_MP_TAC S2N_HFRK_NONOV_EMPTY_ALL THEN REWRITE_TAC[SND] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && aconv (lhand(concl th)) `iod:int64 = word 0`
      then ACCEPT_TAC(MP th (ASSUME `iod:int64 = word 0`)) else NO_TAC);
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) &&
         aconv (lhand(concl th)) `~(iod:int64 = word 0)` &&
         can (find_term (fun t -> t = `17413`)) (concl th)
      then STRIP_ASSUME_TAC(MP th (ASSUME `~(iod:int64 = word 0)`))
      else NO_TAC) THEN
    MATCH_MP_TAC S2N_HFRK_ZF_HOLE THEN EXISTS_TAC `(iod:int64,ios:num)` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_IKH_ALL_APART_SUB THEN
      EXISTS_TAC `(iod:int64,ios:num)` THEN CONJ_TAC THENL
       [hfrk_kn_at `(iod:int64,ios:num)` THEN
        MATCH_MP_TAC S2N_HFRK_K1_APART THEN
        REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
        ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN ASM_ARITH_TAC;
        MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC]];;

let S2N_HFRK_ZF = prove(S2N_HFRK_ZF_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_HFRK_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the facts about the known regions and the blocks *)
  hfrk_kn_at `(conn:int64,s2n_connection_size)` THEN
  hfrk_kn_at `(hs:int64,496)` THEN
  hfrk_kn_at `(sec:int64,952)` THEN
  SUBGOAL_THEN `ALL (\p. FST p + SND p <= s2n_connection_size)
                  [(0,472); (520,56); (592,1304); (1909,123); (2036,2244)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (hs:int64,496))
      [word 0,4096; word pc,846976; word(pc + 1016080),205832; io:int64,iol;
       sec:int64,8]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFRK_K1_APART THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_ikh_zf; s2n_hfr_W; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [hfrk_env_win_tac; ALL_TAC] THENL
   [hfrk_hs_tac;
    hfrk_hs_tac;
    hfrk_hs_tac;
    hfrk_field_tac;
    hfrk_io_tac;
    hfrk_field_tac;
    hfrk_field_tac;
    hfrk_field_tac;
    hfrk_sec_tac]);;

let S2N_HFRK_NONNULL = prove
 (`!pc sk n (stackpointer:int64) (tlsb:int64) (ea:int64) el (ka:int64) kl
    (blocked:int64) (io:int64) iol (eloc:int64) (regions:(int64#num)list)
    align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (conn:int64).
     allocator_model regions align heap_repr live alloc free /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     s2n_srv_apart_stack pc sk n stackpointer tlsb ea el ka kl blocked io iol
       eloc regions /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h)
     ==> ~(conn = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
    `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
    S2N_HFRK_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC S2N_NEGW_NONNULL_OF_NONOV THEN
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`;
                 `(conn:int64,s2n_connection_size)`;
                 `s2n_hfrk_kn pc io iol`] S2N_HFRK_KB_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_hfrk_kn; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
