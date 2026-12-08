(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_geom_spec.ml: the regions that the *)
(* invariant reads through pointers of the connection are kept.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_geom_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Geometry: the regions that the invariant reads through pointers.          *)
(* List lemmas, and regions inside a block: kept bytes and the pairs of      *)
(* regions of the owned blocks.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_PAIRWISE_ENDS = prove
 (`!(R:A->A->bool) a M z e.
     PAIRWISE R (CONS a (APPEND M [z])) /\ MEM e M ==> R a e /\ R e z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; ALL_APPEND; PAIRWISE_APPEND; ALL; GSYM ALL_MEM;
              MEM; APPEND] THEN
  MESON_TAC[]);;

let S2N_HCK_NOV_START = prove
 (`!(a:int64#num) (e:int64#num).
     ~(SND a = 0) /\ ~(SND e = 0) /\ nonoverlapping a e
     ==> ~(FST a = FST e)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;


let S2N_HCK_NOV_SELF = prove
 (`!(r:int64#num) (X:int64#num).
     contained r X /\ nonoverlapping r X ==> SND r = 0`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `b:int64`; `m:num`] THEN
  REWRITE_TAC[CONTAINED; NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0` o
    check (fun th -> can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[]);;

let S2N_HCK_ALL_NOV_CONTAINED = prove
 (`!(r:int64#num) (X:int64#num) (WL:(int64#num)list).
     contained r X /\ ALL (nonoverlapping X) WL
     ==> ALL (nonoverlapping r) WL`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping (X:int64#num)`;
                 `nonoverlapping (r:int64#num)`;
                 `WL:(int64#num)list`] S2N_HCK_ALL_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `X:int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HCK_NOV_SYM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_BLOCK_KEPT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s0:armstate) (conn:int64) (config:int64) (cdata:int64) (sec:int64)
    (WL:(int64#num)list) (p:int64) (m:num) (r:int64#num).
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ heap_repr h s0 /\
    MEM (config,s2n_config_size) (live h) /\
    ALL (nonoverlapping (config,s2n_config_size)) WL /\
    MEM (p,m) (live h) /\ ~(p = conn) /\ ~(p = cdata) /\
    contained r (p,m) /\ nonoverlapping r (sec,8)
    ==> S2N_HCK_KEPT conn (S2N_HCH_BLOCKS_OF live conn config cdata h) sec
                     WL r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:int64 = config` THENL
   [POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `m = s2n_config_size` SUBST_ALL_TAC THENL
     [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                    `alloc:H->num->int64#H`; `free:H->int64->H`;
                    `h:H`; `s0:armstate`; `p:int64`; `s2n_config_size:num`]
              ALLOC_IB_LIVE_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`p:int64`; `m:num`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC S2N_HCK_KEPT_APART THEN
    MATCH_MP_TAC S2N_HCK_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(p:int64,s2n_config_size)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HCK_KEPT_BLK THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(p:int64,m:num)` THEN
    ASM_REWRITE_TAC[S2N_HCH_BLOCKS; FST]]);;

let S2N_HCK_CONT_EMPTY = prove
 (`!(r:int64#num) (p:int64). contained r (p,0) ==> SND r = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HCK_NOV_SELF THEN
  EXISTS_TAC `(p:int64,0)` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[NONOVERLAPPING; LT; CONJ_ACI] THEN MESON_TAC[]);;

(* the live block of a nonempty region is not at address 0 *)
let S2N_HCK_LIVE_NONNULL = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s0:armstate) (p:int64) (m:num).
    allocator_model regions align heap_repr live alloc free /\
    ALL (nonoverlapping (word 0,1)) regions /\ heap_repr h s0 /\
    MEM (p,m) (live h) /\ ~(m = 0)
    ==> ~(p = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`; `m:num`]
          ALLOC_IB_LIVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `0 < val(word 0:int64)` THEN REWRITE_TAC[VAL_WORD_0] THEN
  ARITH_TAC);;

let S2N_HCK_OWNED_SEC = prove
 (`!conn (s:armstate).
     MEM (s2n_fp_blk (read (memory :> bytes64
            (word_add conn (word s2n_connection__secure))) s)
          s2n_crypto_parameters_size) (s2n_owned conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; MEM]);;

let S2N_HCK_CONT_PREFIX = prove
 (`!(a:int64) m n. m <= n ==> contained (a,m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_HCK_LIVE_UNIQ = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s0:armstate) (a:int64) m k.
    allocator_model regions align heap_repr live alloc free /\
    heap_repr h s0 /\ MEM (a,m) (live h) /\ MEM (a,k) (live h)
    ==> m = k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] S2N_HCH_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(live:H->(int64#num)list) (h:H)`; `a:int64`; `m:num`;
                `k:num`] S2N_HCH_UNIQ) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_NOT_AT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (s0:armstate) (p:int64) (m:num) (r:int64#num) (q:int64) (k:num).
    allocator_model regions align heap_repr live alloc free /\
    heap_repr h s0 /\ MEM (p,m) (live h) /\ contained r (p,m) /\
    ~(SND r = 0) /\ MEM (q,k) (live h) /\ q = p /\ nonoverlapping r (q,k)
    ==> F`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `q:int64` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`; `m:num`; `k:num`]
          S2N_HCK_LIVE_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `m:num = k`]) THEN
  MP_TAC(SPECL [`r:int64#num`; `(p:int64,k:num)`] S2N_HCK_NOV_SELF) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_HEAP_PARTS = prove
 (`!pc cfg conn (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
         PAIRWISE nonoverlapping (s2n_owned conn s) /\
         MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h) /\
         ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                                    word(pc + libs2n_data),libs2n_data_size]
                  \/ (EX (contained r) (live h) /\
                      ALL (nonoverlapping r) (s2n_owned conn s)))
             (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCK_OWNED_SPLIT = prove
 (`!conn (s:armstate).
     s2n_owned conn s =
     CONS (conn,s2n_connection_size)
       (APPEND (BUTLAST(TL(s2n_owned conn s)))
         [s2n_fp_blk (read (memory :> bytes64
            (word_add conn
              (word s2n_connection__client_hello__raw_message__data))) s)
          (val(read (memory :> bytes32
            (word_add conn
              (word s2n_connection__client_hello__raw_message__size))) s))])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; TL; BUTLAST; APPEND; LAST;
              NOT_CONS_NIL; COND_CLAUSES] THEN
  REWRITE_TAC[]);;

let S2N_HCK_ALL_AT = prove
 (`!(P:A->bool) L x. ALL P L /\ MEM x L ==> P x`,
  MESON_TAC[ALL_MEM]);;

let hck_is_static_all th =
  can (find_term (fun t -> t = `4096`)) (concl th) &&
  can (find_term (fun t -> t = `WL:(int64#num)list`)) (concl th);;
let hck_has_const name th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name))
      (concl th);;
let hck_is_foreign_all th =
  hck_has_const "s2n_fp_foreign" th && hck_has_const "ALL" th;;
let hck_is_ex th =
  is_comb (concl th) &&
  (try fst(dest_const(rator(rator(concl th)))) = "EX"
   with Failure _ -> false);;
let hck_dtm = `read (memory :> bytes64
  (word_add conn (word s2n_connection__client_hello__raw_message__data)))
  (s0:armstate)`;;
let hck_ztm = `val(read (memory :> bytes32
  (word_add conn (word s2n_connection__client_hello__raw_message__size)))
  (s0:armstate))`;;
let hck_stm = `read (memory :> bytes64
  (word_add conn (word s2n_connection__secure))) (s0:armstate)`;;
let hck_ctm = `read (memory :> bytes64
  (word_add conn (word s2n_connection__config))) (s0:armstate)`;;
let hck_rawtm = mk_comb(mk_comb(`s2n_fp_blk`,hck_dtm),hck_ztm);;
let hck_w0 = `word 0:int64`;;
let hck_tm_pd = mk_neg(mk_eq(`p:int64`,hck_dtm));;
let hck_tm_d0 = mk_eq(hck_dtm,hck_w0);;
let hck_tm_nz = mk_neg(mk_eq(hck_ztm,`0`));;
let hck_tm_dis = mk_disj(hck_tm_d0,hck_tm_nz);;
let hck_model_args =
  [`regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`];;
let hck_spl_rw =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       (try lhs(concl th) = `s2n_owned conn (s0:armstate)`
        with Failure _ -> false)
    then ONCE_REWRITE_TAC[th] else failwith "no spl");;
let hck_owned_sub t =
  SUBGOAL_THEN (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,t),
                        `s2n_owned conn (s0:armstate)`)) ASSUME_TAC;;
let hck_nov_at t =
  SUBGOAL_THEN (mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                `r:int64#num`),t)) ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC t o check (fun th ->
      is_forall(concl th) &&
      hck_has_const "nonoverlapping" th &&
      can (find_term (fun t -> t = `x':int64#num`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;
let hck_lam = `\b:int64#num. SND b = 0 \/
               MEM b ((live:H->(int64#num)list) (h:H))`;;
let hck_live_of t =
  SUBGOAL_THEN (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,t),
                        `(live:H->(int64#num)list) (h:H)`)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [hck_lam; `s2n_owned conn (s0:armstate)`; t]
                  S2N_HCK_ALL_AT) THEN ASM_REWRITE_TAC[SND; ARITH];
    ALL_TAC];;
let hck_nov_t = `nonoverlapping:int64#num->int64#num->bool`;;
let hck_nov = mk_comb(mk_comb(hck_nov_t,`r:int64#num`),
                      mk_comb(mk_comb(`s2n_fp_blk`,hck_stm),`952`));;
let hck_nov952 = mk_comb(mk_comb(hck_nov_t,`r:int64#num`),
                         mk_pair(hck_stm,`952`));;
let hck_nov8 = mk_comb(mk_comb(hck_nov_t,`r:int64#num`),mk_pair(hck_stm,`8`));;


let S2N_HCK_OWNED_KEPT = prove(S2N_HCK_OWNED_KEPT_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `SND (r:int64#num) = 0` THENL
   [MATCH_MP_TAC S2N_HCK_KEPT_EMPTY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_MESON_TAC[S2N_HCK_CONT_EMPTY]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `config:int64` with Failure _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `cdata:int64` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`] S2N_HCK_HEAP_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_HCK_OWNED_SPLIT) THEN
  DISCH_THEN(fun spl ->
    FIRST_ASSUM(fun pw ->
      let c = concl pw in
      if is_comb c && is_comb(rator c) &&
         fst(dest_const(rator(rator c))) = "PAIRWISE"
      then MP_TAC(EQ_MP (AP_TERM
             `PAIRWISE nonoverlapping:(int64#num)list->bool` spl) pw)
      else failwith "pw") THEN
    ASSUME_TAC spl) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(conn:int64,s2n_connection_size)`;
                 `BUTLAST(TL(s2n_owned conn (s0:armstate)))`;
                 hck_rawtm; `(p:int64,m:num)`] S2N_HCK_PAIRWISE_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:int64 = conn)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(conn:int64,s2n_connection_size)`; `(p:int64,m:num)`]
                 S2N_HCK_NOV_START) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (p:int64,m:num) ((live:H->(int64#num)list) (h:H))`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ALL"))
          (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
          (concl th))) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:int64,m:num)`) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
         can (find_term (fun t -> is_const t && fst(dest_const t) = "BUTLAST"))
             (concl th))) THEN
      DISCH_THEN(fun spl -> ONCE_REWRITE_TAC[spl]) THEN
      REWRITE_TAC[MEM; MEM_APPEND] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SND]];
    ALL_TAC] THEN
  SUBGOAL_THEN hck_tm_pd ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC hck_tm_d0 THENL
     [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                    `alloc:H->num->int64#H`; `free:H->int64->H`;
                    `h:H`; `s0:armstate`; `p:int64`; `m:num`]
              S2N_HCK_LIVE_NONNULL) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN hck_tm_nz ASSUME_TAC THENL
       [UNDISCH_TAC hck_tm_dis THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`(p:int64,m:num)`; hck_rawtm] S2N_HCK_NOV_START) THEN
      ASM_REWRITE_TAC[s2n_fp_blk; FST; SND]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`; `conn:int64`;
                hck_ctm;
                hck_dtm; `sec:int64`; `WL:(int64#num)list`; `p:int64`;
                `m:num`; `r:int64#num`] S2N_HCK_BLOCK_KEPT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_HCK_FOREIGN_KEPT = prove(S2N_HCK_FOREIGN_KEPT_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `config:int64` with Failure _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `cdata:int64` with Failure _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `sec:int64` with Failure _ -> false)) THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
                `s0:armstate`] S2N_HCK_HEAP_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o check hck_is_foreign_all) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `r:int64#num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [(* a static region: the image, its data or the first page *)
    FIRST_X_ASSUM(MP_TAC o check hck_is_ex) THEN
    REWRITE_TAC[GSYM EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int64#num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC S2N_HCK_KEPT_APART THEN
    MATCH_MP_TAC S2N_HCK_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `x:int64#num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check hck_is_static_all) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:int64#num`) THEN ASM_REWRITE_TAC[];
    (* a region inside a live block apart from the owned blocks *)
    FIRST_X_ASSUM(CONJUNCTS_THEN2
      (MP_TAC o REWRITE_RULE[GSYM EX_MEM; EXISTS_PAIR_THM]) ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int64` (X_CHOOSE_THEN `m:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_CASES_TAC `SND (r:int64#num) = 0` THENL
     [MATCH_MP_TAC S2N_HCK_KEPT_EMPTY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `m = 0` THENL
     [ASM_MESON_TAC[S2N_HCK_CONT_EMPTY]; ALL_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; `s0:armstate`] S2N_HCK_OWNED_SPLIT) THEN
    DISCH_TAC THEN
    hck_owned_sub `(conn:int64,s2n_connection_size)` THENL
     [hck_spl_rw THEN REWRITE_TAC[MEM]; ALL_TAC] THEN
    hck_owned_sub hck_rawtm THENL
     [hck_spl_rw THEN REWRITE_TAC[MEM; MEM_APPEND]; ALL_TAC] THEN
    hck_owned_sub (mk_comb(mk_comb(`s2n_fp_blk`,hck_stm),
                           `s2n_crypto_parameters_size:num`)) THENL
     [REWRITE_TAC[S2N_HCK_OWNED_SEC]; ALL_TAC] THEN
    hck_nov_at `(conn:int64,s2n_connection_size)` THEN
    hck_nov_at hck_rawtm THEN
    hck_nov_at (mk_comb(mk_comb(`s2n_fp_blk`,hck_stm),
                        `s2n_crypto_parameters_size:num`)) THEN
    hck_live_of `(conn:int64,s2n_connection_size)` THEN
    SUBGOAL_THEN `~(p:int64 = conn)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPECL (hck_model_args @
        [`conn:int64`; `m:num`; `r:int64#num`; `conn:int64`;
         `s2n_connection_size:num`]) S2N_HCK_NOT_AT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN hck_tm_pd ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC hck_tm_d0 THENL
       [MP_TAC(SPECL (hck_model_args @ [`p:int64`; `m:num`])
                S2N_HCK_LIVE_NONNULL) THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN hck_tm_nz ASSUME_TAC THENL
         [UNDISCH_TAC hck_tm_dis THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
          (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                           mk_pair(hck_dtm,hck_ztm)),
                   `(live:H->(int64#num)list) (h:H)`)) ASSUME_TAC THENL
         [MP_TAC(ISPECL [hck_lam; `s2n_owned conn (s0:armstate)`; hck_rawtm]
                        S2N_HCK_ALL_AT) THEN
          ASM_REWRITE_TAC[s2n_fp_blk; SND];
          ALL_TAC] THEN
        MP_TAC(SPECL (hck_model_args @
          [`p:int64`; `m:num`; `r:int64#num`; hck_dtm; hck_ztm])
          S2N_HCK_NOT_AT) THEN
        UNDISCH_TAC (mk_comb(mk_comb(hck_nov_t,`r:int64#num`),hck_rawtm)) THEN
        ASM_REWRITE_TAC[s2n_fp_blk]];
      ALL_TAC] THEN
    SUBGOAL_THEN hck_nov952 ASSUME_TAC THENL
     [UNDISCH_TAC hck_nov THEN ASM_REWRITE_TAC[s2n_fp_blk]; ALL_TAC] THEN
    SUBGOAL_THEN hck_nov8 ASSUME_TAC THENL
     [MP_TAC(ISPECL [mk_pair(hck_stm,`8`); `r:int64#num`;
                     mk_pair(hck_stm,`952`)] CONTAINED_NONOVERLAPPING) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC S2N_HCK_CONT_PREFIX THEN ARITH_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(MP_TAC o MATCH_MP S2N_HCK_NOV_SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL (hck_model_args @
      [`conn:int64`; hck_ctm; hck_dtm; hck_stm; `WL:(int64#num)list`;
       `p:int64`; `m:num`; `r:int64#num`]) S2N_HCK_BLOCK_KEPT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

