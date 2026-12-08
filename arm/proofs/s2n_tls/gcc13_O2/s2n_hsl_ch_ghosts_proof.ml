(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the ghost extraction lemmas of s2n_hsl_ch_ghosts_spec.ml: the   *)
(* groups of the conjuncts of the antecedent and the precondition of         *)
(* s2n_client_hello_recv and s2n_establish_session at the entry state of the *)
(* handler of the ClientHello, from the invariant, and the lemmas assembled  *)
(* from them (S2N_HSL_CH_CHR_ANTPRE, S2N_HSL_CH_ES_ANTPRE, S2N_HSL_CH_ESD).  *)
(* The groups that are not proved here stay assumed in the spec file.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_trace.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;

(* ------------------------------------------------------------------------- *)
(* Library: regions, windows, the allocator's blocks.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_LIVE_EX = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`] o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),_) ->
        MP_TAC(SPEC `(p:int64,n:num)` (REWRITE_RULE[GSYM ALL_MEM] th))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_ALL_EX_NOV = prove
 (`!(x:int64#num) (b:int64#num) (R:(int64#num)list).
     ALL (nonoverlapping x) R /\ EX (contained b) R
     ==> nonoverlapping x b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; EX] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`FST(x:int64#num)`; `SND(x:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`;
                   `FST(x:int64#num)`; `SND(x:int64#num)`;
                   `FST(b:int64#num)`; `SND(b:int64#num)`]
                  NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_ALL_SUB = prove
 (`!(A:int64#num) (W:int64#num) (L:(int64#num)list).
     contained A W /\ ALL (nonoverlapping W) L
     ==> ALL (nonoverlapping A) L`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(W:int64#num)`; `SND(W:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`;
                   `FST(A:int64#num)`; `SND(A:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`]
                  NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_CONT_WIN = prove
 (`!sp:int64 k m n. m <= k /\ k <= n /\ n <= val sp
      ==> contained (word_sub sp (word k),m) (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word k):int64) (word_sub sp (word n)) =
    word (n - k)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `word n = word_add (word k) (word (n - k):int64)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(n - k) MOD 2 EXP 64 = n - k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_HSL_CH_P0_SUB = prove
 (`contained (word 0:int64,1) (word 0:int64,4096)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_CARVE_INST =
  SPECL [`regions0:(int64#num)list`; `align:num`;
         `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`;
         `imp "malloc":int64`; `imp "free":int64`; `ea:int64`; `el:num`;
         `ev:num`; `sk:num`; `conn:int64`; `config:int64`; `h:H`;
         `s:armstate`]
       S2N_HCH_CARVE;;

let S2N_HSL_CH_NOV_SYM = prove
 (`!A B:int64#num. nonoverlapping A B <=> nonoverlapping B A`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_HSL_CH_PAIRWISE_NOV = prove
 (`!(L:(int64#num)list) a b.
     PAIRWISE nonoverlapping L /\ MEM a L /\ MEM b L /\ ~(a = b)
     ==> nonoverlapping a b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[ALL_MEM; S2N_HSL_CH_NOV_SYM]);;

let S2N_HSL_CH_WIN1 = prove
 (`!sp:int64 n. 65888 <= n /\ n <= val sp
      ==> contained (word_sub (word_sub sp (word 128)) (word 65760),65760)
                    (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word 128)) (word 65760):int64 =
                word_sub sp (word 65888)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_WIN2 = prove
 (`!sp:int64 n. 128 <= n /\ n <= val sp
      ==> contained (word_sub sp (word 128),64) (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HSL_CH_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_WIN3 = prove
 (`!sp:int64 n. 64 <= n /\ n <= val sp
      ==> contained (word_add (word_sub sp (word 128)) (word 64),32)
                    (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word 128)) (word 64):int64 =
                word_sub sp (word 64)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_WIN4 = prove
 (`!sp:int64 sk n. sk + 1360 <= n /\ n <= val sp
      ==> contained
           (word_add (word_sub (word_sub sp (word 128)) (word (sk + 1296)))
                     (word 64),sk + 1296)
           (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_sub (word_sub sp (word 128))
                          (word (sk + 1296))) (word 64):int64 =
                word_sub sp (word (sk + 1360))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_NOV_SAME = prove
 (`!(a:int64) m n. nonoverlapping (a,m) (a,n) <=> m = 0 \/ n = 0`,
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL]);;

let S2N_HSL_CH_DIST_FST = prove
 (`!(L:(int64#num)list) x y.
     PAIRWISE (\x y. ~(FST x = FST y)) L /\ MEM x L /\ MEM y L /\
     ~(SND x = SND y)
     ==> ~(FST x = FST y)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_MESON_TAC[]);;

let S2N_HSL_CH_LAM_FST = prove
 (`(\(p:int64,m:num) (q:int64,n:num). ~(p = q)) = (\x y. ~(FST x = FST y))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST]);;
let S2N_HSL_CH_LIVE_DIST = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\ heap_repr h s
     ==> PAIRWISE (\x y. ~(FST x = FST y)) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`] o CONJUNCT1) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(REWRITE_RULE[S2N_HSL_CH_LAM_FST] th)) THEN
  REWRITE_TAC[]);;

let S2N_HSL_CH_BYTELIST_32 = prove
 (`!(a:int64) (k:num) (m:byte list) (s:armstate).
     read (memory :> bytelist(a,k)) s =
     APPEND (SUB_LIST(4,2) m)
            (APPEND (REPLICATE 32 (word 0)) (SUB_LIST(38,LENGTH m - 38) m))
     ==> 32 <= k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES]) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `k:num`)) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC);;
let S2N_HSL_CH_INT_CH_CSIZE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_ch conn live h ms s
     ==> (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []
          ==> read (memory :> bytes64 (word_add conn
                (word s2n_connection__client_hello__raw_message__data))) s =
              word 0) /\
         (~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])
          ==> 32 <= val(read (memory :> bytes32 (word_add conn
                (word s2n_connection__client_hello__raw_message__size))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),a),_) when a = `FILTER (\m. ~(m = []) /\ HD m
          = tls_msg_client_hello) ms = []` ->
          MP_TAC(MP th (ASSUME a))
      | _ -> NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun chsne ->
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),a),_) when a = concl chsne ->
          MP_TAC(MP th chsne)
      | _ -> NO_TAC)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    (match rand(concl th) with
       Comb(Comb(Const("APPEND",_),_),_) -> true | _ -> false) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "bytelist"))
        (lhand(concl th)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_BYTELIST_32) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_PW12 = prove
 (`!(a0:int64#num) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
     PAIRWISE nonoverlapping [a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11]
     ==> nonoverlapping a4 a11`,
  REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_SEC_NE_CDATA = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_ch conn live h ms s /\
     ~(read (memory :> bytes64 (word_add conn
         (word s2n_connection__secure))) s = word 0)
     ==> ~(read (memory :> bytes64 (word_add conn
             (word s2n_connection__secure))) s =
           read (memory :> bytes64 (word_add conn
             (word s2n_connection__client_hello__raw_message__data))) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("s2n_int_ch",_) -> MP_TAC(MATCH_MP S2N_HSL_CH_INT_CH_CSIZE th)
    | _ -> NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("s2n_int_heap",_) ->
        MP_TAC(MATCH_MP S2N_HSL_CH_PW12
          (find (fun th -> match concl th with
                   Comb(Comb(Const("PAIRWISE",_),_),_) -> true | _ -> false)
             (CONJUNCTS(REWRITE_RULE[s2n_int_heap; s2n_owned; LET_DEF;
                                     LET_END_DEF] th))))
    | _ -> NO_TAC) THEN
  REWRITE_TAC[s2n_fp_blk] THEN
  ABBREV_TAC `sec = read (memory :> bytes64 (word_add conn (word 176))) s` THEN
  ABBREV_TAC `cd = read (memory :> bytes64 (word_add conn (word 2752))) s` THEN
  ABBREV_TAC `sz = val(read (memory :> bytes32 (word_add conn (word 2760)))
    s)` THEN
  DISCH_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `(sec:int64) =
    cd`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HSL_CH_NOV_SAME]) THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms =
    []` THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN `32 <= sz` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
    ASM_REWRITE_TAC[COND_CLAUSES; ARITH_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `!x:num. 32 <= x ==> ~(x = 0)`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HSL_CH_PW04 = prove
 (`!(a0:int64#num) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
     PAIRWISE nonoverlapping [a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11]
     ==> nonoverlapping a0 a4`,
  REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let S2N_HSL_CH_SEC_CONN = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\
     ~(read (memory :> bytes64 (word_add conn
         (word s2n_connection__secure))) s = word 0)
     ==> nonoverlapping (read (memory :> bytes64 (word_add conn
                 (word s2n_connection__secure))) s,952) (conn,4280)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    match fst(strip_comb(concl th)) with
      Const("s2n_int_heap",_) ->
        MP_TAC(MATCH_MP S2N_HSL_CH_PW04
          (find (fun th -> match concl th with
                   Comb(Comb(Const("PAIRWISE",_),_),_) -> true | _ -> false)
             (CONJUNCTS(REWRITE_RULE[s2n_int_heap; s2n_owned; LET_DEF;
                                     LET_END_DEF] th))))
    | _ -> NO_TAC) THEN
  REWRITE_TAC[s2n_fp_blk] THEN
  ABBREV_TAC `sec = read (memory :> bytes64 (word_add conn (word 176))) s` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN
  DISCH_THEN(fun th -> MP_TAC th) THEN
  ASM_REWRITE_TAC[COND_CLAUSES] THEN REWRITE_TAC[S2N_HSL_CH_NOV_SYM]);;
let S2N_HSL_CH_EX_MONO = prove
 (`!(a:int64#num) (b:int64#num) (L:(int64#num)list).
     EX (contained a) L /\ contained b a ==> EX (contained b) L`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`FST(b:int64#num)`; `SND(b:int64#num)`;
                   `FST(a:int64#num)`; `SND(a:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`] CONTAINED_TRANS)
                     THEN
    REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_INT_HEAP_CONFIG = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> MEM (read (memory :> bytes64 (word_add conn
                (word s2n_connection__config))) s,s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_STATICD_AT = prove
 (`!pc off k.
     1016080 <= off /\ off + k <= 1221912 /\ pc + 1221912 <= 2 EXP 64
     ==> S2N_CHV2_STATICD pc (word (pc + off),k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_STATICD; CONTAINED_QFREE; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word (pc + off):int64) (word (pc + 1016080)) =
                word (off - 1016080)` SUBST1_TAC THENL
   [SUBGOAL_THEN `word (pc + off):int64 =
                  word_add (word (pc + 1016080)) (word (off - 1016080))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(off - 1016080) MOD 2 EXP 64 = off - 1016080` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_HSL_CH_BYTES_SUB = prove
 (`!(a:int64) (nn:num) (d:num) (k:num) (n:num) (s:armstate).
     read (memory :> bytes(a,nn)) s = d /\ k + n <= nn
     ==> read (memory :> bytes(word_add a (word k),n)) s =
         s2n_elp_bytes_gcc13_O2 d k n`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (nn - k) n = n` SUBST1_TAC THENL
   [UNDISCH_TAC `k + n <= nn` THEN ARITH_TAC; REFL_TAC]);;

let S2N_HSL_CH_READ64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;
let S2N_HSL_CH_DV_SLICE = prove
 (`!(pc:num) (dv:num) (k:num) (n:num) (s:armstate).
     read (memory :> bytes(word(pc + 1016080),205832)) s = dv /\
     k + n <= 205832
     ==> read (memory :> bytes(word((pc + 1016080) + k),n)) s =
         s2n_elp_bytes_gcc13_O2 dv k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word(pc + 1016080):int64`; `205832`; `dv:num`; `k:num`;
                `n:num`; `s:armstate`] S2N_HSL_CH_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[GSYM WORD_ADD] th)));;

let S2N_HSL_CH_FL8_BIT5 = prove
 (`!(c:bool) (d:bool) (fle:byte).
     ~bit 5 fle
     ==> ~bit 5 (word_or (word_or (if c then word 0 else fle) (word 16))
                         (if d then word 0 else word 2))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `c:bool` THEN ASM_CASES_TAC `d:bool` THEN ASM_REWRITE_TAC[]
    THEN
  DISCH_TAC THEN REWRITE_TAC[BIT_WORD_OR; BIT_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the groups.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_VAL_SUB = prove
 (`!x:int64 k. k <= val x /\ k < 2 EXP 64
               ==> val (word_sub x (word k):int64) = val x - k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* introduce the hypotheses: the invariant unfolded to the environment *)
let S2N_HSL_CH_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
              s2n_srv_env_stack] THEN
  STRIP_TAC;;

let S2N_HSL_CH_B02_TAC =
  S2N_HSL_CH_INTRO_TAC THEN
  SUBGOAL_THEN `65888 <= val (sp:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `sk + nw <= val (sp:int64)` THEN
    UNDISCH_TAC `65888 <= sk + nw` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val (word_sub (sp:int64) (word 128)) = val sp - 128`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_VAL_SUB THEN
    UNDISCH_TAC `65888 <= val (sp:int64)` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `65888 <= val (sp:int64)` THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND_64) THEN
    UNDISCH_TAC `65888 <= val (sp:int64)` THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_HSL_CH_INTRO_WITH defs =
  REPEAT GEN_TAC THEN
  REWRITE_TAC([S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
               s2n_srv_env_stack] @ defs) THEN
  STRIP_TAC;;

(* the groups proved by looking up the assumptions *)
let S2N_HSL_CH_LOOKUP_TAC defs =
  S2N_HSL_CH_INTRO_WITH defs THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B03_TAC =
  S2N_HSL_CH_LOOKUP_TAC [s2n_lib_prims; s2n_lib_libc];;
let S2N_HSL_CH_B05_TAC =
  S2N_HSL_CH_LOOKUP_TAC [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                         s2n_lib_init];;

(* introduce the hypotheses without splitting disjunctions *)
let S2N_HSL_CH_STRIP_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_HSL_CH_INTRO2 defs =
  REPEAT GEN_TAC THEN
  REWRITE_TAC([S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
               s2n_srv_env_stack] @ defs) THEN
  S2N_HSL_CH_STRIP_TAC;;

(* normalise the assumptions with the scalar ghost equations read C s = v   *)
let s2n_hsl_ch_scalar_gh th =
  let c = concl th in
  is_eq c &&
  (let l,r = dest_eq c in
   is_var r && not(free_in r l) &&
   (match l with
      Comb(Comb(Const("read",_),_),sv) -> sv = `s:armstate`
    | _ -> false));;

let S2N_HSL_CH_GHNORM_TAC : tactic =
  fun (asl,w) ->
    let done_ = ref [] in
    let rec step (asl,w) =
      let eqs = filter (fun (_,th) -> s2n_hsl_ch_scalar_gh th) asl in
      let pend = filter (fun v -> not(mem v !done_))
                   (map (fun (_,th) -> rand(concl th)) eqs) in
      let ready (_,th) =
        let v = rand(concl th) in
        not(mem v !done_) &&
        forall (fun u -> u = v || not(mem u pend)) (frees(lhand(concl th))) in
      match filter ready eqs with
        [] -> ALL_TAC (asl,w)
      | (_,th)::_ ->
          let v = rand(concl th) in
          done_ := v :: !done_;
          (FIRST_X_ASSUM(fun t -> if concl t = concl th
                                  then SUBST_ALL_TAC t THEN ASSUME_TAC t
                                  else NO_TAC) THEN
           (fun g -> step g)) (asl,w) in
    step (asl,w);;

(* resolve the guard ~(conn = word 0) of the assumptions *)
let S2N_HSL_CH_RESOLVE_CONN : tactic =
  FIRST_ASSUM(fun cth ->
    if concl cth = `~((conn:int64) = word 0)` then
      RULE_ASSUM_TAC(fun th ->
        match concl th with
          Comb(Comb(Const("==>",_),p),_) when p = concl cth -> MP th cth
        | _ -> th)
    else NO_TAC);;

let S2N_HSL_CH_START defs =
  S2N_HSL_CH_INTRO2 defs THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_HSL_CH_RESOLVE_CONN THEN S2N_HSL_CH_GHNORM_TAC;;

let S2N_HSL_CH_CFG_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok; LET_DEF; LET_END_DEF];;

let S2N_HSL_CH_B25_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_CFG_DEFS THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B26_TAC =
  S2N_HSL_CH_START [] THEN ASM_REWRITE_TAC[];;

let S2N_HSL_CH_B01_TAC =
  S2N_HSL_CH_START (S2N_HSL_CH_CFG_DEFS @ [s2n_cfg_rel]) THEN
  SUBGOAL_THEN `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)`
  ASSUME_TAC THENL
   [DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                         ASSUME_TAC(CONJUNCT2 th)) THEN
    UNDISCH_TAC `~((if (override:int64) = word 0 then (cpolicy:int64)
                    else override) = word 0)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

(* the offsets pc + k of the terms word(pc + k) of a term *)
let s2n_hsl_ch_pc_offsets (tm:term) =
  setify(mapfilter (fun t ->
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),pcv),k))
        when pcv = `pc:num` && is_numeral k -> dest_small_numeral k
    | _ -> failwith "no") (find_terms (fun t -> true) tm));;

(* the slot facts have the form word_add (word pc) (word k) *)
let s2n_hsl_ch_slot_norm th =
  if can (find_term (fun t -> match t with
        Comb(Comb(Const("word_add",_),Comb(Const("word",_),pcv)),
             Comb(Const("word",_),k)) -> pcv = `pc:num` && is_numeral k
      | _ -> false)) (concl th)
  then REWRITE_RULE[GSYM WORD_ADD] th else th;;

let S2N_HSL_CH_GOT_TAC defs =
  S2N_HSL_CH_START defs THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  W(fun (asl,w) ->
    ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
      ~select:(elf_slots_at (s2n_hsl_ch_pc_offsets w))) THEN
  RULE_ASSUM_TAC s2n_hsl_ch_slot_norm THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

let S2N_HSL_CH_B24_TAC =
  S2N_HSL_CH_GOT_TAC [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                      s2n_lib_init; s2n_lib_static; s2n_lib_static_ch;
                      s2n_lib_static_tab; s2n_srv_int_core; s2n_int_hashes;
                      LET_DEF; LET_END_DEF];;

let S2N_HSL_CH_VAL_BYTE = prove
 (`!x:byte. val x < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_WORD_NE = prove
 (`~(word 0:int32 = word 1)`, CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
   REWRITE_TAC[]);;

let S2N_HSL_CH_B10_TAC =
  S2N_HSL_CH_START (S2N_HSL_CH_CFG_DEFS @
    [s2n_srv_fields_in; s2n_srv_int_core; s2n_int_aead; s2n_cfg_rel]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPEC `read (memory :> bytes8 (a_prefs:int64)) (s:armstate)`
             S2N_HSL_CH_VAL_BYTE) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[S2N_HSL_CH_WORD_NE];
    MP_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES]
      (ASSUME `read (memory :> bytelist (word_add (ocs:int64) (word 24),2))
                (s:armstate) = la`)) THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[S2N_HSL_CH_WORD_NE]];;

let S2N_HSL_CH_B12_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static_tab] THEN
  FIRST_ASSUM(fun ghv ->
    if concl ghv = `!i. i <= 216 ==> read (memory :> bytes64
          (word (pc + 1141744 + 24 * i))) (s:armstate) = (ver:num->int64) i`
    then ALL_TAC else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun ghv ->
      if concl ghv = `!i. i <= 216 ==> read (memory :> bytes64
          (word (pc + 1141744 + 24 * i))) (s:armstate) = (ver:num->int64) i`
      then
        let e1 = MP (SPEC `216` ghv) (ARITH_RULE `216 <= 216`) in
        FIRST_ASSUM(fun e2 ->
          if concl e2 = mk_eq(lhand(concl e1),`word 0:int64`)
          then ACCEPT_TAC(TRANS (SYM e1) e2) else NO_TAC)
      else NO_TAC);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun ghv ->
      if concl ghv = `!i. i <= 216 ==> read (memory :> bytes64
          (word (pc + 1141744 + 24 * i))) (s:armstate) = (ver:num->int64) i`
      then
        let e1 = MP (SPEC `i:num` ghv) (ARITH_RULE `i < 216 ==> i <= 216` |>
          fun th -> MP th (ASSUME `i < 216`)) in
        FIRST_ASSUM(fun e2 ->
          if concl e2 = `!i. i < 216 ==> ~(read (memory :> bytes64
               (word (pc + 1141744 + 24 * i))) (s:armstate) = word 0)`
          then MP_TAC(MP (SPEC `i:num` e2) (ASSUME `i < 216`)) THEN
            REWRITE_TAC[e1]
          else NO_TAC)
      else NO_TAC);
    ARITH_TAC];;


let S2N_HSL_CH_STATICD_NZ = prove
 (`!pc (a:int64) n.
     contained (a,n) (word (pc + 1016080),205832) /\ 24 < n /\
     pc + 1016080 + 205832 <= 2 EXP 64
     ==> ~(a = word 0) /\ ~(word_add a (word 24) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[CONTAINED_QFREE]
    (ASSUME `contained (a:int64,n) (word (pc + 1016080):int64,205832)`)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `val (word_sub (word 0:int64) (word (pc + 1016080):int64))
                 + n <= 205832` THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
    SUBGOAL_THEN `(pc + 1016080) MOD 2 EXP 64 = pc + 1016080` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a = word_sub (word 0:int64) (word 24)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:int64. word_sub x (word 24)`) THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) x) x = a`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]);
    ALL_TAC] THEN
  UNDISCH_TAC `val (word_sub (word_sub (word 0:int64) (word 24))
                 (word (pc + 1016080):int64)) + n <= 205832` THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
  SUBGOAL_THEN `(pc + 1016080) MOD 2 EXP 64 = pc + 1016080` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_B22_TAC =
  S2N_HSL_CH_START (S2N_HSL_CH_CFG_DEFS @
    [s2n_srv_int_core; s2n_int_suite]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  MP_TAC(SPECL [`pc:num`; `ocs:int64`; `104`] S2N_HSL_CH_STATICD_NZ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[];;

let S2N_HSL_CH_SNI_LEMMA = prove
 (`!(conn:int64) (config:int64) (s:armstate) (fem:num->int64)
    (fwm:num->int64) (dc:num->int64).
    (!t. t < 4 ==> read (memory :> bytes64
          (word_add conn (word (1440 + 8 * t)))) s = fem t) /\
    (!t. t < 4 ==> read (memory :> bytes64
          (word_add conn (word (1472 + 8 * t)))) s = fwm t) /\
    (!t. t < 4 ==> read (memory :> bytes64
          (word_add config (word (24 + 8 * t)))) s = dc t) /\
    ALL (\k. s2n_sni_ptr conn k s = word 0 \/
             s2n_sni_ptr conn k s =
             read (memory :> bytes64
               (word_add config (word (24 + 8 * k MOD 4)))) s)
        [0;1;2;3;4;5;6;7]
    ==> !t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\
                      (fwm t = word 0 \/ fwm t = dc t)`,
  let nconv = DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV ORELSEC
                         NUM_MOD_CONV) in
  let inst4 th =
    CONJ(CONJ (MP (SPEC `0` th) (ARITH_RULE `0 < 4`))
              (MP (SPEC `1` th) (ARITH_RULE `1 < 4`)))
        (CONJ (MP (SPEC `2` th) (ARITH_RULE `2 < 4`))
              (MP (SPEC `3` th) (ARITH_RULE `3 < 4`))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "ALL"))
           (concl th)
    then MP_TAC(CONV_RULE nconv (REWRITE_RULE[ALL; s2n_sni_ptr] th))
    else NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th)
    then MP_TAC(CONV_RULE nconv (inst4 th)) else NO_TAC)) THEN
  REPEAT(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && (match lhand c with
         Comb(Comb(Const("read",_),_),_) -> true | _ -> false)
    then SUBST_ALL_TAC th else NO_TAC)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_B20_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(SPEC_ALL S2N_HSL_CH_SNI_LEMMA) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The groups of the ES lemma.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_CLOSE_TAC =
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

let S2N_HSL_CH_EA01_TAC =
  S2N_HSL_CH_START [] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `65888 <= sk + nw` THEN ARITH_TAC;
    UNDISCH_TAC `65888 <= sk + nw` THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_HSL_CH_EA02_TAC =
  S2N_HSL_CH_START (S2N_HSL_CH_CFG_DEFS @
    [s2n_srv_int_core; s2n_int_aead; s2n_cfg_rel]) THEN
  S2N_HSL_CH_CLOSE_TAC;;

let S2N_HSL_CH_EA03_TAC =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_CLOSE_TAC;;

let S2N_HSL_CH_EA05_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_CFG_DEFS THEN
  ASM_REWRITE_TAC[];;

let S2N_HSL_CH_EA04_TAC =
  S2N_HSL_CH_GOT_TAC [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                      s2n_lib_prims; s2n_lib_libc];;

let S2N_HSL_CH_EA06_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(fun fl ->
    if concl fl = `tls_g_fl g = []` then
      RULE_ASSUM_TAC(REWRITE_RULE[fl; APPEND_NIL]) else NO_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `tls_g_ri g`; `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`;
                `tls_g_S g`; `tls_handshake (word 1:byte,body)`; `F`]
               S2N_HSL_CH_NEXT_CHS2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),a),
           Comb(Const("~",_),Comb(Comb(Const("bit",_),_),f)))
        when f = `fl56:byte` -> MP_TAC(MP th (ASSUME a))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[];;

(* the facts for the carve and the regions, from the environment *)
let S2N_HSL_CH_APART_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_int_heap;
   s2n_srv_heap; s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
   LET_DEF; LET_END_DEF];;

let S2N_HSL_CH_B04_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_APART_DEFS THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1)) regions0` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions0`
      then ACCEPT_TAC(MP (SPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                                 `regions0:(int64#num)list`]
                                S2N_HSL_CH_ALL_SUB)
                         (CONJ S2N_HSL_CH_P0_SUB th))
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC S2N_HSL_CH_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL [UNDISCH_TAC `sk <= 2000` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
         REWRITE_TAC[PAIR] THEN NO_TAC];;

(* expand the lists of the apartness facts into atoms *)
let s2n_hsl_ch_nov_list_fact th =
  match concl th with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
      (try is_list l with Failure _ -> false) ||
      (match l with Comb(Comb(Const("APPEND",_),_),_) -> true | _ -> false)
  | _ -> false;;

let S2N_HSL_CH_EXPAND_NOV : tactic =
  let one = FIRST_X_ASSUM(fun th ->
    if s2n_hsl_ch_nov_list_fact th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL; ALL_APPEND] th))
    else NO_TAC) in
  REPEAT one;;

let s2n_hsl_ch_have tm tac = SUBGOAL_THEN tm ASSUME_TAC THENL [tac; ALL_TAC];;

(* the atoms for the apartness groups: live blocks inside regions, carving *)
let S2N_HSL_CH_APART_BASE_TAC =
  s2n_hsl_ch_have `EX (contained (conn:int64,4280)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hsl_ch_have `EX (contained (config:int64,552)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hsl_ch_have `ALL (nonoverlapping (word 0:int64,1)) regions0`
    (FIRST_ASSUM(fun th ->
      if concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions0`
      then ACCEPT_TAC(MP (SPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                                 `regions0:(int64#num)list`]
                                S2N_HSL_CH_ALL_SUB)
                         (CONJ S2N_HSL_CH_P0_SUB th))
      else NO_TAC)) THEN
  MP_TAC S2N_HSL_CH_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC;;

(* the apartness of the regions of the entry state, B06 and EA13 *)
let s2n_hsl_ch_tm_p0 = `(word 0:int64,4096)`;;
let s2n_hsl_ch_tm_z0 = `(word 0:int64,1)`;;
let s2n_hsl_ch_tm_i = `(word pc:int64,846976)`;;
let s2n_hsl_ch_tm_d = `(word (pc + 1016080):int64,205832)`;;
let s2n_hsl_ch_tm_e = `(ea:int64,el:num)`;;
let s2n_hsl_ch_tm_t = `(tlsb:int64,36)`;;
let s2n_hsl_ch_tm_k = `(ka:int64,kl:num)`;;
let s2n_hsl_ch_tm_c = `(conn:int64,4280)`;;
let s2n_hsl_ch_tm_g = `(config:int64,552)`;;
let s2n_hsl_ch_tm_w = `(word_sub (sp:int64) (word (sk + nw)),sk + nw)`;;
let s2n_hsl_ch_tm_wa =
  `(word_sub (word_sub (sp:int64) (word 128)) (word 65760),65760)`;;
let s2n_hsl_ch_tm_wb = `(word_sub (sp:int64) (word 128),64)`;;
let s2n_hsl_ch_tm_wc =
  `(word_add (word_sub (sp:int64) (word 128)) (word 64),32)`;;
let s2n_hsl_ch_tm_wd =
  `(word_add (word_sub (word_sub (sp:int64) (word 128))
                       (word (sk + 1296))) (word 64),sk + 1296)`;;

let s2n_hsl_ch_all_nov x l =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),l);;
let s2n_hsl_ch_nov x y =
  list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,[x;y]);;
let s2n_hsl_ch_regions0 = `regions0:(int64#num)list`;;
let s2n_hsl_ch_carved =
  `s2n_hsee_carves [(conn:int64,4280); (config:int64,552)] regions0`;;

(* the sub-windows are inside the window of the entry *)
let S2N_HSL_CH_SUBWIN_TAC =
  s2n_hsl_ch_have `contained (word_sub (word_sub (sp:int64) (word 128))
                       (word 65760),65760)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HSL_CH_WIN1 THEN
     UNDISCH_TAC `65888 <= sk + nw` THEN UNDISCH_TAC `sk + nw <= val
       (sp:int64)` THEN
     ARITH_TAC) THEN
  s2n_hsl_ch_have `contained (word_sub (sp:int64) (word 128),64)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HSL_CH_WIN2 THEN
     UNDISCH_TAC `65888 <= sk + nw` THEN UNDISCH_TAC `sk + nw <= val
       (sp:int64)` THEN
     ARITH_TAC) THEN
  s2n_hsl_ch_have `contained (word_add (word_sub (sp:int64) (word 128))
                       (word 64),32)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HSL_CH_WIN3 THEN
     UNDISCH_TAC `65888 <= sk + nw` THEN UNDISCH_TAC `sk + nw <= val
       (sp:int64)` THEN
     ARITH_TAC) THEN
  s2n_hsl_ch_have `contained (word_add (word_sub (word_sub (sp:int64) (word
    128))
                       (word (sk + 1296))) (word 64),sk + 1296)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HSL_CH_WIN4 THEN
     UNDISCH_TAC `1360 <= nw` THEN UNDISCH_TAC `sk + nw <= val (sp:int64)` THEN
     ARITH_TAC);;

let s2n_hsl_ch_is_atom_nov th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | _ -> false;;

let S2N_HSL_CH_NOVLIST_TAC (xs:term list) =
  EVERY(map (fun x ->
    s2n_hsl_ch_have
      (s2n_hsl_ch_all_nov x s2n_hsl_ch_regions0)
      (FIRST_ASSUM(fun th ->
        if concl th = s2n_hsl_ch_all_nov s2n_hsl_ch_tm_w s2n_hsl_ch_regions0
        then
          FIRST_ASSUM(fun cth ->
            if concl cth =
              mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,x),
                                   s2n_hsl_ch_tm_w)
            then ACCEPT_TAC(MP (SPECL [x; s2n_hsl_ch_tm_w; s2n_hsl_ch_regions0]
                                   S2N_HSL_CH_ALL_SUB) (CONJ cth th))
            else NO_TAC)
        else NO_TAC))) xs);;

(* the apartness of the carved regions *)
let S2N_HSL_CH_CARVED_TAC (xs:term list) =
  EVERY(map (fun x ->
    s2n_hsl_ch_have (s2n_hsl_ch_all_nov x s2n_hsl_ch_carved)
      (MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)) xs);;

(* the atoms with the connection and the configuration *)
let S2N_HSL_CH_ATOMS_TAC (xs:term list) =
  EVERY(map (fun x ->
    EVERY(map (fun y ->
      s2n_hsl_ch_have (s2n_hsl_ch_nov x y)
        (FIRST_ASSUM(fun exh ->
           match concl exh with
             Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),_)
               when b = y ->
               FIRST_ASSUM(fun lh ->
                 if concl lh = s2n_hsl_ch_all_nov x s2n_hsl_ch_regions0
                 then ACCEPT_TAC(MP (SPECL [x; y; s2n_hsl_ch_regions0]
                                       S2N_HSL_CH_ALL_EX_NOV) (CONJ lh exh))
                 else NO_TAC)
           | _ -> NO_TAC)))
      [s2n_hsl_ch_tm_c; s2n_hsl_ch_tm_g])) xs);;

let S2N_HSL_CH_B06_PREP =
  S2N_HSL_CH_START S2N_HSL_CH_APART_DEFS THEN S2N_HSL_CH_EXPAND_NOV THEN
  S2N_HSL_CH_APART_BASE_TAC THEN S2N_HSL_CH_SUBWIN_TAC THEN
  s2n_hsl_ch_have `s2n_hsee_carves_ok [(conn:int64,4280); (config:int64,552)]`
    (REWRITE_TAC[s2n_hsee_carves_ok] THEN
     REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]) THEN
  S2N_HSL_CH_NOVLIST_TAC [s2n_hsl_ch_tm_wa; s2n_hsl_ch_tm_wb;
                          s2n_hsl_ch_tm_wc; s2n_hsl_ch_tm_wd] THEN
  S2N_HSL_CH_CARVED_TAC [s2n_hsl_ch_tm_p0; s2n_hsl_ch_tm_i;
    s2n_hsl_ch_tm_d; s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_k; s2n_hsl_ch_tm_w;
    s2n_hsl_ch_tm_wa; s2n_hsl_ch_tm_wb; s2n_hsl_ch_tm_wc; s2n_hsl_ch_tm_wd;
    s2n_hsl_ch_tm_z0] THEN
  S2N_HSL_CH_ATOMS_TAC [s2n_hsl_ch_tm_p0; s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d;
    s2n_hsl_ch_tm_e; s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_k; s2n_hsl_ch_tm_w;
    s2n_hsl_ch_tm_wa; s2n_hsl_ch_tm_wb; s2n_hsl_ch_tm_wc; s2n_hsl_ch_tm_wd;
    s2n_hsl_ch_tm_z0];;

let s2n_hsl_ch_close_atoms =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);;
let S2N_HSL_CH_INTRO_IMP : tactic =
  W(fun (_,w) -> if is_imp w then DISCH_TAC else NO_TAC);;
let S2N_HSL_CH_CARVES_BLOCK_TAC : tactic =
  MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];;
let S2N_HSL_CH_B06_TAC =
  S2N_HSL_CH_B06_PREP THEN REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (MATCH_ACCEPT_TAC CONTAINED_REFL) THEN
  TRY S2N_HSL_CH_INTRO_IMP THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY S2N_HSL_CH_CARVES_BLOCK_TAC THEN
  TRY s2n_hsl_ch_close_atoms THEN
  TRY NONOVERLAPPING_TAC;;

let S2N_HSL_CH_B07_PREP =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_srv_heap; s2n_int_aead; LET_DEF; LET_END_DEF] THEN
  (* the live blocks have distinct addresses *)
  MP_TAC(ISPECL [`regions0:(int64#num)list`; `align:num`;
                 `heap_repr0:H->armstate->bool`;
                 `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
                 `free:H->int64->H`; `h:H`; `s:armstate`]
                S2N_HSL_CH_LIVE_DIST) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `MEM ((config:int64),552) ((live0:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                   `live0:H->(int64#num)list`; `h:H`;
                   `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                   `s:armstate`] S2N_HSL_CH_INT_HEAP_CONFIG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the addresses of the three blocks differ *)
  SUBGOAL_THEN `~((conn:int64) = config)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(live0:H->(int64#num)list) h`; `(conn:int64,4280)`;
                   `(config:int64,552)`] S2N_HSL_CH_DIST_FST) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sec:int64 = word 0) ==> ~(sec = conn) /\ ~(sec = config)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `MEM ((sec:int64),952) ((live0:H->(int64#num)list) h)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `~((sec:int64) = word 0) ==> MEM (sec,952)
          ((live0:H->(int64#num)list) h)`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`(live0:H->(int64#num)list) h`; `(sec:int64,952)`;
                     `(conn:int64,4280)`] S2N_HSL_CH_DIST_FST) THEN
      ASM_REWRITE_TAC[FST; SND] THEN ARITH_TAC;
      MP_TAC(ISPECL [`(live0:H->(int64#num)list) h`; `(sec:int64,952)`;
                     `(config:int64,552)`] S2N_HSL_CH_DIST_FST) THEN
      ASM_REWRITE_TAC[FST; SND] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sec:int64 = cdata)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                   `live0:H->(int64#num)list`; `h:H`;
                   `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                   `s:armstate`] S2N_HSL_CH_SEC_NE_CDATA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_HSL_CH_DETACH : tactic =
  fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    RULE_ASSUM_TAC(fun th -> match concl th with
        Comb(Comb(Const("==>",_),p),_) when mem p facts -> MP th (ASSUME p)
      | _ -> th) (asl,w);;
let S2N_HSL_CH_B07_FIN : tactic =
  S2N_HSL_CH_DETACH THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; MEM; FST; MEM_FILTER] THEN
    NO_TAC;
    REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    MP_TAC(SPECL [`[(conn:int64,4280); (config:int64,552)]`;
                  `heap_repr0:H->armstate->bool`;
                  `live0:H->(int64#num)list`; `h:H`; `s:armstate`]
                 S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; PAIRWISE; ALL; FST] THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[ALL] THEN
    NO_TAC;
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[]];;
let S2N_HSL_CH_B07_TAC = S2N_HSL_CH_B07_PREP THEN S2N_HSL_CH_B07_FIN;;

let s2n_hsl_ch_chs_tm =
  `FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
          (tls_ev_msgs (tls_g_tr (g:tls_ghost)))`;;
let s2n_hsl_ch_chs_nil = mk_eq(s2n_hsl_ch_chs_tm,`[]:(byte list)list`);;
(* the ClientHellos of the trace: none, or the trace has a HelloRetryRequest *)
(* and one hello                                                             *)
let S2N_HSL_CH_CHS_FACT : tactic =
  FIRST_ASSUM(fun fl ->
    if concl fl = `tls_g_fl g = []`
    then RULE_ASSUM_TAC(REWRITE_RULE[fl; APPEND_NIL]) else NO_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `tls_g_ri g`; `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`;
                `tls_g_S g`; `tls_handshake (word 1:byte,body)`; `F`]
               S2N_HSL_CH_NEXT_CHS2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC;;
let s2n_hsl_ch_imp_from a = fun th ->
  match concl th with
    Comb(Comb(Const("==>",_),p),q) when p = a -> free_in `fle:byte` q
  | _ -> false;;
let S2N_HSL_CH_B17_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  S2N_HSL_CH_CHS_FACT THEN
  SUBGOAL_THEN `~bit 2 (fle:byte) /\ ~bit 4 fle /\ ~bit 5 fle` ASSUME_TAC THENL
   [FIRST_ASSUM(fun d ->
      if is_disj(concl d) && lhand(concl d) = s2n_hsl_ch_chs_nil
      then DISJ_CASES_THEN2
        (fun e ->
          FIRST_X_ASSUM(fun th ->
            if s2n_hsl_ch_imp_from (concl e) th then MP_TAC(MP th e)
            else NO_TAC) THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[])
        (fun hr ->
          SUBGOAL_THEN `~(FILTER (\m:byte list. ~(m = []) /\ HD m =
            tls_msg_client_hello)
                           (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = [])`
                             ASSUME_TAC THENL
           [DISCH_TAC THEN
            MP_TAC(CONJUNCT2 hr) THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
            ALL_TAC] THEN
          FIRST_X_ASSUM(fun th ->
            if s2n_hsl_ch_imp_from `~(FILTER (\m:byte list. ~(m = []) /\ HD m
              = tls_msg_client_hello)
                           (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = [])` th
            then MP_TAC(MP th (ASSUME `~(FILTER (\m:byte list. ~(m = []) /\ HD
              m = tls_msg_client_hello)
                           (tls_ev_msgs (tls_g_tr (g:tls_ghost))) = [])`))
            else NO_TAC) THEN
          FIRST_X_ASSUM(fun th ->
            if s2n_hsl_ch_imp_from (concl hr) th then MP_TAC(MP th hr)
            else NO_TAC) THEN
          STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) d
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `~bit 2 (fle:byte) /\ ~bit 4 fle /\ ~bit 5 fle`)) THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_FL8_BIT5 THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];;

let S2N_HSL_CH_CONT_PREFIX = prove
 (`!(a:int64) m n. m <= n ==> contained (a,m) (a,n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ASM_REWRITE_TAC[]);;

let s2n_hsl_ch_tm_sec8 = `(sec:int64,8)`;;

(* the atoms with the 8 bytes at sec: apart from the fixed regions, which   *)
(* are apart from the allocator's regions that hold the secure block       *)
let S2N_HSL_CH_SEC_ATOMS_TAC (xs:term list) =
  EVERY(map (fun x ->
    s2n_hsl_ch_have (s2n_hsl_ch_nov x s2n_hsl_ch_tm_sec8)
      (FIRST_ASSUM(fun lh ->
         if concl lh = s2n_hsl_ch_all_nov x s2n_hsl_ch_regions0
         then FIRST_ASSUM(fun exh ->
           if concl exh = `EX (contained ((sec:int64),8)) regions0`
           then ACCEPT_TAC(MP (SPECL [x; s2n_hsl_ch_tm_sec8;
                                      s2n_hsl_ch_regions0]
                                S2N_HSL_CH_ALL_EX_NOV) (CONJ lh exh))
           else NO_TAC)
         else NO_TAC))) xs);;

let S2N_HSL_CH_EA13_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_srv_heap;
   s2n_int_aead; s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
   LET_DEF; LET_END_DEF];;

let S2N_HSL_CH_EA13_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_EA13_DEFS THEN S2N_HSL_CH_EXPAND_NOV THEN
  SUBGOAL_THEN `MEM ((config:int64),552) ((live0:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                   `live0:H->(int64#num)list`; `h:H`;
                   `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                   `s:armstate`] S2N_HSL_CH_INT_HEAP_CONFIG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_HSL_CH_APART_BASE_TAC THEN
  s2n_hsl_ch_have `s2n_hsee_carves_ok [(conn:int64,4280); (config:int64,552)]`
    (REWRITE_TAC[s2n_hsee_carves_ok] THEN
     REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]) THEN
  (* the secure block *)
  s2n_hsl_ch_have `EX (contained ((sec:int64),952)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
         concl th = `~((sec:int64) = word 0) ==> MEM (sec,952)
           ((live0:H->(int64#num)list) h)`)) THEN
       FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hsl_ch_have `EX (contained ((sec:int64),8)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_EX_MONO THEN EXISTS_TAC `(sec:int64,952)` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN
     ARITH_TAC) THEN
  s2n_hsl_ch_have `nonoverlapping ((sec:int64),8) (conn:int64,4280)`
    (MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                    `live0:H->(int64#num)list`; `h:H`;
                    `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                    `s:armstate`] S2N_HSL_CH_SEC_CONN) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`FST(sec:int64,952)`; `SND(sec:int64,952)`;
                    `FST(conn:int64,4280)`; `SND(conn:int64,4280)`;
                    `FST(sec:int64,8)`; `SND(sec:int64,8)`;
                    `FST(conn:int64,4280)`; `SND(conn:int64,4280)`]
                   NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN ARITH_TAC) THEN
  S2N_HSL_CH_SEC_ATOMS_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d;
    s2n_hsl_ch_tm_e; s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_w] THEN
  S2N_HSL_CH_CARVED_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d; s2n_hsl_ch_tm_t;
    s2n_hsl_ch_tm_e; s2n_hsl_ch_tm_w] THEN
  S2N_HSL_CH_ATOMS_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d; s2n_hsl_ch_tm_e;
    s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_k; s2n_hsl_ch_tm_w] THEN
  REWRITE_TAC[S2N_CHV2_ES_APART; ALL; ALLPAIRS] THEN
  REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (MATCH_ACCEPT_TAC CONTAINED_REFL) THEN
  TRY S2N_HSL_CH_CARVES_BLOCK_TAC THEN
  TRY s2n_hsl_ch_close_atoms THEN
  TRY NONOVERLAPPING_TAC;;

let s2n_hsl_ch_numnorm th =
  CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV))
    (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th);;
(* tys k = word(pc + t) from the instance of the table fact and the slot *)
let s2n_hsl_ch_b13_tys_eq k (asl:(string*thm)list) : thm =
  let kk = mk_small_numeral k in
  let a112 = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c && fst(dest_forall c) = `j:num` &&
      free_in `tys:num->int64` c) asl) in
  let inst = MP (SPEC kk a112) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop
    `(<):num->num->bool` kk `20`))) in
  let c1 = s2n_hsl_ch_numnorm (CONJUNCT1 inst) in
  let slot = snd(find (fun (_,th) -> concl th = mk_eq(lhs(concl c1),
        `word 0:int64`) || (is_eq(concl th) && lhs(concl th) = lhs(concl c1) &&
        is_comb(rhs(concl th)) && rator(rhs(concl th)) = `word:num->int64`))
          asl) in
  TRANS (SYM c1) slot;;
let S2N_HSL_CH_B13_TYS_TAC k : tactic = fun (asl,w) ->
  let eq = s2n_hsl_ch_b13_tys_eq k asl in
  (SUBST1_TAC eq THEN MATCH_MP_TAC S2N_HSL_CH_STATICD_AT THEN
   REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC])
  (asl,w);;

let S2N_HSL_CH_B13_PREP =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static; s2n_lib_static_ch; LET_DEF; LET_END_DEF]
                      THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at (1048888 :: map (fun j -> 1028416 + 8 * j) (0--19)))
      THEN
  RULE_ASSUM_TAC s2n_hsl_ch_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)));;

let S2N_HSL_CH_B13_TAC =
  S2N_HSL_CH_B13_PREP THEN
  SUBGOAL_THEN `n = 20` ASSUME_TAC THENL
   [FIRST_ASSUM(fun a74 ->
      if concl a74 = `val (read (memory :> bytes8 (word (pc + 1048896)))
                           (s:armstate)) = n`
      then FIRST_ASSUM(fun a186 ->
        if concl a186 = `read (memory :> bytes8 (word (pc + 1048896)))
                          (s:armstate) = word 20`
        then MP_TAC a74 THEN REWRITE_TAC[a186; VAL_WORD; DIMINDEX_8] THEN
             CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(ACCEPT_TAC o SYM)
        else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `(arr:int64) = word (pc + 1028416)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun a65 ->
      if concl a65 = `read (memory :> bytes64 (word (pc + 1048888)))
                       (s:armstate) = (arr:int64)`
      then FIRST_ASSUM(fun a0 ->
        if concl a0 = `read (memory :> bytes64 (word (pc + 1048888)))
                        (s:armstate) = word (pc + 1028416)`
        then ACCEPT_TAC(TRANS (SYM a65) a0) else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 20`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `(arr:int64) = word (pc + 1028416)`)) THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    ARITH_TAC;
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    MATCH_MP_TAC S2N_HSL_CH_STATICD_AT THEN
    REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    FIRST (map S2N_HSL_CH_B13_TYS_TAC (0--19))];;

let S2N_HSL_CH_MAPEX_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_int_map; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(fun th -> if is_exists(concl th) then STRIP_ASSUME_TAC th
                          else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Var("P",_)),_) -> SUBST_ALL_TAC th
    | _ -> NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_prims_of; tls_p_H]) THEN
  MAP_EVERY EXISTS_TAC
   [`cap:num`; `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mfound:byte list->bool`; `mdata:byte list->int64`;
    `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_DHX_DEFS =
  S2N_HSL_CH_EA13_DEFS @ [s2n_srv_env; s2n_lib_static_tab; s2n_int_fresh;
                          s2n_cfg_ok];;
let S2N_HSL_CH_DHX_PREP =
  S2N_HSL_CH_START S2N_HSL_CH_DHX_DEFS THEN S2N_HSL_CH_EXPAND_NOV THEN
  SUBGOAL_THEN `MEM ((config:int64),552) ((live0:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                   `live0:H->(int64#num)list`; `h:H`;
                   `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                   `s:armstate`] S2N_HSL_CH_INT_HEAP_CONFIG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_HSL_CH_APART_BASE_TAC THEN
  s2n_hsl_ch_have `s2n_hsee_carves_ok [(conn:int64,4280); (config:int64,552)]`
    (REWRITE_TAC[s2n_hsee_carves_ok] THEN
     REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]) THEN
  s2n_hsl_ch_have `EX (contained ((sec:int64),952)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
         concl th = `~((sec:int64) = word 0) ==> MEM (sec,952)
           ((live0:H->(int64#num)list) h)`)) THEN
       FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hsl_ch_have `EX (contained ((sec:int64),8)) regions0`
    (MATCH_MP_TAC S2N_HSL_CH_EX_MONO THEN EXISTS_TAC `(sec:int64,952)` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN
     ARITH_TAC) THEN
  s2n_hsl_ch_have `nonoverlapping ((sec:int64),8) (conn:int64,4280)`
    (MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                    `live0:H->(int64#num)list`; `h:H`;
                    `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                    `s:armstate`] S2N_HSL_CH_SEC_CONN) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`FST(sec:int64,952)`; `SND(sec:int64,952)`;
                    `FST(conn:int64,4280)`; `SND(conn:int64,4280)`;
                    `FST(sec:int64,8)`; `SND(sec:int64,8)`;
                    `FST(conn:int64,4280)`; `SND(conn:int64,4280)`]
                   NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN ARITH_TAC) THEN
  S2N_HSL_CH_SEC_ATOMS_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d;
    s2n_hsl_ch_tm_e; s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_w] THEN
  S2N_HSL_CH_CARVED_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d; s2n_hsl_ch_tm_t;
    s2n_hsl_ch_tm_e; s2n_hsl_ch_tm_w] THEN
  S2N_HSL_CH_ATOMS_TAC [s2n_hsl_ch_tm_i; s2n_hsl_ch_tm_d; s2n_hsl_ch_tm_e;
    s2n_hsl_ch_tm_t; s2n_hsl_ch_tm_k; s2n_hsl_ch_tm_w; s2n_hsl_ch_tm_p0];;
let S2N_HSL_CH_DHX_CLOSE : tactic =
  REWRITE_TAC[S2N_CHV2_ES_APART; ALL; ALLPAIRS] THEN
  REPEAT CONJ_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (MATCH_ACCEPT_TAC CONTAINED_REFL) THEN
  TRY S2N_HSL_CH_CARVES_BLOCK_TAC THEN
  TRY s2n_hsl_ch_close_atoms THEN
  TRY NONOVERLAPPING_TAC;;

let S2N_HSL_CH_DHX_TBL k : tactic =
  MP_TAC(SPECL [`pc:num`; `dv:num`; mk_small_numeral(k - 1016080);
                `32768`; `s:armstate`] S2N_HSL_CH_DV_SLICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC]
    THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(SYM th)) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN ASM_REWRITE_TAC[];;
let S2N_HSL_CH_DHX_FIN : tactic =
  FIRST
   [UNDISCH_TAC `sk <= 2000` THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN NO_TAC;
    S2N_HSL_CH_DHX_TBL 1074704 THEN NO_TAC;
    S2N_HSL_CH_DHX_TBL 1107472 THEN NO_TAC;
    MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `440`; `s:armstate`]
                 S2N_HSL_CH_READ64) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES;
      s2n_elp_bytes_gcc13_O2] THEN
    ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN MESON_TAC[] THEN NO_TAC];;

let S2N_HSL_CH_DHX_TAC =
  S2N_HSL_CH_DHX_PREP THEN S2N_HSL_CH_DHX_CLOSE THEN S2N_HSL_CH_DHX_FIN;;

(* ------------------------------------------------------------------------- *)
(* The discharge at the entry: P of the discharge from the conclusions of    *)
(* S2N_HSL_CH_CHR_ANTPRE, and the stack leaf (the 10th hypothesis) from the  *)
(* leaves of A79.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_PFA_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj s2n_hsl_ch_asm_concl, s2n_hsl_ch_esd_p_s));;

let S2N_HSL_CH_FLAT_RULES =
  [ALLPAIRS; ALL; FORALL_AND_THM; S2N_ESGD_IMP_AND];;

let s2n_hsl_ch_flat_asms : tactic = fun (asl,w) ->
  let new_ths = flat (map (fun (_,th) ->
     CONJUNCTS (REWRITE_RULE S2N_HSL_CH_FLAT_RULES th)) asl) in
  MAP_EVERY ASSUME_TAC new_ths (asl,w);;

let S2N_HSL_CH_PFA_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[S2N_ESGD_P; S2N_ESGD_AP] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  s2n_hsl_ch_flat_asms THEN
  REWRITE_TAC[s2n_sca_data_gcc13_O2; S2N_ESGD_IMP_AND; FORALL_AND_THM] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_PFA =
  let th = prove(S2N_HSL_CH_PFA_STMT, S2N_HSL_CH_PFA_TAC) in fun () -> th;;

let S2N_HSL_CH_SPSUB = prove
 (`!x:int64. word_sub (word_sub x (word 32)) (word 96) = word_sub x (word
   128)`,
  CONV_TAC WORD_RULE);;

(* the number of leaves of a term, as s2n_hsl_ch_leaves splits it *)
let rec s2n_hsl_ch_nleaves tm =
  if is_forall tm then s2n_hsl_ch_nleaves (snd(dest_forall tm))
  else if is_imp tm then s2n_hsl_ch_nleaves (snd(dest_imp tm))
  else if is_conj tm then
    s2n_hsl_ch_nleaves (lhand tm) + s2n_hsl_ch_nleaves (rand tm)
  else 1;;

(* a proof of tm from theorems of its leaves (in the order of the leaves) *)
let rec s2n_hsl_ch_join (tm:term) (ths:thm list) : thm =
  if is_forall tm then
    let v,b = dest_forall tm in
    GEN v (s2n_hsl_ch_join b (map (SPEC v) ths))
  else if is_imp tm then
    let p,q = dest_imp tm in
    DISCH p (s2n_hsl_ch_join q (map (fun th -> MP th (ASSUME p)) ths))
  else if is_conj tm then
    let l,r = dest_conj tm in
    let n = s2n_hsl_ch_nleaves l in
    let thl,thr = chop_list n ths in
    CONJ (s2n_hsl_ch_join l thl) (s2n_hsl_ch_join r thr)
  else
    (match ths with
       [th] -> th
     | _ -> failwith "s2n_hsl_ch_join: leaf count");;

let s2n_hsl_ch_a79join (leaf_ths:thm list) : thm =
  let conv = REWRITE_CONV[S2N_HSL_CH_SPSUB] s2n_hsl_ch_dh10 in
  let dh10' = rand(concl conv) in
  EQ_MP (SYM conv) (s2n_hsl_ch_join dh10' leaf_ths);;

(* ------------------------------------------------------------------------- *)
(* The assembly of the lemmas from the groups.                               *)
(* ------------------------------------------------------------------------- *)

let rec s2n_hsl_ch_choose_all vs (k:thm->tactic) : thm->tactic =
  match vs with
    [] -> k
  | v::rest -> X_CHOOSE_THEN v (s2n_hsl_ch_choose_all rest k);;

let rec s2n_hsl_ch_split_n th n =
  if n <= 1 then [th]
  else CONJUNCT1 th :: s2n_hsl_ch_split_n (CONJUNCT2 th) (n-1);;

(* a proof of a hypothesis from the facts (conjunctions on the right spine) *)
let rec s2n_hsl_ch_prove_hyp (facts:thm list) (h:term) : thm =
  try find (fun th -> concl th = h) facts
  with Failure _ ->
    let l,r = dest_conj h in
    CONJ (s2n_hsl_ch_prove_hyp facts l) (s2n_hsl_ch_prove_hyp facts r);;

let s2n_hsl_ch_use_group (facts:thm list) (gth:thm) : thm list =
  let th = SPEC_ALL gth in
  let h = fst(dest_imp(concl th)) in
  CONJUNCTS(MP th (s2n_hsl_ch_prove_hyp facts h));;

let s2n_hsl_ch_chr_antpre_tac group_thms cb_thm mapex_thm stmt =
  MAP_EVERY X_GEN_TAC (fst(strip_forall stmt)) THEN
  DISCH_THEN(fun th ->
    let inv_th = CONJUNCT1 th and gh_th = CONJUNCT2 th in
    s2n_hsl_ch_choose_all s2n_hsl_ch_map_vars (fun mapg_th ->
      let facts = [inv_th; gh_th; mapg_th] in
      let cb_ex =
        let c = SPEC_ALL cb_thm in
        MP c (s2n_hsl_ch_prove_hyp facts (fst(dest_imp(concl c)))) in
      s2n_hsl_ch_choose_all s2n_hsl_ch_chosen (fun cb_th ->
        let group_facts =
          flat(map (fun (_,gth) -> s2n_hsl_ch_use_group facts gth)
                   group_thms) in
        let inv_facts = CONJUNCTS(REWRITE_RULE[S2N_HSL_CH_INV] inv_th) in
        MAP_EVERY ASSUME_TAC
          (group_facts @ CONJUNCTS gh_th @ CONJUNCTS mapg_th @
           CONJUNCTS cb_th @ inv_facts)) cb_ex)
      (MP (SPEC_ALL mapex_thm) th)) THEN
  MAP_EVERY EXISTS_TAC (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let s2n_hsl_ch_es_antpre_tac group_thms stmt =
  MAP_EVERY X_GEN_TAC (fst(strip_forall stmt)) THEN
  DISCH_THEN(fun th ->
    let ths = s2n_hsl_ch_split_n th 3 in
    let inv_th = el 0 ths in
    let group_facts =
      flat(map (fun (_,gth) -> s2n_hsl_ch_use_group ths gth) group_thms) in
    let inv_facts = CONJUNCTS(REWRITE_RULE[S2N_HSL_CH_INV] inv_th) in
    MAP_EVERY ASSUME_TAC
      (group_facts @ flat(map CONJUNCTS (tl ths)) @ inv_facts)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let s2n_hsl_ch_esd_tac antpre dhx pfa stmt =
  MAP_EVERY X_GEN_TAC (fst(strip_forall stmt)) THEN
  DISCH_THEN(fun th ->
    let inv_th = CONJUNCT1 th and gh_th = CONJUNCT1(CONJUNCT2 th)
    and esgh_th = CONJUNCT2(CONJUNCT2 th) in
    let ant = MP (SPEC_ALL antpre) (CONJ inv_th gh_th) in
    s2n_hsl_ch_choose_all (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars)
      (fun cth ->
        let facts = CONJUNCTS cth in
        let dhx_facts =
          CONJUNCTS(MP (SPEC_ALL dhx) (CONJ inv_th (CONJ gh_th esgh_th))) in
        let pfa_th = MP (SPEC_ALL pfa) cth in
        let leaves =
          map (fun l -> find (fun f -> aconv (concl f) l) facts)
              s2n_hsl_ch_a79_leaves in
        let dh10 = s2n_hsl_ch_a79join leaves in
        MAP_EVERY ASSUME_TAC (dh10 :: pfa_th :: dhx_facts)) ant) THEN
  MAP_EVERY EXISTS_TAC (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* B14: the number of suites and the session id of the decoded hello fit in  *)
(* the block that the allocator gives for the message (no wrap of the        *)
(* pointer to the suites, of the sum with the size).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_LEN_TLS_LIST_U16 = prove
 (`!cs:int16 list. LENGTH(tls_list tls_u16 cs) = 2 * LENGTH cs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16;
              MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_DECODE_LEN = prove
 (`!l hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest)
     ==> 38 + LENGTH hsid + 2 * LENGTH hcs <= LENGTH l /\
         2 * LENGTH hcs + 2 <= 2 EXP 16`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `hes:tls_exts option` (cases "option")) THENL
   [DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_HELLO_BYTES_NONE);
    DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_HELLO_BYTES_SOME)] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded; S2N_HSL_CH_LEN_TLS_LIST_U16]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                  S2N_HSL_CH_LEN_TLS_LIST_U16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_HSL_CH_CONT_NOWRAP = prove
 (`!(p:int64) n (a:int64) m.
     contained (p,n) (a,m) /\ val a + m < 2 EXP 64 ==> val p + n < 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; VAL_BOUND_64] THEN
    MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN SIMP_TAC[DIMINDEX_64];
    ALL_TAC] THEN
  UNDISCH_TAC `contained (p:int64,n) (a:int64,m)` THEN
  REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  COND_CASES_TAC THEN MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* a block of the allocator inside regions that do not wrap *)
let S2N_HSL_CH_EX_ALL_NOWRAP = prove
 (`!(p:int64) n (R:(int64#num)list).
     ALL (\(a:int64,m:num). val a + m < 2 EXP 64) R /\
     EX (contained (p,n)) R
     ==> val p + n < 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; EX] THEN STRIP_TAC THENL
   [MP_TAC(ISPEC `h:int64#num` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int64`
      (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
    MATCH_MP_TAC S2N_HSL_CH_CONT_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_ALLOC_NOWRAP = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\(a:int64,m:num). val a + m < 2 EXP 64) regions /\
     heap_repr h s /\ ~(FST(alloc h n) = word 0)
     ==> val(FST(alloc h n)) + n < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `(alloc:H->num->int64#H) h n` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int64` (X_CHOOSE_THEN `h':H` ASSUME_TAC)) THEN
  UNDISCH_TAC `~(FST((alloc:H->num->int64#H) h n) = word 0)` THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "allocator_model"
        with Failure _ -> false)
    then MP_TAC(SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`]
                  (el 2 (CONJUNCTS(REWRITE_RULE[allocator_model] th))))
    else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HSL_CH_EX_ALL_NOWRAP THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

(* the arithmetic of the two conjuncts, for the decoded hello *)
let S2N_HSL_CH_B14_CORE = prove
 (`!(p:int64) n sidl nsuites.
     38 + sidl + 2 * nsuites <= n /\ n < 2 EXP 32 /\
     2 * nsuites + 2 <= 2 EXP 16 /\
     (~(p = word 0) ==> val p + n < 2 EXP 64)
     ==> (~(word_subword (word (2 * nsuites):int32) (1,16):int16 = word 0)
          ==> ~(word_add p (word (37 + sidl)):int64 = word 0)) /\
         (~(word_add p (word (37 + sidl)):int64 = word 0)
          ==> val (word_add p (word (37 + sidl)):int64) +
              (val (word_subword (word (2 * nsuites):int32) (1,16):int16) + 1)
              * 2 <= 2 EXP 64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val (word_subword (word (2 * nsuites):int32) (1,16):int16) = nsuites`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(2 * nsuites) MOD 4294967296 = 2 * nsuites` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(2 * nsuites) DIV 2 = nsuites` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val (p:int64) + 37 + sidl < 2 EXP 64` ASSUME_TAC THENL
   [ASM_CASES_TAC `p:int64 = word 0` THENL
     [ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) && is_neg(fst(dest_imp(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val (word_add p (word (37 + sidl)):int64) =
                val (p:int64) + 37 + sidl` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(37 + sidl) MOD 2 EXP 64 = 37 + sidl` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[GSYM VAL_EQ_0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) && is_neg(fst(dest_imp(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* the decoded hello has the shape of a ClientHello *)
let S2N_HSL_CH_GET_SOME = prove
 (`!(l:byte list). ~(s2n_get_client_hello_gcc13_O2 l = NONE)
     ==> ?hv hr hsid hcs hcm hes hrest.
           s2n_get_client_hello_gcc13_O2 l =
           SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`,
  GEN_TAC THEN
  DISJ_CASES_THEN2 (fun th -> ASM_REWRITE_TAC[th])
    (X_CHOOSE_THEN `x:tls_client_hello#byte list` ASSUME_TAC)
    (ISPEC `s2n_get_client_hello_gcc13_O2 (l:byte list)` (cases "option")) THEN
  MP_TAC(ISPEC `x:tls_client_hello#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:tls_client_hello`
    (X_CHOOSE_THEN `hrest:byte list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `hh:tls_client_hello` (cases "tls_client_hello")) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  DISCH_TAC THEN ASM_MESON_TAC[]);;

let S2N_HSL_CH_B14_TAC =
  S2N_HSL_CH_INTRO2 [] THEN S2N_HSL_CH_RESOLVE_CONN THEN
  SUBGOAL_THEN `LENGTH (l:byte list) = val (word_sub (wc:int32) rc)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `l:byte list`
      then MP_TAC(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val (word_sub (wc:int32) rc) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word_sub (wc:int32) rc` VAL_BOUND) THEN
    SIMP_TAC[DIMINDEX_32]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(FST((alloc:H->num->int64#H) (h:H) (val (word_sub (wc:int32) rc))) =
      word 0)
    ==> val(FST(alloc h (val (word_sub wc rc)))) + val (word_sub wc rc)
        < 2 EXP 64`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_HSL_CH_ALLOC_NOWRAP THEN
    MAP_EVERY EXISTS_TAC
     [`regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
      `free:H->int64->H`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `s2n_get_client_hello_gcc13_O2 (l:byte list) = NONE` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_GET_SOME) THEN
    DISCH_THEN(X_CHOOSE_THEN `hv:int16` (X_CHOOSE_THEN `hr:byte list`
      (X_CHOOSE_THEN `hsid:byte list` (X_CHOOSE_THEN `hcs:int16 list`
      (X_CHOOSE_THEN `hcm:byte list` (X_CHOOSE_THEN `hes:tls_exts option`
      (X_CHOOSE_THEN `hrest:byte list` ASSUME_TAC))))))) THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_HSL_CH_HELLO_SOME th)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_DECODE_LEN) THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; tls_ch_suites; tls_ch_sid] THEN
    MATCH_MP_TAC S2N_HSL_CH_B14_CORE THEN
    EXISTS_TAC `val (word_sub (wc:int32) rc)` THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (l:byte list)` THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                           ASM_REWRITE_TAC[LE_REFL]]]];;

(* ------------------------------------------------------------------------- *)
(* B18: the message in handshake.io lies in its blob, which is a live block  *)
(* of the carved model.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_MEM_EX_CONT = prove
 (`!(x:int64#num) (l:(int64#num)list). MEM x l ==> EX (contained x) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`FST(h:int64#num)`; `SND(h:int64#num)`] CONTAINED_REFL) THEN
    REWRITE_TAC[PAIR];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the 32-bit sum of a cursor and a length that fits in the blob *)
let S2N_HSL_CH_VAL_WORD32 = prove
 (`!(a:num) (b:num) (n:int32).
     a + b <= val n ==> val (word (a + b):int32) = a + b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ASM_ARITH_TAC);;

let S2N_HSL_CH_B18_TAC =
  S2N_HSL_CH_START [s2n_srv_io_body; s2n_hsl_hio_ok; s2n_int_hio;
    s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_srv_heap;
    LET_DEF; LET_END_DEF] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_HSL_CH_GHNORM_TAC THEN
  (* the first disjunct of s2n_int_hio: the handshake is not complete *)
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && free_in `17413` (concl th) then
      DISJ_CASES_THEN2 STRIP_ASSUME_TAC
        (fun th2 -> FIRST_ASSUM(fun nf ->
           CONTR_TAC(MP (NOT_ELIM nf) (CONJUNCT1 th2)))) th
    else NO_TAC) THEN
  (* the live blocks have distinct addresses *)
  MP_TAC(ISPECL [`regions0:(int64#num)list`; `align:num`;
                 `heap_repr0:H->armstate->bool`;
                 `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
                 `free:H->int64->H`; `h:H`; `s:armstate`]
                S2N_HSL_CH_LIVE_DIST) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `MEM ((config:int64),552) ((live0:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
                   `live0:H->(int64#num)list`; `h:H`;
                   `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`;
                   `s:armstate`] S2N_HSL_CH_INT_HEAP_CONFIG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((bdata:int64) = config)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(live0:H->(int64#num)list) h`;
                   `(bdata:int64,val (bsize:int32))`; `(config:int64,552)`]
                  S2N_HSL_CH_DIST_FST) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `17413 <= val (bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (wc:int32) = val (rc:int32) + LENGTH (body:byte list)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `wc:int32`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_HSL_CH_VAL_WORD32 THEN
    EXISTS_TAC `bsize:int32` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `val (wc:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN ARITH_TAC;
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `val (wc:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_HSL_CH_MEM_EX_CONT THEN
    REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; MEM; FST; DE_MORGAN_THM] THEN
    ASM_REWRITE_TAC[]];;


(* ------------------------------------------------------------------------- *)
(* The group lemmas that are proved here (the others stay assumed in the     *)
(* spec file: B08 B09 B11 B19 B79 B79P and the callbacks CB).                *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_prove_group name tac =
  let th = prove(s2n_hsl_ch_stmt name, tac) in fun () -> th;;

let S2N_HSL_CH_B01 = s2n_hsl_ch_prove_group "B01" S2N_HSL_CH_B01_TAC;;
let S2N_HSL_CH_B02 = s2n_hsl_ch_prove_group "B02" S2N_HSL_CH_B02_TAC;;
let S2N_HSL_CH_B03 = s2n_hsl_ch_prove_group "B03" S2N_HSL_CH_B03_TAC;;
let S2N_HSL_CH_B04 = s2n_hsl_ch_prove_group "B04" S2N_HSL_CH_B04_TAC;;
let S2N_HSL_CH_B05 = s2n_hsl_ch_prove_group "B05" S2N_HSL_CH_B05_TAC;;
let S2N_HSL_CH_B06 = s2n_hsl_ch_prove_group "B06" S2N_HSL_CH_B06_TAC;;
let S2N_HSL_CH_B07 = s2n_hsl_ch_prove_group "B07" S2N_HSL_CH_B07_TAC;;
let S2N_HSL_CH_B10 = s2n_hsl_ch_prove_group "B10" S2N_HSL_CH_B10_TAC;;
let S2N_HSL_CH_B12 = s2n_hsl_ch_prove_group "B12" S2N_HSL_CH_B12_TAC;;
let S2N_HSL_CH_B13 = s2n_hsl_ch_prove_group "B13" S2N_HSL_CH_B13_TAC;;
let S2N_HSL_CH_B14 = s2n_hsl_ch_prove_group "B14" S2N_HSL_CH_B14_TAC;;
let S2N_HSL_CH_B17 = s2n_hsl_ch_prove_group "B17" S2N_HSL_CH_B17_TAC;;
let S2N_HSL_CH_B18 = s2n_hsl_ch_prove_group "B18" S2N_HSL_CH_B18_TAC;;
let S2N_HSL_CH_B20 = s2n_hsl_ch_prove_group "B20" S2N_HSL_CH_B20_TAC;;
let S2N_HSL_CH_B22 = s2n_hsl_ch_prove_group "B22" S2N_HSL_CH_B22_TAC;;
let S2N_HSL_CH_B24 = s2n_hsl_ch_prove_group "B24" S2N_HSL_CH_B24_TAC;;
let S2N_HSL_CH_B25 = s2n_hsl_ch_prove_group "B25" S2N_HSL_CH_B25_TAC;;
let S2N_HSL_CH_B26 = s2n_hsl_ch_prove_group "B26" S2N_HSL_CH_B26_TAC;;

let S2N_HSL_CH_EA01 = s2n_hsl_ch_prove_group "EA01" S2N_HSL_CH_EA01_TAC;;
let S2N_HSL_CH_EA02 = s2n_hsl_ch_prove_group "EA02" S2N_HSL_CH_EA02_TAC;;
let S2N_HSL_CH_EA03 = s2n_hsl_ch_prove_group "EA03" S2N_HSL_CH_EA03_TAC;;
let S2N_HSL_CH_EA04 = s2n_hsl_ch_prove_group "EA04" S2N_HSL_CH_EA04_TAC;;
let S2N_HSL_CH_EA05 = s2n_hsl_ch_prove_group "EA05" S2N_HSL_CH_EA05_TAC;;
let S2N_HSL_CH_EA06 = s2n_hsl_ch_prove_group "EA06" S2N_HSL_CH_EA06_TAC;;
let S2N_HSL_CH_EA13 = s2n_hsl_ch_prove_group "EA13" S2N_HSL_CH_EA13_TAC;;

let S2N_HSL_CH_MAPEX =
  let th = prove(S2N_HSL_CH_MAPEX_STMT, S2N_HSL_CH_MAPEX_TAC) in
  fun () -> th;;
let S2N_HSL_CH_DHX =
  let th = prove(S2N_HSL_CH_DHX_STMT, S2N_HSL_CH_DHX_TAC) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* The assembled lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_chr_groups () =
  map (fun (n,f) -> (n, f ()))
   ["B01",S2N_HSL_CH_B01; "B02",S2N_HSL_CH_B02; "B03",S2N_HSL_CH_B03;
    "B04",S2N_HSL_CH_B04; "B05",S2N_HSL_CH_B05; "B06",S2N_HSL_CH_B06;
    "B07",S2N_HSL_CH_B07; "B08",S2N_HSL_CH_B08; "B09",S2N_HSL_CH_B09;
    "B10",S2N_HSL_CH_B10; "B11",S2N_HSL_CH_B11; "B12",S2N_HSL_CH_B12;
    "B13",S2N_HSL_CH_B13; "B14",S2N_HSL_CH_B14; "B17",S2N_HSL_CH_B17;
    "B18",S2N_HSL_CH_B18; "B19",S2N_HSL_CH_B19; "B20",S2N_HSL_CH_B20;
    "B22",S2N_HSL_CH_B22; "B24",S2N_HSL_CH_B24; "B25",S2N_HSL_CH_B25;
    "B26",S2N_HSL_CH_B26; "B79",S2N_HSL_CH_B79;
    "B79P",S2N_HSL_CH_B79P];;

let s2n_hsl_ch_es_groups_thms () =
  map (fun (n,f) -> (n, f ()))
   ["EA01",S2N_HSL_CH_EA01; "EA02",S2N_HSL_CH_EA02;
    "EA03",S2N_HSL_CH_EA03; "EA04",S2N_HSL_CH_EA04;
    "EA05",S2N_HSL_CH_EA05; "EA06",S2N_HSL_CH_EA06;
    "EA13",S2N_HSL_CH_EA13];;

let S2N_HSL_CH_CHR_ANTPRE =
  let th = prove(S2N_HSL_CH_CHR_ANTPRE_STMT,
             s2n_hsl_ch_chr_antpre_tac (s2n_hsl_ch_chr_groups ())
               (S2N_HSL_CH_CB ()) (S2N_HSL_CH_MAPEX ())
               S2N_HSL_CH_CHR_ANTPRE_STMT) in
  fun () -> th;;

let S2N_HSL_CH_ES_ANTPRE =
  let th = prove(S2N_HSL_CH_ES_ANTPRE_STMT,
             s2n_hsl_ch_es_antpre_tac (s2n_hsl_ch_es_groups_thms ())
               S2N_HSL_CH_ES_ANTPRE_STMT) in
  fun () -> th;;

let S2N_HSL_CH_ESD =
  let th = prove(S2N_HSL_CH_ESD_STMT,
             s2n_hsl_ch_esd_tac (S2N_HSL_CH_CHR_ANTPRE ())
               (S2N_HSL_CH_DHX ()) (S2N_HSL_CH_PFA ())
               S2N_HSL_CH_ESD_STMT) in
  fun () -> th;;
