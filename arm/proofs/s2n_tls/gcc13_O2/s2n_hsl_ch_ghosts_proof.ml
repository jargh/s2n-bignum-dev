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
(* The group B79P is proved in s2n_hsl_ch_b79p_proof.ml (needed above); the  *)
(* callbacks CB stay assumed in the spec file.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_trace.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_fcm_regs_kv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_b79p_proof.ml";;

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
      Comb(Comb(Const("==>",_),a),c)
        when exists (fun x ->
               match x with
                 Comb(Const("~",_),Comb(Comb(Const("bit",_),_),f)) ->
                   f = `fl56:byte`
               | _ -> false) (conjuncts c)
        -> MP_TAC(MP th (ASSUME a))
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
  CONJ_TAC THENL
   [UNDISCH_TAC(subst [mk_small_numeral s2n_skmax,`skmax:num`]
                      `sk <= skmax`) THEN ARITH_TAC; ALL_TAC] THEN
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
   [UNDISCH_TAC(subst [mk_small_numeral s2n_skmax,`skmax:num`]
                      `sk <= skmax`) THEN ARITH_TAC;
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
(* B11: the static facts about the policy and the cipher suites: the         *)
(* regions of the policy and of its suites are objects of the data of the    *)
(* image, the key exchange of every suite is s2n_ecdhe or the TLS 1.3 one,   *)
(* and the tables of the library (the array of all the cipher suites with    *)
(* their IANA values) are those of the image. Each conjunct of the group has *)
(* a lemma of its own (S2N_HSL_CH_B11_Ck, the first two in parts).           *)
(* ------------------------------------------------------------------------- *)

let s2n_hsl_ch_conj_stmt grp k =
  s2n_hsl_ch_mk_lemma [] [el (k-1) (assoc grp s2n_hsl_ch_groups)];;

(* the conjuncts 1 and 2 of B11 are implications with a conjunction: parts *)
let s2n_hsl_ch_b11_c1 = el 0 (assoc "B11" s2n_hsl_ch_groups);;
let s2n_hsl_ch_b11_c1_hyp,s2n_hsl_ch_b11_c1_body = dest_imp s2n_hsl_ch_b11_c1;;
let s2n_hsl_ch_c1_stmt k =
  s2n_hsl_ch_mk_lemma []
   [mk_imp(s2n_hsl_ch_b11_c1_hyp,
           el (k-1) (conjuncts s2n_hsl_ch_b11_c1_body))];;
let s2n_hsl_ch_b11_c2 = el 1 (assoc "B11" s2n_hsl_ch_groups);;
let s2n_hsl_ch_b11_c2_hyp,s2n_hsl_ch_b11_c2_body = dest_imp s2n_hsl_ch_b11_c2;;
let s2n_hsl_ch_c2_stmt k =
  s2n_hsl_ch_mk_lemma []
   [mk_imp(s2n_hsl_ch_b11_c2_hyp,
           el (k-1) (conjuncts s2n_hsl_ch_b11_c2_body))];;

let S2N_HSL_CH_POL_ARR_EL = prove
 (`!n (a:int64) (s:armstate) i. i < n
     ==> EL i (s2n_pol_arr a n s) =
         read (memory :> bytes64 (word_add a (word (8 * i)))) s`,
  INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `s:armstate`; `i:num`] THEN
  REWRITE_TAC[s2n_pol_arr] THEN
  STRUCT_CASES_TAC(ISPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[EL; HD; MULT_CLAUSES; WORD_ADD_0];
    REWRITE_TAC[EL; TL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add (a:int64) (word 8)`;
                                  `s:armstate`; `n':num`]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC n' = n \/ SUC n' < n` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `word_add (word_add (a:int64) (word 8)) (word (8 * n')) =
                  word_add a (word (8 * SUC n'))` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_SUC; ADD_SYM] THEN CONV_TAC WORD_RULE;
      REWRITE_TAC[]]]);;

let S2N_HSL_CH_POL_ARR_LENGTH = prove
 (`!n (a:int64) (s:armstate). LENGTH (s2n_pol_arr a n s) = n`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr; LENGTH] THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_SCA_FIELD64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> word(s2n_sca_field_gcc13_O2 d k 8):int64 =
         read (memory :> bytes64(word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `s:armstate`]
               S2N_HSL_CH_READ64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; ARITH_RULE `8 * 8 = 64`] THEN
  MP_TAC(INST_TYPE [`:64`,`:N`]
          (SPEC `d DIV 2 EXP (8 * k)` WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_64]);;

let S2N_HSL_CH_ALL_ARR_EL = prove
 (`!(P:int64->bool) a n s i.
     ALL P (s2n_pol_arr a n s) /\ i < n
     ==> P (read (memory :> bytes64 (word_add a (word (8 * i)))) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:int64->bool`; `s2n_pol_arr (a:int64) n s`] ALL_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
    `EL i (s2n_pol_arr (a:int64) n s)`) THEN
  SUBGOAL_THEN `MEM (EL i (s2n_pol_arr (a:int64) n s)) (s2n_pol_arr a n s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[S2N_HSL_CH_POL_ARR_LENGTH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `a:int64`; `s:armstate`; `i:num`]
              S2N_HSL_CH_POL_ARR_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* the effective suite of the policy at the version byte 0 *)
let S2N_HSL_CH_SCA_W0 = prove
 (`~((word 0:byte) = word 30)`, CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

(* the facts of the suite i of the policy, from the ghost equations *)
let s2n_hsl_ch_cs_thm (i:term) (hyp:thm) (asl:(string*thm)list) : thm =
  let th = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c &&
      (let v,b = dest_forall c in
       is_imp b && is_conj(snd(dest_imp b)) &&
       (let h = lhand(snd(dest_imp b)) in
        is_eq h && rand h = mk_comb(`cs:num->int64`,v)))) asl) in
  MP (SPEC i th) hyp;;

let S2N_HSL_CH_B11_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok; LET_DEF; LET_END_DEF];;

let S2N_HSL_CH_EFF_W0 = prove
 (`!(cs:num->int64) csv i. s2n_sca_eff_gcc13_O2 (word 0) cs csv i = cs i`,
  REWRITE_TAC[s2n_sca_eff_gcc13_O2; S2N_HSL_CH_SCA_W0]);;
let S2N_HSL_CH_EFFV_W0 = prove
 (`!csv svv i. s2n_sca_effv_gcc13_O2 (word 0) csv svv i = csv i`,
  REWRITE_TAC[s2n_sca_effv_gcc13_O2; S2N_HSL_CH_SCA_W0]);;

(* the list of the suites of the policy, in the ghosts *)
let S2N_HSL_CH_SUITE_LIST_FACT : tactic =
  SUBGOAL_THEN
   `s2n_pol_suite_list conn s = s2n_pol_arr suites (val (ncs:int16)) s`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_suite_list; s2n_pol_cp; s2n_policy_of; LET_DEF;
                LET_END_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let s2n_hsl_ch_find_c asl c =
  snd(find (fun (_,th) -> concl th = c) asl);;

(* the facts about the suite number i of the policy (the variable i, with   *)
(* i < val ncs among the assumptions): its pointer and its 104 bytes (the   *)
(* ghost equations), the fields of the key exchange and of the record       *)
(* algorithm as reads of the structure, and what the invariant says of      *)
(* every suite of the policy                                                *)
let S2N_HSL_CH_SUITE_I : tactic = fun (asl,w) ->
  let fc = s2n_hsl_ch_find_c asl in
  let lt = fc `i < val (ncs:int16)` in
  let th = s2n_hsl_ch_cs_thm `i:num` lt asl in
  let cs_i = CONJUNCT1 th and csv_i = CONJUNCT1(CONJUNCT2 th) in
  let fld k =
    MP (SPECL [`(cs:num->int64) i`; `104`; `(csv:num->num) i`;
               mk_small_numeral k; `s:armstate`] S2N_HSL_CH_SCA_FIELD64)
       (CONJ csv_i (EQT_ELIM(NUM_REDUCE_CONV
         (mk_binary "<=" (mk_binary "+" (mk_small_numeral k,`8`),`104`))))) in
  let sl = fc `s2n_pol_suite_list conn s =
               s2n_pol_arr suites (val (ncs:int16)) s` in
  let at def pred =
    let nr = REWRITE_RULE[def; sl] (fc pred) in
    BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_ARR_EL (CONJ nr lt)) in
  let atc def pred =
    let nr = REWRITE_RULE[def; sl] (fc pred) in
    BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_ARR_EL (CONJ (CONJUNCT1 nr) lt)) in
  let facts =
    [REWRITE_RULE[cs_i] (at s2n_pol_ecdhe_only `s2n_pol_ecdhe_only pc conn s`);
     REWRITE_RULE[cs_i] (at s2n_pol_no_rsa `s2n_pol_no_rsa pc conn s`);
     REWRITE_RULE[cs_i] (atc s2n_pol_closed `s2n_pol_closed pc conn s`);
     fld 32; fld 48; cs_i; csv_i] in
  MAP_EVERY ASSUME_TAC facts (asl,w);;

(* addresses of the data of the image are static *)
let S2N_HSL_CH_STATIC_ADDR = prove
 (`!pc off k.
     1016080 <= off /\ off + k <= 1221912 /\
     pc + 1016080 + 205832 <= 2 EXP 64
     ==> S2N_CHV2_STATIC pc (word(pc + off),k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_STATIC; EX] THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`pc:num`; `off:num`; `k:num`] S2N_HSL_CH_STATICD_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `pc + 1016080 + 205832 <= 2 EXP 64` THEN
    ARITH_TAC;
    REWRITE_TAC[S2N_CHV2_STATICD]]);;

let S2N_HSL_CH_STATICD_STATIC = prove
 (`!pc (r:int64#num). S2N_CHV2_STATICD pc r ==> S2N_CHV2_STATIC pc r`,
  REWRITE_TAC[S2N_CHV2_STATICD; S2N_CHV2_STATIC; EX] THEN MESON_TAC[]);;

(* the static objects of the image that the policy can point to lie in the   *)
(* data of the image                                                         *)
let S2N_HSL_CH_SUITES_RANGE = prove
 (`ALL (\t:num#num#num#num#num. 1016080 <= FST t /\ FST t + 104 <= 1221912)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL; FST] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_RAS_RANGE = prove
 (`ALL (\t:num#num. 1016080 <= FST t /\ FST t + 24 <= 1221912)
       s2n_static_ras_gcc13_O2`,
  REWRITE_TAC[s2n_static_ras_gcc13_O2; ALL; FST] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_CURVES_RANGE = prove
 (`ALL (\t:num#num#num. 1016080 <= FST t /\ FST t + 24 <= 1221912)
       s2n_static_curves_gcc13_O2`,
  REWRITE_TAC[s2n_static_curves_gcc13_O2; ALL; FST] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_SUITE_ADDR = prove
 (`!pc (c:int64).
     EX (\t. c = word (pc + FST t)) s2n_static_suites_gcc13_O2
     ==> ?a. 1016080 <= a /\ a + 104 <= 1221912 /\ c = word (pc + a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `FST(t:num#num#num#num#num)` THEN
  MP_TAC(SPEC `t:num#num#num#num#num`
          (REWRITE_RULE[GSYM ALL_MEM] S2N_HSL_CH_SUITES_RANGE)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_RA_ADDR = prove
 (`!pc (c:int64).
     EX (\t. c = word (pc + FST t)) s2n_static_ras_gcc13_O2
     ==> ?a. 1016080 <= a /\ a + 24 <= 1221912 /\ c = word (pc + a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `FST(t:num#num)` THEN
  MP_TAC(SPEC `t:num#num`
          (REWRITE_RULE[GSYM ALL_MEM] S2N_HSL_CH_RAS_RANGE)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CURVE_ADDR = prove
 (`!pc (c:int64).
     EX (\t. c = word (pc + FST t)) s2n_static_curves_gcc13_O2
     ==> ?a. 1016080 <= a /\ a + 24 <= 1221912 /\ c = word (pc + a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `FST(t:num#num#num)` THEN
  MP_TAC(SPEC `t:num#num#num`
          (REWRITE_RULE[GSYM ALL_MEM] S2N_HSL_CH_CURVES_RANGE)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* an address of the data of the image is not NULL and does not wrap *)
let S2N_HSL_CH_DATA_ADDR_VAL = prove
 (`!pc a. 1016080 <= a /\ a + 1 <= 1221912 /\ pc + 1016080 + 205832 <= 2 EXP 64
          ==> val(word(pc + a):int64) = pc + a /\
              ~(word(pc + a):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(pc + a):int64) = pc + a` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_HSL_CH_CONT_SUB = prove
 (`!(a:int64) k n m (b:int64#num).
     k + n <= m /\ contained (a,m) b
     ==> contained (word_add a (word k),n) b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `contained (word_add (a:int64) (word k),n) (a,m)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[CONTAINED_TRIVIAL]; ALL_TAC] THEN
    REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN STRIP_TAC THEN
    SUBGOAL_THEN `word_sub (word_add (a:int64) (word k)) a = word k`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word k)`; `n:num`; `a:int64`; `m:num`;
                 `FST(b:int64#num)`; `SND(b:int64#num)`] CONTAINED_TRANS) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_B11_C3_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_B11_DEFS THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  S2N_HSL_CH_SUITE_LIST_FACT THEN S2N_HSL_CH_SUITE_I THEN
  REWRITE_TAC[S2N_HSL_CH_EFFV_W0; s2n_sca_kex_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;
let S2N_HSL_CH_B11_C3 =
  prove(s2n_hsl_ch_conj_stmt "B11" 3, S2N_HSL_CH_B11_C3_TAC);;

let S2N_HSL_CH_B11_C4_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_B11_DEFS THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  S2N_HSL_CH_SUITE_LIST_FACT THEN S2N_HSL_CH_SUITE_I THEN
  REWRITE_TAC[S2N_HSL_CH_EFFV_W0; s2n_sca_kex_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(DISJ_CASES_THEN (fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_disj(concl th) &&
    free_in `word (pc + 1022696):int64` (concl th))) THEN
  MATCH_MP_TAC S2N_HSL_CH_STATIC_ADDR THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];;
let S2N_HSL_CH_B11_C4 =
  prove(s2n_hsl_ch_conj_stmt "B11" 4, S2N_HSL_CH_B11_C4_TAC);;

let S2N_HSL_CH_B11_C5_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_B11_DEFS THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  S2N_HSL_CH_SUITE_LIST_FACT THEN S2N_HSL_CH_SUITE_I THEN
  REWRITE_TAC[S2N_HSL_CH_EFF_W0] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `EX (\t. (cs:num->int64) i = word (pc + FST t))
                      s2n_static_suites_gcc13_O2`
    then X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC
           (MATCH_MP S2N_HSL_CH_SUITE_ADDR th)
    else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `a:num`] S2N_HSL_CH_DATA_ADDR_VAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `a + 104 <= 1221912` THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `a + 104 <= 1221912` THEN
  UNDISCH_TAC `pc + 1016080 + 205832 <= 2 EXP 64` THEN ARITH_TAC;;
let S2N_HSL_CH_B11_C5 =
  prove(s2n_hsl_ch_conj_stmt "B11" 5, S2N_HSL_CH_B11_C5_TAC);;

(* the data regions of the policy, and what s2n_pol_static says of the      *)
(* first three (the policy, the cipher preferences, the array of suites)    *)
let S2N_HSL_CH_C2_PREFIX : tactic =
  S2N_HSL_CH_START (s2n_srv_env :: S2N_HSL_CH_B11_DEFS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_pol_data_regions conn s =
      APPEND [((if (override:int64) = word 0 then (cpolicy:int64)
                else override), 72);
              (cp:int64, 24); (suites:int64, 8 * val (ncs:int16))]
        (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc)
                (s2n_pol_suite_list conn s) ([]:(int64#num)list))`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_data_regions; s2n_pol_cp; s2n_policy_of; LET_DEF;
                LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (fun (asl,w) ->
     let fc = s2n_hsl_ch_find_c asl in
     let dr = fc `s2n_pol_data_regions conn s =
      APPEND [((if (override:int64) = word 0 then (cpolicy:int64)
                else override), 72);
              (cp:int64, 24); (suites:int64, 8 * val (ncs:int16))]
        (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc)
                (s2n_pol_suite_list conn s) ([]:(int64#num)list))` in
     let ps = CONJUNCT2 (REWRITE_RULE[s2n_pol_static]
                           (fc `s2n_pol_static pc conn s`)) in
     let ps' = CONJUNCT1(REWRITE_RULE[dr; ALL_APPEND; ALL] ps) in
     let ps'' = CONV_RULE(DEPTH_CONV NUM_EQ_CONV) ps' in
     ASSUME_TAC (REWRITE_RULE[] ps'') (asl,w));;

let s2n_hsl_ch_c2_ps asl =
  snd(find (fun (_,th) ->
    let c = concl th in
    is_conj c && free_in `suites:int64` c && free_in `cp:int64` c) asl);;

let S2N_HSL_CH_C2P1_TAC =
  S2N_HSL_CH_C2_PREFIX THEN
  REWRITE_TAC[S2N_CHV2_STATICD] THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_SUB THEN EXISTS_TAC `72` THEN
  CONJ_TAC THENL
   [ARITH_TAC;
    (fun (asl,w) ->
       ACCEPT_TAC (CONJUNCT2(CONJUNCT1(s2n_hsl_ch_c2_ps asl))) (asl,w))];;

let S2N_HSL_CH_C2P2_TAC =
  S2N_HSL_CH_C2_PREFIX THEN
  REWRITE_TAC[S2N_CHV2_STATICD] THEN
  (fun (asl,w) ->
     ACCEPT_TAC (CONJUNCT2(CONJUNCT1(CONJUNCT2(s2n_hsl_ch_c2_ps asl))))
       (asl,w));;

let S2N_HSL_CH_C2P3_TAC =
  S2N_HSL_CH_C2_PREFIX THEN
  REWRITE_TAC[S2N_CHV2_STATICD] THEN
  (fun (asl,w) ->
     let c3 = CONJUNCT2(CONJUNCT2(s2n_hsl_ch_c2_ps asl)) in
     (DISJ_CASES_THEN2
        (fun th -> REWRITE_TAC[th; CONTAINED_TRIVIAL])
        (fun th -> ACCEPT_TAC (CONJUNCT2 th)) c3) (asl,w));;

let S2N_HSL_CH_B11_C2P1 = prove(s2n_hsl_ch_c2_stmt 1, S2N_HSL_CH_C2P1_TAC);;
let S2N_HSL_CH_B11_C2P2 = prove(s2n_hsl_ch_c2_stmt 2, S2N_HSL_CH_C2P2_TAC);;
let S2N_HSL_CH_B11_C2P3 = prove(s2n_hsl_ch_c2_stmt 3, S2N_HSL_CH_C2P3_TAC);;

let S2N_HSL_CH_SUITE_ADDR2 = prove
 (`!pc (c:int64).
     EX (\t. c = word (pc + FST t)) s2n_static_suites_gcc13_O2
     ==> ?t. MEM t s2n_static_suites_gcc13_O2 /\
             c = word (pc + FST t) /\
             1016080 <= FST t /\ FST t + 104 <= 1221912`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:num#num#num#num#num` THEN
  MP_TAC(SPEC `t:num#num#num#num#num`
          (REWRITE_RULE[GSYM ALL_MEM] S2N_HSL_CH_SUITES_RANGE)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the static suites list instance of the ALL of the invariant *)
let S2N_HSL_CH_ALL_AT = prove
 (`!(P:A->bool) l t. ALL P l /\ MEM t l ==> P t`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_HSL_CH_STATICD_ADDR = prove
 (`!pc off k.
     1016080 <= off /\ off + k <= 1221912 /\
     pc + 1016080 + 205832 <= 2 EXP 64
     ==> S2N_CHV2_STATICD pc (word(pc + off),k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `off:num`; `k:num`] S2N_HSL_CH_STATICD_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `pc + 1016080 + 205832 <= 2 EXP 64` THEN
    ARITH_TAC;
    REWRITE_TAC[]]);;

let S2N_HSL_CH_C2P4_TAC =
  S2N_HSL_CH_START (s2n_srv_env :: s2n_lib_init :: S2N_HSL_CH_B11_DEFS) THEN
  STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  S2N_HSL_CH_SUITE_LIST_FACT THEN S2N_HSL_CH_SUITE_I THEN
  REWRITE_TAC[S2N_HSL_CH_EFF_W0; S2N_HSL_CH_EFFV_W0; s2n_sca_kex_gcc13_O2;
              s2n_sca_ra_gcc13_O2] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `EX (\t. (cs:num->int64) i = word (pc + FST t))
                      s2n_static_suites_gcc13_O2`
    then X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC
           (MATCH_MP S2N_HSL_CH_SUITE_ADDR2 th)
    else NO_TAC) THEN
  (fun (asl,w) ->
     let fc = s2n_hsl_ch_find_c asl in
     let h = fc `(cs:num->int64) i =
                 word (pc + FST (t:num#num#num#num#num))` in
     let f5 = fc `word (s2n_sca_field_gcc13_O2 ((csv:num->num) i) 32 8):int64 =
        read (memory :> bytes64 (word_add ((cs:num->int64) i) (word 32))) s` in
     let f6 = fc `word (s2n_sca_field_gcc13_O2 ((csv:num->num) i) 48 8):int64 =
        read (memory :> bytes64 (word_add ((cs:num->int64) i) (word 48))) s` in
     let f7 = fc `read (memory :> bytes64
        (word_add ((cs:num->int64) i) (word 32))) s = word (pc + 1030408) \/
        read (memory :> bytes64 (word_add ((cs:num->int64) i) (word 32))) s =
        word (pc + 1022696)` in
     let mt = fc `MEM (t:num#num#num#num#num) s2n_static_suites_gcc13_O2` in
     let ras = snd(find (fun (_,th) -> let c = concl th in
                  is_comb c &&
                  (try fst(dest_const(rator(rator c))) = "ALL"
                   with _ -> false) &&
                  free_in `s2n_static_ras_gcc13_O2` c) asl) in
     let inst = BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_AT (CONJ ras mt)) in
     let f7' = REWRITE_RULE[h] f7 in
     (REWRITE_TAC[f5; f6; h] THEN REPEAT CONJ_TAC THENL
       [(* ~(cs i = 0) twice *)
        MP_TAC(SPECL [`pc:num`; `FST(t:num#num#num#num#num)`]
                     S2N_HSL_CH_DATA_ADDR_VAL) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            UNDISCH_TAC `FST(t:num#num#num#num#num) + 104 <= 1221912` THEN
            ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        MP_TAC(SPECL [`pc:num`; `FST(t:num#num#num#num#num)`]
                     S2N_HSL_CH_DATA_ADDR_VAL) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            UNDISCH_TAC `FST(t:num#num#num#num#num) + 104 <= 1221912` THEN
            ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        MATCH_MP_TAC S2N_HSL_CH_STATICD_ADDR THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_HSL_CH_STATICD_ADDR THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        (* the key exchange *)
        DISCH_TAC THEN
        DISJ_CASES_THEN (fun th -> REWRITE_TAC[th]) f7' THEN
        REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
        MATCH_MP_TAC S2N_HSL_CH_STATICD_ADDR THEN
        REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
        (* the record algorithm *)
        REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
        DISJ_CASES_THEN2
          (fun th -> DISCH_THEN(fun n -> CONTR_TAC(MP (NOT_ELIM n) th)))
          (fun th -> DISCH_THEN(fun _ ->
             X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC
               (MATCH_MP S2N_HSL_CH_RA_ADDR th) THEN
             ASM_REWRITE_TAC[] THEN
             MATCH_MP_TAC S2N_HSL_CH_STATICD_ADDR THEN
             REPEAT CONJ_TAC THENL
              [FIRST_ASSUM ACCEPT_TAC;
               UNDISCH_TAC `a + 24 <= 1221912` THEN ARITH_TAC;
               FIRST_ASSUM ACCEPT_TAC]))
          inst]) (asl,w));;

let S2N_HSL_CH_ALLCS_IN_SUITES = prove
 (`!i. i < 36
       ==> EX (\t. FST t = SND(EL i s2n_all_cipher_suites_gcc13_O2))
              s2n_static_suites_gcc13_O2`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SND] THEN
  REWRITE_TAC[s2n_static_suites_gcc13_O2; EX; FST] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_C2P5_TAC =
  S2N_HSL_CH_START (s2n_srv_env :: s2n_lib_init :: S2N_HSL_CH_B11_DEFS) THEN
  STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  (fun (asl,w) ->
     let fc = s2n_hsl_ch_find_c asl in
     let lt = fc `i < 36` in
     let gh = snd(find (fun (_,th) ->
        let c = concl th in
        is_forall c &&
        (let v,b = dest_forall c in
         is_imp b && is_eq(snd(dest_imp b)) &&
         rand(snd(dest_imp b)) = mk_comb(`rafn:num->int64`,v))) asl) in
     let rx = MP (SPEC `i:num` gh) lt in
     let ec = MP (SPEC `i:num` S2N_HSL_CH_ALLCS_IN_SUITES) lt in
     let ras = snd(find (fun (_,th) -> let c = concl th in
                  is_comb c &&
                  (try fst(dest_const(rator(rator c))) = "ALL"
                   with _ -> false) &&
                  free_in `s2n_static_ras_gcc13_O2` c) asl) in
     (X_CHOOSE_THEN `t:num#num#num#num#num` STRIP_ASSUME_TAC
        (REWRITE_RULE[GSYM EX_MEM] ec) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
      (fun (asl2,w2) ->
         let fc2 = s2n_hsl_ch_find_c asl2 in
         let mt = fc2 `MEM (t:num#num#num#num#num)
                          s2n_static_suites_gcc13_O2` in
         let ft = fc2 `FST(t:num#num#num#num#num) =
                       SND(EL i s2n_all_cipher_suites_gcc13_O2)` in
         let inst = REWRITE_RULE[ft]
                      (BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_AT (CONJ ras mt))) in
         (REWRITE_TAC[GSYM rx] THEN
          REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
          DISJ_CASES_THEN2
            (fun th ->
               FIRST_ASSUM(fun nz ->
                 if concl nz = `~((rafn:num->int64) i = word 0)`
                 then CONTR_TAC(MP (NOT_ELIM nz) (TRANS (SYM rx) th))
                 else NO_TAC))
            (fun th ->
               X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC
                 (MATCH_MP S2N_HSL_CH_RA_ADDR th) THEN
               ASM_REWRITE_TAC[] THEN
               MATCH_MP_TAC S2N_HSL_CH_STATICD_ADDR THEN
               REPEAT CONJ_TAC THENL
                [FIRST_ASSUM ACCEPT_TAC;
                 UNDISCH_TAC `a + 24 <= 1221912` THEN ARITH_TAC;
                 FIRST_ASSUM ACCEPT_TAC])
            inst) (asl2,w2))) (asl,w));;

let S2N_HSL_CH_RESOLVE_ECCP : tactic =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),p),_) when p = `~((eccp:int64) = word 0)` ->
        MP th (ASSUME p)
    | _ -> th);;

let S2N_HSL_CH_POLREG_DEFS =
  [s2n_pol_regions; s2n_pol_cp; s2n_pol_sp; s2n_pol_ep; s2n_pol_gp;
   s2n_policy_of; s2n_pol_suite_list; s2n_pol_scheme_list; s2n_pol_curve_list;
   LET_DEF; LET_END_DEF; MEM_APPEND; MEM];;

let S2N_HSL_CH_C1_PREFIX : tactic =
  S2N_HSL_CH_START (s2n_srv_env :: s2n_lib_init :: S2N_HSL_CH_B11_DEFS) THEN
  STRIP_TAC THEN S2N_HSL_CH_RESOLVE_ECCP THEN
  SUBGOAL_THEN `MEM ((eccp:int64),16) (s2n_pol_regions conn s)`
  ASSUME_TAC THENL
   [REWRITE_TAC S2N_HSL_CH_POLREG_DEFS THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((ecurves:int64),8 * val (ecnt:byte))
                    (s2n_pol_regions conn s)` ASSUME_TAC THENL
   [REWRITE_TAC S2N_HSL_CH_POLREG_DEFS THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];
    ALL_TAC];;

(* the static fact of a region of the policy that the invariant gives *)
let s2n_hsl_ch_pol_region_at (r:term) asl =
  let fc = s2n_hsl_ch_find_c asl in
  let ps = CONJUNCT1(REWRITE_RULE[s2n_pol_static]
             (fc `s2n_pol_static pc conn s`)) in
  let mem = fc (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,r),
                        `s2n_pol_regions conn s`)) in
  let at = BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_AT (CONJ ps mem)) in
  CONV_RULE(DEPTH_CONV NUM_EQ_CONV) (REWRITE_RULE[FST; SND] at);;

let S2N_HSL_CH_C1P1_TAC =
  S2N_HSL_CH_C1_PREFIX THEN
  (fun (asl,w) ->
     let at = REWRITE_RULE[]
                (s2n_hsl_ch_pol_region_at `(eccp:int64),16` asl) in
     (REWRITE_TAC[S2N_CHV2_STATIC] THEN ACCEPT_TAC (CONJUNCT2 at)) (asl,w));;

let S2N_HSL_CH_C1P2_TAC =
  S2N_HSL_CH_C1_PREFIX THEN
  (fun (asl,w) ->
     let at = s2n_hsl_ch_pol_region_at
                `(ecurves:int64),8 * val (ecnt:byte)` asl in
     (REWRITE_TAC[S2N_CHV2_STATIC] THEN
      DISJ_CASES_THEN2
        (fun th -> REWRITE_TAC[th; CONTAINED_TRIVIAL; EX])
        (fun th -> ACCEPT_TAC (CONJUNCT2 th)) at) (asl,w));;

let S2N_HSL_CH_B11_C1P1 = prove(s2n_hsl_ch_c1_stmt 1, S2N_HSL_CH_C1P1_TAC);;
let S2N_HSL_CH_B11_C1P2 = prove(s2n_hsl_ch_c1_stmt 2, S2N_HSL_CH_C1P2_TAC);;

let S2N_HSL_CH_C1P3_TAC =
  S2N_HSL_CH_START (s2n_srv_env :: s2n_lib_init :: S2N_HSL_CH_B11_DEFS) THEN
  STRIP_TAC THEN S2N_HSL_CH_RESOLVE_ECCP THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_pol_curve_list conn s =
                s2n_pol_arr ecurves (val (ecnt:byte)) s` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_curve_list; s2n_pol_ep; s2n_policy_of; LET_DEF;
                LET_END_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (fun (asl,w) ->
     let fc = s2n_hsl_ch_find_c asl in
     let cl = fc `s2n_pol_curve_list conn s =
                  s2n_pol_arr ecurves (val (ecnt:byte)) s` in
     let nr = CONJUNCT2(CONJUNCT2(REWRITE_RULE[s2n_pol_closed; cl]
                (fc `s2n_pol_closed pc conn s`))) in
     let lt = fc `i < val (ecnt:byte)` in
     let al = BETA_RULE(MATCH_MP S2N_HSL_CH_ALL_ARR_EL (CONJ nr lt)) in
     let gh = snd(find (fun (_,th) ->
                let c = concl th in
                is_conj c && free_in `ecv:num->int64` c &&
                free_in `eids:num->int16` c) asl) in
     let eq = CONJUNCT1(MP (SPEC `i:num` (CONJUNCT2(CONJUNCT2 gh))) lt) in
     let al' = REWRITE_RULE[eq] al in
     (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC
        (MATCH_MP S2N_HSL_CH_CURVE_ADDR al') THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HSL_CH_STATIC_ADDR THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `a + 24 <= 1221912` THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC]) (asl,w));;

let S2N_HSL_CH_B11_C1P3 = prove(s2n_hsl_ch_c1_stmt 3, S2N_HSL_CH_C1P3_TAC);;

let S2N_HSL_CH_B11_C6_TAC =
  S2N_HSL_CH_START (s2n_srv_env :: S2N_HSL_CH_B11_DEFS) THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at (map (fun j -> 1067312 + 8 * j) (0--35))) THEN
  RULE_ASSUM_TAC s2n_hsl_ch_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC
                                      NUM_MULT_CONV))) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[SND] THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B11_C6 =
  prove(s2n_hsl_ch_conj_stmt "B11" 6, S2N_HSL_CH_B11_C6_TAC);;

let S2N_HSL_CH_BYTES16_NUM = prove
 (`!(a:int64) (w:int16) s.
     read (memory :> bytes16 a) s = w
     ==> read (memory :> bytes(a,2)) s = val w`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_BYTES16_LIST = prove
 (`!(a:int64) (w:int16) s.
     read (memory :> bytes16 a) s = w
     ==> read (memory :> bytelist(a,2)) s =
         [word(val w MOD 256):byte; word((val w DIV 256) MOD 256)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `w:int16`; `s:armstate`]
              S2N_HSL_CH_BYTES16_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  REWRITE_TAC[num_of_bytelist; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `w:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_MOD_REFL; ARITH_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (w:int16) DIV 256 < 256` ASSUME_TAC THENL
   [UNDISCH_TAC `val (w:int16) < 65536` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val (w:int16) DIV 256) MOD 256 = val w DIV 256`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARITH_TAC);;

let S2N_HSL_CH_TLS_U16_LIST = prove
 (`!(v:int16). tls_u16 v = [word((val v DIV 256) MOD 256):byte;
                            word(val v MOD 256)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE; APPEND]);;

(* the table of the static suites: the bytes of the iana values as lists *)
let s2n_hsl_ch_u16_conv =
  DEPTH_CONV(WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV);;

let s2n_hsl_ch_iana_fact (th:thm) : thm option =
  match concl th with
    Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytes16",_),_))),_)),
          Comb(Const("word",_),_)) ->
      (try Some(CONV_RULE s2n_hsl_ch_u16_conv
                  (MATCH_MP S2N_HSL_CH_BYTES16_LIST th))
       with Failure _ -> None)
  | _ -> None;;

let S2N_HSL_CH_B11_C7_TAC =
  S2N_HSL_CH_START (s2n_srv_env :: S2N_HSL_CH_B11_DEFS) THEN
  (fun (asl,w) ->
     let tab = snd(find (fun (_,th) -> concl th = `s2n_lib_static_tab pc s`)
                       asl) in
     let tab1 = CONJUNCT1(REWRITE_RULE[s2n_lib_static_tab] tab) in
     let tab' = REWRITE_RULE[s2n_static_suites_gcc13_O2; ALL] tab1 in
     let facts = CONJUNCTS(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC
                                                 NUM_MULT_CONV)) tab') in
     let facts = map (REWRITE_RULE[GSYM WORD_ADD]) facts in
     let facts = map (CONV_RULE(DEPTH_CONV(NUM_ADD_CONV))) facts in
     let lists = mapfilter (fun th ->
        match s2n_hsl_ch_iana_fact th with Some t -> t | None -> fail())
       facts in
     MAP_EVERY ASSUME_TAC lists (asl,w)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[FST; SND; S2N_HSL_CH_TLS_U16_LIST] THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV ORELSEC
                      WORD_NUM_RED_CONV)) THEN
  CONV_TAC s2n_hsl_ch_u16_conv THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B11_C7 =
  prove(s2n_hsl_ch_conj_stmt "B11" 7, S2N_HSL_CH_B11_C7_TAC);;


let S2N_HSL_CH_B11_C2P4 = prove(s2n_hsl_ch_c2_stmt 4, S2N_HSL_CH_C2P4_TAC);;
let S2N_HSL_CH_B11_C2P5 = prove(s2n_hsl_ch_c2_stmt 5, S2N_HSL_CH_C2P5_TAC);;

(* the conjuncts 1 and 2 from their parts *)
let s2n_hsl_ch_combine_tac (parts:thm list) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun h ->
    DISCH_THEN(fun p ->
      ACCEPT_TAC(end_itlist CONJ
        (map (fun th -> MP (MP (SPEC_ALL th) h) p) parts))));;

let S2N_HSL_CH_B11_C1 =
  prove(s2n_hsl_ch_conj_stmt "B11" 1,
        s2n_hsl_ch_combine_tac
         [S2N_HSL_CH_B11_C1P1; S2N_HSL_CH_B11_C1P2; S2N_HSL_CH_B11_C1P3]);;

let S2N_HSL_CH_B11_C2 =
  prove(s2n_hsl_ch_conj_stmt "B11" 2,
        s2n_hsl_ch_combine_tac
         [S2N_HSL_CH_B11_C2P1; S2N_HSL_CH_B11_C2P2; S2N_HSL_CH_B11_C2P3;
          S2N_HSL_CH_B11_C2P4; S2N_HSL_CH_B11_C2P5]);;

let S2N_HSL_CH_B11_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun h ->
    ACCEPT_TAC(end_itlist CONJ
      (map (fun th -> MP (SPEC_ALL th) h)
           [S2N_HSL_CH_B11_C1; S2N_HSL_CH_B11_C2; S2N_HSL_CH_B11_C3;
            S2N_HSL_CH_B11_C4; S2N_HSL_CH_B11_C5; S2N_HSL_CH_B11_C6;
            S2N_HSL_CH_B11_C7])));;

(* ------------------------------------------------------------------------- *)
(* B09: the domain-name map of the configuration and the lookup of a name.   *)
(* The conjuncts: the contract of the lookup (the map is a hash table that   *)
(* the lookup of the image is stated for, with its pieces in blocks of the   *)
(* allocator: C1 at the window 4096 from the digest contracts of the small   *)
(* class of the environment (the window 3072), by the monotonicity in the    *)
(* window (S2N_SKM2_*, to 4096 - 352) and the proved contract of the lookup),*)
(* the representation (C2, C5: the                                           *)
(* hypothesis MAPG), the values of the entries (C3: 32 bytes apart from the *)
(* connection, from the foreign footprint of s2n_int_heap; C4: the four     *)
(* pointers of a value are NULL or the default certificates, from the map    *)
(* part of s2n_cfg_ok).                                                      *)
(* ------------------------------------------------------------------------- *)

(* EXISTS_TAC with the variable of the goal of that name (the type of a     *)
(* quotation would be a fresh variable)                                      *)
let S2N_HSL_CH_EXISTS_VAR (name:string) : tactic =
  fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let v = find (fun v -> fst(dest_var v) = name)
                 (frees(list_mk_conj tms)) in
    EXISTS_TAC v (asl,w);;

let S2N_HSL_CH_FPMAP_MEM = prove
 (`!(tbl:int64) n i (s:armstate).
     i < n /\
     ~(read (memory :> bytes32 (word_add (word_add tbl (word (48 * i)))
          (word (s2n_map_entry__key + s2n_blob__size)))) s = word 0)
     ==> MEM (read (memory :> bytes64 (word_add (word_add tbl (word (48 * i)))
                   (word s2n_map_entry__key))) s,
              val(read (memory :> bytes32 (word_add (word_add tbl
                   (word (48 * i))) (word (s2n_map_entry__key +
                   s2n_blob__size)))) s))
             (s2n_fp_map_only tbl n s) /\
         MEM (read (memory :> bytes64 (word_add (word_add tbl
                   (word (48 * i))) (word s2n_map_entry__value))) s, 32)
             (s2n_fp_map_only tbl n s)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `i:num` THEN X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[s2n_fp_map_only; s2n_fp_map_entry; LET_DEF; LET_END_DEF;
              MEM_APPEND] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[MEM; COND_CLAUSES];
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_TBL_ADDR = prove
 (`!(tbl:int64) i k. word_add (word_add tbl (word (48 * i))) (word k) =
                     word_add tbl (word (48 * i + k))`,
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let S2N_HSL_CH_MAP_ENTRY = prove
 (`!(map:int64) cap (tbl:int64) (keys:num->byte list) (kp:num->int64)
    (mdata:byte list->int64) (mval:byte list->byte list) (s:armstate) i.
     s2n_map_table_gcc13_O2 map cap tbl keys kp mdata mval s /\ i < cap
     ==> read (memory :> bytes32 (word_add (word_add tbl (word (48 * i)))
           (word (s2n_map_entry__key + s2n_blob__size)))) s =
         word (LENGTH (keys i)) /\
         (~(keys i = [])
          ==> read (memory :> bytes64 (word_add (word_add tbl (word (48 * i)))
                (word s2n_map_entry__key))) s = kp i /\
              read (memory :> bytes64 (word_add (word_add tbl (word (48 * i)))
                (word s2n_map_entry__value))) s = mdata (keys i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_map_table_gcc13_O2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_HSL_CH_TBL_ADDR; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_HSL_CH_LEN_NZ = prove
 (`!(l:byte list). ~(l = []) /\ LENGTH l < 2 EXP 32
     ==> ~(word (LENGTH l):int32 = word 0) /\
         val(word (LENGTH l):int32) = LENGTH l`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word (LENGTH (l:byte list)):int32) = LENGTH l`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  ASM_REWRITE_TAC[VAL_WORD_0; LENGTH_EQ_NIL]);;

let S2N_HSL_CH_MAP_VAL_FP = prove
 (`!(H:num->byte list->byte list) (map:int64) cap (tbl:int64)
    (keys:num->byte list) (kp:num->int64) mfound
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num) (s:armstate) k.
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\ mfound k
     ==> MEM (mdata k,32) (s2n_fp_map_only tbl cap s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_map_regs_gcc13_O2")) THEN
  REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:byte list` o
    check (fun th -> is_forall(concl th) &&
      is_eq(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`map:int64`; `cap:num`; `tbl:int64`; `keys:num->byte list`;
                 `kp:num->int64`; `mdata:byte list->int64`;
                 `mval:byte list->byte list`; `s:armstate`; `i:num`]
                S2N_HSL_CH_MAP_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tbl:int64`; `cap:num`; `i:num`; `s:armstate`]
                S2N_HSL_CH_FPMAP_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) then
    MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `keys (i:num):byte list` S2N_HSL_CH_LEN_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CFGOK_MAP = prove
 (`!(conn:int64) (s:armstate) (config:int64) (map:int64) (tbl:int64) cap.
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     ~(map = word 0) /\
     read (memory :> bytes64 (word_add map (word s2n_map__table))) s = tbl /\
     val(read (memory :> bytes32 (word_add map (word s2n_map__capacity)))
       s) = cap
     ==> !r. MEM r (APPEND [map,24; tbl,48 * cap]
                           (s2n_fp_map_only tbl cap s))
             ==> MEM r (s2n_fp_cfg_ok conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[s2n_fp_cfg_ok; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[MEM_APPEND; COND_CLAUSES; MEM] THEN
  MESON_TAC[]);;

let S2N_HSL_CH_FOREIGN_CFGOK = prove
 (`!(cfg:tls_cfg) (conn:int64) ms (s:armstate) r.
     MEM r (s2n_fp_cfg_ok conn s) ==> MEM r (s2n_fp_foreign cfg conn ms s)`,
  REWRITE_TAC[s2n_fp_foreign; MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HSL_CH_NOV_SUB = prove
 (`!(r:int64#num) (r':int64#num) (b:int64#num).
     contained r r' /\ nonoverlapping r' b ==> nonoverlapping r b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(r':int64#num)`; `SND(r':int64#num)`;
                 `FST(b:int64#num)`; `SND(b:int64#num)`;
                 `FST(r:int64#num)`; `SND(r:int64#num)`;
                 `FST(b:int64#num)`; `SND(b:int64#num)`]
                NONOVERLAPPING_SUBREGIONS) THEN
  REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_INT_HEAP_FOREIGN = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                                    word(pc + libs2n_data),libs2n_data_size]
                  \/ (EX (contained r) (live h) /\
                      ALL (nonoverlapping r) (s2n_owned conn s)))
             (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_INT_HEAP_MAPAPART = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate) (config:int64) (map:int64) (tbl:int64) cap.
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     ~(map = word 0) /\
     read (memory :> bytes64 (word_add map (word s2n_map__table))) s = tbl /\
     val(read (memory :> bytes32 (word_add map (word s2n_map__capacity)))
       s) = cap
     ==> ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
             (APPEND [map,24; tbl,48 * cap] (s2n_fp_map_only tbl cap s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_heap")) THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = v)))
    [`config:int64`; `map:int64`; `tbl:int64`; `cap:num`] THEN
  FIRST_X_ASSUM(fun nc ->
    if is_neg(concl nc) then
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "s2n_fp_certs")) (concl th))) THEN
      REWRITE_TAC[nc; COND_CLAUSES; ALL_APPEND] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ALL_APPEND]
    else NO_TAC));;

let S2N_HSL_CH_ALL_MEM_P = prove
 (`!(P:A->bool) x l. ALL P l /\ MEM x l ==> P x`,
  MESON_TAC[ALL_MEM]);;

let S2N_HSL_CH_LIVE_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (p:int64) (n:num) (X:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ ALL (nonoverlapping X) regions
     ==> nonoverlapping X (p,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`;
                 `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                 `free:H->int64->H`; `h:H`; `s:armstate`; `p:int64`; `n:num`]
                S2N_HSL_CH_LIVE_EX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`X:int64#num`; `(p:int64,n:num)`;
                 `regions:(int64#num)list`] S2N_HSL_CH_ALL_EX_NOV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_FP_NOV_CONN = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate) regions align (heap_repr:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64) el
    (ka:int64) kl (io:int64) iol (eloc:int64) (r:int64#num).
     s2n_int_heap pc cfg conn live h ms s /\
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (conn,s2n_connection_size) (live h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     MEM r (s2n_fp_foreign cfg conn ms s)
     ==> nonoverlapping r (conn,s2n_connection_size)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_INT_HEAP_FOREIGN o
    check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_heap")) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_ALL_MEM_P
    (CONJ th (ASSUME
      `MEM (r:int64#num) (s2n_fp_foreign cfg conn ms s)`)))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[EX] THEN
  SUBGOAL_THEN `!X:int64#num. ALL (nonoverlapping X) regions
                  ==> nonoverlapping X (conn,s2n_connection_size)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HSL_CH_LIVE_APART THEN
    MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `h:H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_apart_fixed")) THEN
  REWRITE_TAC[s2n_srv_apart_fixed; ALLPAIRS; ALL] THEN
  STRIP_TAC THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_NOV_SUB THEN EXISTS_TAC `(word 0:int64,4096)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HSL_CH_NOV_SUB THEN EXISTS_TAC
      `(word pc:int64,libs2n_size)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HSL_CH_NOV_SUB THEN EXISTS_TAC
      `(word(pc + libs2n_data):int64,libs2n_data_size)` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "s2n_owned"))
          (concl th) && is_forall(concl th) = false)) THEN
    REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; ALL] THEN
    MESON_TAC[]]);;

let S2N_HSL_CH_BYTE_STEP = prove
 (`!(h:byte) (x:num) (e:num).
     (val h + 256 * x) DIV (256 * e) = x DIV e /\
     (val h + 256 * x) MOD (256 * e) = val h + 256 * (x MOD e)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN DISCH_TAC THEN
  ASM_CASES_TAC `e = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIV_0; MOD_0] THEN
    REWRITE_TAC[DIV_ZERO; MOD_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(256 * e = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:num`; `e:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `q = x DIV e` THEN ABBREV_TAC `r = x MOD e` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(h:byte) + 256 * r` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `r < e` THEN UNDISCH_TAC `val(h:byte) < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `r < e` THEN UNDISCH_TAC `val(h:byte) < 256` THEN ARITH_TAC);;

let S2N_HSL_CH_EXP8 = prove
 (`!k. 2 EXP (8 * SUC k) = 256 * 2 EXP (8 * k)`,
  GEN_TAC THEN REWRITE_TAC[MULT_SUC; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_NBL_SUB = prove
 (`!(l:byte list) m n.
     num_of_bytelist (SUB_LIST (m,n) l) =
     (num_of_bytelist l DIV 2 EXP (8 * m)) MOD 2 EXP (8 * n)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist] THEN
    REPEAT GEN_TAC THEN
    SIMP_TAC[DIV_0; MOD_0; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN X_GEN_TAC `n:num` THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THENL
   [STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
     [REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; MULT_0; EXP; MOD_1];
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n':num`]) THEN
      REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; MULT_0; EXP; DIV_1;
                  S2N_HSL_CH_EXP8; S2N_HSL_CH_BYTE_STEP] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; S2N_HSL_CH_EXP8;
                S2N_HSL_CH_BYTE_STEP] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':num`; `n:num`]) THEN
    REWRITE_TAC[]]);;

let S2N_HSL_CH_WORD_MOD64 = prove
 (`!n. word (n MOD 2 EXP 64):int64 = word n`,
  GEN_TAC THEN MP_TAC(INST_TYPE [`:64`,`:N`] (SPEC `n:num` WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_64]);;

let S2N_HSL_CH_BL_PTR = prove
 (`!(a:int64) (l:byte list) t (s:armstate).
     read (memory :> bytelist(a,LENGTH l)) s = l /\ 8 * t + 8 <= LENGTH l
     ==> read (memory :> bytes64 (word_add a (word (8 * t)))) s =
         S2N_CHV2_MAPPTR l t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `LENGTH (l:byte list)`; `num_of_bytelist l`;
                 `8 * t`; `s:armstate`] S2N_HSL_CH_READ64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_CHV2_MAPPTR; S2N_HSL_CH_NBL_SUB] THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`; S2N_HSL_CH_WORD_MOD64]);;

let S2N_HSL_CH_MAPONLY_EL = prove
 (`!(tbl:int64) n (config:int64) (s:armstate) i.
     s2n_map_only tbl n config s /\ i < n
     ==> s2n_map_entry_ok tbl i config s`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT; s2n_map_only] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`config:int64`; `s:armstate`; `i:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_MAP_HDR = prove
 (`!(H:num->byte list->byte list) (map:int64) cap (tbl:int64)
    (keys:num->byte list) (kp:num->int64) mfound
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num) (s:armstate).
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s
     ==> read (memory :> bytes64 (word_add map (word s2n_map__table))) s =
         tbl /\
         val(read (memory :> bytes32 (word_add map (word s2n_map__capacity)))
           s) = cap`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[s2n_map_table_gcc13_O2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_ALL4 = prove
 (`!(P:num->bool). ALL P [0;1;2;3] ==> !j. j < 4 ==> P j`,
  GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL
   [UNDISCH_TAC `j < 4` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let S2N_HSL_CH_MAP_BL = prove
 (`!(map:int64) cap (tbl:int64) (keys:num->byte list) (kp:num->int64)
    (mdata:byte list->int64) (mval:byte list->byte list) (s:armstate) i.
     s2n_map_table_gcc13_O2 map cap tbl keys kp mdata mval s /\ i < cap /\
     ~(keys i = [])
     ==> read (memory :> bytelist (mdata (keys i),LENGTH (mval (keys i)))) s =
         mval (keys i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_map_table_gcc13_O2] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_MAP_PTRS = prove
 (`!(H:num->byte list->byte list) (map:int64) cap (tbl:int64)
    (keys:num->byte list) (kp:num->int64) mfound
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num) (s:armstate) (config:int64) k t.
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
     s2n_map_only tbl cap config s /\ mfound k /\ LENGTH (mval k) = 32 /\
     t < 4
     ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
         S2N_CHV2_MAPPTR (mval k) t =
         read (memory :> bytes64 (word_add config
                 (word (s2n_config__default_certs_by_type + 8 * t)))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_map_regs_gcc13_O2")) THEN
  REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:byte list` o
    check (fun th -> is_forall(concl th) &&
      is_eq(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      concl th = `(keys:num->byte list) i = k`)) THEN
  MP_TAC(ISPECL [`map:int64`; `cap:num`; `tbl:int64`; `keys:num->byte list`;
                 `kp:num->int64`; `mdata:byte list->int64`;
                 `mval:byte list->byte list`; `s:armstate`; `i:num`]
                S2N_HSL_CH_MAP_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th) &&
      is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "LENGTH"))
          (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `(keys:num->byte list) i` S2N_HSL_CH_LEN_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tbl:int64`; `cap:num`; `config:int64`; `s:armstate`;
                `i:num`] S2N_HSL_CH_MAPONLY_EL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_map_entry_ok; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `t:num`
      (MATCH_MP S2N_HSL_CH_ALL4 th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(mdata:byte list->int64) ((keys:num->byte list) (i:num))`;
                `(mval:byte list->byte list) ((keys:num->byte list) (i:num))`;
                `t:num`; `s:armstate`] S2N_HSL_CH_BL_PTR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) =
        "s2n_map_table_gcc13_O2")) THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_MAP_BL
        (CONJ th (CONJ (ASSUME `(i:num) < cap`)
          (ASSUME `~((keys:num->byte list) i = [])`))))) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `t < 4` THEN
      UNDISCH_TAC `LENGTH ((mval:byte list->byte list)
                     ((keys:num->byte list) (i:num))) = 32` THEN ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_CFGOK_MAPONLY = prove
 (`!pc (conn:int64) (s:armstate) (config:int64) (map:int64) (tbl:int64) cap.
     s2n_cfg_ok pc conn s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     ~(map = word 0) /\
     read (memory :> bytes64 (word_add map (word s2n_map__table))) s = tbl /\
     val(read (memory :> bytes32 (word_add map (word s2n_map__capacity)))
       s) = cap
     ==> s2n_map_only tbl cap config s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_cfg_ok")) THEN
  REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = v)))
    [`config:int64`; `map:int64`; `tbl:int64`; `cap:num`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "s2n_map_only")) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_REGS_NN = prove
 (`!(H:num->byte list->byte list) (map:int64) cap (tbl:int64)
    (keys:num->byte list) (kp:num->int64) mfound
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num).
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr
     ==> ~(map = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_MEM_APP_R = prove
 (`!(x:A) l1 l2. MEM x l2 ==> MEM x (APPEND l1 l2)`,
  REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]);;

let S2N_HSL_CH_NOV_SUB2 = prove
 (`!(r:int64#num) (b:int64#num) (b':int64#num).
     contained b b' /\ nonoverlapping r b' ==> nonoverlapping r b`,
  MESON_TAC[S2N_HSL_CH_NOV_SUB; S2N_HSL_CH_NOV_SYM]);;

let S2N_HSL_CH_MAP_NOV = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (map:int64)
    (H:num->byte list->byte list) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mfound:byte list->bool)
    (mdata:byte list->int64)
    (mval:byte list->byte list) (mvr:int64#num->num) (k:byte list).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\ mfound k
     ==> nonoverlapping (mdata k,32) (word_add conn (word 1440),64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (s2n_fp_map_only (tbl:int64) (cap:num) (s:armstate))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_VAL_FP THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `map:int64`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add map (word s2n_map__table)))
                  s = tbl /\
                val(read (memory :> bytes32 (word_add map
                  (word s2n_map__capacity))) s) = cap` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_HDR THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((map:int64) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_REGS_NN THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `cap:num`;
      `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mfound:byte list->bool`; `mdata:byte list->int64`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (s2n_fp_cfg_ok (conn:int64) (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `map:int64`;
      `tbl:int64`; `cap:num`] S2N_HSL_CH_CFGOK_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(mdata:byte list->int64) k,32`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC S2N_HSL_CH_MEM_APP_R THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (s2n_fp_foreign (cfgr:tls_cfg) (conn:int64)
                     (ms:(byte list)list) (s:armstate))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`cfgr:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
      `s:armstate`; `(mdata:byte list->int64) k,32`]
      S2N_HSL_CH_FOREIGN_CFGOK) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping ((mdata:byte list->int64) (k:byte list),32)
                  (conn:int64,(s2n_connection_size:num))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
      `live0:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
      `s:armstate`; `regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
      `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
      `(mdata:byte list->int64) k,32`] S2N_HSL_CH_FP_NOV_CONN) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HSL_CH_NOV_SUB2 THEN
  EXISTS_TAC `(conn:int64,(s2n_connection_size:num))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_SUB THEN
  EXISTS_TAC `(s2n_connection_size:num)` THEN
  REWRITE_TAC[CONTAINED_REFL] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_MAP_DC = prove
 (`!pc (conn:int64) (s:armstate) (config:int64) (map:int64)
    (H:num->byte list->byte list) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mfound:byte list->bool)
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num) (k:byte list) (t:num) (dc:num->int64).
     s2n_cfg_ok pc conn s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
     mfound k /\ LENGTH (mval k) = 32 /\ t < 4 /\
     (!t. t < 4 ==> read (memory :> bytes64 (word_add config
        (word (24 + 8 * t)))) s = dc t)
     ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
         S2N_CHV2_MAPPTR (mval k) t = dc t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add map (word s2n_map__table)))
                  s = tbl /\
                val(read (memory :> bytes32 (word_add map
                  (word s2n_map__capacity))) s) = cap` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_HDR THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((map:int64) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_REGS_NN THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `cap:num`;
      `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mfound:byte list->bool`; `mdata:byte list->int64`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_map_only (tbl:int64) (cap:num) (config:int64)
                  (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `config:int64`;
      `map:int64`; `tbl:int64`; `cap:num`] S2N_HSL_CH_CFGOK_MAPONLY) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`H:num->byte list->byte list`; `map:int64`; `cap:num`;
    `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mfound:byte list->bool`; `mdata:byte list->int64`;
    `mval:byte list->byte list`; `mvr:int64#num->num`; `s:armstate`;
    `config:int64`; `k:byte list`; `t:num`] S2N_HSL_CH_MAP_PTRS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* the conjuncts of the group from the invariant *)

let S2N_HSL_CH_INTRO_NG defs =
  S2N_HSL_CH_INTRO2 defs THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_HSL_CH_RESOLVE_CONN;;

(* the messages argument of the s2n_int_heap fact among the assumptions *)
let s2n_hsl_ch_heap_ms (asl:(string*thm) list) : term =
  let _,th = find (fun (_,th) ->
    match strip_comb(concl th) with
      Const("s2n_int_heap",_),_ -> true | _ -> false) asl in
  el 5 (snd(strip_comb(concl th)));;

(* the digest contracts at the window 4096 - 352 from those of the small    *)
(* class at s2n_skw                                                          *)
let S2N_HSL_CH_SKM2_STEP : tactic =
  FIRST (map (fun lem ->
    MATCH_MP_TAC lem THEN EXISTS_TAC (mk_small_numeral s2n_skw) THEN
    CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC)
   [S2N_SKM2_EVP_MD_CTX_NEW; S2N_SKM2_EVP_DIGESTINIT_EX;
    S2N_SKM2_EVP_MD_CTX_MD; S2N_SKM2_EVP_DIGESTUPDATE;
    S2N_SKM2_EVP_MD_CTX_SIZE; S2N_SKM2_EVP_DIGESTFINAL_EX;
    S2N_SKM2_EVP_DIGESTFINALXOF; S2N_SKM2_EVP_MD_CTX_FREE]);;

let S2N_HSL_CH_B09_C1_TAC =
  S2N_HSL_CH_START [s2n_lib_prims; s2n_lib_small; s2n_lib_digest;
                    s2n_lib_libc; s2n_hash_sizes_law] THEN
  MATCH_MP_TAC(GEN_ALL(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (INST [`3744`,`sk:num`]
          (SPEC_ALL S2N_FCM_LOOKUP_REGS_PAIR_CONTRACT)))) THEN
  REPEAT(FIRST [S2N_HSL_CH_EXISTS_VAR "HL"; S2N_HSL_CH_EXISTS_VAR "mo"]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_HSL_CH_KO_TIES) THEN
         DISCH_THEN ACCEPT_TAC;
         S2N_HSL_CH_SKM2_STEP];;

let S2N_HSL_CH_B09_C2_TAC =
  S2N_HSL_CH_INTRO_NG [] THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B09_C5_TAC =
  S2N_HSL_CH_INTRO_NG [] THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B09_LEN_TAC =
  FIRST_ASSUM(MP_TAC o SPEC `k:byte list` o check (fun th ->
    is_forall(concl th) &&
    (match snd(dest_forall(concl th)) with
       Comb(Comb(Const("==>",_),_),_) -> true | _ -> false) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "LENGTH"))
        (concl th))) THEN
  DISCH_THEN(fun th ->
    ACCEPT_TAC(MP th (ASSUME `(mfound:byte list->bool) (k:byte list)`)));;

let S2N_HSL_CH_B09_C3_TAC =
  S2N_HSL_CH_INTRO_NG [s2n_srv_inv_pend_in; s2n_srv_int_core; s2n_srv_heap;
                       LET_DEF; LET_END_DEF] THEN
  X_GEN_TAC `k:byte list` THEN DISCH_TAC THEN CONJ_TAC THENL
   [S2N_HSL_CH_B09_LEN_TAC;
    fun (asl,w) ->
      (MP_TAC(SPEC_ALL
         (SPEC (s2n_hsl_ch_heap_ms asl) S2N_HSL_CH_MAP_NOV)) THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         DISCH_THEN ACCEPT_TAC]) (asl,w)];;

let S2N_HSL_CH_B09_C4_TAC =
  S2N_HSL_CH_INTRO_NG [s2n_srv_inv_pend_in; s2n_srv_mem_in] THEN
  MAP_EVERY X_GEN_TAC [`k:byte list`; `t:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH ((mval:byte list->byte list) (k:byte list)) = 32`
  ASSUME_TAC THENL [S2N_HSL_CH_B09_LEN_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL S2N_HSL_CH_MAP_DC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC];;

let S2N_HSL_CH_B09_C1 =
  prove(s2n_hsl_ch_conj_stmt "B09" 1, S2N_HSL_CH_B09_C1_TAC);;
let S2N_HSL_CH_B09_C2 =
  prove(s2n_hsl_ch_conj_stmt "B09" 2, S2N_HSL_CH_B09_C2_TAC);;
let S2N_HSL_CH_B09_C3 =
  prove(s2n_hsl_ch_conj_stmt "B09" 3, S2N_HSL_CH_B09_C3_TAC);;
let S2N_HSL_CH_B09_C4 =
  prove(s2n_hsl_ch_conj_stmt "B09" 4, S2N_HSL_CH_B09_C4_TAC);;
let S2N_HSL_CH_B09_C5 =
  prove(s2n_hsl_ch_conj_stmt "B09" 5, S2N_HSL_CH_B09_C5_TAC);;

(* a group lemma from the lemmas of its conjuncts: the antecedent of each   *)
(* is a sub-conjunction of that of the group                                *)
let s2n_hsl_ch_parts_tac (parts:thm list) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun h ->
    let pool = CONJUNCTS h in
    let rec prove_conj tm =
      if is_conj tm then CONJ (prove_conj (lhand tm)) (prove_conj (rand tm))
      else try find (fun th -> aconv (concl th) tm) pool
           with Failure _ -> failwith "s2n_hsl_ch_parts_tac: antecedent" in
    ACCEPT_TAC(end_itlist CONJ
      (map (fun th ->
              let th' = SPEC_ALL th in
              MP th' (prove_conj (fst(dest_imp(concl th'))))) parts)));;

let S2N_HSL_CH_B09_TAC =
  s2n_hsl_ch_parts_tac [S2N_HSL_CH_B09_C1; S2N_HSL_CH_B09_C2;
    S2N_HSL_CH_B09_C3; S2N_HSL_CH_B09_C4; S2N_HSL_CH_B09_C5];;

(* ------------------------------------------------------------------------- *)
(* B08: the regions that the chain reads through pointers (S2N_CHV2_READSET: *)
(* the policy, the cipher suite, the groups, the signature preferences, the  *)
(* default certificates with their chains, the pieces of the domain-name     *)
(* map) and the values of the entries of the map that a lookup finds are     *)
(* foreign (S2N_CHV2_FOREIGN): in the first page, the image or its data, or  *)
(* in a live block other than the connection, the configuration and the      *)
(* stored message, and apart from the first word of the secure crypto        *)
(* parameters (which the chain writes). They come from the foreign          *)
(* footprint of the invariant (s2n_fp_foreign in s2n_int_heap) by            *)
(* containment: S2N_HSL_CH_FOREIGN_OF_FP is the general step. CL1: the       *)
(* policy, the suite and the groups; CL2: the signature preferences; CL3:    *)
(* the default certificates (s2n_certs_rel of the configuration gives each   *)
(* certificate and its chain, s2n_fp_certs their regions); CL4: the pieces   *)
(* of the map (the footprint of the map); the values of the entries (C2).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_ALL_LOS = prove
 (`!(P:A->bool) f n. ALL P (list_of_seq f n) <=> (!i. i < n ==> P (f i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[LT]);;

let S2N_HSL_CH_CONT_EMPTY = prove
 (`!(a:int64) m (b:int64). contained (a,m) (b,0) ==> m = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LT]);;

let S2N_HSL_CH_CONT_NOV_F = prove
 (`!(a:int64) m (b:int64#num).
     contained (a,m) b /\ nonoverlapping (a,m) b ==> m = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(a:int64,m:num)`; `(a:int64,m:num)`; `b:int64#num`]
                S2N_HSL_CH_NOV_SUB2) THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_NOV_SAME]);;

let S2N_HSL_CH_NOT_APART = prove
 (`!(a:int64) m (r0:int64#num) (b:int64#num).
     contained (a,m) r0 /\ contained r0 b /\ nonoverlapping r0 b ==> m = 0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_HSL_CH_CONT_NOV_F THEN EXISTS_TAC `a:int64` THEN
  EXISTS_TAC `b:int64#num` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `m:num`; `FST(r0:int64#num)`;
                   `SND(r0:int64#num)`; `FST(b:int64#num)`;
                   `SND(b:int64#num)`] CONTAINED_TRANS) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_HSL_CH_NOV_SUB THEN EXISTS_TAC `r0:int64#num` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_EX_MEM = prove
 (`!(P:A->bool) l. EX P l <=> (?x. MEM x l /\ P x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_HSL_CH_NOV_AT0 = prove
 (`!n. nonoverlapping (word 0:int64,4096) (word 0,n) ==> n = 0`,
  GEN_TAC THEN REWRITE_TAC[S2N_HSL_CH_NOV_SAME] THEN ARITH_TAC);;

let S2N_HSL_CH_OWNED_APART = prove
 (`!(x:int64#num) (conn:int64) (s:armstate).
     ALL (nonoverlapping x) (s2n_owned conn s)
     ==> nonoverlapping x (conn,s2n_connection_size) /\
         nonoverlapping x
          (read (memory :> bytes64 (word_add conn
             (word s2n_connection__secure))) s,
           if read (memory :> bytes64 (word_add conn
             (word s2n_connection__secure))) s = word 0
           then 0 else s2n_crypto_parameters_size) /\
         nonoverlapping x
          (read (memory :> bytes64 (word_add conn
             (word s2n_connection__client_hello__raw_message__data))) s,
           if read (memory :> bytes64 (word_add conn
             (word s2n_connection__client_hello__raw_message__data))) s =
              word 0
           then 0
           else val(read (memory :> bytes32 (word_add conn
             (word s2n_connection__client_hello__raw_message__size))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; ALL; s2n_fp_blk] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_LIVE_FST_EQ = prove
 (`!(L:(int64#num)list) x y.
     PAIRWISE (\x y. ~(FST x = FST y)) L /\ MEM x L /\ MEM y L /\
     FST x = FST y
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:(int64#num)list`; `x:int64#num`; `y:int64#num`]
                S2N_HSL_CH_DIST_FST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FST(x:int64#num) = FST y /\ SND x = SND y` MP_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[GSYM PAIR_EQ; PAIR]]);;

let s2n_hsl_ch_cdsz_term =
  `word s2n_connection__client_hello__raw_message__size:int64`;;

let S2N_HSL_CH_OWNED_LIVE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s)
     ==> ~(read (memory :> bytes64 (word_add conn
            (word s2n_connection__client_hello__raw_message__data))) s =
           word 0) /\
         ~(val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s) = 0)
         ==> MEM (read (memory :> bytes64 (word_add conn
                   (word s2n_connection__client_hello__raw_message__data))) s,
                  val(read (memory :> bytes32 (word_add conn
                   (word s2n_connection__client_hello__raw_message__size)))
                   s))
                 (live h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; ALL; s2n_fp_blk] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = s2n_hsl_ch_cdsz_term)) (concl th) &&
    is_disj(concl th))) THEN
  ASM_REWRITE_TAC[SND]);;

let S2N_HSL_CH_CONT_EMPTY2 = prove
 (`!(a:int64) m (b:int64#num). contained (a,m) b /\ SND b = 0 ==> m = 0`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[SND] THEN STRIP_TAC THEN
  ASM_MESON_TAC[S2N_HSL_CH_CONT_EMPTY]);;

let S2N_HSL_CH_INT_HEAP_OWNED_LIVE = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_NOX_TAC (x:term) : tactic =
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC x o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    type_of(fst(dest_forall(concl th))) = `:int64#num`)) THEN
  ASM_REWRITE_TAC[FST];;

let S2N_HSL_CH_FOREIGN_OF_FP = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool) (alloc:H->num->int64#H)
    (free:H->int64->H) (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num)
    (io:int64) (iol:num) (eloc:int64) (config:int64) (cdata:int64)
    (sec:int64) (a:int64) (m:num) (a0:int64) (m0:num).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     MEM (a0,m0) (s2n_fp_foreign cfgr conn ms s) /\
     contained (a,m) (a0,m0) /\
     (m0 = 0 \/ nonoverlapping (a0,m0) (config,s2n_config_size))
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (a,m)`,

  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[S2N_CHV2_FOREIGN] THEN
  ASM_CASES_TAC `m = 0` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[EX; CONTAINED_TRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `contained (a:int64,m:num) (a0:int64,m0:num)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
      S2N_HSL_CH_CONT_EMPTY) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (a0:int64,m0:num) (config:int64,
                  (s2n_config_size:num))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> t = `m0:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_INT_HEAP_FOREIGN o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "s2n_int_heap")) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_ALL_MEM_P
    (CONJ th (ASSUME `MEM (a0:int64,m0:num)
               (s2n_fp_foreign cfgr conn ms s)`)))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_HSL_CH_EX_MONO THEN
    EXISTS_TAC `(a0:int64,m0:num)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC o
    REWRITE_RULE[S2N_HSL_CH_EX_MEM] o
    check (fun th -> can (find_term (fun t -> t = `live0:H->(int64#num)list`))
      (concl th) && is_comb(concl th) &&
      (match concl th with
         Comb(Comb(Const("EX",_),_),_) -> true | _ -> false))) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_OWNED_APART o
    check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("s2n_owned",_),_),_))
        -> true
    | _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `PAIRWISE (\(x:int64#num) (y:int64#num). ~(FST x = FST y))
                   ((live0:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`]
      S2N_HSL_CH_LIVE_DIST) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `contained (a:int64,m:num) b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `m:num`; `a0:int64`; `m0:num`;
      `FST(b:int64#num)`; `SND(b:int64#num)`] CONTAINED_TRANS) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (config:int64,(s2n_config_size:num))
                    ((live0:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_INT_HEAP_CONFIG o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "s2n_int_heap")) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,4096))
                    (regions0:(int64#num)list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "s2n_srv_apart_fixed")) THEN
    REWRITE_TAC[s2n_srv_apart_fixed; ALLPAIRS] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `b:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:int64` (X_CHOOSE_THEN `bn:num`
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `!X:int64#num. MEM X ((live0:H->(int64#num)list) (h:H)) /\
                                (bb:int64) = FST X /\
                                nonoverlapping (a0:int64,m0:num) X ==> F`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(live0:H->(int64#num)list) (h:H)`;
                   `(bb:int64,bn:num)`; `X:int64#num`]
                  S2N_HSL_CH_LIVE_FST_EQ) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`a:int64`; `m:num`; `(a0:int64,m0:num)`;
                   `(bb:int64,bn:num)`] S2N_HSL_CH_NOT_APART) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_HSL_CH_EX_MEM] THEN EXISTS_TAC `(bb:int64,bn:num)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MEM_FILTER; S2N_HSEE_CARVES_LIVE; MAP; MEM; FST;
                DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `cdata:int64 = word 0` THENL
       [SUBGOAL_THEN `bn = 0` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`regions0:(int64#num)list`; `align:num`;
            `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
            `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
            `s:armstate`; `bb:int64`; `bn:num`; `(word 0:int64,4096)`]
            S2N_HSL_CH_LIVE_APART) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_NOV_AT0) THEN
          REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `bn = 0`)) THEN
        MP_TAC(ISPECL [`a0:int64`; `m0:num`; `bb:int64`]
                      S2N_HSL_CH_CONT_EMPTY) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `32 <= val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          match fst(strip_comb(concl th)) with
            Const("s2n_int_ch",_) ->
              MP_TAC(MATCH_MP S2N_HSL_CH_INT_CH_CSIZE th)
          | _ -> NO_TAC) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s) = 0)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `32 <= val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s)` THEN
        ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `MEM (cdata:int64,
          val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s))
          ((live0:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          match fst(strip_comb(concl th)) with
            Const("s2n_int_heap",_) ->
              MP_TAC(MATCH_MP S2N_HSL_CH_OWNED_LIVE
                       (MATCH_MP S2N_HSL_CH_INT_HEAP_OWNED_LIVE th))
          | _ -> NO_TAC) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun nc ->
        if concl nc = `~(cdata:int64 = word 0)` then
          FIRST_ASSUM(fun th ->
            if (match concl th with
                  Comb(Comb(Const("nonoverlapping",_),_),
                       Comb(Comb(Const(",",_),c),_)) -> c = `cdata:int64`
                | _ -> false)
            then ASSUME_TAC(REWRITE_RULE[nc] th) else NO_TAC)
        else NO_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(cdata:int64,
          val(read (memory :> bytes32 (word_add conn
            (word s2n_connection__client_hello__raw_message__size))) s))` o
        check (fun th -> is_forall(concl th) &&
          is_imp(snd(dest_forall(concl th))) &&
          type_of(fst(dest_forall(concl th))) = `:int64#num`)) THEN
      ASM_REWRITE_TAC[FST];
      S2N_NOX_TAC `(conn:int64,(s2n_connection_size:num))`;
      S2N_NOX_TAC `(config:int64,(s2n_config_size:num))`];
    ASM_CASES_TAC `sec:int64 = word 0` THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HSL_CH_NOV_SUB2 THEN
      EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN ARITH_TAC;
        ONCE_REWRITE_TAC[S2N_HSL_CH_NOV_SYM] THEN
        MATCH_MP_TAC S2N_HSL_CH_NOV_SUB2 THEN
        EXISTS_TAC `(bb:int64,bn:num)` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`regions0:(int64#num)list`; `align:num`;
          `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
          `s:armstate`; `bb:int64`; `bn:num`; `(word 0:int64,4096)`]
          S2N_HSL_CH_LIVE_APART) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC S2N_HSL_CH_NOV_SUB2 THEN
      EXISTS_TAC `(sec:int64,952)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC S2N_HSL_CH_CONT_PREFIX THEN ARITH_TAC;
        MATCH_MP_TAC S2N_HSL_CH_NOV_SUB THEN
        EXISTS_TAC `(a0:int64,m0:num)` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          match concl th with
            Comb(Comb(Const("nonoverlapping",_),_),
                 Comb(Comb(Const(",",_),sc),_))
              -> sc = `sec:int64` &&
                 can (find_term (fun t -> is_cond t)) (concl th)
          | _ -> false)) THEN
        ASM_REWRITE_TAC[]]]]);;

let S2N_HSL_CH_MAP_FOREIGN = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (map:int64) (cdata:int64) (sec:int64)
    (H:num->byte list->byte list) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mfound:byte list->bool)
    (mdata:byte list->int64)
    (mval:byte list->byte list) (mvr:int64#num->num) (k:byte list).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\ mfound k
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (mdata k,32)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (s2n_fp_map_only (tbl:int64) (cap:num) (s:armstate))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_VAL_FP THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `map:int64`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add map (word s2n_map__table)))
                  s = tbl /\
                val(read (memory :> bytes32 (word_add map
                  (word s2n_map__capacity))) s) = cap` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_HDR THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((map:int64) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_REGS_NN THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `cap:num`;
      `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mfound:byte list->bool`; `mdata:byte list->int64`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (APPEND [map,24; (tbl:int64),48 * cap]
                          (s2n_fp_map_only tbl cap (s:armstate)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MEM_APP_R THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM ((mdata:byte list->int64) (k:byte list),32)
                  (s2n_fp_foreign (cfgr:tls_cfg) (conn:int64)
                     (ms:(byte list)list) (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `map:int64`;
      `tbl:int64`; `cap:num`] S2N_HSL_CH_CFGOK_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(mdata:byte list->int64) k,32`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_FOREIGN_CFGOK) THEN
    DISCH_THEN(MP_TAC o SPECL [`cfgr:tls_cfg`; `ms:(byte list)list`]) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping ((mdata:byte list->int64) (k:byte list),32)
                  (config:int64,(s2n_config_size:num))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
      `live0:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
      `s:armstate`; `config:int64`; `map:int64`; `tbl:int64`; `cap:num`]
      S2N_HSL_CH_INT_HEAP_MAPAPART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_ALL_MEM_P o
      (fun th -> CONJ th (ASSUME `MEM ((mdata:byte list->int64)
         (k:byte list),32) (APPEND [map,24; (tbl:int64),48 * cap]
           (s2n_fp_map_only tbl cap (s:armstate)))`))) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SND] THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
    `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
    `regions0:(int64#num)list`; `align:num`;
    `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
    `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
    `cdata:int64`; `sec:int64`; `(mdata:byte list->int64) (k:byte list)`;
    `32`; `(mdata:byte list->int64) (k:byte list)`; `32`]
    S2N_HSL_CH_FOREIGN_OF_FP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
           DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HSL_CH_POLREG_FOREIGN = prove
 (`!pc (conn:int64) (s:armstate) (a:int64) (m:num) (a0:int64) (m0:num)
    (blocks:(int64#num)list) (sec:int64).
     s2n_pol_static pc conn s /\ MEM (a0,m0) (s2n_pol_regions conn s) /\
     contained (a,m) (a0,m0)
     ==> S2N_CHV2_FOREIGN pc blocks sec (a,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_static] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("s2n_pol_regions",_),_),_))
        -> true
    | _ -> false)) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_ALL_MEM_P
    (CONJ th (ASSUME `MEM (a0:int64,m0:num) (s2n_pol_regions conn s)`)))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SND; FST] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[S2N_CHV2_FOREIGN] THEN DISJ1_TAC THEN
    SUBGOAL_THEN `m = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_CH_CONT_EMPTY THEN
      MAP_EVERY EXISTS_TAC [`a:int64`; `a0:int64`] THEN
      UNDISCH_TAC `contained (a:int64,m:num) (a0:int64,m0:num)` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[EX; CONTAINED_TRIVIAL];
    REWRITE_TAC[S2N_CHV2_FOREIGN] THEN DISJ1_TAC THEN
    MATCH_MP_TAC S2N_HSL_CH_EX_MONO THEN
    EXISTS_TAC `(a0:int64,m0:num)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `EX (contained (a0:int64,m0:num))
       [word pc,846976; word (pc + 1016080),205832]` THEN
    REWRITE_TAC[EX] THEN MESON_TAC[]]);;

let S2N_HSL_CH_ITLIST_MEM = prove
 (`!(f:int64->(int64#num)list) (l:int64 list) x r.
     MEM x l /\ MEM r (f x)
     ==> MEM r (ITLIST (\y acc. APPEND (f y) acc) l [])`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_APPEND] THEN
  ASM_MESON_TAC[]);;

let S2N_HSL_CH_POLREG_SCHEME = prove
 (`!(conn:int64) (s:armstate) (sc:int64) (r:int64#num).
     MEM sc (s2n_pol_scheme_list conn s) /\
     MEM r (s2n_pol_scheme_regions sc s)
     ==> MEM r (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`\y:int64. s2n_pol_scheme_regions y (s:armstate)`;
                 `s2n_pol_scheme_list (conn:int64) (s:armstate)`;
                 `sc:int64`; `r:int64#num`] S2N_HSL_CH_ITLIST_MEM) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_SCHEME_LIST_EL = prove
 (`!(conn:int64) (s:armstate) i.
     ~(s2n_pol_sp conn s = word 0) /\
     i < val(read (memory :> bytes8 (s2n_pol_sp conn s)) s)
     ==> MEM (read (memory :> bytes64 (word_add (read (memory :> bytes64
               (word_add (s2n_pol_sp conn s)
                 (word s2n_signature_preferences__signature_schemes))) s)
               (word (8 * i)))) s) (s2n_pol_scheme_list conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_pol_scheme_list; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`val(read (memory :> bytes8 (s2n_pol_sp (conn:int64)
                  (s:armstate))) s)`;
                `read (memory :> bytes64 (word_add (s2n_pol_sp (conn:int64)
                  (s:armstate))
                (word s2n_signature_preferences__signature_schemes))) s`;
                `s:armstate`; `i:num`] S2N_HSL_CH_POL_ARR_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[S2N_HSL_CH_POL_ARR_LENGTH]);;

let S2N_HSL_CH_POLREG_POL = prove
 (`!(conn:int64) (s:armstate).
     MEM (s2n_policy_of conn s,72) (s2n_pol_regions conn s)`,
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM]);;

let S2N_HSL_CH_POLREG_SP = prove
 (`!(conn:int64) (s:armstate).
     ~(s2n_pol_sp conn s = word 0)
     ==> MEM (s2n_pol_sp conn s,16) (s2n_pol_regions conn s) /\
         MEM (read (memory :> bytes64 (word_add (s2n_pol_sp conn s)
                (word s2n_signature_preferences__signature_schemes))) s,
              8 * val(read (memory :> bytes8 (s2n_pol_sp conn s)) s))
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM] THEN
  ASM_REWRITE_TAC[MEM; PAIR_EQ]);;

let S2N_HSL_CH_POLREG_GP = prove
 (`!(conn:int64) (s:armstate).
     ~(s2n_pol_gp conn s = word 0)
     ==> MEM (s2n_pol_gp conn s,16) (s2n_pol_regions conn s) /\
         MEM (read (memory :> bytes64 (word_add (s2n_pol_gp conn s)
                (word 8))) s,
              2 * val(read (memory :> bytes8 (s2n_pol_gp conn s)) s))
             (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM] THEN
  ASM_REWRITE_TAC[MEM; PAIR_EQ]);;

let S2N_HSL_CH_FOREIGN_DATA = prove
 (`!pc (a:int64) (m:num) (blocks:(int64#num)list) (sec:int64).
     contained (a,m) (word(pc + libs2n_data),libs2n_data_size)
     ==> S2N_CHV2_FOREIGN pc blocks sec (a,m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN; EX] THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_FOREIGN_EMPTY = prove
 (`!pc (a:int64) (blocks:(int64#num)list) (sec:int64).
     S2N_CHV2_FOREIGN pc blocks sec (a,0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN; EX; CONTAINED_TRIVIAL]);;

let S2N_HSL_CH_POLICY_OF = prove
 (`!(conn:int64) (s:armstate) (override:int64) (config:int64)
    (cpolicy:int64).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__security_policy))) s = cpolicy
     ==> s2n_policy_of conn s = (if override = word 0 then cpolicy
                                 else override)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CL1 = prove
 (`!pc (conn:int64) (s:armstate) (override:int64) (cpolicy:int64)
    (config:int64) (psk:int64) (sec:int64) (ocs:int64) (gp:int64)
    (cnt:byte) (ids:int64) (blocks:(int64#num)list).
     s2n_pol_static pc conn s /\
     contained (ocs,s2n_cipher_suite_size)
       (word(pc + libs2n_data),libs2n_data_size) /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__security_policy))) s = cpolicy /\
     psk = word 0 /\
     read (memory :> bytes64 (word_add (if override = word 0 then cpolicy
       else override) (word s2n_security_policy__strongly_preferred_groups)))
       s = gp /\
     (~(gp = word 0) ==> read (memory :> bytes8 gp) s = cnt) /\
     (~(gp = word 0) ==> read (memory :> bytes64 (word_add gp (word 8))) s =
                          ids)
     ==> ALL (S2N_CHV2_FOREIGN pc blocks sec)
          [S2N_CHV2_BLK (if override = word 0 then cpolicy else override) 72;
           (if psk = word 0 then (word 0:int64,0)
            else (word_add psk (word 56),4));
           (word_add ocs (word 24),2);
           (if gp = word 0 then (word 0:int64,0) else (gp,16));
           (if gp = word 0 then (word 0:int64,0) else (ids,2 * val cnt))]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `override:int64`;
                `config:int64`; `cpolicy:int64`] S2N_HSL_CH_POLICY_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_pol_gp (conn:int64) (s:armstate) = gp` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_gp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
   [(* the policy *)
    REWRITE_TAC[S2N_CHV2_BLK] THEN
    ASM_CASES_TAC `(if (override:int64) = word 0 then (cpolicy:int64)
                    else override) = word 0` THENL
     [ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`;
      `(if (override:int64) = word 0 then (cpolicy:int64) else override)`;
      `72`;
      `(if (override:int64) = word 0 then (cpolicy:int64) else override)`;
      `72`;
      `blocks:(int64#num)list`; `sec:int64`] S2N_HSL_CH_POLREG_FOREIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HSL_CH_POLREG_POL) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    (* the chosen psk *)
    ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY];
    (* the suite *)
    MATCH_MP_TAC S2N_HSL_CH_FOREIGN_DATA THEN
    MATCH_MP_TAC S2N_HSL_CH_CONT_SUB THEN
    EXISTS_TAC `(s2n_cipher_suite_size:num)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_CASES_TAC `gp:int64 = word 0` THENL
     [ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY]; ALL_TAC] THEN
    S2N_HSL_CH_DETACH THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `gp:int64`; `16`;
      `gp:int64`; `16`; `blocks:(int64#num)list`; `sec:int64`]
      S2N_HSL_CH_POLREG_FOREIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HSL_CH_POLREG_GP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1 th));
      DISCH_THEN ACCEPT_TAC];
    ASM_CASES_TAC `gp:int64 = word 0` THENL
     [ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY]; ALL_TAC] THEN
    S2N_HSL_CH_DETACH THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `ids:int64`;
      `2 * val (cnt:byte)`; `ids:int64`; `2 * val (cnt:byte)`;
      `blocks:(int64#num)list`; `sec:int64`] S2N_HSL_CH_POLREG_FOREIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HSL_CH_POLREG_GP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2 th));
      DISCH_THEN ACCEPT_TAC]] );;

let S2N_HSL_CH_FOREIGN_PAGE0 = prove
 (`!pc (a:int64) (m:num) (blocks:(int64#num)list) (sec:int64).
     contained (a,m) (word 0,4096)
     ==> S2N_CHV2_FOREIGN pc blocks sec (a,m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN; EX] THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_POLREG_SP_EQ = prove
 (`!(conn:int64) (s:armstate) (override:int64) (config:int64)
    (cpolicy:int64) (a_prefs:int64).
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__security_policy))) s = cpolicy /\
     read (memory :> bytes64 (word_add (if override = word 0 then cpolicy
       else override) (word s2n_security_policy__signature_preferences)))
       s = a_prefs
     ==> s2n_pol_sp conn s = a_prefs`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `override:int64`;
                `config:int64`; `cpolicy:int64`] S2N_HSL_CH_POLICY_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_sp] THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CL2 = prove
 (`!pc (conn:int64) (s:armstate) (override:int64) (cpolicy:int64)
    (config:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
    (a_sch:num->int64) (a_curve:num->int64) (blocks:(int64#num)list)
    (sec:int64).
     s2n_pol_static pc conn s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__security_policy_override))) s = override /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__security_policy))) s = cpolicy /\
     ~(override = word 0 /\ cpolicy = word 0) /\ ~(a_prefs = word 0) /\
     read (memory :> bytes64 (word_add (if override = word 0 then cpolicy
       else override) (word s2n_security_policy__signature_preferences)))
       s = a_prefs /\
     val(read (memory :> bytes8 a_prefs) s) = a_count /\
     read (memory :> bytes64 (word_add a_prefs (word 8))) s = a_sarr /\
     (!i. i < a_count
          ==> read (memory :> bytes64 (word_add a_sarr (word (8 * i)))) s =
              a_sch i) /\
     (!i. i < a_count ==> ~(a_sch i = word 0)
          ==> read (memory :> bytes64 (word_add (a_sch i) (word 32))) s =
              a_curve i)
     ==> ALL (S2N_CHV2_FOREIGN pc blocks sec)
          (if override = word 0 /\ cpolicy = word 0 \/ a_prefs = word 0
           then []
           else APPEND [a_prefs,16; a_sarr,8 * a_count]
                 (APPEND (list_of_seq (\i. S2N_CHV2_BLK (a_sch i) 56) a_count)
                    (list_of_seq (\i. if a_sch i = word 0 then (word 0:int64,0)
                                      else (word_add (a_curve i) (word 4),4))
                                 a_count)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; S2N_HSL_CH_ALL_LOS] THEN
  SUBGOAL_THEN `s2n_pol_sp (conn:int64) (s:armstate) = a_prefs`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `override:int64`;
                  `config:int64`; `cpolicy:int64`; `a_prefs:int64`]
                 S2N_HSL_CH_POLREG_SP_EQ) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HSL_CH_POLREG_SP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `a_prefs:int64`; `16`;
      `a_prefs:int64`; `16`; `blocks:(int64#num)list`; `sec:int64`]
      S2N_HSL_CH_POLREG_FOREIGN) THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `a_sarr:int64`;
      `8 * a_count`; `a_sarr:int64`; `8 * a_count`;
      `blocks:(int64#num)list`; `sec:int64`]
      S2N_HSL_CH_POLREG_FOREIGN) THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[S2N_CHV2_BLK] THEN
    ASM_CASES_TAC `(a_sch:num->int64) i = word 0` THENL
     [ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add a_sarr (word (8 * i))))
                    s = (a_sch:num->int64) i` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        (match snd(dest_imp(snd(dest_forall(concl th)))) with
           Comb(Comb(Const("=",_),l),_) ->
             (match l with Comb(Comb(Const("read",_),_),_) -> true
                         | _ -> false)
         | _ -> false))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`;
      `(a_sch:num->int64) i`; `56`; `(a_sch:num->int64) i`; `56`;
      `blocks:(int64#num)list`; `sec:int64`] S2N_HSL_CH_POLREG_FOREIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `(a_sch:num->int64) i`;
        `((a_sch:num->int64) i,56)`] S2N_HSL_CH_POLREG_SCHEME) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `i:num`]
            S2N_HSL_CH_SCHEME_LIST_EL) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[s2n_pol_scheme_regions] THEN
          ASM_REWRITE_TAC[MEM; PAIR_EQ]];
        DISCH_THEN ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(a_sch:num->int64) i = word 0` THENL
     [ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add a_sarr (word (8 * i))))
                    s = (a_sch:num->int64) i` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        (match snd(dest_imp(snd(dest_forall(concl th)))) with
           Comb(Comb(Const("=",_),l),_) ->
             (match l with Comb(Comb(Const("read",_),_),_) -> true
                         | _ -> false)
         | _ -> false))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(a_curve:num->int64) i = word 0` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSL_CH_FOREIGN_PAGE0 THEN
      MATCH_MP_TAC S2N_HSL_CH_CONT_SUB THEN EXISTS_TAC `4096` THEN
      REWRITE_TAC[CONTAINED_REFL] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add ((a_sch:num->int64) i)
                    (word 32))) s = (a_curve:num->int64) i` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        (match snd(dest_imp(snd(dest_forall(concl th)))) with
           Comb(Comb(Const("==>",_),_),_) -> true | _ -> false) &&
        can (find_term (fun t -> t = `a_curve:num->int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`;
      `word_add ((a_curve:num->int64) i) (word 4)`; `4`;
      `word_add ((a_curve:num->int64) i) (word 4)`; `4`;
      `blocks:(int64#num)list`; `sec:int64`] S2N_HSL_CH_POLREG_FOREIGN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL] THEN
      MP_TAC(SPECL [`conn:int64`; `s:armstate`; `(a_sch:num->int64) i`;
        `(word_add ((a_curve:num->int64) i) (word 4),4)`]
        S2N_HSL_CH_POLREG_SCHEME) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `i:num`]
            S2N_HSL_CH_SCHEME_LIST_EL) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[s2n_pol_scheme_regions; s2n_fp_blko] THEN
          ASM_REWRITE_TAC[MEM; PAIR_EQ]];
        DISCH_THEN ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC]]);;

let S2N_HSL_CH_CERTS_REL_MEM = prove
 (`!pkv ka kl schemes (ps:(num#int64)list) (cs:tls_cert list) (s:armstate)
    (tt:num) (pp:int64).
     s2n_certs_rel pkv ka kl schemes ps cs s /\ MEM (tt,pp) ps
     ==> ?c. s2n_cert_rel pkv ka kl schemes tt pp c s /\
             (!r. MEM r (s2n_fp_cert pp c s)
                  ==> MEM r (s2n_fp_certs ps cs s))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM]; ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_certs_rel; MEM] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `tt:num`; `pp:int64`] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `h':tls_cert` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      let l,r = dest_eq(concl th) in
      type_of l = `:num#int64`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    ASM_REWRITE_TAC[FST; SND; s2n_fp_certs; MEM_APPEND] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`;
                                  `tt:num`; `pp:int64`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:tls_cert` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:tls_cert` THEN ASM_REWRITE_TAC[s2n_fp_certs; MEM_APPEND] THEN
    ASM_MESON_TAC[]]);;

let S2N_HSL_CH_DEFAULT_CERTS_MEM = prove
 (`!(config:int64) (s:armstate) (tt:num) (p:int64).
     tt < 4 /\ ~(p = word 0) /\
     read (memory :> bytes64 (word_add config
       (word(s2n_config__default_certs_by_type + 8 * tt)))) s = p
     ==> MEM (tt,p) (s2n_default_certs config s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_default_certs; MEM_FILTER; MEM_MAP] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `tt:num` THEN REWRITE_TAC[MEM; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_HSL_CH_FOREIGN_CFGREL = prove
 (`!(cfg:tls_cfg) (conn:int64) ms (s:armstate) (config:int64) r.
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     MEM r (s2n_fp_certs (s2n_default_certs config s) (tls_cfg_certs cfg) s)
     ==> MEM r (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fp_foreign; s2n_fp_cfg_rel; LET_DEF; LET_END_DEF;
              MEM_APPEND] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_INT_HEAP_CERTAPART = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate) (config:int64).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config
     ==> ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
             (s2n_fp_certs (s2n_default_certs config s)
                           (tls_cfg_certs cfg) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_heap")) THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `config:int64`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "s2n_fp_certs")) (concl th) &&
    is_comb(concl th) &&
    (match concl th with
       Comb(Comb(Const("ALL",_),_),_) -> true | _ -> false))) THEN
  REWRITE_TAC[ALL_APPEND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CERT_FP3 = prove
 (`!pkv ka kl schemes (tt:num) (chk:int64) (c:tls_cert) (s:armstate)
    (cch:int64) (leaf:int64).
     s2n_cert_rel pkv ka kl schemes tt chk c s /\
     read (memory :> bytes64 chk) s = cch /\
     read (memory :> bytes64 (word_add cch (word 8))) s = leaf
     ==> MEM (chk,88) (s2n_fp_cert chk c s) /\
         MEM (word_add cch (word 8),8) (s2n_fp_cert chk c s) /\
         MEM (leaf,112) (s2n_fp_cert chk c s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:byte list xs. tls_cert_chain (c:tls_cert) = CONS x xs`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `tls_cert_chain (c:tls_cert) = []` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "s2n_cert_rel")) THEN
      REWRITE_TAC[s2n_cert_rel; LET_DEF; LET_END_DEF; WORD_ADD_0] THEN
      ASM_REWRITE_TAC[s2n_chain_rel] THEN MESON_TAC[];
      MP_TAC(ISPEC `tls_cert_chain (c:tls_cert)` list_CASES) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_fp_cert; LET_DEF; LET_END_DEF; WORD_ADD_0; MEM_APPEND;
              MEM] THEN
  ASM_REWRITE_TAC[s2n_fp_chain; LET_DEF; LET_END_DEF; MEM]);;

let S2N_HSL_CH_FOREIGN_OF_CERTS = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (cdata:int64) (sec:int64) (a:int64) (m:num)
    (a0:int64) (m0:num).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     MEM (a0,m0) (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfgr) s) /\
     contained (a,m) (a0,m0)
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (a,m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `MEM (a0:int64,m0:num) (s2n_fp_foreign (cfgr:tls_cfg)
                  (conn:int64) (ms:(byte list)list) (s:armstate))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`cfgr:tls_cfg`; `conn:int64`; `ms:(byte list)list`;
      `s:armstate`; `config:int64`; `(a0:int64,m0:num)`]
      S2N_HSL_CH_FOREIGN_CFGREL) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m0 = 0 \/
                nonoverlapping (a0:int64,m0:num) (config:int64,
                  (s2n_config_size:num))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
      `live0:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
      `s:armstate`; `config:int64`]
      S2N_HSL_CH_INT_HEAP_CERTAPART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_ALL_MEM_P o
      (fun th -> CONJ th (ASSUME `MEM (a0:int64,m0:num)
         (s2n_fp_certs (s2n_default_certs (config:int64) (s:armstate))
                       (tls_cfg_certs (cfgr:tls_cfg)) s)`))) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SND];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
    `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
    `regions0:(int64#num)list`; `align:num`;
    `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
    `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
    `cdata:int64`; `sec:int64`; `a:int64`; `m:num`; `a0:int64`; `m0:num`]
    S2N_HSL_CH_FOREIGN_OF_FP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HSL_CH_CERT_FOREIGN = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (cdata:int64) (sec:int64) pkv schemes (tt:num)
    (chk:int64) (cch:int64) (leaf:int64).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     s2n_certs_rel pkv ka kl schemes (s2n_default_certs config s)
       (tls_cfg_certs cfgr) s /\
     MEM (tt,chk) (s2n_default_certs config s) /\
     read (memory :> bytes64 chk) s = cch /\
     read (memory :> bytes64 (word_add cch (word 8))) s = leaf
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (chk,16) /\
         S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (word_add cch (word 8),8) /\
         S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (leaf,68)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `schemes:int16 list`; `s2n_default_certs (config:int64) (s:armstate)`;
    `tls_cfg_certs (cfgr:tls_cfg)`; `s:armstate`; `tt:num`; `chk:int64`]
    S2N_HSL_CH_CERTS_REL_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:tls_cert` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `schemes:int16 list`; `tt:num`; `chk:int64`; `c:tls_cert`; `s:armstate`;
    `cch:int64`; `leaf:int64`] S2N_HSL_CH_CERT_FP3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(a:int64) (m:num) (a0:int64) (m0:num).
      MEM (a0,m0) (s2n_fp_cert (chk:int64) (c:tls_cert) (s:armstate)) /\
      contained (a,m) (a0,m0)
      ==> S2N_CHV2_FOREIGN (pc:num)
           (FILTER (\b. ~(FST b = (cdata:int64)))
             (s2n_hsee_carves_live (live0:H->(int64#num)list)
               [conn,s2n_connection_size; config,s2n_config_size] (h:H)))
           (sec:int64) (a,m)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
      `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
      `regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
      `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
      `cdata:int64`; `sec:int64`; `a:int64`; `m:num`; `a0:int64`; `m0:num`]
      S2N_HSL_CH_FOREIGN_OF_CERTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                   FIRST_ASSUM ACCEPT_TAC)] THEN NO_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`chk:int64`; `16`; `chk:int64`; `88`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`chk:int64`; `0`; `16`; `88`; `(chk:int64,88)`]
        S2N_HSL_CH_CONT_SUB) THEN
      REWRITE_TAC[WORD_ADD_0; CONTAINED_REFL] THEN ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add (cch:int64) (word 8)`; `8`;
      `word_add (cch:int64) (word 8)`; `8`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONTAINED_REFL]; DISCH_THEN ACCEPT_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`leaf:int64`; `68`; `leaf:int64`;
                                  `112`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`leaf:int64`; `0`; `68`; `112`; `(leaf:int64,112)`]
        S2N_HSL_CH_CONT_SUB) THEN
      REWRITE_TAC[WORD_ADD_0; CONTAINED_REFL] THEN ARITH_TAC;
      DISCH_THEN ACCEPT_TAC]]);;

let S2N_HSL_CH_CL3 = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (cdata:int64) (sec:int64) pkv schemes
    (dc:num->int64) (a_ch:num->int64) (a_hd:num->int64).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     s2n_certs_rel pkv ka kl schemes (s2n_default_certs config s)
       (tls_cfg_certs cfgr) s /\
     (!t. t < 4 ==> read (memory :> bytes64 (word_add config
        (word(24 + 8 * t)))) s = dc t) /\
     (!t. t < 4 /\ ~(dc t = word 0) ==> read (memory :> bytes64 (dc t)) s =
        a_ch t) /\
     (!t. t < 4 /\ ~(dc t = word 0) ==> ~(a_ch t = word 0)
          ==> read (memory :> bytes64 (word_add (a_ch t) (word 8))) s =
              a_hd t)
     ==> ALL (S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h)) sec)
          (APPEND (list_of_seq (\t. S2N_CHV2_BLK (dc t) 16) 4)
            (APPEND (list_of_seq (\t. if dc t = word 0 \/ a_ch t = word 0
                                      then (word 0:int64,0)
                                      else (word_add (a_ch t) (word 8),8)) 4)
                    (list_of_seq (\t. if dc t = word 0 \/ a_ch t = word 0 \/
                                         a_hd t = word 0
                                      then (word 0:int64,0)
                                      else (a_hd t,68)) 4)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ALL_APPEND; S2N_HSL_CH_ALL_LOS] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `!t. t < 4 ==> ~((dc:num->int64) t = word 0)
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = (cdata:int64)))
             (s2n_hsee_carves_live (live0:H->(int64#num)list)
               [conn,s2n_connection_size; config,s2n_config_size] (h:H)))
           (sec:int64) (dc t,16) /\
         (~((a_ch:num->int64) t = word 0)
          ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (word_add (a_ch t) (word 8),8) /\
              S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec ((a_hd:num->int64) t,68))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
      `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
      `regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
      `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
      `cdata:int64`; `sec:int64`; `pkv:num->int64->num option`;
      `schemes:int16 list`; `t:num`; `(dc:num->int64) t`;
      `(a_ch:num->int64) t`;
      `read (memory :> bytes64 (word_add ((a_ch:num->int64) t) (word 8))) s`]
      S2N_HSL_CH_CERT_FOREIGN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC S2N_HSL_CH_DEFAULT_CERTS_MEM THEN
             ASM_REWRITE_TAC[] THEN
             FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
               is_forall(concl th) &&
               can (find_term (fun t -> t = `24`)) (concl th))) THEN
             ASM_REWRITE_TAC[];
             FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
               is_forall(concl th) &&
               can (find_term (fun t -> t = `a_ch:num->int64`)) (concl th) &&
               not(can (find_term (fun t -> t = `a_hd:num->int64`))
                       (concl th)))) THEN
             ASM_REWRITE_TAC[]] THEN NO_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add ((a_ch:num->int64) t)
                    (word 8))) s = (a_hd:num->int64) t` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `a_hd:num->int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_CHV2_BLK] THEN
  ASM_CASES_TAC `(dc:num->int64) t = word 0` THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY] THEN
  ASM_CASES_TAC `(a_ch:num->int64) t = word 0` THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY] THEN
  ASM_CASES_TAC `(a_hd:num->int64) t = word 0` THEN
  ASM_REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_MAP_IN_FP = prove
 (`!(H:num->byte list->byte list) (map:int64) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mfound:byte list->bool)
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num) (s:armstate).
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
     (!k. mfound k ==> LENGTH (mval k) = 32)
     ==> ALL (\r. SND r = 0 \/
                  MEM r (APPEND [map,24; tbl,48 * cap]
                                (s2n_fp_map_only tbl cap s)))
             (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match fst(strip_comb(concl th)) with
      Const("s2n_map_regs_gcc13_O2",_) -> true | _ -> false)) THEN
  REWRITE_TAC[s2n_map_regs_gcc13_O2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate` o
    check (fun th -> is_forall(concl th) &&
                     is_imp(snd(dest_forall(concl th))) &&
                     is_var(fst(dest_forall(concl th))) &&
                     type_of(fst(dest_forall(concl th))) = `:armstate`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_map_pieces_gcc13_O2; ALL_APPEND; ALL;
              S2N_HSL_CH_ALL_LOS] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  (let tac34 =
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     (COND_CASES_TAC THENL
       [DISJ1_TAC THEN REWRITE_TAC[SND]; ALL_TAC]) THEN
     DISJ2_TAC THEN REWRITE_TAC[MEM_APPEND] THEN DISJ2_TAC THEN
     MP_TAC(ISPECL [`map:int64`; `cap:num`; `tbl:int64`;
                    `keys:num->byte list`; `kp:num->int64`;
                    `mdata:byte list->int64`; `mval:byte list->byte list`;
                    `s:armstate`; `i:num`] S2N_HSL_CH_MAP_ENTRY) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
       is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "LENGTH"))
           (concl th) &&
       is_var(fst(dest_forall(concl th))) &&
       type_of(fst(dest_forall(concl th))) = `:num`)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN `LENGTH ((mval:byte list->byte list)
                     ((keys:num->byte list) i)) = 32` ASSUME_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o SPEC `(keys:num->byte list) i` o check (fun th ->
         is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
         type_of(fst(dest_forall(concl th))) = `:byte list` &&
         can (find_term (fun t -> is_const t && fst(dest_const t) = "LENGTH"))
             (concl th))) THEN
       ANTS_TAC THENL
        [FIRST_X_ASSUM(MP_TAC o SPEC `(keys:num->byte list) i` o check
           (fun th -> is_forall(concl th) &&
                      is_iff(snd(dest_forall(concl th))))) THEN
         DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
         EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
         DISCH_THEN ACCEPT_TAC];
       ALL_TAC] THEN
     MP_TAC(SPEC `(keys:num->byte list) i` S2N_HSL_CH_LEN_NZ) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     MP_TAC(SPECL [`tbl:int64`; `cap:num`; `i:num`; `s:armstate`]
                 S2N_HSL_CH_FPMAP_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[] in
   REPEAT CONJ_TAC THENL
    [DISJ2_TAC THEN REWRITE_TAC[MEM_APPEND; MEM];
     DISJ2_TAC THEN REWRITE_TAC[MEM_APPEND; MEM];
     tac34; tac34]));;

let S2N_HSL_CH_FOREIGN_OF_L = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (map:int64) (cdata:int64) (sec:int64) (cap:num)
    (tbl:int64) (a:int64) (m:num).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     ~(map = word 0) /\
     read (memory :> bytes64 (word_add map (word s2n_map__table))) s = tbl /\
     val(read (memory :> bytes32 (word_add map (word s2n_map__capacity)))
       s) = cap /\
     MEM (a,m) (APPEND [map,24; tbl,48 * cap] (s2n_fp_map_only tbl cap s))
     ==> S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h))
           sec (a,m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `MEM (a:int64,m:num) (s2n_fp_foreign (cfgr:tls_cfg)
                  (conn:int64) (ms:(byte list)list) (s:armstate))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `map:int64`;
      `tbl:int64`; `cap:num`] S2N_HSL_CH_CFGOK_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(a:int64,m:num)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_FOREIGN_CFGOK) THEN
    DISCH_THEN(MP_TAC o SPECL [`cfgr:tls_cfg`; `ms:(byte list)list`]) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (a:int64,m:num) = 0 \/
                nonoverlapping (a:int64,m:num) (config:int64,
                  (s2n_config_size:num))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
      `live0:H->(int64#num)list`; `h:H`; `ms:(byte list)list`;
      `s:armstate`; `config:int64`; `map:int64`; `tbl:int64`; `cap:num`]
      S2N_HSL_CH_INT_HEAP_MAPAPART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_ALL_MEM_P o
      (fun th -> CONJ th (ASSUME `MEM (a:int64,m:num)
         (APPEND [map,24; (tbl:int64),48 * cap]
           (s2n_fp_map_only tbl cap (s:armstate)))`))) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
    `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
    `regions0:(int64#num)list`; `align:num`;
    `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
    `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
    `cdata:int64`; `sec:int64`; `a:int64`; `m:num`; `a:int64`; `m:num`]
    S2N_HSL_CH_FOREIGN_OF_FP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
           UNDISCH_TAC `SND (a:int64,m:num) = 0 \/
                nonoverlapping (a:int64,m:num) (config:int64,
                  (s2n_config_size:num))` THEN
           REWRITE_TAC[SND] THEN MESON_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;
let S2N_HSL_CH_CL4 = prove
 (`!ms pc (cfgr:tls_cfg) (conn:int64) (live0:H->(int64#num)list) (h:H)
    (s:armstate) (regions0:(int64#num)list) (align:num)
    (heap_repr0:H->armstate->bool)
    (alloc:H->num->int64#H) (free:H->int64->H) (tlsb:int64) (ea:int64)
    (el:num) (ka:int64) (kl:num) (io:int64) (iol:num) (eloc:int64)
    (config:int64) (map:int64) (cdata:int64) (sec:int64)
    (H:num->byte list->byte list) (cap:num) (tbl:int64)
    (keys:num->byte list) (kp:num->int64) (mfound:byte list->bool)
    (mdata:byte list->int64) (mval:byte list->byte list)
    (mvr:int64#num->num).
     s2n_int_heap pc cfgr conn live0 h ms s /\
     allocator_model regions0 align heap_repr0 live0 alloc free /\
     heap_repr0 h s /\ MEM (conn,s2n_connection_size) (live0 h) /\
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions0 /\
     s2n_int_ch conn live0 h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add config
       (word s2n_config__domain_name_to_cert_map))) s = map /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))
       s = sec /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
     (!k. mfound k ==> LENGTH (mval k) = 32)
     ==> ALL (S2N_CHV2_FOREIGN pc
           (FILTER (\b. ~(FST b = cdata))
             (s2n_hsee_carves_live live0
               [conn,s2n_connection_size; config,s2n_config_size] h)) sec)
          (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add map (word s2n_map__table))) s
                = tbl /\ val(read (memory :> bytes32 (word_add map
                  (word s2n_map__capacity))) s) = cap` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_MAP_HDR THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`;
      `keys:num->byte list`; `kp:num->int64`; `mfound:byte list->bool`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((map:int64) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CH_REGS_NN THEN
    MAP_EVERY EXISTS_TAC [`H:num->byte list->byte list`; `cap:num`;
      `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mfound:byte list->bool`; `mdata:byte list->int64`;
      `mval:byte list->byte list`; `mvr:int64#num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`H:num->byte list->byte list`; `map:int64`; `cap:num`;
    `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mfound:byte list->bool`; `mdata:byte list->int64`;
    `mval:byte list->byte list`; `mvr:int64#num->num`; `s:armstate`]
    S2N_HSL_CH_MAP_IN_FP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
    [`\r:int64#num. SND r = 0 \/ MEM r (APPEND [map,24; (tbl:int64),48 * cap]
        (s2n_fp_map_only tbl cap (s:armstate)))`;
     `S2N_CHV2_FOREIGN pc (FILTER (\b. ~(FST b = (cdata:int64)))
       (s2n_hsee_carves_live (live0:H->(int64#num)list)
         [conn,s2n_connection_size; config,s2n_config_size] (h:H)))
     (sec:int64)`;
     `s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval`] ALL_IMP) THEN
  CONJ_TAC THENL
   [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `r:int64#num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN BETA_TAC THEN
  MP_TAC(ISPEC `r:int64#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64`
    (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [REWRITE_TAC[S2N_HSL_CH_FOREIGN_EMPTY];
    MP_TAC(SPECL [`ms:(byte list)list`; `pc:num`; `cfgr:tls_cfg`;
      `conn:int64`; `live0:H->(int64#num)list`; `h:H`; `s:armstate`;
      `regions0:(int64#num)list`; `align:num`;
      `heap_repr0:H->armstate->bool`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
      `kl:num`; `io:int64`; `iol:num`; `eloc:int64`; `config:int64`;
      `map:int64`; `cdata:int64`; `sec:int64`; `cap:num`; `tbl:int64`;
      `a:int64`; `m:num`] S2N_HSL_CH_FOREIGN_OF_L) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
      DISCH_THEN ACCEPT_TAC]]);;

let S2N_HSL_CH_B08_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_srv_heap;
   s2n_cfg_ok; s2n_cfg_rel; LET_DEF; LET_END_DEF];;

let s2n_hsl_ch_is_head (name:string) (th:thm) =
  match strip_comb(concl th) with
    Const(n,_),_ -> n = name | _ -> false;;

(* the blocks of the allocator that the foreign regions may lie in *)
let s2n_hsl_ch_b08_blocks =
  `FILTER (\b. ~(FST b = (cdata:int64)))
     (s2n_hsee_carves_live (live0:H->(int64#num)list)
       [(conn:int64),s2n_connection_size; (config:int64),s2n_config_size]
       (h:H))`;;

(* the lemma cl at the variables of the goal, its hypotheses by assumption *)
let s2n_hsl_ch_use_cl cl =
  MP_TAC(INST [s2n_hsl_ch_b08_blocks,`blocks:(int64#num)list`]
              (SPEC_ALL cl)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
    DISCH_TAC];;

(* the same for the lemmas that have the messages ms and the schemes of the *)
(* certificates as variables: those of the assumptions                      *)
let s2n_hsl_ch_use_cl_ms cl : tactic =
  fun (asl,w) ->
    let ms = s2n_hsl_ch_heap_ms asl in
    let crs = try Some(snd(find (fun (_,th) ->
                s2n_hsl_ch_is_head "s2n_certs_rel" th) asl))
              with Failure _ -> None in
    let insts = [ms,`ms:(byte list)list`] @
      (match crs with
         Some th -> [el 3 (snd(strip_comb(concl th))),`schemes:int16 list`]
       | None -> []) in
    (MP_TAC(INST insts (SPEC_ALL cl)) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
       DISCH_TAC]) (asl,w);;

(* the signature preferences of the policy: the case of the guard *)
let S2N_HSL_CH_B08_SIG_TAC : tactic =
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0 \/
                 a_prefs:int64 = word 0` THENL
   [FIRST_ASSUM(fun th -> if is_disj(concl th) then REWRITE_TAC[th; ALL]
                          else NO_TAC);
    SUBGOAL_THEN `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
         is_disj(rand(concl th)))) THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(a_prefs:int64 = word 0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
         is_disj(rand(concl th)))) THEN MESON_TAC[]; ALL_TAC] THEN
    S2N_HSL_CH_DETACH THEN S2N_HSL_CH_DETACH THEN
    s2n_hsl_ch_use_cl S2N_HSL_CH_CL2 THEN FIRST_ASSUM ACCEPT_TAC];;

(* a conjunct of an assumption that is a conjunction *)
let S2N_HSL_CH_IN_CONJ : tactic =
  fun (asl,w) ->
    ACCEPT_TAC (tryfind (fun (_,th) ->
      find (fun c -> aconv (concl c) w) (CONJUNCTS th)) asl) (asl,w);;

let S2N_HSL_CH_B08_C1_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_B08_DEFS THEN
  SUBGOAL_THEN `psk:int64 = word 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (s2n_hsl_ch_is_head "s2n_int_fresh")) THEN
    REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (ocs:int64,s2n_cipher_suite_size)
       (word(pc + libs2n_data),libs2n_data_size)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (s2n_hsl_ch_is_head "s2n_int_suite")) THEN
    REWRITE_TAC[s2n_int_suite; LET_DEF; LET_END_DEF; WORD_ADD_0] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  s2n_hsl_ch_use_cl S2N_HSL_CH_CL1 THEN
  s2n_hsl_ch_use_cl_ms S2N_HSL_CH_CL4 THEN
  s2n_hsl_ch_use_cl_ms S2N_HSL_CH_CL3 THEN
  REWRITE_TAC[S2N_CHV2_READSET; ALL_APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HSL_CH_IN_CONJ;
         S2N_HSL_CH_B08_SIG_TAC];;

let S2N_HSL_CH_B08_C2_TAC =
  S2N_HSL_CH_START S2N_HSL_CH_B08_DEFS THEN
  X_GEN_TAC `k:byte list` THEN DISCH_TAC THEN
  s2n_hsl_ch_use_cl_ms S2N_HSL_CH_MAP_FOREIGN THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B08_C1 =
  prove(s2n_hsl_ch_conj_stmt "B08" 1, S2N_HSL_CH_B08_C1_TAC);;
let S2N_HSL_CH_B08_C2 =
  prove(s2n_hsl_ch_conj_stmt "B08" 2, S2N_HSL_CH_B08_C2_TAC);;

let S2N_HSL_CH_B08_TAC =
  s2n_hsl_ch_parts_tac [S2N_HSL_CH_B08_C1; S2N_HSL_CH_B08_C2];;

(* ------------------------------------------------------------------------- *)
(* B79: the leaves of the antecedent of s2n_client_hello_recv about the      *)
(* hello that the library decodes from the message and about the connection *)
(* after the parse (S2N_CHV2_PARSED). C1 to C4: the shape of the decoded     *)
(* hello (it has an extensions block, by the scope of the abstract machine:  *)
(* the exit classes of the message are excluded, and the other fields are    *)
(* those of the decode); C5 to C8: the table of the extension types of the   *)
(* library (the types, their receive functions and the functions for a       *)
(* missing extension are objects of the image, relocated pointers of the     *)
(* loader, and the IANA values are in the list of the supported extensions); *)
(* C9 to C12, C16 to C21: the bytes of the connection that the parse keeps   *)
(* (each lies in a kept range of S2N_CHV2_PARSE_KEEP and is a ghost of the   *)
(* entry state); C13 to C15: the flags byte and the blob of the cipher       *)
(* suites of the parsed hello (clauses of S2N_CHV2_PARSED and of its fields).*)
(* ------------------------------------------------------------------------- *)


let S2N_HSL_CH_ELP_MOD_DIV = prove
 (`!x a b n. b + n <= a
     ==> ((x MOD 2 EXP a) DIV 2 EXP b) MOD 2 EXP n =
         (x DIV 2 EXP b) MOD 2 EXP n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (a - b) n = n` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_HSL_CH_ELP_SUB = prove
 (`!c c' p l k n.
     s2n_elp_bytes_gcc13_O2 c p l = s2n_elp_bytes_gcc13_O2 c' p l /\
     p <= k /\ k + n <= p + l
     ==> s2n_elp_bytes_gcc13_O2 c k n = s2n_elp_bytes_gcc13_O2 c' k n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. s2n_elp_bytes_gcc13_O2 d k n =
      ((s2n_elp_bytes_gcc13_O2 d p l) DIV 2 EXP (8 * (k - p))) MOD
      2 EXP (8 * n)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
    MP_TAC(SPECL [`(d DIV 2 EXP (8 * p))`; `8 * l`; `8 * (k - p)`; `8 * n`]
      S2N_HSL_CH_ELP_MOD_DIV) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    SUBGOAL_THEN `8 * p + 8 * (k - p) = 8 * k` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_READ32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 = 8 * 4`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 4 = MIN 4 4` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HSL_CH_READ8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  PURE_REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
                   READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_HSL_CH_KEPT64 = prove
 (`!(conn:int64) (c0:num) (c0e:num) (s:armstate) (k:num) (g:int64) (p:num)
    (l:num).
     read (memory :> bytes(conn,4280)) s = c0e /\
     read (memory :> bytes64(word_add conn (word k))) s = g /\
     s2n_elp_bytes_gcc13_O2 c0 p l = s2n_elp_bytes_gcc13_O2 c0e p l /\
     p <= k /\ k + 8 <= p + l /\ k + 8 <= 4280
     ==> word(s2n_elp_bytes_gcc13_O2 c0 k 8) = g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `c0e:num`; `p:num`; `l:num`; `k:num`; `8`]
    S2N_HSL_CH_ELP_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `s:armstate`]
    S2N_HSL_CH_READ64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if rand(concl th) = `g:int64` then
      DISCH_THEN(fun r -> SUBST1_TAC(TRANS (SYM th) r))
    else NO_TAC) THEN
  GEN_REWRITE_TAC (RAND_CONV) [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_KEPT32 = prove
 (`!(conn:int64) (c0:num) (c0e:num) (s:armstate) (k:num) (g:int32) (p:num)
    (l:num).
     read (memory :> bytes(conn,4280)) s = c0e /\
     read (memory :> bytes32(word_add conn (word k))) s = g /\
     s2n_elp_bytes_gcc13_O2 c0 p l = s2n_elp_bytes_gcc13_O2 c0e p l /\
     p <= k /\ k + 4 <= p + l /\ k + 4 <= 4280
     ==> word(s2n_elp_bytes_gcc13_O2 c0 k 4) = g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `c0e:num`; `p:num`; `l:num`; `k:num`; `4`]
    S2N_HSL_CH_ELP_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `s:armstate`]
    S2N_HSL_CH_READ32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if rand(concl th) = `g:int32` then
      DISCH_THEN(fun r -> SUBST1_TAC(TRANS (SYM th) r))
    else NO_TAC) THEN
  GEN_REWRITE_TAC (RAND_CONV) [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_KEPT8 = prove
 (`!(conn:int64) (c0:num) (c0e:num) (s:armstate) (k:num) (g:byte) (p:num)
    (l:num).
     read (memory :> bytes(conn,4280)) s = c0e /\
     read (memory :> bytes8(word_add conn (word k))) s = g /\
     s2n_elp_bytes_gcc13_O2 c0 p l = s2n_elp_bytes_gcc13_O2 c0e p l /\
     p <= k /\ k + 1 <= p + l /\ k + 1 <= 4280
     ==> word(s2n_elp_bytes_gcc13_O2 c0 k 1) = g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `c0e:num`; `p:num`; `l:num`; `k:num`; `1`]
    S2N_HSL_CH_ELP_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `s:armstate`]
    S2N_HSL_CH_READ8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if rand(concl th) = `g:byte` then
      DISCH_THEN(fun r -> SUBST1_TAC(TRANS (SYM th) r))
    else NO_TAC) THEN
  GEN_REWRITE_TAC (RAND_CONV) [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_B79_PARSED_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o check (s2n_hsl_ch_is_head "S2N_CHV2_PARSED")) THEN
  REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_PARSE_KEEP; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

let s2n_hsl_ch_kept_tac (kept:thm) (k:term) (g:term) : tactic =
  FIRST (map (fun (p,l) ->
    MP_TAC(SPECL [`conn:int64`; `c0:num`; `c0e:num`; `s:armstate`; k; g;
                  mk_small_numeral p; mk_small_numeral l] kept) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC;
             (FIRST_ASSUM(fun th -> if concl th = `t < 4` then
                MP_TAC th else NO_TAC) THEN ARITH_TAC)] THEN NO_TAC;
      DISCH_THEN ACCEPT_TAC])
    [(0,128); (162,1734); (1900,852); (3592,688)]);;

let s2n_hsl_ch_b79_kept_leaf kept k g : tactic =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_B79_PARSED_TAC THEN
  s2n_hsl_ch_kept_tac kept k g;;

let S2N_HSL_CH_B79_C10_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT8 `1505` `fwc:byte`;;

let S2N_HSL_CH_B79_C11_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT64 `8` `config:int64`;;

let S2N_HSL_CH_B79_C12_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT64 `176` `sec:int64`;;

let S2N_HSL_CH_B79_C16_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT64 `16` `override:int64`;;

let S2N_HSL_CH_B79_C17_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT64 `1592` `psk:int64`;;

let S2N_HSL_CH_B79_C18_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT32 `92` `mode:int32`;;

let S2N_HSL_CH_B79_C19_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT32 `2032` `mn:int32`;;

let S2N_HSL_CH_B79_C13_TAC =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_B79_PARSED_TAC THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_B79_BLOB_TAC : tactic =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_B79_PARSED_TAC THEN
  FIRST_ASSUM(MP_TAC o check (s2n_hsl_ch_is_head "S2N_CHV2_FIELDS")) THEN
  REWRITE_TAC[S2N_CHV2_FIELDS; S2N_CHV2_BLOB] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhand(concl th)) &&
       (match concl th with
          Comb(Comb(Const("=",_),Comb(Const("s2n_get_client_hello_gcc13_O2",_),
              _)),_) -> true
        | _ -> false)
    then ASSUME_TAC(MATCH_MP S2N_HSL_CH_HELLO_SOME th) else NO_TAC) THEN
  ASM_REWRITE_TAC[tls_ch_sid; tls_ch_suites; option_DISTINCT];;

let S2N_HSL_CH_B79_C14_TAC = S2N_HSL_CH_B79_BLOB_TAC;;

let S2N_HSL_CH_B79_C15_TAC = S2N_HSL_CH_B79_BLOB_TAC;;

let S2N_HSL_CH_B79_C20_TAC =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_B79_PARSED_TAC THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64)
      (word(1440 + 8 * t)))) (s:armstate) = (fem:num->int64) t`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      is_forall(concl th) && free_in `fem:num->int64` (concl th) &&
      free_in `conn:int64` (concl th))) THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(MP th (ASSUME `t < 4`))); ALL_TAC] THEN
  s2n_hsl_ch_kept_tac S2N_HSL_CH_KEPT64 `1440 + 8 * t`
                      `(fem:num->int64) t`;;

let S2N_HSL_CH_B79_C21_TAC =
  S2N_HSL_CH_START [] THEN S2N_HSL_CH_B79_PARSED_TAC THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64)
      (word(1472 + 8 * t)))) (s:armstate) = (fwm:num->int64) t`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
      is_forall(concl th) && free_in `fwm:num->int64` (concl th) &&
      free_in `conn:int64` (concl th))) THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(MP th (ASSUME `t < 4`))); ALL_TAC] THEN
  s2n_hsl_ch_kept_tac S2N_HSL_CH_KEPT64 `1472 + 8 * t`
                      `(fwm:num->int64) t`;;

let S2N_HSL_CH_BODY_EQ = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) (bsize:int32) (body:byte list)
    (l:byte list) (s:armstate).
     read (memory :> bytelist(word_add bdata (word(val rc)),LENGTH body)) s =
     body /\
     wc = word(val rc + LENGTH body) /\
     val rc + LENGTH body <= val bsize /\
     LENGTH body < 2 EXP 24 /\
     read (memory :> bytelist(word_add bdata (word(val rc)),
                              val(word_sub wc rc))) s = l
     ==> l = body /\ LENGTH l = val(word_sub wc rc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = LENGTH(body:byte list)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `word_sub wc rc:int32 = word(LENGTH(body:byte list))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `wc:int32`
                    then SUBST1_TAC th else NO_TAC) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
      CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                          rand(concl th) = `l:byte list`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_HSL_CH_SCOPE2 = prove
 (`!P cfg ms (body:byte list) hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 body =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     LENGTH body < 2 EXP 24 /\
     ~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))
     ==> ?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
              tls_find_ext (word 42) es = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] hes)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`body:byte list`;
                  `ClientHello hv hr hsid hcs hcm hes`;
                  `hrest:byte list`] S2N_CHB_MSG_CH_HS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[tls_ch_repair] THEN DISCH_TAC THEN
    UNDISCH_TAC `~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))`
      THEN
    REWRITE_TAC[tls_exit_msg; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `ClientHello hv hr hsid hcs [word 0] hes`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_exit_ch; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] NONE)`
    THEN REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                     tls_ext_supported_versions; tls_opt_decode; tls_opt_mem];
    EXISTS_TAC `es:tls_exts` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
      `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] (SOME es))` THEN
    REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                tls_ext_early_data; tls_ext_supported_versions] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `tls_opt_mem (word 0x0304:int16)
       (tls_opt_decode tls_get_supported_versions_client
          (tls_find_ext (word 43) es))` THEN
    ASM_REWRITE_TAC[tls_opt_decode; tls_opt_mem]]);;

(* word(pc + a) is not 0 when 0 < a and pc + a < 2 EXP 64 *)
let S2N_HSL_CH_WORD_NZ = prove
 (`!pc a. 0 < a /\ pc + a < 2 EXP 64 ==> ~(word(pc + a):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + a) MOD 2 EXP 64 = pc + a` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* the addresses of the 20 types of the extensions of the ClientHello (list  *)
(* 0 of the library), in the order of the list                               *)
let s2n_hsl_ch_ext_addrs =
  [1028024; 1027984; 1027704; 1027944; 1027864; 1027544; 1028616; 1027584;
   1027824; 1027744; 1027904; 1028104; 1027784; 1018480; 1027624; 1018560;
   1028656; 1018400; 1027664; 1018440];;

(* the slots of the table: the array of list 0, its slots, the fields recv  *)
(* and if_missing of each type                                               *)
let s2n_hsl_ch_tab_slots =
  1048888 :: map (fun j -> 1028416 + 8 * j) (0--19) @
  flat(map (fun a -> [a + 16; a + 32]) s2n_hsl_ch_ext_addrs);;

(* the equations tys k = word(pc + a), iana k = word i, recvx k = word(pc + *)
(* r), mfn k = word(pc + m) from the table fact (with n = 20 and the array   *)
(* arr = word(pc + 1028416) substituted) and the slot facts                  *)
let s2n_hsl_ch_tab_eqs (k:int) (asl:(string*thm)list) : thm list =
  let kk = mk_small_numeral k in
  let f1 = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c && fst(dest_forall c) = `j:num` &&
      free_in `tys:num->int64` c && free_in `recvx:num->int64` c) asl) in
  let inst = MP (SPEC kk f1) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop
    `(<):num->num->bool` kk `20`))) in
  let cs = CONJUNCTS inst in
  let find_fact l =
    snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l &&
      is_comb(rhs(concl th)) &&
      (try let r = rator(rhs(concl th)) in is_const r &&
         fst(dest_const r) = "word" with _ -> false)) asl) in
  let c_tys = s2n_hsl_ch_numnorm (el 0 cs) in
  let e_tys = TRANS (SYM c_tys) (find_fact (lhs(concl c_tys))) in
  let on_c i = REWRITE_RULE[e_tys] (el i cs) in
  let c_iana = s2n_hsl_ch_numnorm (on_c 1) in
  let c_recv = s2n_hsl_ch_numnorm (on_c 4) in
  let c_mfn = s2n_hsl_ch_numnorm (on_c 5) in
  [e_tys;
   TRANS (SYM c_iana) (find_fact (lhs(concl c_iana)));
   TRANS (SYM c_recv) (find_fact (lhs(concl c_recv)));
   TRANS (SYM c_mfn) (find_fact (lhs(concl c_mfn)))];;

let S2N_HSL_CH_B79_TAB_CONCL =
 `n = 20 /\ (!j. j < n ==> ~((tys:num->int64) j = word 0) /\
     ~((recvx:num->int64) j = word 0) /\ ~((mfn:num->int64) j = word 0) /\
     MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2)`;;

let S2N_HSL_CH_B79_TAB_STMT =
  s2n_hsl_ch_mk_lemma [] [S2N_HSL_CH_B79_TAB_CONCL];;

(* the goals of the table lemma, one for each type and field *)
let S2N_HSL_CH_TAB_GOAL : tactic = fun (asl,w) ->
  let k_of t = Num.int_of_num(dest_numeral t) in
  if is_neg w then
    let fk = lhand(rand w) in
    let f,kk = dest_comb fk in
    let eqs = s2n_hsl_ch_tab_eqs (k_of kk) asl in
    let e = (match fst(dest_var f) with
               "tys" -> el 0 eqs | "recvx" -> el 2 eqs | "mfn" -> el 3 eqs
             | _ -> failwith "S2N_HSL_CH_TAB_GOAL") in
    (SUBST1_TAC e THEN MATCH_MP_TAC S2N_HSL_CH_WORD_NZ THEN CONJ_TAC THENL
      [ARITH_TAC;
       FIRST [UNDISCH_TAC `pc + 1221912 <= 2 EXP 64`;
              UNDISCH_TAC `pc + 1016080 + 205832 <= 2 EXP 64`] THEN
       ARITH_TAC])
    (asl,w)
  else
    let x = rand(rator w) in
    let f,kk = dest_comb x in
    let eqs = s2n_hsl_ch_tab_eqs (k_of kk) asl in
    (SUBST1_TAC (el 1 eqs) THEN
     REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
     CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[])
    (asl,w);;

let S2N_HSL_CH_B79_TAB_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static; s2n_lib_static_ch; LET_DEF; LET_END_DEF]
    THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at s2n_hsl_ch_tab_slots) THEN
  RULE_ASSUM_TAC s2n_hsl_ch_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)))
    THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_0]) THEN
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
  CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  S2N_HSL_CH_TAB_GOAL;;

let S2N_HSL_CH_B79_TAB =
  prove(S2N_HSL_CH_B79_TAB_STMT, S2N_HSL_CH_B79_TAB_TAC);;

let S2N_HSL_CH_B79_SHAPE_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP S2N_HSL_CH_HELLO_SOME th)) THEN
  ASM_REWRITE_TAC[tls_ch_suites; S2N_HSL_CH_EXTS];;

let S2N_HSL_CH_B79_C2_TAC = S2N_HSL_CH_B79_SHAPE_TAC;;

let S2N_HSL_CH_B79_C3_TAC = S2N_HSL_CH_B79_SHAPE_TAC;;

let S2N_HSL_CH_B79_C4_TAC = S2N_HSL_CH_B79_SHAPE_TAC;;

let S2N_HSL_CH_B79_TABLEAF_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ante ->
    let tab = MATCH_MP (SPEC_ALL S2N_HSL_CH_B79_TAB) ante in
    REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    (fun g ->
       let inst = MP (SPEC `j:num` (CONJUNCT2 tab))
                     (ASSUME `j < n`) in
       STRIP_ASSUME_TAC (REWRITE_RULE[CONJUNCT1 tab] inst) g) THEN
    FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_B79_C5_TAC = S2N_HSL_CH_B79_TABLEAF_TAC;;

let S2N_HSL_CH_B79_C6_TAC = S2N_HSL_CH_B79_TABLEAF_TAC;;

let S2N_HSL_CH_B79_C7_TAC = S2N_HSL_CH_B79_TABLEAF_TAC;;

let S2N_HSL_CH_B79_C8_TAC = S2N_HSL_CH_B79_TABLEAF_TAC;;

let S2N_HSL_CH_B79_C1_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                    s2n_int_fresh; s2n_int_misc; s2n_cfg_ok;
                    s2n_srv_io_body; LET_DEF; LET_END_DEF] THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_HSL_CH_GHNORM_TAC THEN
  MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `wc:int32`; `bsize:int32`;
                `body:byte list`; `l:byte list`; `s:armstate`]
               S2N_HSL_CH_BODY_EQ) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`;
                `tls_ev_msgs (tls_g_tr g)`; `body:byte list`;
                `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`;
                `hes:tls_exts option`; `hrest:byte list`]
               S2N_HSL_CH_SCOPE2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun lb -> if concl lb = `(l:byte list) = body` then
        FIRST_ASSUM(fun dec ->
          if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
            SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
          then ACCEPT_TAC(REWRITE_RULE[lb] dec) else NO_TAC)
      else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:tls_exts` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[distinctness "option"];;

let S2N_HSL_CH_B79_C9_TAC =
  s2n_hsl_ch_b79_kept_leaf S2N_HSL_CH_KEPT8 `1504` `fex:byte`;;

let S2N_HSL_CH_B79_C1 =
  prove(s2n_hsl_ch_conj_stmt "B79" 1, S2N_HSL_CH_B79_C1_TAC);;

let S2N_HSL_CH_B79_C2 =
  prove(s2n_hsl_ch_conj_stmt "B79" 2, S2N_HSL_CH_B79_C2_TAC);;

let S2N_HSL_CH_B79_C3 =
  prove(s2n_hsl_ch_conj_stmt "B79" 3, S2N_HSL_CH_B79_C3_TAC);;

let S2N_HSL_CH_B79_C4 =
  prove(s2n_hsl_ch_conj_stmt "B79" 4, S2N_HSL_CH_B79_C4_TAC);;

let S2N_HSL_CH_B79_C5 =
  prove(s2n_hsl_ch_conj_stmt "B79" 5, S2N_HSL_CH_B79_C5_TAC);;

let S2N_HSL_CH_B79_C6 =
  prove(s2n_hsl_ch_conj_stmt "B79" 6, S2N_HSL_CH_B79_C6_TAC);;

let S2N_HSL_CH_B79_C7 =
  prove(s2n_hsl_ch_conj_stmt "B79" 7, S2N_HSL_CH_B79_C7_TAC);;

let S2N_HSL_CH_B79_C8 =
  prove(s2n_hsl_ch_conj_stmt "B79" 8, S2N_HSL_CH_B79_C8_TAC);;

let S2N_HSL_CH_B79_C9 =
  prove(s2n_hsl_ch_conj_stmt "B79" 9, S2N_HSL_CH_B79_C9_TAC);;

let S2N_HSL_CH_B79_C10 =
  prove(s2n_hsl_ch_conj_stmt "B79" 10, S2N_HSL_CH_B79_C10_TAC);;

let S2N_HSL_CH_B79_C11 =
  prove(s2n_hsl_ch_conj_stmt "B79" 11, S2N_HSL_CH_B79_C11_TAC);;

let S2N_HSL_CH_B79_C12 =
  prove(s2n_hsl_ch_conj_stmt "B79" 12, S2N_HSL_CH_B79_C12_TAC);;

let S2N_HSL_CH_B79_C13 =
  prove(s2n_hsl_ch_conj_stmt "B79" 13, S2N_HSL_CH_B79_C13_TAC);;

let S2N_HSL_CH_B79_C14 =
  prove(s2n_hsl_ch_conj_stmt "B79" 14, S2N_HSL_CH_B79_C14_TAC);;

let S2N_HSL_CH_B79_C15 =
  prove(s2n_hsl_ch_conj_stmt "B79" 15, S2N_HSL_CH_B79_C15_TAC);;

let S2N_HSL_CH_B79_C16 =
  prove(s2n_hsl_ch_conj_stmt "B79" 16, S2N_HSL_CH_B79_C16_TAC);;

let S2N_HSL_CH_B79_C17 =
  prove(s2n_hsl_ch_conj_stmt "B79" 17, S2N_HSL_CH_B79_C17_TAC);;

let S2N_HSL_CH_B79_C18 =
  prove(s2n_hsl_ch_conj_stmt "B79" 18, S2N_HSL_CH_B79_C18_TAC);;

let S2N_HSL_CH_B79_C19 =
  prove(s2n_hsl_ch_conj_stmt "B79" 19, S2N_HSL_CH_B79_C19_TAC);;

let S2N_HSL_CH_B79_C20 =
  prove(s2n_hsl_ch_conj_stmt "B79" 20, S2N_HSL_CH_B79_C20_TAC);;

let S2N_HSL_CH_B79_C21 =
  prove(s2n_hsl_ch_conj_stmt "B79" 21, S2N_HSL_CH_B79_C21_TAC);;


let S2N_HSL_CH_B79_TAC =
  s2n_hsl_ch_parts_tac
   [S2N_HSL_CH_B79_C1; S2N_HSL_CH_B79_C2; S2N_HSL_CH_B79_C3;
    S2N_HSL_CH_B79_C4; S2N_HSL_CH_B79_C5; S2N_HSL_CH_B79_C6;
    S2N_HSL_CH_B79_C7; S2N_HSL_CH_B79_C8; S2N_HSL_CH_B79_C9;
    S2N_HSL_CH_B79_C10; S2N_HSL_CH_B79_C11; S2N_HSL_CH_B79_C12;
    S2N_HSL_CH_B79_C13; S2N_HSL_CH_B79_C14; S2N_HSL_CH_B79_C15;
    S2N_HSL_CH_B79_C16; S2N_HSL_CH_B79_C17; S2N_HSL_CH_B79_C18;
    S2N_HSL_CH_B79_C19; S2N_HSL_CH_B79_C20; S2N_HSL_CH_B79_C21];;

(* ------------------------------------------------------------------------- *)
(* B19: the stored first hello (raw message block, hello struct, handshake   *)
(* flags of the retry). C1: no stored message means no block and no size;    *)
(* C2: a stored message exists only after a HelloRetryRequest, in a growable *)
(* block of the application's heap apart from the connection and the         *)
(* configuration (s2n_int_ch, s2n_int_heap: the owned blocks), of room for   *)
(* its size; C3: the view of the stored hello struct is the ghost one and    *)
(* its blobs lie in the raw message (from s2n_int_ch, or, before the first   *)
(* hello, from the zero bytes of the struct that s2n_int_fresh gives). The   *)
(* retry facts (the HelloRetryRequest bit of the handshake type once the     *)
(* trace has messages) are lemmas of s2n_hsl_ch_parts_spec.ml and            *)
(* s2n_hsl_ch_choices_spec.ml.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CH_LIVE_NONNULL = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) (p:int64) (n:num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ~(p = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`] o CONJUNCT1)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),_) ->
        MP_TAC(SPEC `(p:int64,n:num)` (REWRITE_RULE[GSYM ALL_MEM] th))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;


let S2N_HSL_CH_B19_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_int_ch;
   s2n_srv_heap; LET_DEF; LET_END_DEF];;

(* the invariant of the stored hello at the entry, with the ghosts *)
let S2N_HSL_CH_B19_PREP : tactic =
  S2N_HSL_CH_START S2N_HSL_CH_B19_DEFS THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_HSL_CH_GHNORM_TAC THEN
  ABBREV_TAC `chs:(byte list)list =
    FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))`;;

let S2N_HSL_CH_B19_C1_TAC =
  S2N_HSL_CH_B19_PREP THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `chs:(byte list)list = []` THENL
   [FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),p),_) when p = `chs:(byte list)list = []`
          -> MP_TAC th
      | _ -> NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("==>",_),p),_) when p = `~(chs:(byte list)list = [])`
          -> MP_TAC th
      | _ -> NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`regions0:(int64#num)list`; `align:num`;
                   `heap_repr0:H->armstate->bool`;
                   `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
                   `free:H->int64->H`; `h:H`; `s:armstate`; `cdata:int64`;
                   `val (calloc:int32)`] S2N_HSL_CH_LIVE_NONNULL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]];;


let S2N_HSL_CH_B19_C1 =
  prove(s2n_hsl_ch_conj_stmt "B19" 1, S2N_HSL_CH_B19_C1_TAC);;

let S2N_HSL_CH_RETRY_FACTS = prove
 (`!P cfg ss tr ri ro R rest S pend part (conn:int64) (s0:armstate).
     (?st. tls_srv_view P cfg ss tr ri ro R rest S pend st part) /\
     s2n_srv_fields_in conn tr s0 /\
     tls_srv_next_event tr (s2n_hsl_recv_ev (word 1)) /\
     ~(tls_ev_msgs tr = [])
     ==> bit 4 (read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__handshake_type))) s0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tls_srv_order (tr:tls_ev list) (st:tls_server_state)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP S2N_HSL_CH_VIEW_TRACE
      (ASSUME `tls_srv_view P cfg ss tr ri ro R rest S pend st part`)) THEN
    REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `st:tls_server_state`;
                `s0:armstate`] S2N_HCP_SHAPE_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `tls_srv_next_event tr (s2n_hsl_recv_ev (word 1))` THEN
    REWRITE_TAC[S2N_HSL_CH_RECV_EV_CH]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `tr:tls_ev list`; `s0:armstate`]
              S2N_HCC_RETRY) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_HSL_CH_PW011 = prove
 (`!(a0:int64#num) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
     PAIRWISE nonoverlapping [a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11]
     ==> nonoverlapping a0 a11`,
  REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_CDATA_APART = prove
 (`!pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H) ms
    (s:armstate) (config:int64) (cdata:int64).
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word s2n_connection__config)))
       s = config /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__client_hello__raw_message__data))) s = cdata /\
     ~(cdata = word 0) /\
     ~(val(read (memory :> bytes32 (word_add conn
       (word s2n_connection__client_hello__raw_message__size))) s) = 0)
     ==> ~(cdata = conn) /\ ~(cdata = config)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_heap")) THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  (SUBGOAL_THEN `nonoverlapping (conn:int64,(s2n_connection_size:num))
      (cdata:int64, if cdata = word 0 then 0
        else val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("PAIRWISE",_),_),
           Comb(Comb(Const("s2n_owned",_),_),_)) -> true | _ -> false)) THEN
    REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_PW011) THEN
    ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `SND (cdata:int64, if cdata = word 0 then 0
        else val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s)) = 0 \/
      nonoverlapping (cdata:int64, if cdata = word 0 then 0
        else val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__client_hello__raw_message__size))) s))
        (config:int64,(s2n_config_size:num))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,_)),
           Comb(Comb(Const("s2n_owned",_),_),_)) -> true | _ -> false)) THEN
    REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; ALL; s2n_fp_blk] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(last(CONJUNCTS th)) ORELSE NO_TAC);
    ALL_TAC]) THEN
  (CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `(cdata:int64) = conn`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false)) THEN
    ASM_REWRITE_TAC[S2N_HSL_CH_NOV_SAME] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `(cdata:int64) = config`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
    ASM_REWRITE_TAC[SND; S2N_HSL_CH_NOV_SAME] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]));;

let S2N_HSL_CH_FRESH_ACTUAL = prove
 (`!(conn:int64) ms (s:armstate).
     s2n_int_fresh conn ms s /\
     ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])
     ==> read (memory :> bytes8 (word_add conn
           (word s2n_connection__actual_protocol_version))) s = word 34`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
    Comb(Comb(Const("==>",_),p),
         Comb(Comb(Const("=",_),l),_)) ->
      p = concl(ASSUME `~(FILTER (\m. ~(m = []) /\ HD m =
                                    tls_msg_client_hello) ms = [])`) &&
      (match l with Comb(Comb(Const("read",_),_),_) -> true | _ -> false)
  | _ -> false)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_B19_C2_TAC =
  S2N_HSL_CH_B19_PREP THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(chs:(byte list)list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("==>",_),p),_) -> p = `chs:(byte list)list = []`
    | _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("==>",_),p),_) -> p = `~(chs:(byte list)list = [])`
    | _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_BYTELIST_32 th)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(val (csize:int32) = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `32 <= LENGTH (LAST (chs:(byte list)list)) - 4` THEN
    UNDISCH_TAC `val (csize:int32) = LENGTH (LAST (chs:(byte list)list)) - 4`
    THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_ev_msgs (tls_g_tr g) = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `~(chs:(byte list)list = [])`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("FILTER",_),_),_)),c) ->
        c = `chs:(byte list)list` | _ -> false)) THEN
    ASM_REWRITE_TAC[APPEND_NIL; FILTER]; ALL_TAC] THEN
  SUBGOAL_THEN `(actual0:byte) = word 34` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`;
      `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`]
      S2N_HSL_CH_FRESH_ACTUAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `bit 4 (htype0:int32)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                  `tls_g_ri g`; `tls_g_ro g`; `tls_g_R g`; `tls_g_rest g`;
                  `tls_g_S g`; `tls_handshake (word 1:byte,body)`; `F`;
                  `conn:int64`; `s:armstate`] S2N_HSL_CH_RETRY_FACTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (read (memory :> bytes32 (word_add conn (word 2760)))
                   (s:armstate)) = 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `read (memory :> bytes32
        (word_add conn (word 2760))) (s:armstate) = (csize:int32)`
      then SUBST1_TAC th else NO_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_pch_hrr_gcc13_O2;
                s2n_connection_protocol_version_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; MEM; FST; DE_MORGAN_THM] THEN
    MP_TAC(SPECL [`pc:num`; `cfgr:tls_cfg`; `conn:int64`;
      `live0:H->(int64#num)list`; `h:H`;
      `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`;
      `config:int64`; `cdata:int64`] S2N_HSL_CH_CDATA_APART) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]];;
let S2N_HSL_CH_B19_C2 =
  prove(s2n_hsl_ch_conj_stmt "B19" 2, S2N_HSL_CH_B19_C2_TAC);;

let S2N_HSL_CH_RD32 = prove
 (`!(a:int64) (m:int64->byte).
     read (bytes32 a) m = word(read (bytes(a,4)) m)`,
  REWRITE_TAC[bytes32; asword; through; READ_COMPONENT_COMPOSE; read]);;

let S2N_HSL_CH_ZSIZE = prove
 (`!(a:int64) n j (s:armstate).
     read (memory :> bytes(a,n)) s = 0 /\ j + 12 <= n
     ==> read (bytes32 (word_add (word_add a (word j)) (word 8)))
           (read memory s) = word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_CH_RD32] THEN
  SUBGOAL_THEN `word_add (word_add (a:int64) (word j)) (word 8) =
                word_add a (word (j + 8))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `j + 8`; `4`; `s:armstate`]
    S2N_HSL_CH_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SIMP_TAC[DIV_0; MOD_0; EXP_EQ_0; ARITH_EQ]);;

let S2N_HSL_CH_PCH_IN_ZERO = prove
 (`!(conn:int64) (md:int64) n (s:armstate).
     read (memory :> bytes (word_add conn (word s2n_connection__client_hello),
                            832)) s = 0
     ==> s2n_pch_in_gcc13_O2 (word_add conn
           (word s2n_connection__client_hello)) md n (read memory s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2; s2n_pch_blob_in_gcc13_O2] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`word_add (conn:int64) (word s2n_connection__client_hello)`;
      `832`; `(s2n_client_hello__session_id:num)`; `s:armstate`]
      S2N_HSL_CH_ZSIZE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    MP_TAC(SPECL [`word_add (conn:int64) (word s2n_connection__client_hello)`;
      `832`; `(s2n_client_hello__cipher_suites:num)`; `s:armstate`]
      S2N_HSL_CH_ZSIZE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    MP_TAC(SPECL [`word_add (conn:int64) (word s2n_connection__client_hello)`;
      `832`; `(s2n_client_hello__compression_methods:num)`; `s:armstate`]
      S2N_HSL_CH_ZSIZE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`word_add (conn:int64) (word s2n_connection__client_hello)`;
      `832`; `(s2n_client_hello__extensions:num) + 32 * k`; `s:armstate`]
      S2N_HSL_CH_ZSIZE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `k < 21` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let S2N_HSL_CH_FRESH_ZERO = prove
 (`!(conn:int64) ms (s:armstate).
     s2n_int_fresh conn ms s /\
     FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []
     ==> read (memory :> bytes (word_add conn
           (word s2n_connection__client_hello),832)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
    Comb(Comb(Const("==>",_),p),_) ->
      p = `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []`
  | _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSL_CH_VIEW_TAC : tactic = fun (asl,w) ->
  let vars = map (fun n -> find (fun v -> fst(dest_var v) = n) (frees w))
    ["lv0";"r0";"sid0";"cs0";"cm0";"e0"] in
  (MAP_EVERY (fun v ->
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = v &&
        (match lhand(concl th) with
           Comb(Const(("FST"|"SND"),_),_) -> true | _ -> false))))
    vars THEN REWRITE_TAC[PAIR]) (asl,w);;
let S2N_HSL_CH_B19_C3_TAC =
  S2N_HSL_CH_B19_PREP THEN DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [S2N_HSL_CH_VIEW_TAC;
    ASM_CASES_TAC `chs:(byte list)list = []` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("==>",_),p),_) -> p = `chs:(byte list)list = []`
      | _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC S2N_HSL_CH_PCH_IN_ZERO THEN
      MP_TAC(SPECL [`conn:int64`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`]
        S2N_HSL_CH_FRESH_ZERO) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("==>",_),p),_) ->
          p = `~(chs:(byte list)list = [])`
      | _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]]];;
let S2N_HSL_CH_B19_C3 =
  prove(s2n_hsl_ch_conj_stmt "B19" 3, S2N_HSL_CH_B19_C3_TAC);;

let S2N_HSL_CH_B19_TAC =
  s2n_hsl_ch_parts_tac [S2N_HSL_CH_B19_C1; S2N_HSL_CH_B19_C2;
                        S2N_HSL_CH_B19_C3];;

(* ------------------------------------------------------------------------- *)
(* The group lemmas that are proved here (the callbacks CB stay assumed in   *)
(* the spec file; B79P is bound by its own file).                            *)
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
let S2N_HSL_CH_B08 = s2n_hsl_ch_prove_group "B08" S2N_HSL_CH_B08_TAC;;
let S2N_HSL_CH_B09 = s2n_hsl_ch_prove_group "B09" S2N_HSL_CH_B09_TAC;;
let S2N_HSL_CH_B10 = s2n_hsl_ch_prove_group "B10" S2N_HSL_CH_B10_TAC;;
let S2N_HSL_CH_B11 = s2n_hsl_ch_prove_group "B11" S2N_HSL_CH_B11_TAC;;
let S2N_HSL_CH_B12 = s2n_hsl_ch_prove_group "B12" S2N_HSL_CH_B12_TAC;;
let S2N_HSL_CH_B13 = s2n_hsl_ch_prove_group "B13" S2N_HSL_CH_B13_TAC;;
let S2N_HSL_CH_B14 = s2n_hsl_ch_prove_group "B14" S2N_HSL_CH_B14_TAC;;
let S2N_HSL_CH_B17 = s2n_hsl_ch_prove_group "B17" S2N_HSL_CH_B17_TAC;;
let S2N_HSL_CH_B18 = s2n_hsl_ch_prove_group "B18" S2N_HSL_CH_B18_TAC;;
let S2N_HSL_CH_B19 = s2n_hsl_ch_prove_group "B19" S2N_HSL_CH_B19_TAC;;
let S2N_HSL_CH_B20 = s2n_hsl_ch_prove_group "B20" S2N_HSL_CH_B20_TAC;;
let S2N_HSL_CH_B22 = s2n_hsl_ch_prove_group "B22" S2N_HSL_CH_B22_TAC;;
let S2N_HSL_CH_B24 = s2n_hsl_ch_prove_group "B24" S2N_HSL_CH_B24_TAC;;
let S2N_HSL_CH_B25 = s2n_hsl_ch_prove_group "B25" S2N_HSL_CH_B25_TAC;;
let S2N_HSL_CH_B26 = s2n_hsl_ch_prove_group "B26" S2N_HSL_CH_B26_TAC;;
let S2N_HSL_CH_B79 = s2n_hsl_ch_prove_group "B79" S2N_HSL_CH_B79_TAC;;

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
