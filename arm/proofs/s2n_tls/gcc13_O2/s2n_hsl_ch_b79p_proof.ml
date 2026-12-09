(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* GHOST EXTRACTION for the lift of the handler of the ClientHello: the      *)
(* group B79P (s2n_hsl_ch_ghosts_spec.ml), the 11 leaves of the antecedent   *)
(* of s2n_client_hello_recv (A79) that say where things lie, from the        *)
(* invariant at the entry state of the handler.                              *)
(*                                                                           *)
(* WHAT IS PROVED. For the hello that the library decodes from the message,  *)
(* the contents c0 of the connection after the parse (S2N_CHV2_PARSED: the   *)
(* block that the allocator gives for the message holds the bytes, and the   *)
(* fields of the parsed connection point into it) and the contents after the *)
(* two writes of the chain (at bytes below the table of the extensions):     *)
(*  - the table of the parsed extensions (the 704 bytes at connection +      *)
(*    2808) does not wrap around the address space and is apart from the     *)
(*    carved regions of the allocator (the connection, the configuration     *)
(*    and the block of the message carved out), the image and its data, the  *)
(*    stack windows, the thread-local block, the region of the contracts,    *)
(*    the configuration and the memory of AWS-LC;                            *)
(*  - the array of the 20 types of the extensions of the ClientHello and     *)
(*    each type are objects of the data of the image (relocated pointers),   *)
(*    apart from the stack windows, the thread-local block, AWS-LC's memory, *)
(*    the connection, its table and the carved regions;                      *)
(*  - the entry of the parsed table of each of these types has a data        *)
(*    pointer that is NULL only for an empty extension, pointer plus size    *)
(*    does not wrap around, the entry lies in the block of the message and   *)
(*    so is apart from the carved regions and, when the allocation of the    *)
(*    block succeeded, from the regions above and from the type.             *)
(*                                                                           *)
(* THE GUARD. The entries lie inside the block of the message. If the        *)
(* allocation fails the block is at address 0 and the entries lie in         *)
(* (word 0,n), which the invariant does not separate from the image (it only *)
(* keeps the first page free): the leaf of the entries apart from the        *)
(* explicit list (position 18 of the leaves of A79) is false there. It has   *)
(* the guard ~(FST(alloc h (val(word_sub wc rc))) = word 0) right after     *)
(* ~(word_add conn (word 2808) = word 0) in S2N_HB79P_STMT; the other ten    *)
(* leaves are as in s2n_hsl_ch_ghosts_spec.ml. When the chain statement has  *)
(* the guard, the statement of the spec is S2N_HB79P_STMT and the theorem is *)
(* bound to S2N_HSL_CH_B79P at the end of this file.                         *)
(*                                                                           *)
(* The proof works on the invariant unfolded as in the groups B06 and B13 of *)
(* s2n_hsl_ch_ghosts_proof.ml (whose helpers are copied here with the prefix *)
(* S2N_HB79P_): the apartness of the regions, the carved model, the          *)
(* allocator, the relocated pointers of the types. The facts about the hello *)
(* come from S2N_CHV2_PARSED (fields and blocks) and the lengths from the    *)
(* decoder (s2n_ch_bridge_decode.ml). No hypothesis is left.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;

(* ----------------------------------------------------------------------- *)
(* Library: regions, windows, the allocator's blocks (as in the proofs of  *)
(* the groups B06 and B14 of s2n_hsl_ch_ghosts_proof.ml).                  *)
(* ----------------------------------------------------------------------- *)

let S2N_HB79P_LIVE_EX = prove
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

let S2N_HB79P_ALL_EX_NOV = prove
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

let S2N_HB79P_ALL_SUB = prove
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

let S2N_HB79P_CONT_WIN = prove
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

let S2N_HB79P_P0_SUB = prove
 (`contained (word 0:int64,1) (word 0:int64,4096)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HB79P_CARVE_INST =
  SPECL [`regions0:(int64#num)list`; `align:num`;
         `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`;
         `imp "malloc":int64`; `imp "free":int64`; `ea:int64`; `el:num`;
         `ev:num`; `sk:num`; `conn:int64`; `config:int64`; `h:H`;
         `s:armstate`]
       S2N_HCH_CARVE;;

let S2N_HB79P_NOV_SYM = prove
 (`!A B:int64#num. nonoverlapping A B <=> nonoverlapping B A`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_HB79P_WIN1 = prove
 (`!sp:int64 n. 65888 <= n /\ n <= val sp
      ==> contained (word_sub (word_sub sp (word 128)) (word 65760),65760)
                    (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word 128)) (word 65760):int64 =
                word_sub sp (word 65888)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HB79P_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HB79P_WIN2 = prove
 (`!sp:int64 n. 128 <= n /\ n <= val sp
      ==> contained (word_sub sp (word 128),64) (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HB79P_CONT_WIN THEN ASM_ARITH_TAC);;

let S2N_HB79P_STATICD_AT = prove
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

let S2N_HB79P_CONT_NOWRAP = prove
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
let S2N_HB79P_EX_ALL_NOWRAP = prove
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
    MATCH_MP_TAC S2N_HB79P_CONT_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HB79P_ALLOC_NOWRAP = prove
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
  MATCH_MP_TAC S2N_HB79P_EX_ALL_NOWRAP THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on addresses.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_VAL_ADD = prove
 (`!(x:int64) k. val x + k < 2 EXP 64
                 ==> val (word_add x (word k):int64) = val x + k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_HB79P_TB_IN_C = prove
 (`!conn:int64. contained (word_add conn (word 2808),704) (conn,4280)`,
  GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add conn (word 2808)) conn:int64 = word 2808`
  SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the block of a successful allocation: inside a region, apart from the live
   blocks *)
let S2N_HB79P_ALLOC_FACTS = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ ~(FST(alloc h n) = word 0)
     ==> EX (contained (FST(alloc h n),n)) regions /\
         ALL (\(q:int64,m:num). ~(q = FST(alloc h n)) /\
                                nonoverlapping (FST(alloc h n),n) (q,m))
             (live h)`,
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
  ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The hello and its table of parsed extensions: the writes of the chain,  *)
(* the lengths of the decoded hello, the entries of the table.             *)
(* ----------------------------------------------------------------------- *)

(* the bytes of a region above a splice (one write at [a, a + l)) are those
   of the original *)
let S2N_HB79P_SPL1 = prove
 (`!c a l v x m. a + l <= x /\ x + m <= 4280
     ==> s2n_elp_bytes_gcc13_O2
           (s2n_prch_splice_gcc13_O2 c 0 4280 [(a,l,v)]) x m =
         s2n_elp_bytes_gcc13_O2 c x m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND; SUB_0; MULT_CLAUSES; EXP;
              DIV_1] THEN
  MP_TAC(SPECL [`c MOD 2 EXP (8 * a)`;
                `v MOD 2 EXP (8 * l) +
                 2 EXP (8 * l) *
                 (c DIV 2 EXP (8 * (a + l))) MOD 2 EXP (8 * (4280 - (a + l)))`;
                `a:num`; `x:num`; `m:num`] S2N_ESGD_HIGH1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`v MOD 2 EXP (8 * l)`;
                `(c DIV 2 EXP (8 * (a + l))) MOD 2 EXP (8 * (4280 - (a + l)))`;
                `l:num`; `x - a:num`; `m:num`] S2N_ESGD_HIGH1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM(SPECL [`c:num`; `a + l`; `4280 - (a + l)`]
                         s2n_elp_bytes_gcc13_O2)] THEN
  MP_TAC(SPECL [`c:num`; `a + l`; `4280 - (a + l)`; `(x - a) - l`; `m:num`]
         S2N_ESGD_ELP_ELP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(a + l) + ((x - a) - l) = x` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

(* the table of the parsed extensions, in the bytes after the two writes of  *)
(* the chain, is that of the parse                                           *)
let S2N_HB79P_SPL = prove
 (`!(c0:num) (cci:num) (ccx:num) (v1:num) (v2:num) (cond:bool).
     cci = (if cond then c0
            else s2n_prch_splice_gcc13_O2 c0 0 4280 [(162,2,v1)]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [(600,8,v2)]
     ==> s2n_elp_bytes_gcc13_O2 ccx 2808 704 =
         s2n_elp_bytes_gcc13_O2 c0 2808 704`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `cond:bool` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`c0:num`; `600`; `8`; `v2:num`; `2808`; `704`]
           S2N_HB79P_SPL1) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`s2n_prch_splice_gcc13_O2 c0 0 4280 [(162,2,v1)]`; `600`;
                  `8`; `v2:num`; `2808`; `704`] S2N_HB79P_SPL1) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c0:num`; `162`; `2`; `v1:num`; `2808`; `704`]
           S2N_HB79P_SPL1) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN ACCEPT_TAC]]);;

(* a prefix of the list of extensions encodes to at most as many bytes *)
let S2N_HB79P_LEN_PREFIX = prove
 (`!(es:tls_exts) j. LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) <=
                     LENGTH(tls_list tls_extension es)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH; LE_REFL];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH; LE_0];
    ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; TLS_LIST_CLAUSES; LENGTH_APPEND] THEN
  MATCH_MP_TAC LE_ADD2 THEN REWRITE_TAC[LE_REFL] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decoded hello: the sizes of its parts against the length of the       *)
(* message.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_LEN_TLS_LIST_U16 = prove
 (`!cs:int16 list. LENGTH(tls_list tls_u16 cs) = 2 * LENGTH cs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16;
              MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let S2N_HB79P_DECODE_LEN = prove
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
  RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded; S2N_HB79P_LEN_TLS_LIST_U16]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                  S2N_HB79P_LEN_TLS_LIST_U16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* the offset of an extension in the message: the fixed part, the session id,
   the suites, the compression methods, the extensions before it and its
   header all fit in the message (plus the four bytes of its header) *)
let S2N_HB79P_DECODE_EXT_LEN = prove
 (`!l hv hr hsid hcs hcm es hrest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm (SOME es),hrest)
     ==> 44 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm +
         LENGTH(tls_list tls_extension es) <= LENGTH l + 4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_HELLO_BYTES_SOME) THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_bounded; S2N_HB79P_LEN_TLS_LIST_U16]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
                  S2N_HB79P_LEN_TLS_LIST_U16; tls_extensions] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The entries of the table of parsed extensions (S2N_CHV2_FIELDS): the     *)
(* entry of a supported type is zero, or its data pointer is that of an     *)
(* extension of the hello, at an offset in the message.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_INDEX_NOT_MEM = prove
 (`!(t:int16) l. ~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; MEM; LENGTH; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HB79P_ID_LT = prove
 (`!(t:int16). s2n_extension_id_gcc13_O2 t < 21
               ==> MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
         S2N_HB79P_INDEX_NOT_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HB79P_PEXT_DATA = prove
 (`!c off (data:int64) x w.
     S2N_CHV2_PEXT c off data x w
     ==> word(s2n_elp_bytes_gcc13_O2 c off 8):int64 = data`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[S2N_CHV2_PEXT] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HB79P_ENT_SOME = prove
 (`!(c:num) (md:int64) hv hr hsid hcs hcm (es:tls_exts) k.
     S2N_CHV2_FIELDS c 2752 md (ClientHello hv hr hsid hcs hcm (SOME es)) /\
     k < 21
     ==> s2n_elp_bytes_gcc13_O2 c (2808 + 32 * k) 32 = 0 \/
         ?j. j < LENGTH es /\
             word(s2n_elp_bytes_gcc13_O2 c (2808 + 32 * k) 8):int64 =
             word_add (word_add md
               (word(40 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm)))
               (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHV2_FIELDS; option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts` o check (fun th ->
    is_forall(concl th))) THEN
  REWRITE_TAC[S2N_CHV2_PEL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `?j. j < LENGTH (es:tls_exts) /\
                     s2n_extension_id_gcc13_O2 (FST (EL j es)) = k` THENL
   [DISJ2_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "j" &&
      free_in `S2N_CHV2_PEXT` (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HB79P_ID_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HB79P_PEXT_DATA) THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC;
    DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "k")) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC]);;

let S2N_HB79P_ENT_NONE = prove
 (`!(c:num) (md:int64) hv hr hsid hcs hcm k.
     S2N_CHV2_FIELDS c 2752 md (ClientHello hv hr hsid hcs hcm NONE) /\
     k < 21
     ==> s2n_elp_bytes_gcc13_O2 c (2808 + 32 * k) 32 = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHV2_FIELDS; option_DISTINCT; option_INJ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `S2N_CHV2_PEL` (concl th))) THEN
  REWRITE_TAC[S2N_CHV2_PEL; LENGTH; LT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "k")) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let S2N_HB79P_ZERO32 = prove
 (`!c a. s2n_elp_bytes_gcc13_O2 c a 32 = 0
         ==> s2n_elp_bytes_gcc13_O2 c a 8 = 0 /\
             s2n_elp_bytes_gcc13_O2 c (a + 8) 4 = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:num`; `a:num`; `32`; `0`; `8`] S2N_ESGD_ELP_ELP) THEN
  MP_TAC(SPECL [`c:num`; `a:num`; `32`; `8`; `4`] S2N_ESGD_ELP_ELP) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; s2n_elp_bytes_gcc13_O2; DIV_0; MOD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_0; MOD_0; s2n_elp_bytes_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_HB79P_VAL_WORD32_BYTES = prove
 (`!c a. val(word(s2n_elp_bytes_gcc13_O2 c a 4):int32) =
         s2n_elp_bytes_gcc13_O2 c a 4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HB79P_ENTRY = prove
 (`!(c:num) (md:int64) (n:num) hv hr hsid hcs hcm hes k.
     S2N_CHV2_FIELDS c 2752 md (ClientHello hv hr hsid hcs hcm hes) /\
     S2N_CHV2_IN c 2752 md n /\
     (!es. hes = SOME es
           ==> 44 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm +
               LENGTH(tls_list tls_extension es) < 2 EXP 64) /\
     k < 21
     ==> contained (s2n_elp_pdata_gcc13_O2
                      (s2n_elp_bytes_gcc13_O2 c 2808 704) k,
                    val(s2n_elp_psize_gcc13_O2
                          (s2n_elp_bytes_gcc13_O2 c 2808 704) k))
                   (md,n) /\
         (val(s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 2808 704) k) =
          0 \/
          ?ofs. 0 < ofs /\ ofs < 2 EXP 64 /\
                s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 2808 704) k =
                word_add md (word ofs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 2808 704)
                  (32 * k) 8 =
                s2n_elp_bytes_gcc13_O2 c (2808 + 32 * k) 8` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESGD_ELP_ELP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 2808 704)
                  (32 * k + 8) 4 =
                s2n_elp_bytes_gcc13_O2 c (2808 + (32 * k + 8)) 4` ASSUME_TAC
   THENL [MATCH_MP_TAC S2N_ESGD_ELP_ELP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_psize_gcc13_O2] THEN
  ASM_REWRITE_TAC[S2N_HB79P_VAL_WORD32_BYTES] THEN
  UNDISCH_TAC `S2N_CHV2_IN c 2752 md n` THEN
  REWRITE_TAC[S2N_CHV2_IN; S2N_CHV2_BLOB_IN] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2752 + 56 + 32 * k = 2808 + 32 * k`;
                  ARITH_RULE `(2808 + 32 * k) + 8 = 2808 + (32 * k + 8)`] THEN
  DISCH_TAC THEN
  (* the containment holds for every entry *)
  SUBGOAL_THEN
   `contained (word (s2n_elp_bytes_gcc13_O2 c (2808 + 32 * k) 8):int64,
               s2n_elp_bytes_gcc13_O2 c (2808 + (32 * k + 8)) 4) (md,n)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `s2n_elp_bytes_gcc13_O2 c (2808 + (32 * k + 8)) 4 = 0` THENL
     [ASM_REWRITE_TAC[CONTAINED_TRIVIAL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the zero entry, or the entry of an extension of the hello *)
  UNDISCH_TAC `S2N_CHV2_FIELDS c 2752 md (ClientHello hv hr hsid hcs hcm hes)`
  THEN
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`c:num`; `md:int64`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `k:num`] S2N_HB79P_ENT_NONE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_HB79P_ZERO32) THEN
    REWRITE_TAC[ARITH_RULE `(2808 + 32 * k) + 8 = 2808 + (32 * k + 8)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`c:num`; `md:int64`; `hv:int16`; `hr:byte list`;
                  `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                  `es:tls_exts`; `k:num`] S2N_HB79P_ENT_SOME) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HB79P_ZERO32) THEN
      REWRITE_TAC[ARITH_RULE `(2808 + 32 * k) + 8 = 2808 + (32 * k + 8)`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      EXISTS_TAC `(40 + LENGTH (hsid:byte list) + 2 * LENGTH (hcs:int16 list)
                   + LENGTH (hcm:byte list)) +
                  (LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4)` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts` o check (fun th ->
        is_forall(concl th) && free_in `2 EXP 64` (concl th))) THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`es:tls_exts`; `j:num`] S2N_HB79P_LEN_PREFIX) THEN
      DISCH_TAC THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]]]);;

(* the ids of the 20 types of the ClientHello list are below 21 *)
let S2N_HB79P_IANA_B = prove
 (`!x. MEM x [43; 10; 51; 13; 0; 16; 13172; 5; 18; 1; 35; 11; 65025; 65281;
              44; 57; 45; 42; 23; 41]
       ==> s2n_extension_id_gcc13_O2 (word x:int16) < 21`,
  REWRITE_TAC[MEM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HB79P_IANA_ID = prove
 (`!j. j < 20 ==> s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) < 21`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_IANA] THEN
  MATCH_MP_TAC S2N_HB79P_IANA_B THEN
  MATCH_MP_TAC MEM_EL THEN CONV_TAC(RAND_CONV LENGTH_CONV) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the parsed table.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_PARSED_FI = prove
 (`!c0e c0 (md:int64) n wc fl v r sid cs m e.
     S2N_CHV2_PARSED c0e c0 md n wc fl (ClientHello v r sid cs m e)
     ==> S2N_CHV2_FIELDS c0 2752 md (ClientHello v r sid cs m e) /\
         S2N_CHV2_IN c0 2752 md n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_PARSED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the bound that the entry lemma asks for, from the decode of the hello *)
let S2N_HB79P_EXT_BOUND = prove
 (`!l hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 l =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     LENGTH l < 2 EXP 32
     ==> (!es. hes = SOME es
               ==> 44 + LENGTH hsid + 2 * LENGTH hcs + LENGTH hcm +
                   LENGTH(tls_list tls_extension es) < 2 EXP 64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `es:tls_exts` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                `es:tls_exts`; `hrest:byte list`]
               S2N_HB79P_DECODE_EXT_LEN) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME `LENGTH (l:byte list) < 2 EXP 32`) THEN
  ARITH_TAC);;

(* an address in a block that does not wrap *)
let S2N_HB79P_VAL_IN_BLOCK = prove
 (`!(a:int64) sz (md:int64) n.
     contained (a,sz) (md,n) /\ 0 < sz /\ val md + n < 2 EXP 64
     ==> val a = val md + val (word_sub a md) /\
         val (word_sub a md) + sz <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `contained (a:int64,sz) (md:int64,n)` THEN
  REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `a = word_add md (word_sub a md):int64` MP_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_HB79P_E9 = prove
 (`!(a:int64) sz (md:int64) n.
     contained (a,sz) (md,n) /\ val md + n < 2 EXP 64
     ==> val a + sz < 2 EXP 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `sz = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN ARITH_TAC;
    MP_TAC(SPECL [`a:int64`; `sz:num`; `md:int64`; `n:num`]
           S2N_HB79P_VAL_IN_BLOCK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let S2N_HB79P_E8 = prove
 (`!(a:int64) sz (md:int64) n.
     contained (a,sz) (md,n) /\
     (sz = 0 \/ ?ofs. 0 < ofs /\ ofs < 2 EXP 64 /\
                      a = word_add md (word ofs)) /\
     val md + n < 2 EXP 64 /\ a = word 0
     ==> sz = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `sz = 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `sz:num`; `md:int64`; `n:num`]
         S2N_HB79P_VAL_IN_BLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val (a:int64) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `a:int64 = word 0`
      then MP_TAC(AP_TERM `val:int64->num` th) THEN REWRITE_TAC[VAL_WORD_0]
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (a:int64) md = word ofs` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `a:int64 = word_add md (word ofs)`
      then GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]
      else NO_TAC) THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `val (word_sub (a:int64) md) = ofs` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `word_sub (a:int64) md = word ofs`
      then REWRITE_TAC[th; VAL_WORD; DIMINDEX_64] else NO_TAC) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ----------------------------------------------------------------------- *)
(* The tactics: the invariant unfolded with the apartness facts of the     *)
(* entry state (the group B06), the relocated pointers of the types (the   *)
(* group B13).                                                             *)
(* ----------------------------------------------------------------------- *)

let S2N_HB79P_STRIP_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_HB79P_INTRO2 defs =
  REPEAT GEN_TAC THEN
  REWRITE_TAC([S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
               s2n_srv_env_stack] @ defs) THEN
  S2N_HB79P_STRIP_TAC;;

(* normalise the assumptions with the scalar ghost equations read C s = v   *)
let s2n_hb79p_scalar_gh th =
  let c = concl th in
  is_eq c &&
  (let l,r = dest_eq c in
   is_var r && not(free_in r l) &&
   (match l with
      Comb(Comb(Const("read",_),_),sv) -> sv = `s:armstate`
    | _ -> false));;

let S2N_HB79P_GHNORM_TAC : tactic =
  fun (asl,w) ->
    let done_ = ref [] in
    let rec step (asl,w) =
      let eqs = filter (fun (_,th) -> s2n_hb79p_scalar_gh th) asl in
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
let S2N_HB79P_RESOLVE_CONN : tactic =
  FIRST_ASSUM(fun cth ->
    if concl cth = `~((conn:int64) = word 0)` then
      RULE_ASSUM_TAC(fun th ->
        match concl th with
          Comb(Comb(Const("==>",_),p),_) when p = concl cth -> MP th cth
        | _ -> th)
    else NO_TAC);;

let S2N_HB79P_START defs =
  S2N_HB79P_INTRO2 defs THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_HB79P_RESOLVE_CONN THEN S2N_HB79P_GHNORM_TAC;;

let S2N_HB79P_APART_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_int_heap;
   s2n_srv_heap; s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
   LET_DEF; LET_END_DEF];;

(* expand the lists of the apartness facts into atoms *)
let s2n_hb79p_nov_list_fact th =
  match concl th with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
      (try is_list l with Failure _ -> false) ||
      (match l with Comb(Comb(Const("APPEND",_),_),_) -> true | _ -> false)
  | _ -> false;;

let S2N_HB79P_EXPAND_NOV : tactic =
  let one = FIRST_X_ASSUM(fun th ->
    if s2n_hb79p_nov_list_fact th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL; ALL_APPEND] th))
    else NO_TAC) in
  REPEAT one;;

let s2n_hb79p_have tm tac = SUBGOAL_THEN tm ASSUME_TAC THENL [tac; ALL_TAC];;

(* the atoms for the apartness groups: live blocks inside regions, carving *)
let S2N_HB79P_APART_BASE_TAC =
  s2n_hb79p_have `EX (contained (conn:int64,4280)) regions0`
    (MATCH_MP_TAC S2N_HB79P_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hb79p_have `EX (contained (config:int64,552)) regions0`
    (MATCH_MP_TAC S2N_HB79P_LIVE_EX THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr0:H->armstate->bool`;
       `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `h:H`; `s:armstate`] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
  s2n_hb79p_have `ALL (nonoverlapping (word 0:int64,1)) regions0`
    (FIRST_ASSUM(fun th ->
      if concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions0`
      then ACCEPT_TAC(MP (SPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                                 `regions0:(int64#num)list`]
                                S2N_HB79P_ALL_SUB)
                         (CONJ S2N_HB79P_P0_SUB th))
      else NO_TAC)) THEN
  MP_TAC S2N_HB79P_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC;;

(* the apartness of the regions of the entry state, B06 and EA13 *)
let s2n_hb79p_tm_p0 = `(word 0:int64,4096)`;;
let s2n_hb79p_tm_z0 = `(word 0:int64,1)`;;
let s2n_hb79p_tm_i = `(word pc:int64,846976)`;;
let s2n_hb79p_tm_d = `(word (pc + 1016080):int64,205832)`;;
let s2n_hb79p_tm_e = `(ea:int64,el:num)`;;
let s2n_hb79p_tm_t = `(tlsb:int64,36)`;;
let s2n_hb79p_tm_k = `(ka:int64,kl:num)`;;
let s2n_hb79p_tm_c = `(conn:int64,4280)`;;
let s2n_hb79p_tm_g = `(config:int64,552)`;;
let s2n_hb79p_tm_w = `(word_sub (sp:int64) (word (sk + nw)),sk + nw)`;;
let s2n_hb79p_tm_wa =
  `(word_sub (word_sub (sp:int64) (word 128)) (word 65760),65760)`;;
let s2n_hb79p_tm_wb = `(word_sub (sp:int64) (word 128),64)`;;

let s2n_hb79p_all_nov x l =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),l);;
let s2n_hb79p_nov x y =
  list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,[x;y]);;
let s2n_hb79p_regions0 = `regions0:(int64#num)list`;;
let s2n_hb79p_carved =
  `s2n_hsee_carves [(conn:int64,4280); (config:int64,552)] regions0`;;

let s2n_hb79p_is_atom_nov th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | _ -> false;;

let S2N_HB79P_NOVLIST_TAC (xs:term list) =
  EVERY(map (fun x ->
    s2n_hb79p_have
      (s2n_hb79p_all_nov x s2n_hb79p_regions0)
      (FIRST_ASSUM(fun th ->
        if concl th = s2n_hb79p_all_nov s2n_hb79p_tm_w s2n_hb79p_regions0
        then
          FIRST_ASSUM(fun cth ->
            if concl cth =
              mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,x),
                                   s2n_hb79p_tm_w)
            then ACCEPT_TAC(MP (SPECL [x; s2n_hb79p_tm_w; s2n_hb79p_regions0]
                                   S2N_HB79P_ALL_SUB) (CONJ cth th))
            else NO_TAC)
        else NO_TAC))) xs);;

(* the apartness of the carved regions *)
let S2N_HB79P_CARVED_TAC (xs:term list) =
  EVERY(map (fun x ->
    s2n_hb79p_have (s2n_hb79p_all_nov x s2n_hb79p_carved)
      (MATCH_MP_TAC S2N_HSEE_CARVES_APART THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)) xs);;

(* the atoms with the connection and the configuration *)
let S2N_HB79P_ATOMS_TAC (xs:term list) =
  EVERY(map (fun x ->
    EVERY(map (fun y ->
      s2n_hb79p_have (s2n_hb79p_nov x y)
        (FIRST_ASSUM(fun exh ->
           match concl exh with
             Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),_)
               when b = y ->
               FIRST_ASSUM(fun lh ->
                 if concl lh = s2n_hb79p_all_nov x s2n_hb79p_regions0
                 then ACCEPT_TAC(MP (SPECL [x; y; s2n_hb79p_regions0]
                                       S2N_HB79P_ALL_EX_NOV) (CONJ lh exh))
                 else NO_TAC)
           | _ -> NO_TAC)))
      [s2n_hb79p_tm_c; s2n_hb79p_tm_g])) xs);;

(* the offsets pc + k of the terms word(pc + k) of a term *)
let s2n_hb79p_pc_offsets (tm:term) =
  setify(mapfilter (fun t ->
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),pcv),k))
        when pcv = `pc:num` && is_numeral k -> dest_small_numeral k
    | _ -> failwith "no") (find_terms (fun t -> true) tm));;

(* the slot facts have the form word_add (word pc) (word k) *)
let s2n_hb79p_slot_norm th =
  if can (find_term (fun t -> match t with
        Comb(Comb(Const("word_add",_),Comb(Const("word",_),pcv)),
             Comb(Const("word",_),k)) -> pcv = `pc:num` && is_numeral k
      | _ -> false)) (concl th)
  then REWRITE_RULE[GSYM WORD_ADD] th else th;;

let s2n_hb79p_numnorm th =
  CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV))
    (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th);;
(* tys k = word(pc + t) from the instance of the table fact and the slot *)
let s2n_hb79p_b13_tys_eq k (asl:(string*thm)list) : thm =
  let kk = mk_small_numeral k in
  let a112 = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c && fst(dest_forall c) = `j:num` &&
      free_in `tys:num->int64` c) asl) in
  let inst = MP (SPEC kk a112) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop
    `(<):num->num->bool` kk `20`))) in
  let c1 = s2n_hb79p_numnorm (CONJUNCT1 inst) in
  let slot = snd(find (fun (_,th) -> concl th = mk_eq(lhs(concl c1),
        `word 0:int64`) || (is_eq(concl th) && lhs(concl th) = lhs(concl c1) &&
        is_comb(rhs(concl th)) && rator(rhs(concl th)) = `word:num->int64`))
          asl) in
  TRANS (SYM c1) slot;;
let S2N_HB79P_B13_TYS_TAC k : tactic = fun (asl,w) ->
  let eq = s2n_hb79p_b13_tys_eq k asl in
  (SUBST1_TAC eq THEN MATCH_MP_TAC S2N_HB79P_STATICD_AT THEN
   REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC])
  (asl,w);;

let S2N_HB79P_B13_PREP =
  S2N_HB79P_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static; s2n_lib_static_ch; LET_DEF; LET_END_DEF]
                      THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at (1048888 :: map (fun j -> 1028416 + 8 * j) (0--19)))
      THEN
  RULE_ASSUM_TAC s2n_hb79p_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)));;


(* the stack windows of the groups of the statement are inside the window   *)
(* of the entry state                                                       *)
let S2N_HB79P_SUBWIN_TAC =
  s2n_hb79p_have `contained (word_sub (word_sub (sp:int64) (word 128))
                       (word 65760),65760)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HB79P_WIN1 THEN
     UNDISCH_TAC `65888 <= sk + nw` THEN
     UNDISCH_TAC `sk + nw <= val (sp:int64)` THEN ARITH_TAC) THEN
  s2n_hb79p_have `contained (word_sub (sp:int64) (word 128),64)
                       (word_sub sp (word (sk + nw)),sk + nw)`
    (MATCH_MP_TAC S2N_HB79P_WIN2 THEN
     UNDISCH_TAC `65888 <= sk + nw` THEN
     UNDISCH_TAC `sk + nw <= val (sp:int64)` THEN ARITH_TAC);;

(* the premises of a leaf *)
let S2N_HB79P_INTRO : tactic = REPEAT(GEN_TAC ORELSE DISCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statics: the array and the types of the extensions of the ClientHello *)
(* are objects of the data of the image (relocated pointers), with the IANA  *)
(* values of the static data.                                                *)
(* ------------------------------------------------------------------------- *)

(* iana k = word v from the table facts and the static data of the type *)
let s2n_hb79p_iana_eq k (asl:(string*thm)list) : thm =
  let kk = mk_small_numeral k in
  let a112 = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c && fst(dest_forall c) = `j:num` &&
      free_in `tys:num->int64` c) asl) in
  let inst = MP (SPEC kk a112) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop
    `(<):num->num->bool` kk `20`))) in
  let c2 = CONJUNCT1(CONJUNCT2 inst) in
  let teq = s2n_hb79p_b13_tys_eq k asl in
  let c2' = REWRITE_RULE[teq] c2 in
  let st = snd(find (fun (_,th) ->
      is_eq(concl th) && lhs(concl th) = lhs(concl c2') &&
      is_comb(rhs(concl th)) &&
      (try fst(dest_const(rator(rhs(concl th)))) = "word" with _ -> false))
      asl) in
  TRANS (SYM c2') st;;

let S2N_HB79P_IANA_TAC k : tactic = fun (asl,w) ->
  let eq = s2n_hb79p_iana_eq k asl in
  if not(can (find_term (fun t -> t = lhs(concl eq))) w)
  then failwith "S2N_HB79P_IANA_TAC: other index" else
  let v = rand(rhs(concl eq)) in
  (SUBST1_TAC eq THEN MP_TAC(SPEC v S2N_HB79P_IANA_B) THEN
   REWRITE_TAC[MEM; ARITH_EQ]) (asl,w);;

let S2N_HB79P_FACTS_B_CONCL =
 `n = 20 /\ S2N_CHV2_STATICD pc (arr:int64,8 * n) /\
  (!j. j < n ==> S2N_CHV2_STATICD pc ((tys:num->int64) j,40)) /\
  (!j. j < n ==> s2n_extension_id_gcc13_O2 ((iana:num->int16) j) < 21)`;;

let s2n_hb79p_b79p_vs,s2n_hb79p_b79p_ant =
  let vs,body = strip_forall (s2n_hsl_ch_stmt "B79P") in
  vs,fst(dest_imp body);;

let S2N_HB79P_FACTS_B_STMT =
  list_mk_forall(s2n_hb79p_b79p_vs,
    mk_imp(s2n_hb79p_b79p_ant,S2N_HB79P_FACTS_B_CONCL));;

let S2N_HB79P_FACTS_B_TAC =
  S2N_HB79P_B13_PREP THEN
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
  REPEAT CONJ_TAC THENL
   [REFL_TAC;
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    MATCH_MP_TAC S2N_HB79P_STATICD_AT THEN
    REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    FIRST (map S2N_HB79P_B13_TYS_TAC (0--19));
    CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
    FIRST (map S2N_HB79P_IANA_TAC (0--19))];;

let S2N_HB79P_FACTS_B = prove(S2N_HB79P_FACTS_B_STMT, S2N_HB79P_FACTS_B_TAC);;

(* ----------------------------------------------------------------------- *)
(* The statement and the proof of the leaves.                              *)
(* ----------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The statement: the 11 leaves of the group B79P, with the leaf of the      *)
(* entries of the parsed table apart from the library, the stack and the     *)
(* connection (position 18 of the leaves of A79) under the guard that the    *)
(* allocation of the block of the message succeeds: at FST(alloc h n) = word *)
(* 0 the entries lie in (word 0,n), which the invariant does not separate    *)
(* from the image.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hb79p_guard =
 `~(FST((alloc:H->num->int64#H) (h:H) (val(word_sub (wc:int32) (rc:int32))))
    = word 0)`;;

let s2n_hb79p_ne_tm = `~(word_add (conn:int64) (word 2808) = word 0)`;;

let rec s2n_hb79p_add_guard tm =
  if is_forall tm then
    let v,b = dest_forall tm in mk_forall(v,s2n_hb79p_add_guard b)
  else if is_imp tm then
    let p,q = dest_imp tm in
    if p = s2n_hb79p_ne_tm then mk_imp(p,mk_imp(s2n_hb79p_guard,q))
    else mk_imp(p,s2n_hb79p_add_guard q)
  else tm;;

(* a leaf that has the guard already (in the spec) is kept as it is *)
let s2n_hb79p_has_guard tm =
  can (find_term (fun t -> t = s2n_hb79p_guard)) tm;;

let S2N_HB79P_LEAVES =
  let ls = s2n_hsl_ch_a79_par in
  mapi (fun i l -> if i = 9 && not(s2n_hb79p_has_guard l)
                   then s2n_hb79p_add_guard l else l) ls;;

let S2N_HB79P_STMT =
  list_mk_forall(s2n_hb79p_b79p_vs,
    mk_imp(s2n_hb79p_b79p_ant,list_mk_conj S2N_HB79P_LEAVES));;

(* ------------------------------------------------------------------------- *)
(* The proof of the leaves: the invariant unfolded with the apartness facts  *)
(* of the entry state (the preparation of the group B06 of the ghost         *)
(* extraction).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_PREP =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ant ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS(MP (SPEC_ALL S2N_HB79P_FACTS_B) ant)) THEN MP_TAC ant) THEN
  S2N_HB79P_START S2N_HB79P_APART_DEFS THEN S2N_HB79P_EXPAND_NOV THEN
  S2N_HB79P_APART_BASE_TAC THEN S2N_HB79P_SUBWIN_TAC THEN
  s2n_hb79p_have `s2n_hsee_carves_ok [(conn:int64,4280); (config:int64,552)]`
    (REWRITE_TAC[s2n_hsee_carves_ok] THEN
     REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]) THEN
  S2N_HB79P_NOVLIST_TAC [s2n_hb79p_tm_wa; s2n_hb79p_tm_wb] THEN
  S2N_HB79P_CARVED_TAC [s2n_hb79p_tm_p0; s2n_hb79p_tm_i; s2n_hb79p_tm_d;
    s2n_hb79p_tm_t; s2n_hb79p_tm_k; s2n_hb79p_tm_w; s2n_hb79p_tm_wa;
    s2n_hb79p_tm_wb; s2n_hb79p_tm_z0; s2n_hb79p_tm_e] THEN
  S2N_HB79P_ATOMS_TAC [s2n_hb79p_tm_p0; s2n_hb79p_tm_i; s2n_hb79p_tm_d;
    s2n_hb79p_tm_e; s2n_hb79p_tm_t; s2n_hb79p_tm_k; s2n_hb79p_tm_w;
    s2n_hb79p_tm_wa; s2n_hb79p_tm_wb; s2n_hb79p_tm_z0];;

(* ------------------------------------------------------------------------- *)
(* Facts shared by the leaves: the length of the message, the block of the   *)
(* allocation does not wrap around.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_MAINFACTS_TAC : tactic =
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
   `val (FST((alloc:H->num->int64#H) (h:H) (val (word_sub (wc:int32) rc)))) +
    val (word_sub wc rc) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_CASES_TAC
     `FST((alloc:H->num->int64#H) (h:H) (val (word_sub (wc:int32) rc))) =
      word 0` THENL
     [ASM_REWRITE_TAC[VAL_WORD_0] THEN
      UNDISCH_TAC `val (word_sub (wc:int32) rc) < 2 EXP 32` THEN ARITH_TAC;
      MP_TAC(SPECL [`regions0:(int64#num)list`; `align:num`;
                    `heap_repr0:H->armstate->bool`;
                    `live0:H->(int64#num)list`; `alloc:H->num->int64#H`;
                    `free:H->int64->H`; `h:H`; `s:armstate`;
                    `val (word_sub (wc:int32) rc)`]
                   S2N_HB79P_ALLOC_NOWRAP) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val (FST((alloc:H->num->int64#H) (h:H) (val (word_sub (wc:int32) rc)))) +
    val (word_sub wc rc) <= 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (match concl th with
            Comb(Comb(Const("<",_),lhs),_) ->
              free_in `val (FST((alloc:H->num->int64#H) (h:H)
                         (val (word_sub (wc:int32) rc))))` lhs
          | _ -> false)
      then MP_TAC th THEN ARITH_TAC else NO_TAC);
    ALL_TAC];;

(* 0 < the length of the message, from the decode of the hello *)
let S2N_HB79P_POS_TAC : tactic =
  FIRST_ASSUM(fun dec ->
    let c1 = CONJUNCT1(MATCH_MP S2N_HB79P_DECODE_LEN dec) in
    FIRST_ASSUM(fun lf ->
      if concl lf = `LENGTH (l:byte list) = val (word_sub (wc:int32) rc)`
      then SUBGOAL_THEN `0 < val (word_sub (wc:int32) rc)` ASSUME_TAC THENL
            [MP_TAC c1 THEN MP_TAC lf THEN ARITH_TAC; ALL_TAC]
      else NO_TAC));;

(* a region apart from the carved regions of the message block, from its     *)
(* apartness from the regions without it                                    *)
let S2N_HB79P_R2_APART : tactic =
  MATCH_MP_TAC ALLOC_IB_CARVE_APART THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HB79P_LEAF2_TAC =
  S2N_HB79P_INTRO THEN S2N_HB79P_POS_TAC THEN
  MATCH_MP_TAC(SPECL [`word_add (conn:int64) (word 2808)`; `704`;
                      `conn:int64`; `4280`] ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC S2N_HB79P_TB_IN_C; S2N_HB79P_R2_APART];;

(* keep only the facts that the leaves use: the regions and the allocator    *)
let s2n_hb79p_keep (c:term) : bool =
  let hn t = try fst(dest_const(fst(strip_comb t))) with Failure _ -> "" in
  let has_read = can (find_term (fun t ->
    is_const t && fst(dest_const t) = "read")) c in
  let all_ok =
    hn c = "ALL" &&
    (let f = rand(rator c) in
     (is_comb f && (try fst(dest_const(rator f)) = "nonoverlapping"
                    with Failure _ -> false)) ||
     (is_abs f || is_comb f) && free_in `2 EXP 64` f) in
  (not has_read) &&
  (mem (hn c) ["nonoverlapping"; "contained"; "EX"; "MEM";
               "allocator_model"; "s2n_hsee_carves_ok"; "aligned"] ||
   all_ok ||
   c = `(heap_repr0:H->armstate->bool) (h:H) (s:armstate)` ||
   c = `~(conn:int64 = word 0)` || c = `~(conn:int64 = config)` ||
   (hn c = "<=" && free_in `2 EXP 64` c) ||
   (hn c = "<" && free_in `2 EXP 32` c) ||
   (hn c = "<" && free_in `val (word_sub (wc:int32) rc)` c) ||
   (is_eq c && lhand c = `LENGTH (l:byte list)`) ||
   (is_eq c && lhand c = `n:num`) ||
   free_in `S2N_CHV2_STATICD` c ||
   free_in `s2n_extension_id_gcc13_O2` c);;

let S2N_HB79P_KEEP : tactic =
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY ASSUME_TAC
      (filter (fun th -> s2n_hb79p_keep(concl th)) (rev ths)));;

let S2N_HB79P_CLOSE_ATOMS : tactic =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];;

(* the table of the extensions is apart from the library, the stack, ... *)
let S2N_HB79P_LEAF3_TAC =
  S2N_HB79P_INTRO THEN
  MATCH_MP_TAC(SPECL [`word_add (conn:int64) (word 2808)`; `704`;
                      `conn:int64`; `4280`] ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC S2N_HB79P_TB_IN_C; S2N_HB79P_CLOSE_ATOMS];;

let S2N_HB79P_NOV_SUB = prove
 (`!a b c:int64#num. contained a b /\ nonoverlapping b c
                     ==> nonoverlapping a c`,
  MESON_TAC[CONTAINED_NONOVERLAPPING; S2N_HB79P_NOV_SYM]);;

(* apartness of a region of the static data of the image from a stack window,
   the TLS block, the AWS-LC region and the connection with its table *)
let s2n_hb79p_dd = `(word (pc + 1016080):int64,205832)`;;

let S2N_HB79P_DD_APART : tactic =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST
   [ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (* a stack window inside the window of the call *)
    ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN
    MATCH_MP_TAC(SPECL [s2n_hb79p_tm_wa; s2n_hb79p_tm_w; s2n_hb79p_dd]
                       S2N_HB79P_NOV_SUB) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN
    MATCH_MP_TAC(SPECL [s2n_hb79p_tm_wb; s2n_hb79p_tm_w; s2n_hb79p_dd]
                       S2N_HB79P_NOV_SUB) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    (* the table of the extensions, inside the connection *)
    ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN
    MATCH_MP_TAC(SPECL [`(word_add (conn:int64) (word 2808),704)`;
                        s2n_hb79p_tm_c; s2n_hb79p_dd] S2N_HB79P_NOV_SUB) THEN
    CONJ_TAC THENL
     [MATCH_ACCEPT_TAC S2N_HB79P_TB_IN_C;
      ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]];;

let S2N_HB79P_STATICD_FACT (x:term) : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = mk_comb(`S2N_CHV2_STATICD pc`,x)
    then MP_TAC th THEN REWRITE_TAC[S2N_CHV2_STATICD] else NO_TAC);;

let S2N_HB79P_LEAF4_TAC =
  S2N_HB79P_INTRO THEN
  MATCH_MP_TAC(SPECL [`arr:int64`; `8 * n`; `word (pc + 1016080):int64`;
                      `205832`] ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL
   [S2N_HB79P_STATICD_FACT `(arr:int64,8 * n)`; S2N_HB79P_DD_APART];;

let S2N_HB79P_LEAF5_TAC =
  S2N_HB79P_INTRO THEN S2N_HB79P_POS_TAC THEN
  MATCH_MP_TAC(SPECL [`arr:int64`; `8 * n`; `word (pc + 1016080):int64`;
                      `205832`] ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL
   [S2N_HB79P_STATICD_FACT `(arr:int64,8 * n)`; S2N_HB79P_R2_APART];;

let S2N_HB79P_STATICJ_FACT : tactic =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && free_in `S2N_CHV2_STATICD` (concl th) &&
       free_in `tys:num->int64` (concl th) then
      MP_TAC(SPEC `j:num` th) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[S2N_CHV2_STATICD]]
    else NO_TAC);;

let S2N_HB79P_LEAF6_TAC =
  S2N_HB79P_INTRO THEN
  MATCH_MP_TAC(SPECL [`(tys:num->int64) j`; `40`;
                      `word (pc + 1016080):int64`; `205832`]
                     ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL [S2N_HB79P_STATICJ_FACT; S2N_HB79P_DD_APART];;

let S2N_HB79P_LEAF7_TAC =
  S2N_HB79P_INTRO THEN S2N_HB79P_POS_TAC THEN
  MATCH_MP_TAC(SPECL [`(tys:num->int64) j`; `40`;
                      `word (pc + 1016080):int64`; `205832`]
                     ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL [S2N_HB79P_STATICJ_FACT; S2N_HB79P_R2_APART];;

let S2N_HB79P_MAINFACTS2_TAC : tactic =
  SUBGOAL_THEN `LENGTH (l:byte list) < 2 EXP 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun lf ->
      if concl lf = `LENGTH (l:byte list) = val (word_sub (wc:int32) rc)`
      then FIRST_ASSUM(fun lt ->
        if concl lt = `val (word_sub (wc:int32) rc) < 2 EXP 32`
        then MP_TAC lf THEN MP_TAC lt THEN ARITH_TAC else NO_TAC)
      else NO_TAC);
    ALL_TAC];;

let s2n_hb79p_has_const (name:string) (tm:term) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

(* the facts of the entry of the table for the type j, in the proofs of the  *)
(* leaves 8 to 11 of the group (positions 16 to 19 of the leaves of A79),    *)
(* after the introduction of the premises                                    *)
let S2N_HB79P_ENTRY_PREP : tactic =
  FIRST_ASSUM(fun pth ->
    if free_in `S2N_CHV2_PARSED` (concl pth) then
      let fi = MATCH_MP S2N_HB79P_PARSED_FI pth in
      ASSUME_TAC (CONJUNCT1 fi) THEN ASSUME_TAC (CONJUNCT2 fi)
    else NO_TAC) THEN
  FIRST_ASSUM(fun eqs ->
    if is_conj(concl eqs) && free_in `s2n_prch_splice_gcc13_O2` (concl eqs)
    then
      let [e1;e2;e3] = CONJUNCTS eqs in
      let spl = MATCH_MP S2N_HB79P_SPL (CONJ e1 e2) in
      SUBST_ALL_TAC(TRANS e3 spl)
    else NO_TAC) THEN
  FIRST_ASSUM(fun dec ->
    if is_eq(concl dec) && free_in `s2n_get_client_hello_gcc13_O2` (concl dec)
    then
      FIRST_ASSUM(fun lt ->
        if concl lt = `LENGTH (l:byte list) < 2 EXP 32`
        then ASSUME_TAC(MATCH_MP S2N_HB79P_EXT_BOUND (CONJ dec lt))
        else NO_TAC)
    else NO_TAC) THEN
  MP_TAC(SPECL [`c0:num`;
                `FST((alloc:H->num->int64#H) (h:H)
                     (val (word_sub (wc:int32) rc)))`;
                `val (word_sub (wc:int32) rc)`;
                `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `hes:tls_exts option`;
                `s2n_extension_id_gcc13_O2 ((iana:num->int16) j)`]
               S2N_HB79P_ENTRY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) && free_in `2 EXP 64` (concl th) &&
           s2n_hb79p_has_const "tls_list" (concl th)
        then ACCEPT_TAC th else NO_TAC);
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) &&
           free_in `s2n_extension_id_gcc13_O2` (concl th) &&
           free_in `iana:num->int16` (concl th) &&
           not(free_in `S2N_CHV2_STATICD` (concl th))
        then MP_TAC(SPEC `j:num` th) THEN
             ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]
        else NO_TAC)];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the terms of the entry j *)
let s2n_hb79p_pd =
 `s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c0 2808 704)
    (s2n_extension_id_gcc13_O2 ((iana:num->int16) j))`;;
let s2n_hb79p_sz =
 `val (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c0 2808 704)
        (s2n_extension_id_gcc13_O2 ((iana:num->int16) j)))`;;
let s2n_hb79p_md =
 `FST((alloc:H->num->int64#H) (h:H) (val (word_sub (wc:int32) rc)))`;;
let s2n_hb79p_nn = `val (word_sub (wc:int32) rc)`;;

let S2N_HB79P_LEAF8_FIN : tactic =
  MP_TAC(SPECL [s2n_hb79p_pd; s2n_hb79p_sz; s2n_hb79p_md; s2n_hb79p_nn]
               S2N_HB79P_E8) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];;

let S2N_HB79P_LEAF9_FIN : tactic =
  MP_TAC(SPECL [s2n_hb79p_pd; s2n_hb79p_sz; s2n_hb79p_md; s2n_hb79p_nn]
               S2N_HB79P_E9) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];;

let S2N_HB79P_LEAF11_FIN : tactic =
  MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HB79P_PRE_ENTRY : tactic =
  S2N_HB79P_INTRO THEN S2N_HB79P_POS_TAC THEN S2N_HB79P_ENTRY_PREP;;

let S2N_HB79P_LEAF8_TAC = S2N_HB79P_PRE_ENTRY THEN S2N_HB79P_LEAF8_FIN;;
let S2N_HB79P_LEAF9_TAC = S2N_HB79P_PRE_ENTRY THEN S2N_HB79P_LEAF9_FIN;;
let S2N_HB79P_LEAF11_TAC = S2N_HB79P_PRE_ENTRY THEN S2N_HB79P_LEAF11_FIN;;

(* a block of the allocator is apart from the live blocks other than itself  *)
let S2N_HB79P_LIVE_NOV = prove
 (`!(p:int64) n (q:int64) m (live:(int64#num)list).
     ALL (\(q:int64,m:num). ~(q = p) /\ nonoverlapping (p,n) (q,m)) live /\
     MEM (q,m) live
     ==> nonoverlapping (p,n) (q,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(q:int64,m:num)`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[]);;

(* the block of the message *)
let s2n_hb79p_mdnn = mk_pair(s2n_hb79p_md,s2n_hb79p_nn);;

let s2n_hb79p_blk_apart (y:term) : term =
  mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                  s2n_hb79p_mdnn),y);;

(* the block of the message is apart from a live block *)
let S2N_HB79P_LIVE_APART (y:term) : tactic =
  SUBGOAL_THEN (s2n_hb79p_blk_apart y) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HB79P_LIVE_NOV THEN
    EXISTS_TAC `(live0:H->(int64#num)list) h` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

(* a region apart from the regions of the allocator is apart from the block *)
let S2N_HB79P_REGION_APART0 : tactic =
  MATCH_MP_TAC S2N_HB79P_ALL_EX_NOV THEN
  EXISTS_TAC `regions0:(int64#num)list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HB79P_REGION_APART : tactic =
  ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN S2N_HB79P_REGION_APART0;;

(* a region inside a region that is apart from the block *)
let S2N_HB79P_SUB_APART (a:term) (b:term) (inner:tactic) : tactic =
  ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN
  MATCH_MP_TAC(SPECL [a; b; s2n_hb79p_mdnn] S2N_HB79P_NOV_SUB) THEN
  CONJ_TAC THENL [inner; ALL_TAC];;

(* leaf 10 of the group (position 18 of the leaves of A79): the entries of   *)
(* the parsed table (inside the block of the message) apart from the         *)
(* library, the stack, the connection, its table and the type                *)
let S2N_HB79P_LEAF10_FIN : tactic =
  MP_TAC(SPECL [`regions0:(int64#num)list`; `align:num`;
                `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`; s2n_hb79p_nn] S2N_HB79P_ALLOC_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  S2N_HB79P_LIVE_APART `(config:int64,552)` THEN
  S2N_HB79P_LIVE_APART `(conn:int64,4280)` THEN
  MATCH_MP_TAC(SPECL [s2n_hb79p_pd; s2n_hb79p_sz; s2n_hb79p_md;
                      s2n_hb79p_nn] ALLOC_IB_ALL_SUBRANGE) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_HB79P_REGION_APART;
    (* the table of the extensions, inside the connection *)
    S2N_HB79P_SUB_APART `(word_add (conn:int64) (word 2808),704)`
      s2n_hb79p_tm_c
      (MATCH_ACCEPT_TAC S2N_HB79P_TB_IN_C) THEN
    ONCE_REWRITE_TAC[S2N_HB79P_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    (* the type, inside the static data *)
    S2N_HB79P_SUB_APART `((tys:num->int64) j,40)` s2n_hb79p_dd
      S2N_HB79P_STATICJ_FACT THEN
    S2N_HB79P_REGION_APART0];;

let S2N_HB79P_LEAF10_TAC = S2N_HB79P_PRE_ENTRY THEN S2N_HB79P_LEAF10_FIN;;

(* leaf 1 of the group (position 5 of the leaves of A79): the table does    *)
(* not wrap around the address space                                        *)
let S2N_HB79P_LEAF1_TAC =
  S2N_HB79P_INTRO THEN
  SUBGOAL_THEN `val (word_add (conn:int64) (word 2808)) = val conn + 2808`
    (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC S2N_HB79P_VAL_ADD THEN
    UNDISCH_TAC `val (conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `val (conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HB79P_TAC =
  S2N_HB79P_PREP THEN
  S2N_HB79P_MAINFACTS_TAC THEN S2N_HB79P_MAINFACTS2_TAC THEN
  S2N_HB79P_KEEP THEN
  REPEAT CONJ_TAC THENL
   [S2N_HB79P_LEAF1_TAC; S2N_HB79P_LEAF2_TAC; S2N_HB79P_LEAF3_TAC;
    S2N_HB79P_LEAF4_TAC; S2N_HB79P_LEAF5_TAC; S2N_HB79P_LEAF6_TAC;
    S2N_HB79P_LEAF7_TAC; S2N_HB79P_LEAF8_TAC; S2N_HB79P_LEAF9_TAC;
    S2N_HB79P_LEAF10_TAC; S2N_HB79P_LEAF11_TAC];;

let S2N_HB79P_GUARDED = prove(S2N_HB79P_STMT, S2N_HB79P_TAC);;

(* the lemma of the spec, when the statement of the spec has the guard *)
let S2N_HSL_CH_B79P =
  if aconv S2N_HB79P_STMT (s2n_hsl_ch_stmt "B79P")
  then (fun () -> S2N_HB79P_GUARDED) else S2N_HSL_CH_B79P;;
