(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE GEOMETRY OF THE PIECE T21 OF s2n_handshake_read_io, PROVED.           *)
(*                                                                           *)
(* The lemmas S2N_RT21_PRE, S2N_RT21_PRE_WIPE and S2N_RT21_CFGOK of          *)
(* s2n_rio_t21_spec.ml and S2N_RT_CFGOK_KEEP of s2n_rio_rt_lib.ml, from the  *)
(* environment of the statement of the driver, the heap model and the        *)
(* invariant inside the call of the read (s2n_rio_rdok):                     *)
(*  - PRE and PRE_WIPE: the antecedents of the statements of                 *)
(*    s2n_process_alert_fragment and of s2n_record_wipe at the state of the  *)
(*    label of the piece, and the facts of the invariant that the calls are  *)
(*    given (the alert_in stuffer is a view of its 2 bytes, the two bytes of *)
(*    the record and the fragment in `in`, the slots of the loader, the      *)
(*    flags of the configuration and of the connection, the header and the   *)
(*    data of `in` apart from the alert buffer and the connection);          *)
(*  - FPAPART: the read set of s2n_cfg_ok (s2n_fpl_cfg_ok) is apart from the *)
(*    regions that the failed outcomes write: the stack window, the          *)
(*    thread-local block and the five pieces of the connection that the     *)
(*    alert call writes;                                                     *)
(*  - CFGOK and KEEP: a frame with these regions keeps s2n_cfg_ok and the    *)
(*    pointer to the block of the configuration (S2N_RT21P_TRANSFER, from    *)
(*    the agreement lemma of s2n_cfg_ok), which are live at the state.       *)
(*                                                                           *)
(* The geometry: the connection, the configuration and the blocks of the     *)
(* buffers are live blocks of the allocator, inside its regions, which the   *)
(* environment keeps apart from the stack window, the thread-local block,    *)
(* the image and its data. A prover of apartness between two regions        *)
(* (S2N_RT21P_NOV3_TAC) uses the facts of the assumptions, the empty         *)
(* regions, the sub-regions (the window of the callee inside the window of   *)
(* the environment, the slots of the GOT inside the data) and the regions at *)
(* numeric offsets of the connection or of the configuration. The read set  *)
(* of s2n_cfg_ok is the list of the regions of the connection (explicit), of *)
(* the configuration (the block, the fields, the map of domain names), of    *)
(* the policy and of the default certificates; the regions that are not     *)
(* explicit lie, by the heap part of the invariant, in the known regions or  *)
(* in live blocks that are apart from the blocks that the connection owns.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas about regions and the allocator.                           *)
(* ------------------------------------------------------------------------- *)

(* generic geometry lemmas *)

let S2N_RT21P_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_SYM]);;

let S2N_RT21P_CONTAINED_OFF = prove
 (`!(x:int64) j k n. j + k <= n /\ n < 2 EXP 64
                     ==> contained (word_add x (word j),k) (x,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (x:int64) y) x = y`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RT21P_CONTAINED_NOWRAP = prove
 (`!(x:int64) k (a:int64) n.
     contained (x,k) (a,n) /\ val a + n < 2 EXP 64
     ==> val x + k <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?j. j < n /\ (2 EXP 64 == val(a:int64) + j) (mod (2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - val(x:int64)`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `val(x:int64) + 2 EXP 64 - val x = 2 EXP 64`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. j < n /\ (2 EXP 64 - 1 == val(a:int64) + j) (mod (2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - val(x:int64) - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `val(x:int64) + 2 EXP 64 - val x - 1 = 2 EXP 64 - 1`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `j':num`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `j:num`)) (concl th))) THEN
  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN `(val(a:int64) + j) MOD 2 EXP 64 = val a + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(a:int64) + j') MOD 2 EXP 64 = val a + j'` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 - 1) MOD 2 EXP 64 = 2 EXP 64 - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 64 MOD 2 EXP 64 = 0` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_REFL]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* a region inside a region of a list that another region is apart from *)
let S2N_RT21P_EX_NONOV = prove
 (`!(regions:(int64#num)list) (x:int64#num) (b:int64#num).
     EX (contained b) regions /\ ALL (nonoverlapping x) regions
     ==> nonoverlapping x b /\ nonoverlapping b x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`b:int64#num`; `x:int64#num`; `regions:(int64#num)list`]
               EX_CONTAINED_NONOVERLAPPING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_RT21P_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

(* a region inside another that something is apart from *)
let S2N_RT21P_SUB_NONOV = prove
 (`!(x:int64#num) (y:int64#num) (z:int64#num).
     contained y z /\ nonoverlapping x z
     ==> nonoverlapping x y /\ nonoverlapping y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`y:int64#num`; `x:int64#num`; `z:int64#num`]
               CONTAINED_NONOVERLAPPING) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_RT21P_NONOV_SYM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_RT21P_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

(* the live blocks of the allocator, from its model *)
let S2N_RT21P_LIVE = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. ~(FST b = word 0) /\ EX (contained b) regions) (live h) /\
         PAIRWISE nonoverlapping (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
       Comb(Comb(Const("ALL",_),_),_) -> true | _ -> false)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
    MESON_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o check (fun th -> match concl th with
       Comb(Comb(Const("PAIRWISE",_),Const("nonoverlapping",_)),_) -> true
     | _ -> false))]);;

let S2N_RT21P_LIVE_MEM = prove
 (`!(live:H->(int64#num)list) (h:H) regions (p:int64) (n:num).
     ALL (\b. ~(FST b = word 0) /\ EX (contained b) regions) (live h) /\
     MEM (p,n) (live h)
     ==> ~(p = word 0) /\ EX (contained (p,n)) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `(p:int64,n:num)` (CONJUNCT1 th)) THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_REWRITE_TAC[FST]);;

let S2N_RT21P_PAIRWISE_NONOV = prove
 (`!(l:(int64#num)list) b1 b2.
     PAIRWISE nonoverlapping l /\ MEM b1 l /\ MEM b2 l /\ ~(b1 = b2)
     ==> nonoverlapping b1 b2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "ALLH") (LABEL_TAC "PW"))
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (LABEL_TAC "B1H") (LABEL_TAC "B1T"))
      (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (LABEL_TAC "B2H") (LABEL_TAC "B2T"))
         (LABEL_TAC "NE")))) THENL
   [USE_THEN "NE" MP_TAC THEN USE_THEN "B1H" MP_TAC THEN
    USE_THEN "B2H" MP_TAC THEN MESON_TAC[];
    USE_THEN "B1H" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ALLH" (MP_TAC o SPEC `b2:int64#num`) THEN
    USE_THEN "B2T" (fun th -> REWRITE_TAC[th]);
    USE_THEN "B2H" (fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[S2N_RT21P_NONOV_SYM] THEN
    USE_THEN "ALLH" (MP_TAC o SPEC `b1:int64#num`) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]);
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "PW" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B2T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "NE" (fun th -> REWRITE_TAC[th])]);;

let S2N_RT21P_EX_NOWRAP = prove
 (`!(regions:(int64#num)list) (x:int64) k.
     EX (contained (x,k)) regions /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions
     ==> val x + k <= 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_RT21P_CONTAINED_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* a region of the image or its data at an offset *)
let S2N_RT21P_PC_SUB = prove
 (`!pc a m k n. a <= k /\ (k - a) + n <= m /\ m < 2 EXP 64
                ==> contained (word (pc + k):int64,n) (word (pc + a),m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word (pc + k):int64 =
                word_add (word (pc + a)) (word (k - a))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_RT21P_CONTAINED_OFF THEN ASM_REWRITE_TAC[]]);;

(* the window of the callees inside the window of the environment *)
let S2N_RT21P_WIN304 = prove
 (`!(sp:int64) sk.
     sk + 130832 <= val sp
     ==> contained (word_sub (word_sub sp (word 112)) (word 304),304)
                   (word_sub sp (word (sk + 130832)),sk + 130832)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub (word_sub (sp:int64) (word 112)) (word 304))
             (word_sub sp (word (sk + 130832))):int64 = word (sk + 130416)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 130416) MOD 2 EXP 64 = sk + 130416` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* the first byte of the window of the environment *)
let S2N_RT21P_WIN_BYTE = prove
 (`!(sp:int64) sk.
     sk + 130832 <= val sp
     ==> contained (word_sub sp (word (sk + 130832)),1)
                   (word_sub sp (word (sk + 130832)),sk + 130832)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub (sp:int64) (word (sk + 130832))`; `0`; `1`;
                 `sk + 130832`] S2N_RT21P_CONTAINED_OFF) THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

(* two regions of the same base at offsets that do not overlap *)
let S2N_RT21P_NONOV_OFFSETS = prove
 (`!(c:int64) o1 n1 o2 n2.
     (o1 + n1 <= o2 \/ o2 + n2 <= o1) /\
     o1 + n1 <= 2 EXP 64 /\ o2 + n2 <= 2 EXP 64
     ==> nonoverlapping (word_add c (word o1),n1) (word_add c (word o2),n2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC NONOVERLAPPING_SIMPLE_64 THEN DISCH_TAC THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `&o1 + &n1 <= (&o2:int)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&o2 + &n2 <= (&18446744073709551616:int)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN ASM_INT_ARITH_TAC;
    DISJ1_TAC THEN
    SUBGOAL_THEN `&o2 + &n2 <= (&o1:int)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&o1 + &n1 <= (&18446744073709551616:int)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN ASM_INT_ARITH_TAC]);;

(* the byte at the bottom of the window is below the window of the callees *)
let S2N_RT21P_WIN_BYTE_BELOW = prove
 (`!(sp:int64) sk.
     sk + 130832 <= val sp
     ==> nonoverlapping (word_sub sp (word (sk + 130832)),1)
                        (word_sub (word_sub sp (word 112)) (word 304),304)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_sub (sp:int64) (word 112)) (word 304) =
    word_add (word_sub sp (word (sk + 130832))) (word (sk + 130416))`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`word_sub (sp:int64) (word (sk + 130832))`; `0`; `1`;
                 `sk + 130416`; `304`] S2N_RT21P_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RT21P_WORD_ADD_NEST = prove
 (`!(a:int64) x y. word_add (word_add a (word x)) (word y) =
                   word_add a (word (x + y))`,
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let s2n_rt21p_norm_rule th =
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[S2N_RT21P_WORD_ADD_NEST] th);;

let S2N_RT21P_PW_HD = prove
 (`!(x:int64#num) (l:(int64#num)list).
     PAIRWISE nonoverlapping (CONS x l) ==> ALL (nonoverlapping x) l`,
  REWRITE_TAC[PAIRWISE] THEN MESON_TAC[]);;

let S2N_RT21P_EX_CONTAINED_SUB = prove
 (`!(x:int64#num) (y:int64#num) l.
     EX (contained y) l /\ contained x y ==> EX (contained x) l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int64`; `xn:num`; `ya:int64`; `yn:num`] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`za:int64`; `zn:num`] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`ya:int64`; `yn:num`] THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the data of the stuffer `in`: a view of the block of buffer_in *)
let S2N_RT21P_INBUF = prove
 (`!(ibd:int64) (ibsz:int32) (bd:int64) (bsz:int32) (fl:byte) (conn:int64)
    (live:H->(int64#num)list) (h:H) (regions:(int64#num)list).
     (ibd = word 0 ==> ibsz = word 0) /\
     (ibd = word 0 \/ ibd = word_add bd (word 5) /\ val ibsz + 5 <= val bsz) /\
     (bd = word 0 ==> bsz = word 0) /\
     bit 0 fl /\
     (bit 0 fl ==> bd = word 0 \/ MEM (bd,val bsz) (live h)) /\
     ALL (\b. ~(FST b = word 0) /\ EX (contained b) regions) (live h) /\
     nonoverlapping (conn,4280)
       (if bit 0 fl then s2n_fp_blk bd (val bsz) else (word 0,0))
     ==> ~(val ibsz = 0)
         ==> EX (contained (ibd,val ibsz)) regions /\
             nonoverlapping (conn,4280) (ibd,val ibsz)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2
    (LABEL_TAC "P2") (CONJUNCTS_THEN2 (LABEL_TAC "P3") (CONJUNCTS_THEN2
    (LABEL_TAC "P5") (CONJUNCTS_THEN2 (LABEL_TAC "P4") (CONJUNCTS_THEN2
    (LABEL_TAC "P6") (LABEL_TAC "P7"))))))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ibd:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ibsz:int32 = word 0` ASSUME_TAC THENL
     [USE_THEN "P1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(val (ibsz:int32) = 0)` THEN ASM_REWRITE_TAC[VAL_WORD_0];
    ALL_TAC] THEN
  USE_THEN "P2" (fun th ->
    MP_TAC(REWRITE_RULE[ASSUME `~(ibd:int64 = word 0)`] th)) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(bd:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `bsz:int32 = word 0` ASSUME_TAC THENL
     [USE_THEN "P3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `val (ibsz:int32) + 5 <= val (bsz:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (bd:int64,val (bsz:int32)) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [USE_THEN "P4" (fun th -> USE_THEN "P5" (fun p5 -> MP_TAC(MP th p5))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[])
                                ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EX (contained (bd:int64,val (bsz:int32))) (regions:(int64#num)list)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`;
                   `regions:(int64#num)list`; `bd:int64`; `val (bsz:int32)`]
                  S2N_RT21P_LIVE_MEM) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (ibd:int64,val (ibsz:int32)) (bd:int64,val (bsz:int32))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RT21P_CONTAINED_OFF THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,4280) (bd:int64,val (bsz:int32))`
  ASSUME_TAC THENL
   [USE_THEN "P7" (fun th ->
      MP_TAC(REWRITE_RULE[ASSUME `bit 0 (fl:byte)`; s2n_fp_blk;
                          ASSUME `~(bd:int64 = word 0)`] th)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(bd:int64,val (bsz:int32))` THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`(conn:int64,4280)`; `(ibd:int64,val (ibsz:int32))`;
                   `(bd:int64,val (bsz:int32))`] S2N_RT21P_SUB_NONOV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

let S2N_RT21P_ALIGN_112 = prove
 (`!sp:int64. aligned 16 sp ==> aligned 16 (word_sub sp (word 112))`,
  GEN_TAC THEN DISCH_TAC THEN ALIGNED_WORD_TAC);;

let S2N_RT21P_EX_MEM = prove
 (`!(x:int64#num) (l:(int64#num)list). MEM x l ==> EX (contained x) l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`;`n:num`] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CONTAINED_REFL];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RT21P_CONTAINED_EMPTY = prove
 (`!(a:int64) (b:int64) n. contained (a,0) (b,n)`,
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN ARITH_TAC);;

(* the first m bytes of the data of the stuffer `in`: inside a live block *)
let S2N_RT21P_INBUF_LIVE = prove
 (`!(ibd:int64) (ibsz:int32) (bd:int64) (bsz:int32) (fl:byte) (conn:int64)
    (live:H->(int64#num)list) (h:H) (m:num).
     (ibd = word 0 ==> ibsz = word 0) /\
     (ibd = word 0 \/ ibd = word_add bd (word 5) /\ val ibsz + 5 <= val bsz) /\
     (bd = word 0 ==> bsz = word 0) /\
     bit 0 fl /\
     (bit 0 fl ==> bd = word 0 \/ MEM (bd,val bsz) (live h)) /\
     MEM (conn,4280) (live h) /\ m <= val ibsz
     ==> EX (contained (ibd,m)) (live h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2
    (LABEL_TAC "P2") (CONJUNCTS_THEN2 (LABEL_TAC "P3") (CONJUNCTS_THEN2
    (LABEL_TAC "P5") (CONJUNCTS_THEN2 (LABEL_TAC "P4") (CONJUNCTS_THEN2
    (LABEL_TAC "P6") (LABEL_TAC "P7"))))))) THEN
  ASM_CASES_TAC `m = 0` THENL
   [MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RT21P_EX_MEM THEN USE_THEN "P6" ACCEPT_TAC;
      ASM_REWRITE_TAC[S2N_RT21P_CONTAINED_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ibd:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ibsz:int32 = word 0` ASSUME_TAC THENL
     [USE_THEN "P1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(m:num) <= val (ibsz:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "P2" (fun th ->
    MP_TAC(REWRITE_RULE[ASSUME `~(ibd:int64 = word 0)`] th)) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(bd:int64 = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `bsz:int32 = word 0` ASSUME_TAC THENL
     [USE_THEN "P3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `val (ibsz:int32) + 5 <= val (bsz:int32)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (bd:int64,val (bsz:int32)) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [USE_THEN "P4" (fun th -> USE_THEN "P5" (fun p5 -> MP_TAC(MP th p5))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[])
                                ACCEPT_TAC);
    ALL_TAC] THEN
  MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
  EXISTS_TAC `(bd:int64,val (bsz:int32))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RT21P_EX_MEM THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `ibd = word_add bd (word 5):int64` SUBST1_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC S2N_RT21P_CONTAINED_OFF THEN
    MP_TAC(ISPEC `bsz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC]);;

let S2N_RT21P_WIN80 = prove
 (`!(sp:int64) sk.
     sk + 130832 <= val sp
     ==> contained (word_sub (word_sub sp (word 112)) (word 80),80)
                   (word_sub sp (word (sk + 130832)),sk + 130832)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub (word_sub (sp:int64) (word 112)) (word 80))
             (word_sub sp (word (sk + 130832))):int64 = word (sk + 130640)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 130640) MOD 2 EXP 64 = sk + 130640` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* an address inside the connection is not NULL *)
let S2N_RT21P_NONNULL_OFF = prove
 (`!(conn:int64) k. val conn + 4280 <= 2 EXP 64 /\ ~(conn = word 0) /\
                    k < 4280
                    ==> ~(word_add conn (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[GSYM(ISPEC `conn:int64` VAL_EQ_0)])
       ASSUME_TAC)) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (word_add (conn:int64) (word k)) = 0` MP_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val (conn:int64) + k) MOD 2 EXP 64 = val conn + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* a region of a live block is in a region of the allocator *)
let S2N_RT21P_LIVE_SUB = prove
 (`!(L:(int64#num)list) (regions:(int64#num)list) (x:int64#num).
     ALL (\b. EX (contained b) regions) L /\ EX (contained x) L
     ==> EX (contained x) regions`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; EX] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
    EXISTS_TAC `h:int64#num` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the regions that are inside a known region or a live block that they are  *)
(* apart from the owned blocks: apart from a region w that the environment   *)
(* keeps apart from the known regions and the regions of the allocator       *)
let S2N_RT21P_FA1 = prove
 (`!(FL:(int64#num)list) (K3:(int64#num)list) (L:(int64#num)list)
    (regions:(int64#num)list) (Q:int64#num->bool) (w:int64#num).
     ALL (\r. EX (contained r) K3 \/ (EX (contained r) L /\ Q r)) FL /\
     ALL (nonoverlapping w) K3 /\
     ALL (\b. EX (contained b) regions) L /\
     ALL (nonoverlapping w) regions
     ==> ALL (\r. nonoverlapping r w) FL`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "K")
    (CONJUNCTS_THEN2 (LABEL_TAC "L") (LABEL_TAC "R")))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_TAC THEN MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `K3:(int64#num)list` THEN
    USE_THEN "K" (fun th -> ASM_REWRITE_TAC[th]);
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN
    USE_THEN "R" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC S2N_RT21P_LIVE_SUB THEN EXISTS_TAC `L:(int64#num)list` THEN
    USE_THEN "L" (fun th -> ASM_REWRITE_TAC[th])]);;

(* the same for a region c that is the head of the owned blocks *)
let S2N_RT21P_FA2 = prove
 (`!(FL:(int64#num)list) (K3:(int64#num)list) (L:(int64#num)list)
    (c:int64#num) (OS:(int64#num)list).
     ALL (\r. EX (contained r) K3 \/
              (EX (contained r) L /\ ALL (nonoverlapping r) (CONS c OS))) FL /\
     ALL (nonoverlapping c) K3
     ==> ALL (\r. nonoverlapping r c) FL`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "K")) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_TAC THEN MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `K3:(int64#num)list` THEN
    USE_THEN "K" (fun th -> ASM_REWRITE_TAC[th]);
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[ALL] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let S2N_RT21P_ALL_ALL = prove
 (`!(L:(int64#num)list) (W:(int64#num)list).
     (!w. MEM w W ==> ALL (\r. nonoverlapping r w) L)
     ==> ALL (\r. ALL (nonoverlapping r) W) L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:int64#num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `r:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC);;

let S2N_RT21P_ALL_SUBW = prove
 (`!(L:(int64#num)list) (c:int64#num) (p:int64#num).
     ALL (\r. nonoverlapping r c) L /\ contained p c
     ==> ALL (\r. nonoverlapping r p) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ALL (\r. nonoverlapping r (c:int64#num)) (L:(int64#num)list)` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:int64#num`; `p:int64#num`; `c:int64#num`]
                S2N_RT21P_SUB_NONOV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let S2N_RT21P_ALL_ITLIST = prove
 (`!(P:int64#num->bool) (f:A->(int64#num)list) (l:A list).
     (!x. MEM x l ==> ALL P (f x))
     ==> ALL P (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; ALL; MEM; ALL_APPEND] THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the chain-and-key struct and the private key of a default certificate    *)
(* are among the regions that s2n_cfg_rel reads (s2n_fp_certs)              *)
let S2N_RT21P_CERTS_REL_FP_MEM = prove
 (`!(ps:(num#int64)list) (cs:tls_cert list) pkv ka kl schemes (s:armstate)
    (p:num#int64).
     s2n_certs_rel pkv ka kl schemes ps cs s /\ MEM p ps
     ==> MEM (SND p,s2n_cert_chain_and_key_size) (s2n_fp_certs ps cs s) /\
         MEM (read (memory :> bytes64
               (word_add (SND p) (word s2n_cert_chain_and_key__private_key)))
              s,48) (s2n_fp_certs ps cs s)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM]; ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
   [REWRITE_TAC[s2n_certs_rel]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_certs_rel; MEM; s2n_fp_certs] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[MEM_APPEND; s2n_fp_cert; LET_DEF; LET_END_DEF; MEM;
                PAIR_EQ];
    ASM_MESON_TAC[MEM_APPEND]]);;

let S2N_RT21P_CFG_REL_CERT_MEM = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (p:num#int64).
     s2n_cfg_rel pkv ka kl conn cfg s /\
     MEM p (s2n_default_certs
              (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s) s)
     ==> MEM (SND p,s2n_cert_chain_and_key_size) (s2n_fp_cfg_rel cfg conn s) /\
         MEM (read (memory :> bytes64
               (word_add (SND p) (word s2n_cert_chain_and_key__private_key)))
              s,48) (s2n_fp_cfg_rel cfg conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cfg_rel; s2n_fp_cfg_rel; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let cs = CONJUNCTS th in
    let c = find (fun t -> try fst(dest_const(fst(strip_comb(concl t)))) =
                                "s2n_certs_rel" with Failure _ -> false) cs in
    MP_TAC(MATCH_MP S2N_RT21P_CERTS_REL_FP_MEM
      (CONJ c (ASSUME `MEM (p:num#int64)
        (s2n_default_certs (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) (s:armstate))
          s)`)))) THEN
  REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]);;

let S2N_RT21P_ALL_MEM_NOV = prove
 (`!(L:(int64#num)list) (x:int64#num) (w:int64#num).
     ALL (\r. nonoverlapping r w) L /\ MEM x L ==> nonoverlapping x w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x:int64#num` (CONJUNCT1 th)) THEN
                       ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The states that a frame relates agree outside its regions, and s2n_cfg_ok *)
(* is kept when its read set is apart from them.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RT21P_SEQ_KEEP = prove
 (`!(c:(armstate,num)component) R1 R2.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_RT21P_REGS_KEEP = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                 X30; SP]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC S2N_RT21P_SEQ_KEEP THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_RT21P_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                 X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18] ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27;
                             X28; X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_RT21P_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_RT21P_REGS_KEEP];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

let S2N_RT21P_READ_BYTES64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_RT21P_TRANSFER = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate) (W:(int64#num)list).
     ALL (\r. ALL (nonoverlapping r) W) (s2n_fpl_cfg_ok pc conn s) /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29;
                 X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s' /\
     s2n_cfg_ok pc conn s
     ==> s2n_cfg_ok pc conn s' /\
         read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s' =
         read (memory :> bytes64
           (word_add conn (word s2n_connection__config))) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AP") (CONJUNCTS_THEN2
    (LABEL_TAC "FR") (LABEL_TAC "OK"))) THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_cfg_ok pc (conn:int64) (s:armstate)) s s'`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_agree] THEN
    USE_THEN "AP" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_RT21P_FRAME_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_AGREE_CFG_OK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "OK" ACCEPT_TAC;
    MP_TAC(ISPECL [`s2n_fpl_cfg_ok pc (conn:int64) (s:armstate)`;
                   `(word_add (conn:int64) (word s2n_connection__config),8)`;
                   `s:armstate`; `s':armstate`] S2N_AGREE_MEM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; MEM_APPEND; MEM];
      REWRITE_TAC[S2N_RT21P_READ_BYTES64] THEN DISCH_THEN SUBST1_TAC THEN
      REFL_TAC]]);;

(* a prover of nonoverlapping facts between regions from the assumptions,  *)
(* the sub-region facts and empty regions                                  *)

let s2n_rt21p_novc = `nonoverlapping:int64#num->int64#num->bool`;;
let s2n_rt21p_cont : (term * term * thm) list ref = ref [];;


(* regions at numeric offsets of the connection and of its configuration:    *)
(* the containment in the block and the apartness of two of them are decided *)
(* by the numbers                                                            *)

let s2n_rt21p_bases : (term * int) list ref =
  ref [`conn:int64`, 4280;
       `read (memory :> bytes64 (word_add conn (word 8))) (s:armstate)`,
       552];;

(* a = (base + k, n) with numerals k, n: (base, k, n, size of the block) *)
let s2n_rt21p_base_off (a:term) : (term * int * int * int) option =
  try let (x,n) = dest_pair a in
      let (b,w) = dest_binary "word_add" x in
      let sz = assoc b !s2n_rt21p_bases in
      Some (b, dest_small_numeral (rand w), dest_small_numeral n, sz)
  with Failure _ -> None;;

let s2n_rt21p_base_sub (b:term) (k:int) (n:int) (sz:int) : thm =
  let th = SPECL [b; mk_small_numeral k; mk_small_numeral n;
                  mk_small_numeral sz] S2N_RT21P_CONTAINED_OFF in
  MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th))));;

let s2n_rt21p_base_nov (b:term) (k1:int) (n1:int) (k2:int) (n2:int) : thm =
  let th = SPECL [b; mk_small_numeral k1; mk_small_numeral n1;
                  mk_small_numeral k2; mk_small_numeral n2]
                 S2N_RT21P_NONOV_OFFSETS in
  MP th (EQT_ELIM ((NUM_REDUCE_CONV THENC REWRITE_CONV[])
                     (lhand (concl th))));;

let rec s2n_rt21p_nov3 (facts:thm list) (depth:int) (a:term) (b:term) : thm =
  if depth > 3 then failwith "s2n_rt21p_nov3: depth" else
  let nov x y = mk_comb(mk_comb(s2n_rt21p_novc,x),y) in
  let goal = nov a b in
  try find (fun th -> aconv (concl th) goal) facts
  with Failure _ ->
  try (let th = find (fun th -> aconv (concl th) (nov b a)) facts in
       EQ_MP (SPECL [b; a] S2N_RT21P_NONOV_SYM) th)
  with Failure _ ->
  try (let (_,na) = dest_pair a and (_,nb) = dest_pair b in
       if na = `0` || nb = `0` then
         let (xa,_) = dest_pair a and (xb,_) = dest_pair b in
         let pth = ISPECL [xa; xb; na; nb] NONOVERLAPPING_TRIVIAL in
         MP pth (if na = `0` then DISJ1 (REFL `0`) (mk_eq(nb,`0`))
                 else DISJ2 (mk_eq(na,`0`)) (REFL `0`))
       else failwith "nonempty")
  with Failure _ ->
  try (match s2n_rt21p_base_off a, s2n_rt21p_base_off b with
         Some (b1,k1,n1,_), Some (b2,k2,n2,_) when b1 = b2 ->
           s2n_rt21p_base_nov b1 k1 n1 k2 n2
       | _ -> failwith "base")
  with Failure _ ->
  try (tryfind (fun (s,z,cth) ->
         if aconv s a then
           let th = s2n_rt21p_nov3 facts (depth+1) b z in
           CONJUNCT2 (MP (SPECL [b; a; z] S2N_RT21P_SUB_NONOV) (CONJ cth th))
         else failwith "cont") !s2n_rt21p_cont)
  with Failure _ ->
  try (tryfind (fun (s,z,cth) ->
         if aconv s b then
           let th = s2n_rt21p_nov3 facts (depth+1) a z in
           CONJUNCT1 (MP (SPECL [a; b; z] S2N_RT21P_SUB_NONOV) (CONJ cth th))
         else failwith "cont") !s2n_rt21p_cont)
  with Failure _ ->
  try (match s2n_rt21p_base_off a with
         Some (bs,k,n,sz) ->
           let cth = s2n_rt21p_base_sub bs k n sz in
           let z = mk_pair(bs,mk_small_numeral sz) in
           let th = s2n_rt21p_nov3 facts (depth+1) b z in
           CONJUNCT2 (MP (SPECL [b; a; z] S2N_RT21P_SUB_NONOV) (CONJ cth th))
       | None -> failwith "base")
  with Failure _ ->
  try (match s2n_rt21p_base_off b with
         Some (bs,k,n,sz) ->
           let cth = s2n_rt21p_base_sub bs k n sz in
           let z = mk_pair(bs,mk_small_numeral sz) in
           let th = s2n_rt21p_nov3 facts (depth+1) a z in
           CONJUNCT1 (MP (SPECL [a; b; z] S2N_RT21P_SUB_NONOV) (CONJ cth th))
       | None -> failwith "base")
  with Failure _ ->
  failwith ("s2n_rt21p_nov3: " ^ string_of_term goal);;

let S2N_RT21P_NOV3_TAC : tactic =
  fun (asl,w) ->
    let facts = map snd asl in
    let (a,b) = (rand(rator w), rand w) in
    ACCEPT_TAC (s2n_rt21p_nov3 facts 0 a b) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The setup of the proofs of S2N_RT21_PRE and S2N_RT21_PRE_WIPE: the       *)
(* facts of the environment, of the heap and of the buffers at the state s.  *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21p_acc = FIRST_ASSUM ACCEPT_TAC;;

let s2n_rt21p_hv (tm:term) (tac:tactic) : tactic =
  SUBGOAL_THEN tm ASSUME_TAC THENL [tac THEN NO_TAC; ALL_TAC];;

let s2n_rt21p_pt (s:string) : term = parse_term s;;

(* x is apart from a region b inside one of the regions of the allocator *)
let s2n_rt21p_regs_of (xtm:string) (btm:string) : tactic =
  s2n_rt21p_hv
    (s2n_rt21p_pt (Printf.sprintf "nonoverlapping (%s) (%s)" xtm btm))
    (MP_TAC(ISPECL [`regions:(int64#num)list`;
                    s2n_rt21p_pt ("(" ^ xtm ^ "):int64#num");
                    s2n_rt21p_pt ("(" ^ btm ^ "):int64#num")]
                   S2N_RT21P_EX_NONOV) THEN
     ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* the sub-region facts of the prover: the window of the callees and the    *)
(* first byte of the window of the environment, the GOT slots and the flag  *)
let s2n_rt21p_cont_tac : tactic =
  W(fun (asl,_) ->
    let hsk = snd(find (fun (_,th) ->
      concl th = `sk + 130832 <= val (stackpointer:int64)`) asl) in
    let w0t = `(word_sub (stackpointer:int64) (word (sk + 130832)),
                sk + 130832)`
    and w304t = `(word_sub (word_sub (stackpointer:int64) (word 112))
                    (word 304),304)`
    and swt = `(word_sub (stackpointer:int64) (word (sk + 130832)),1)`
    and datt = `(word (pc + 1016080):int64,205832)` in
    let gotth k n =
      let th = SPECL [`pc:num`; `1016080`; `205832`; mk_small_numeral k;
                      mk_small_numeral n] S2N_RT21P_PC_SUB in
      MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th)))) in
    s2n_rt21p_cont :=
      [w304t, w0t, MP (SPECL [`stackpointer:int64`; `sk:num`]
                         S2N_RT21P_WIN304) hsk;
       swt, w0t, MP (SPECL [`stackpointer:int64`; `sk:num`]
                       S2N_RT21P_WIN_BYTE) hsk]
      @ map (fun (k,n) ->
               let th = gotth k n in (rand(rator(concl th)), datt, th))
            [1047856,8; 1047848,8; 1048016,8; 1147304,1];
    ALL_TAC);;

let s2n_rt21p_cfgp = "(read (memory :> bytes64 (word_add conn (word 8))) s)";;
let s2n_rt21p_ibd =
  "(read (memory :> bytes64 (word_add conn (word 1712))) s)";;
let s2n_rt21p_ibsz =
  "(read (memory :> bytes32 (word_add conn (word 1720))) s)";;
let s2n_rt21p_bdt =
  "(read (memory :> bytes64 (word_add conn (word 1672))) s)";;
let s2n_rt21p_bsz =
  "(read (memory :> bytes32 (word_add conn (word 1680))) s)";;
let s2n_rt21p_fl =
  "(read (memory :> bytes8 (word_add conn (word 1708))) s)";;

let s2n_rt21p_norm2 th = REWRITE_RULE[WORD_ADD_0] (s2n_rt21p_norm_rule th);;

(* unfold the assumption whose head is c (not a conjunction) and add its    *)
(* conjuncts, normalised                                                    *)
let s2n_rt21p_unfold_tac (c:string) (defs:thm list) : tactic =
  FIRST_ASSUM(fun th ->
    if has_const_named c (concl th) && not (is_conj (concl th)) &&
       not (has_const_named "s2n_rio_rdok" (concl th)) &&
       not (has_const_named "s2n_srv_env_hyp" (concl th))
    then MAP_EVERY ASSUME_TAC
           (map s2n_rt21p_norm2 (CONJUNCTS (REWRITE_RULE defs th)))
    else NO_TAC);;

let S2N_RT21P_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (* the environment *)
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env_hyp" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack;
                          s2n_srv_env_lib; s2n_srv_apart_stack;
                          s2n_srv_apart_fixed; ALLPAIRS; ALL; ALL_APPEND] th)
    else NO_TAC) THEN STRIP_TAC THEN
  (* the invariant at the state s *)
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_rio_rdok" (concl th) && not (is_conj (concl th))
    then MP_TAC(REWRITE_RULE[s2n_rio_rdok; s2n_rio_recm; s2n_drv_mem_mid] th)
    else NO_TAC) THEN STRIP_TAC THEN
  (* the live blocks *)
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`;
                 `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                 `free:H->int64->H`; `h':H`; `s:armstate`]
                S2N_RT21P_LIVE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN STRIP_TAC THEN
  (* the connection *)
  s2n_rt21p_hv `EX (contained (conn:int64,4280)) (regions:(int64#num)list)`
    (MP_TAC(ISPECL [`live:H->(int64#num)list`; `h':H`;
                    `regions:(int64#num)list`; `conn:int64`; `4280`]
                   S2N_RT21P_LIVE_MEM) THEN
     ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN(ACCEPT_TAC o CONJUNCT2)) THEN
  s2n_rt21p_hv `val (conn:int64) + 4280 <= 2 EXP 64`
    (MP_TAC(ISPECL [`regions:(int64#num)list`; `conn:int64`; `4280`]
                   S2N_RT21P_EX_NOWRAP) THEN
     ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN ACCEPT_TAC) THEN
  s2n_rt21p_regs_of "word_sub (stackpointer:int64) (word (sk + 130832)),\
                     sk + 130832" "conn:int64,4280" THEN
  s2n_rt21p_regs_of "tlsb:int64,36" "conn:int64,4280" THEN
  s2n_rt21p_regs_of "ea:int64,el" "conn:int64,4280" THEN
  s2n_rt21p_regs_of "word pc:int64,846976" "conn:int64,4280" THEN
  s2n_rt21p_regs_of "word (pc + 1016080):int64,205832" "conn:int64,4280" THEN
  s2n_rt21p_cont_tac THEN
  s2n_rt21p_hv `ALL (nonoverlapping (word_sub (word_sub (stackpointer:int64)
        (word 112)) (word 304),304))
   [word pc,846976; word (pc + 1047856),8; word (pc + 1047848),8;
    word (pc + 1048016),8; word (pc + 1147304),1; tlsb:int64,36;
    ea:int64,el]`
    (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC) THEN
  s2n_rt21p_hv `ALL (nonoverlapping (tlsb:int64,36))
   [word pc,846976; word (pc + 1047856),8; word (pc + 1047848),8;
    word (pc + 1048016),8; word (pc + 1147304),1; ea:int64,el]`
    (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC) THEN
  s2n_rt21p_hv `ALL (nonoverlapping (conn:int64,4280))
   [word pc,846976; word (pc + 1047856),8; word (pc + 1047848),8;
    word (pc + 1048016),8; word (pc + 1147304),1;
    word_sub (word_sub (stackpointer:int64) (word 112)) (word 304),304;
    tlsb:int64,36; ea:int64,el]`
    (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC) THEN
  (* the configuration *)
  s2n_rt21p_hv (s2n_rt21p_pt ("MEM (" ^ s2n_rt21p_cfgp ^
      ",552) ((live:H->(int64#num)list) h')"))
    (FIRST_ASSUM(fun th ->
       if has_const_named "s2n_int_heap" (concl th) && not (is_conj (concl th))
       then MP_TAC (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th)
       else NO_TAC) THEN
     DISCH_THEN(fun th ->
       ACCEPT_TAC(find (fun c -> aconv (concl c)
         (s2n_rt21p_pt ("MEM (" ^ s2n_rt21p_cfgp ^
            ",552) ((live:H->(int64#num)list) h')"))) (CONJUNCTS th)))) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("EX (contained (" ^ s2n_rt21p_cfgp ^
      ",552)) (regions:(int64#num)list)"))
    (MP_TAC(ISPECL [`live:H->(int64#num)list`; `h':H`;
                    `regions:(int64#num)list`; s2n_rt21p_pt s2n_rt21p_cfgp;
                    `552`] S2N_RT21P_LIVE_MEM) THEN
     ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN(ACCEPT_TAC o CONJUNCT2)) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("~(" ^ s2n_rt21p_cfgp ^ " = word 0)"))
    (MP_TAC(ISPECL [`live:H->(int64#num)list`; `h':H`;
                    `regions:(int64#num)list`; s2n_rt21p_pt s2n_rt21p_cfgp;
                    `552`] S2N_RT21P_LIVE_MEM) THEN
     ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN(ACCEPT_TAC o CONJUNCT1)) THEN
  s2n_rt21p_regs_of "word_sub (stackpointer:int64) (word (sk + 130832)),\
                     sk + 130832" (s2n_rt21p_cfgp ^ ",552") THEN
  s2n_rt21p_regs_of "tlsb:int64,36" (s2n_rt21p_cfgp ^ ",552") THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("nonoverlapping (conn:int64,4280) (" ^
      s2n_rt21p_cfgp ^ ",552)"))
    (FIRST_ASSUM(fun th ->
       if has_const_named "s2n_int_heap" (concl th) && not (is_conj (concl th))
       then MP_TAC (REWRITE_RULE[s2n_int_heap; LET_DEF; LET_END_DEF] th)
       else NO_TAC) THEN
     DISCH_THEN(fun th ->
       let ow = find (fun c ->
         has_const_named "s2n_owned" (concl c) &&
         has_const_named "nonoverlapping" (concl c) &&
         not (has_const_named "MEM" (concl c)) &&
         not (has_const_named "PAIRWISE" (concl c)) &&
         not (has_const_named "s2n_fp_foreign" (concl c))) (CONJUNCTS th) in
       let ow' = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL; SND] ow in
       ACCEPT_TAC(REWRITE_RULE[ARITH_EQ] (hd (CONJUNCTS ow'))))) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("ALL (nonoverlapping (" ^ s2n_rt21p_cfgp ^
      ",552)) [word_sub (word_sub (stackpointer:int64) (word 112)) (word 304),\
      304; tlsb:int64,36; conn:int64,4280]"))
    (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC) THEN
  (* the buffers and the blobs *)
  s2n_rt21p_unfold_tac "s2n_int_bufs"
    [s2n_int_bufs; s2n_int_stuffer; LET_DEF; LET_END_DEF; ALL] THEN
  s2n_rt21p_unfold_tac "s2n_int_heap"
    [s2n_int_heap; s2n_int_shape; s2n_int_blobs; LET_DEF; LET_END_DEF;
     ALL] THEN
  (* the blocks that the connection owns do not overlap the connection *)
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("PAIRWISE",_),_),
           Comb(Comb(Const("s2n_owned",_),_),_)) ->
        MAP_EVERY ASSUME_TAC
          (map s2n_rt21p_norm_rule
            (CONJUNCTS (REWRITE_RULE[ALL]
              (MATCH_MP S2N_RT21P_PW_HD
                (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))))
    | _ -> NO_TAC) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ibsz ^
      " = 0) ==> EX (contained (" ^ s2n_rt21p_ibd ^ ",val " ^
      s2n_rt21p_ibsz ^ ")) (regions:(int64#num)list) /\\ nonoverlapping \
      (conn:int64,4280) (" ^ s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ibsz ^ ")"))
    (MP_TAC(ISPECL [s2n_rt21p_pt s2n_rt21p_ibd; s2n_rt21p_pt s2n_rt21p_ibsz;
                    s2n_rt21p_pt s2n_rt21p_bdt; s2n_rt21p_pt s2n_rt21p_bsz;
                    s2n_rt21p_pt s2n_rt21p_fl; `conn:int64`;
                    `live:H->(int64#num)list`; `h':H`;
                    `regions:(int64#num)list`] S2N_RT21P_INBUF) THEN
     ANTS_TAC THENL [REPEAT CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
     DISCH_THEN ACCEPT_TAC) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("ALL (nonoverlapping (" ^ s2n_rt21p_ibd ^
      ",val " ^ s2n_rt21p_ibsz ^ ")) [word_sub (word_sub (stackpointer:int64) \
      (word 112)) (word 304),304; tlsb:int64,36; conn:int64,4280]"))
    (ASM_CASES_TAC (s2n_rt21p_pt ("val " ^ s2n_rt21p_ibsz ^ " = 0")) THENL
      [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
       MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
       s2n_rt21p_acc;
       FIRST_ASSUM(fun th ->
         if is_imp (concl th) && lhand (concl th) =
              s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ibsz ^ " = 0)") &&
            has_const_named "EX" (concl th)
         then MP_TAC(MATCH_MP th
           (ASSUME (s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ibsz ^ " = 0)"))))
         else NO_TAC) THEN
       DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
       MAP_EVERY (fun xt ->
         SUBGOAL_THEN (s2n_rt21p_pt ("nonoverlapping (" ^ xt ^ ") (" ^
             s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ibsz ^ ")")) ASSUME_TAC THENL
          [MP_TAC(ISPECL [`regions:(int64#num)list`;
                   s2n_rt21p_pt ("(" ^ xt ^ "):int64#num");
                   s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                 s2n_rt21p_ibsz ^ "):int64#num")]
                  S2N_RT21P_EX_NONOV) THEN
           ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
           DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
           ALL_TAC])
         ["word_sub (stackpointer:int64) (word (sk + 130832)),\
           sk + 130832"; "tlsb:int64,36"] THEN
       REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC]) THEN
  (* the relocated slots of the loader and the facts of the configuration *)
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) &&
       not (has_const_named "s2n_srv_env_hyp" (concl th)) &&
       not (is_conj (concl th)) &&
       not (has_const_named "s2n_rio_rdok" (concl th))
    then MP_TAC(REWRITE_RULE[s2n_srv_env] th) else NO_TAC) THEN
  STRIP_TAC THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at [1047856; 1047848; 1048016]) THEN
  s2n_rt21p_unfold_tac "s2n_cfg_ok"
    [s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  s2n_rt21p_unfold_tac "s2n_rio_recx"
    [s2n_rio_recx; s2n_rio_g1; tls_g_tr; LET_DEF; LET_END_DEF] THEN
  s2n_rt21p_unfold_tac "s2n_drv_in_rec"
    [s2n_drv_in_rec; LET_DEF; LET_END_DEF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]);;

let s2n_rt21p_bitfacts_tac : tactic =
  DISCH_THEN(fun th ->
    let b3 = CONJUNCT1 th in
    FIRST_ASSUM(fun nb ->
      if (try concl nb = mk_neg(concl b3) with Failure _ -> false)
      then CONTR_TAC(MP (NOT_ELIM nb) b3) else NO_TAC));;

let S2N_RT21P_PRE_TAC : tactic =
  S2N_RT21P_SETUP_TAC THEN
  REPEAT CONJ_TAC THENL
   [s2n_rt21p_acc; s2n_rt21p_acc;
    MATCH_MP_TAC S2N_RT21P_ALIGN_112 THEN s2n_rt21p_acc;
    s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc;
    s2n_rt21p_bitfacts_tac;
    s2n_rt21p_acc; s2n_rt21p_acc;
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc;
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `val (read (memory :> bytes32
                    (word_add conn (word 1744))) (s:armstate))` THEN
      CONJ_TAC THEN s2n_rt21p_acc;
      MATCH_MP_TAC LT_IMP_LE THEN s2n_rt21p_acc;
      s2n_rt21p_acc; s2n_rt21p_acc;
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `val (read (memory :> bytes32
                    (word_add conn (word 1824))) (s:armstate))` THEN
      CONJ_TAC THENL
       [s2n_rt21p_acc;
        FIRST_ASSUM(fun th ->
          if concl th = `read (memory :> bytes32
                           (word_add conn (word 1824))) (s:armstate) = word 2`
          then REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN
               CONV_TAC NUM_REDUCE_CONV
          else NO_TAC)];
      s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc;
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC;
      SUBGOAL_THEN `nonoverlapping (word_sub (stackpointer:int64)
          (word (sk + 130832)),1)
          (word_sub (word_sub stackpointer (word 112)) (word 304),304)`
        ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_RT21P_WIN_BYTE_BELOW THEN s2n_rt21p_acc; ALL_TAC] THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC];
    s2n_rt21p_acc; s2n_rt21p_acc;
    CONV_TAC(LAND_CONV BYTELIST_EXPAND_CONV) THEN
    REWRITE_TAC[S2N_RT21P_WORD_ADD_NEST];
    s2n_rt21p_acc;
    s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc;
    s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc;
    s2n_rt21p_acc];;


let S2N_RT21_PRE_PROVED = prove(S2N_RT21_PRE_STMT, S2N_RT21P_PRE_TAC);;

(* ------------------------------------------------------------------------- *)
(* S2N_RT21_PRE_WIPE: the facts about the header and the high water mark of  *)
(* `in`.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_rt21p_hdt =
  "(read (memory :> bytes64 (word_add conn (word 1632))) s)";;
let s2n_rt21p_hhwm =
  "(read (memory :> bytes32 (word_add conn (word 1664))) s)";;
let s2n_rt21p_ihwm =
  "(read (memory :> bytes32 (word_add conn (word 1744))) s)";;

let s2n_rt21p_hd_eq_tm =
  `read (memory :> bytes64 (word_add conn (word 1632))) (s:armstate) =
   word_add conn (word 1624)`;;

let s2n_rt21p_hd_eq : tactic -> tactic = fun tac -> tac;;

let s2n_rt21p_ihreg_tm =
  s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ihwm ^ " = 0) ==> EX (contained (" ^
    s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ihwm ^ ")) \
    (regions:(int64#num)list) /\\ nonoverlapping (conn:int64,4280) (" ^
    s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ihwm ^ ")");;

let s2n_rt21p_ibreg_tm =
  s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ibsz ^ " = 0) ==> EX (contained (" ^
    s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ibsz ^ ")) \
    (regions:(int64#num)list) /\\ nonoverlapping (conn:int64,4280) (" ^
    s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ibsz ^ ")");;

(* the sub-region facts of the wipe: the window of the callee, the pieces    *)
(* of the connection, the header data and the first high water mark bytes    *)
let s2n_rt21p_wipe_cont_tac : tactic =
  W(fun (asl,_) ->
    let hsk = snd(find (fun (_,th) ->
      concl th = `sk + 130832 <= val (stackpointer:int64)`) asl) in
    let hd_eq = snd(find (fun (_,th) -> concl th = s2n_rt21p_hd_eq_tm) asl) in
    let off k n =
      let th = SPECL [`conn:int64`; mk_small_numeral k; mk_small_numeral n;
                      `4280`] S2N_RT21P_CONTAINED_OFF in
      MP th (EQT_ELIM (NUM_REDUCE_CONV (lhand (concl th)))) in
    let ent th = (rand(rator(concl th)), rand(concl th), th) in
    let hdth =
      let th = SPECL [`conn:int64`; `1624`;
                      s2n_rt21p_pt ("val " ^ s2n_rt21p_hhwm); `4280`]
                     S2N_RT21P_CONTAINED_OFF in
      let th' = MP th (TAC_PROOF((asl, lhand(concl th)),
        CONJ_TAC THENL
         [FIRST_ASSUM(fun h ->
            if concl h = s2n_rt21p_pt ("val " ^ s2n_rt21p_hhwm ^ " <= 5")
            then MP_TAC h THEN ARITH_TAC else NO_TAC);
          CONV_TAC NUM_REDUCE_CONV])) in
      REWRITE_RULE[GSYM hd_eq] th' in
    let ihth =
      let th = SPECL [s2n_rt21p_pt s2n_rt21p_ibd; `0`;
                      s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm);
                      s2n_rt21p_pt ("val " ^ s2n_rt21p_ibsz)]
                     S2N_RT21P_CONTAINED_OFF in
      let th' = MP th (TAC_PROOF((asl, lhand(concl th)),
        CONJ_TAC THENL
         [FIRST_ASSUM(fun h ->
            if concl h = s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm ^ " <= val " ^
                                       s2n_rt21p_ibsz)
            then MP_TAC h THEN ARITH_TAC else NO_TAC);
          MP_TAC(ISPEC `read (memory :> bytes32
                          (word_add conn (word 1720))) (s:armstate)`
                       VAL_BOUND) THEN
          REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC])) in
      REWRITE_RULE[WORD_ADD_0] th' in
    s2n_rt21p_cont := !s2n_rt21p_cont @
      [ent (MP (SPECL [`stackpointer:int64`; `sk:num`] S2N_RT21P_WIN80) hsk);
       ent (off 1632 120); ent (off 1792 4); ent hdth; ent ihth];
    ALL_TAC);;

(* the header data is apart from a piece of the connection *)
let s2n_rt21p_nov_hd (o2:int) (n2:int) : tactic =
  s2n_rt21p_hv
    (s2n_rt21p_pt (Printf.sprintf
       "nonoverlapping (%s,val %s) (word_add conn (word %d),%d)"
       s2n_rt21p_hdt s2n_rt21p_hhwm o2 n2))
    (MP_TAC(ISPECL [`conn:int64`; `1624`;
                    s2n_rt21p_pt ("val " ^ s2n_rt21p_hhwm);
                    mk_small_numeral o2; mk_small_numeral n2]
                   S2N_RT21P_NONOV_OFFSETS) THEN
     ANTS_TAC THENL
      [MP_TAC(ASSUME(s2n_rt21p_pt ("val " ^ s2n_rt21p_hhwm ^ " <= 5"))) THEN
       CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;
       ALL_TAC] THEN
     FIRST_ASSUM(fun th ->
       if concl th = s2n_rt21p_hd_eq_tm then REWRITE_TAC[GSYM th]
       else NO_TAC) THEN
     DISCH_THEN ACCEPT_TAC);;

let S2N_RT21P_WIPE_SETUP_TAC : tactic =
  S2N_RT21P_SETUP_TAC THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("val " ^ s2n_rt21p_hhwm ^ " <= 5"))
    (MATCH_MP_TAC LE_TRANS THEN
     EXISTS_TAC `val (read (memory :> bytes32 (word_add conn (word 1640)))
                       (s:armstate))` THEN
     CONJ_TAC THENL
      [s2n_rt21p_acc;
       FIRST_ASSUM(fun th ->
         if concl th = `read (memory :> bytes32 (word_add conn (word 1640)))
                         (s:armstate) = word 5`
         then REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN
              CONV_TAC NUM_REDUCE_CONV
         else NO_TAC)]) THEN
  s2n_rt21p_hv (s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm ^ " <= val " ^
                              s2n_rt21p_ibsz)) s2n_rt21p_acc THEN
  s2n_rt21p_wipe_cont_tac THEN
  s2n_rt21p_hv s2n_rt21p_ihreg_tm
    (DISCH_TAC THEN
     SUBGOAL_THEN (s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ibsz ^ " = 0)"))
       ASSUME_TAC THENL
      [UNDISCH_TAC (s2n_rt21p_pt ("~(val " ^ s2n_rt21p_ihwm ^ " = 0)")) THEN
       MP_TAC(ASSUME(s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm ^ " <= val " ^
                                   s2n_rt21p_ibsz))) THEN ARITH_TAC;
       ALL_TAC] THEN
     FIRST_ASSUM(fun th ->
       if concl th = s2n_rt21p_ibreg_tm
       then MP_TAC(MATCH_MP th (ASSUME(s2n_rt21p_pt
              ("~(val " ^ s2n_rt21p_ibsz ^ " = 0)"))))
       else NO_TAC) THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
     W(fun (asl,_) ->
       let ihcont = (let (_,_,th) = find (fun (a,_,_) ->
         aconv a (s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                s2n_rt21p_ihwm ^ "):int64#num")))
         !s2n_rt21p_cont in th) in
       CONJ_TAC THENL
        [MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
         EXISTS_TAC (s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                   s2n_rt21p_ibsz ^ "):int64#num")) THEN
         CONJ_TAC THENL [s2n_rt21p_acc; ACCEPT_TAC ihcont];
         MP_TAC(ISPECL [`(conn:int64,4280)`;
                  s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                s2n_rt21p_ihwm ^ "):int64#num");
                  s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                s2n_rt21p_ibsz ^ "):int64#num")]
                 S2N_RT21P_SUB_NONOV) THEN
         ANTS_TAC THENL
          [CONJ_TAC THENL [ACCEPT_TAC ihcont; s2n_rt21p_acc];
           DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]])) THEN
  s2n_rt21p_hv
    (s2n_rt21p_pt ("ALL (nonoverlapping (" ^ s2n_rt21p_ibd ^ ",val " ^
       s2n_rt21p_ihwm ^ ")) [word pc,846976; word (pc + 1016080),205832; \
       ea:int64,el; tlsb:int64,36; word_sub (word_sub (stackpointer:int64) \
       (word 112)) (word 80),80; word_add conn (word 1632),120; \
       word_add conn (word 1792),4; " ^ s2n_rt21p_hdt ^ ",val " ^
       s2n_rt21p_hhwm ^ "]"))
    (ASM_CASES_TAC (s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm ^ " = 0")) THENL
      [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
       MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
       s2n_rt21p_acc;
       FIRST_ASSUM(fun th ->
         if concl th = s2n_rt21p_ihreg_tm
         then MP_TAC(MATCH_MP th (ASSUME(s2n_rt21p_pt
                ("~(val " ^ s2n_rt21p_ihwm ^ " = 0)"))))
         else NO_TAC) THEN
       DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
       MAP_EVERY (fun xt ->
         SUBGOAL_THEN (s2n_rt21p_pt ("nonoverlapping (" ^ xt ^ ") (" ^
             s2n_rt21p_ibd ^ ",val " ^ s2n_rt21p_ihwm ^ ")")) ASSUME_TAC THENL
          [MP_TAC(ISPECL [`regions:(int64#num)list`;
                   s2n_rt21p_pt ("(" ^ xt ^ "):int64#num");
                   s2n_rt21p_pt ("(" ^ s2n_rt21p_ibd ^ ",val " ^
                                 s2n_rt21p_ihwm ^ "):int64#num")]
                  S2N_RT21P_EX_NONOV) THEN
           ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
           DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
           ALL_TAC])
         ["word_sub (stackpointer:int64) (word (sk + 130832)),\
           sk + 130832"; "tlsb:int64,36"; "word pc:int64,846976";
          "word (pc + 1016080):int64,205832"; "ea:int64,el"] THEN
       REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC]) THEN
  s2n_rt21p_hv
    (s2n_rt21p_pt ("nonoverlapping (" ^ s2n_rt21p_ibd ^ ",val " ^
       s2n_rt21p_ihwm ^ ") (conn:int64,4280)"))
    (ASM_CASES_TAC (s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm ^ " = 0")) THENL
      [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ1_TAC THEN
       s2n_rt21p_acc;
       FIRST_ASSUM(fun th ->
         if concl th = s2n_rt21p_ihreg_tm
         then MP_TAC(MATCH_MP th (ASSUME(s2n_rt21p_pt
                ("~(val " ^ s2n_rt21p_ihwm ^ " = 0)"))))
         else NO_TAC) THEN
       DISCH_THEN(fun th -> ASSUME_TAC (CONJUNCT2 th)) THEN
       S2N_RT21P_NOV3_TAC]) THEN
  s2n_rt21p_nov_hd 1632 120 THEN s2n_rt21p_nov_hd 1792 4 THEN
  s2n_rt21p_nov_hd 1808 2 THEN s2n_rt21p_nov_hd 1816 40;;

let S2N_RT21P_WIPE_TAC : tactic =
  S2N_RT21P_WIPE_SETUP_TAC THEN
  REPEAT CONJ_TAC THENL
   [s2n_rt21p_acc; s2n_rt21p_acc;
    MATCH_MP_TAC S2N_RT21P_ALIGN_112 THEN s2n_rt21p_acc;
    s2n_rt21p_acc; s2n_rt21p_acc;
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC;
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC;
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [s2n_rt21p_acc; s2n_rt21p_acc;
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC;
      DISCH_TAC THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      S2N_RT21P_NOV3_TAC;
      DISCH_TAC THEN s2n_rt21p_acc];
    FIRST_ASSUM(fun th ->
      if concl th = s2n_rt21p_hd_eq_tm
      then REWRITE_TAC[th] THEN MATCH_MP_TAC S2N_RT21P_NONNULL_OFF THEN
           REPEAT CONJ_TAC THEN FIRST [s2n_rt21p_acc; CONV_TAC NUM_REDUCE_CONV]
      else NO_TAC);
    MATCH_MP_TAC S2N_RT21P_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RT21P_EX_MEM THEN s2n_rt21p_acc;
      W(fun (asl,w) ->
        let (_,_,th) = find (fun (a,_,_) -> aconv a (rand(rator w)))
                            !s2n_rt21p_cont in ACCEPT_TAC th)];
    MP_TAC(ISPECL [s2n_rt21p_pt s2n_rt21p_ibd; s2n_rt21p_pt s2n_rt21p_ibsz;
                   s2n_rt21p_pt s2n_rt21p_bdt; s2n_rt21p_pt s2n_rt21p_bsz;
                   s2n_rt21p_pt s2n_rt21p_fl; `conn:int64`;
                   `live:H->(int64#num)list`; `h':H`;
                   s2n_rt21p_pt ("val " ^ s2n_rt21p_ihwm)]
                  S2N_RT21P_INBUF_LIVE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    s2n_rt21p_acc; s2n_rt21p_acc; s2n_rt21p_acc];;


let S2N_RT21_PRE_WIPE_PROVED =
  prove(S2N_RT21_PRE_WIPE_STMT, S2N_RT21P_WIPE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The read set of s2n_cfg_ok (s2n_fpl_cfg_ok) is apart from the regions    *)
(* that the calls of the piece write: the stack window, the thread-local     *)
(* block, and the pieces of the connection of the alert call.                *)
(* ------------------------------------------------------------------------- *)

let S2N_RT21P_FPAPART_STMT =
  list_mk_forall(s2n_rt21_vars,
    mk_imp(mk_conj(s2n_rio_hyps, s2n_rt21_rdok),
      subst [s2n_rt21_alert_regions, `W:(int64#num)list`]
       `ALL (\r. ALL (nonoverlapping r) W) (s2n_fpl_cfg_ok pc conn s)`));;

let s2n_rt21p_conn_sub_tac : tactic =
  W(fun (asl,w) ->
    match s2n_rt21p_base_off (rand(rator w)) with
      Some (b,k,n,sz) -> ACCEPT_TAC (s2n_rt21p_base_sub b k n sz)
    | None -> failwith "s2n_rt21p_conn_sub_tac");;

(* the regions of a list of foreign regions that are apart from w, w, and    *)
(* the pieces of the connection: from the facts about the three             *)
let s2n_rt21p_fpart_tac : tactic =
  MATCH_MP_TAC S2N_RT21P_ALL_ALL THEN X_GEN_TAC `w:int64#num` THEN
  REWRITE_TAC[MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  FIRST [s2n_rt21p_acc;
         MATCH_MP_TAC S2N_RT21P_ALL_SUBW THEN
         EXISTS_TAC `(conn:int64,4280)` THEN
         CONJ_TAC THENL [s2n_rt21p_acc; s2n_rt21p_conn_sub_tac]];;

let s2n_rt21p_with_bases (extra:(term*int) list) (tac:tactic) : tactic =
  fun g ->
    let saved = !s2n_rt21p_bases in
    s2n_rt21p_bases := saved @ extra;
    (try let r = tac g in s2n_rt21p_bases := saved; r
     with e -> s2n_rt21p_bases := saved; raise e);;

let S2N_RT21P_FPAPART_TAC : tactic =
  S2N_RT21P_SETUP_TAC THEN
  s2n_rt21p_regs_of "word 0:int64,4096" "conn:int64,4280" THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; ALL_APPEND] THEN
  W(fun (asl,_) ->
    let fth = snd(find (fun (_,th) ->
      has_const_named "s2n_fp_foreign" (concl th) && is_comb (concl th))
      asl) in
    let fl = rand (concl fth) in
    let k3 = `[word 0:int64,4096; word pc:int64,846976;
               word (pc + 1016080):int64,205832]` in
    let w0 = `(word_sub (stackpointer:int64) (word (sk + 130832)),
                sk + 130832)` in
    let tl36 = `(tlsb:int64,36)` and cn = `(conn:int64,4280)` in
    let livh = `(live:H->(int64#num)list) h'` in
    let ownq = `\r:int64#num. ALL (nonoverlapping r)
                   (s2n_owned (conn:int64) (s:armstate))` in
    let ownth = prove(`s2n_owned (conn:int64) (s:armstate) =
                        CONS (conn,4280) (TL (s2n_owned conn s))`,
      REWRITE_TAC[s2n_owned; LET_DEF; LET_END_DEF; TL]) in
    let nov_k3 x =
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),k3) in
    let fa1 w = BETA_RULE (ISPECL [fl; k3; livh;
      `regions:(int64#num)list`; ownq; w] S2N_RT21P_FA1) in
    let fa2 = BETA_RULE (ISPECL [fl; k3; livh; cn;
      `TL (s2n_owned (conn:int64) (s:armstate))`] S2N_RT21P_FA2) in
    let mk_all_nov_fl x =
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        mk_abs(`r:int64#num`,
          mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                          `r:int64#num`),x))),fl) in
    let find_fact tm = FIRST_ASSUM(fun th ->
      if concl th = tm then ACCEPT_TAC th else NO_TAC) in
    let lregs =
      `ALL (\b. EX (contained b) (regions:(int64#num)list))
           ((live:H->(int64#num)list) h')` in
    let regs_w0 = `ALL (nonoverlapping (word_sub (stackpointer:int64)
        (word (sk + 130832)),sk + 130832)) (regions:(int64#num)list)`
    and regs_tl = `ALL (nonoverlapping (tlsb:int64,36))
        (regions:(int64#num)list)` in
    let fthc = concl fth in
    MAP_EVERY (fun (x,regs) ->
      s2n_rt21p_hv (nov_k3 x)
        (REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC))
      [w0,regs_w0; tl36,regs_tl; cn,regs_tl] THEN
    s2n_rt21p_hv lregs
      (FIRST_ASSUM(fun th ->
         if concl th = `ALL (\b. ~(FST b = word 0) /\
              EX (contained b) (regions:(int64#num)list))
              ((live:H->(int64#num)list) h')` then MP_TAC th else NO_TAC) THEN
       MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN GEN_TAC THEN
       BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)) THEN
    MAP_EVERY (fun (x,regs) ->
      s2n_rt21p_hv (mk_all_nov_fl x)
        (MATCH_MP_TAC (fa1 x) THEN REPEAT CONJ_TAC THEN
         FIRST [find_fact fthc; find_fact (nov_k3 x); find_fact lregs;
                find_fact regs]))
      [w0,regs_w0; tl36,regs_tl] THEN
    s2n_rt21p_hv (mk_all_nov_fl cn)
      (MATCH_MP_TAC fa2 THEN CONJ_TAC THENL
        [ACCEPT_TAC (ONCE_REWRITE_RULE[ownth] fth);
         find_fact (nov_k3 cn)]) THEN
    MAP_EVERY (fun x ->
      FIRST_ASSUM(fun th ->
        if concl th = mk_all_nov_fl x
        then MAP_EVERY ASSUME_TAC
               (CONJUNCTS (REWRITE_RULE[s2n_fp_foreign; ALL_APPEND] th))
        else NO_TAC)) [w0; tl36; cn]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_fpl_cfgok_c; ALL] THEN REPEAT CONJ_TAC THEN
    S2N_RT21P_NOV3_TAC;
    REWRITE_TAC[s2n_fp_config; ALL] THEN REPEAT CONJ_TAC THEN
    S2N_RT21P_NOV3_TAC;
    s2n_rt21p_fpart_tac;
    REWRITE_TAC[s2n_fpl_pol; ALL_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_fpl_polbase; ALL] THEN REPEAT CONJ_TAC THEN
      S2N_RT21P_NOV3_TAC;
      s2n_rt21p_fpart_tac];
    REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
    MATCH_MP_TAC S2N_RT21P_ALL_ITLIST THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    W(fun (asl,_) ->
      let cfgr = `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` in
      let pkey = `read (memory :> bytes64 (word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key)))
                   (s:armstate)` in
      let mem1 = `MEM (SND (p:num#int64),88) (s2n_fp_cfg_rel (cfg:tls_cfg)
                     (conn:int64) (s:armstate))`
      and mem2 = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                 mk_pair(pkey,`48`)),cfgr) in
      let w0 = `(word_sub (stackpointer:int64) (word (sk + 130832)),
                  sk + 130832)`
      and tl36 = `(tlsb:int64,36)` and cn = `(conn:int64,4280)` in
      let nov_of blk x =
        mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,blk),x) in
      let all_nov_cr x =
        mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
          mk_abs(`r:int64#num`,
            mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                            `r:int64#num`),x))),cfgr) in
      let find_fact tm = FIRST_ASSUM(fun th ->
        if concl th = tm then ACCEPT_TAC th else NO_TAC) in
      let blk1 = `(SND (p:num#int64),88)` and blk2 = mk_pair(pkey,`48`) in
      MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                    `conn:int64`; `cfg:tls_cfg`; `s:armstate`;
                    `p:num#int64`] S2N_RT21P_CFG_REL_CERT_MEM) THEN
      ANTS_TAC THENL [CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      MAP_EVERY (fun x ->
        MAP_EVERY (fun (blk,memth) ->
          s2n_rt21p_hv (nov_of blk x)
            (MP_TAC(ISPECL [cfgr; blk; x] S2N_RT21P_ALL_MEM_NOV) THEN
             ANTS_TAC THENL
              [CONJ_TAC THENL [find_fact (all_nov_cr x); find_fact memth];
               ALL_TAC] THEN
             DISCH_THEN ACCEPT_TAC))
          [blk1,mem1; blk2,mem2]) [w0; tl36; cn] THEN
      s2n_rt21p_with_bases [`SND (p:num#int64)`, 88; pkey, 48]
        (REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; ALL] THEN
         REPEAT CONJ_TAC THEN S2N_RT21P_NOV3_TAC));
    REWRITE_TAC[s2n_fpl_env; ALL] THEN REPEAT CONJ_TAC THEN
    S2N_RT21P_NOV3_TAC];;

let S2N_RT21P_FPAPART = prove(S2N_RT21P_FPAPART_STMT, S2N_RT21P_FPAPART_TAC);;

(* ------------------------------------------------------------------------- *)
(* S2N_RT21_CFGOK and S2N_RT_CFGOK_KEEP: the failed outcomes keep s2n_cfg_ok *)
(* and the block of the configuration.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RT21P_CFGOK_TAC (w2:bool) : tactic =
  S2N_RT21P_SETUP_TAC THEN
  MP_TAC(SPECL s2n_rt21_vars S2N_RT21P_FPAPART) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN s2n_rt21p_acc; ALL_TAC] THEN
  DISCH_TAC THEN
  (if w2 then
     (* the frame of the pieces that write only the stack and the TLS block *)
     W(fun (asl,_) ->
       let ths = REWRITE_RULE[MAP]
         (SPECL [`pc:num`; `conn:int64`; `s:armstate`; `s':armstate`;
                 `[word_sub (stackpointer:int64) (word (sk + 130832)),
                   sk + 130832; tlsb:int64,36]`] S2N_RT21P_TRANSFER) in
       MP_TAC ths THEN
       ANTS_TAC THENL
        [CONJ_TAC THENL
          [FIRST_ASSUM(fun th ->
             if has_const_named "s2n_fpl_cfg_ok" (concl th)
             then MP_TAC th THEN
                  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
                  GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[ALL] THEN
                  STRIP_TAC THEN ASM_REWRITE_TAC[]
             else NO_TAC);
           CONJ_TAC THENL [s2n_rt21p_acc; s2n_rt21p_acc]];
         ALL_TAC])
   else
     MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `s':armstate`;
                   s2n_rt21_alert_regions] S2N_RT21P_TRANSFER) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL
        [s2n_rt21p_acc; CONJ_TAC THENL [s2n_rt21p_acc; s2n_rt21p_acc]];
       ALL_TAC]) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [s2n_rt21p_acc;
    FIRST_X_ASSUM(fun th ->
      if is_eq (concl th) &&
         has_const_named "bytes64" (concl th) &&
         (try fst(dest_var(rand(rhs(concl th)))) = "s" with Failure _ -> false)
      then REWRITE_TAC[th] THEN s2n_rt21p_acc
      else NO_TAC)];;

let S2N_RT21_CFGOK_PROVED =
  prove(S2N_RT21_CFGOK_STMT, S2N_RT21P_CFGOK_TAC false);;

let S2N_RT_CFGOK_KEEP_PROVED =
  prove(S2N_RT_CFGOK_KEEP_STMT, S2N_RT21P_CFGOK_TAC true);;

(* the registers' frame keeps s2n_cfg_ok: S2N_RIO_T22_CFG_REGS of            *)
(* s2n_rio_t22_cfg_spec.ml (the memory is unchanged: the read set agrees)    *)

let S2N_RIO_T22_CFG_REGS_PROVED = prove
 (`!pc conn (s:armstate) s'.
     s2n_cfg_ok pc conn s /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP]) s s'
     ==> s2n_cfg_ok pc conn s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `s':armstate`]
               S2N_AGREE_CFG_OK) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_agree; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_RT21P_REGS_KEEP THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;
