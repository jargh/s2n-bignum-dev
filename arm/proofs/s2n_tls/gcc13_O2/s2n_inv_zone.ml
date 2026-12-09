(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ZONE: where the invariant reads, and the classification of the read   *)
(* sets of its parts.                                                        *)
(*                                                                           *)
(* The wrapper s2n_negotiate writes only the window W = s2n_negw_win (the    *)
(* 448 bytes below the stack pointer, the flag negotiate_in_use, the         *)
(* embedded event, the thread-local block and errno). The zone Z of a state  *)
(* is the list of the regions that W is apart from: the connection without   *)
(* the flag and the event, the first page, the image, its data, the region   *)
(* (ka,kl) of AWS-LC, the callbacks' region (io,iol) and the live blocks of  *)
(* the allocator other than the connection. s2n_zf says that W is apart      *)
(* from Z (it follows from the environment of the statement and the          *)
(* allocator model, S2N_NEGW_ZONE_APART); s2n_zc says that the regions of a  *)
(* list are empty or inside Z; S2N_ZC_AGREE: two states that agree outside   *)
(* W agree on a list whose regions are in Z. The classification lemmas       *)
(* S2N_ZC_FPL_P say, for the read set of each part of the invariant, that it *)
(* is in the zone, from facts of the invariant at the state (the live        *)
(* blocks of the owned list, the foreign regions, the shapes of the          *)
(* buffers).                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_glue.ml";;

let S2N_EX_APPEND = prove
 (`!P (l1:A list) l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; EX; DISJ_ASSOC]);;

let S2N_NONOV_EMPTY_R = prove
 (`!(w:int64#num) (b:int64#num). SND b = 0 ==> nonoverlapping w b`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[]);;

(* a region in the zone is apart from whatever the zone is apart from *)
let S2N_ZONE_ALL = prove
 (`!(W:(int64#num)list) (Z:(int64#num)list) (R:(int64#num)list).
     ALL (\w. ALL (nonoverlapping w) Z) W /\
     ALL (\r. SND r = 0 \/ EX (contained r) Z) R
     ==> ALL (\w. ALL (nonoverlapping w) R) W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN X_GEN_TAC `r:int64#num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (w:int64#num)) (Z:(int64#num)list)`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (r:int64#num) = 0 \/ EX (contained r) (Z:(int64#num)list)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_NONOV_EMPTY_R THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `Z:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

(* a non-empty region inside a block cannot be apart from it *)
let S2N_CONTAINED_NONEMPTY_OVERLAP = prove
 (`!(r:int64#num) (b:int64#num).
     contained r b /\ ~(SND r = 0) ==> ~(nonoverlapping r b)`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `c:int64`; `m:num`] THEN
  REWRITE_TAC[contained; nonoverlapping; contained_modulo;
              nonoverlapping_modulo; DIMINDEX_64] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`0`; `j:num`] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_ARITH_TAC);;

(* the zone: the connection without the flag and the event, the regions that *)
(* the environment fixes, and the live blocks apart from the connection      *)

let s2n_negw_cpieces = new_definition
 `s2n_negw_cpieces (conn:int64) : (int64#num)list =
    [conn,4114; word_add conn (word 4115),101]`;;

let s2n_negw_known = new_definition
 `s2n_negw_known (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) :
    (int64#num)list =
    [word 0,4096; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
     ka,kl; io,iol]`;;

let s2n_negw_zone = new_definition
 `s2n_negw_zone (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num)
    (conn:int64) (live:H->(int64#num)list) (h:H) : (int64#num)list =
    APPEND (s2n_negw_cpieces conn)
     (APPEND (s2n_negw_known pc ka kl io iol)
             (FILTER (\b. ~(b = (conn,s2n_connection_size))) (live h)))`;;

(* ZC: the regions of a list are empty or inside the zone *)
let s2n_zc = new_definition
 `s2n_zc (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) (conn:int64)
    (live:H->(int64#num)list) (h:H) (R:(int64#num)list) <=>
    ALL (\r. SND r = 0 \/
             EX (contained r) (s2n_negw_zone pc ka kl io iol conn live h)) R`;;

(* ZF: the regions written by the wrapper are apart from the zone *)
let s2n_zf = new_definition
 `s2n_zf (pc:num) (ka:int64) (kl:num) (io:int64) (iol:num) (conn:int64)
    (live:H->(int64#num)list) (h:H) (W:(int64#num)list) <=>
    ALL (\w. ALL (nonoverlapping w)
               (s2n_negw_zone pc ka kl io iol conn live h)) W`;;

let S2N_ZC_NIL = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h []`,
  REWRITE_TAC[s2n_zc; ALL]);;

let S2N_ZC_CONS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) r R.
     s2n_zc pc ka kl io iol conn live h (CONS r R) <=>
     (SND r = 0 \/ EX (contained r)
                       (s2n_negw_zone pc ka kl io iol conn live h)) /\
     s2n_zc pc ka kl io iol conn live h R`,
  REWRITE_TAC[s2n_zc; ALL]);;

let S2N_ZC_APPEND = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) A B.
     s2n_zc pc ka kl io iol conn live h (APPEND A B) <=>
     s2n_zc pc ka kl io iol conn live h A /\
     s2n_zc pc ka kl io iol conn live h B`,
  REWRITE_TAC[s2n_zc; ALL_APPEND]);;

(* from the zone to the agreement of two states *)
let S2N_ZC_AGREE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (W:(int64#num)list) (R:(int64#num)list) (s:armstate) (s':armstate).
     s2n_zf pc ka kl io iol conn live h W /\
     s2n_zc pc ka kl io iol conn live h R /\
     s2n_negw_agree W s s'
     ==> s2n_agree R s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_zf; s2n_zc; s2n_negw_agree] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_AGREE_OUTSIDE THEN
  EXISTS_TAC `W:(int64#num)list` THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_ZONE_ALL THEN
    EXISTS_TAC `s2n_negw_zone (pc:num) (ka:int64) (kl:num) (io:int64)
                  (iol:num) (conn:int64) (live:H->(int64#num)list) (h:H)` THEN
    ASM_REWRITE_TAC[]]);;

(* a region inside a zc region is zc *)
let S2N_ZC_SUB = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (r:int64#num) (b:int64#num).
     contained r b /\
     (SND b = 0 \/ EX (contained b)
                      (s2n_negw_zone pc ka kl io iol conn live h))
     ==> SND r = 0 \/ EX (contained r)
                         (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
    SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; SND; CONTAINED] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    ASM_CASES_TAC `p2_1 = 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]]);;

(* the pieces of the zone *)
let S2N_ZONE_LIVE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (b:int64#num) (r:int64#num).
     MEM b (live h) /\ ~(b = (conn,s2n_connection_size)) /\ contained r b
     ==> EX (contained r) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[MEM_FILTER]);;

let S2N_ZONE_KNOWN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (b:int64#num) (r:int64#num).
     MEM b (s2n_negw_known pc ka kl io iol) /\ contained r b
     ==> EX (contained r) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_zone; S2N_EX_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]);;

(* the fields of the connection that avoid the flag and the event *)
let S2N_ZONE_CONN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) k n.
     (k + n <= 4114 \/ 4115 <= k /\ k + n <= 4216)
     ==> EX (contained (word_add conn (word k),n))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[s2n_negw_zone; S2N_EX_APPEND; s2n_negw_cpieces; EX] THEN
  DISJ1_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    DISJ2_TAC THEN
    SUBGOAL_THEN `word_add conn (word k):int64 =
                  word_add (word_add conn (word 4115)) (word(k - 4115))`
     SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]]]);;

(* a field through a pointer that is NULL (the first page) or a live block   *)
(* that is not the connection                                                *)
let S2N_ZONE_PTR_FIELD = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (p:int64) sz k n.
     k + n <= 4096 /\ k + n <= sz /\ sz < 2 EXP 64 /\ ~(sz =
       s2n_connection_size) /\
     (p = word 0 \/ MEM (p,sz) (live h))
     ==> EX (contained (word_add p (word k),n))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_ZONE_KNOWN THEN
    EXISTS_TAC `(word 0:int64,4096)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_negw_known; MEM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC S2N_ZONE_LIVE THEN EXISTS_TAC `(p:int64,sz:num)` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_REWRITE_TAC[]]);;

(* the live blocks other than the connection are apart from what is inside  *)
(* it *)
let S2N_ZONE_FILTER_CONN = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (w:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM (conn,s2n_connection_size) (live
       h) /\ contained w (conn,s2n_connection_size)
     ==> ALL (nonoverlapping w)
             (FILTER (\b. ~(b = (conn,s2n_connection_size))) (live h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
  EXISTS_TAC `(live:H->(int64#num)list) h` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_NEGW_CONTAINED_OFF0 = prove
 (`!(x:int64) k n. k <= n /\ n < 2 EXP 64 ==> contained (x,k) (x,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int64`; `0`; `k:num`; `n:num`] S2N_NEGW_CONTAINED_OFF) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* every live block is inside a region of the allocator *)
let S2N_NEGW_LIVE_ALL_CONTAINED = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. EX (contained b) regions) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC S2N_NEGW_LIVE_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `h:H`; `s:armstate`] THEN ASM_REWRITE_TAC[]);;

(* a region apart from the regions of the allocator, from the connection and *)
(* from the known regions is apart from the zone *)
let S2N_ZONE_APART_X = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (regions:(int64#num)list) (x:int64#num).
     ALL (\b. EX (contained b) regions) (live h) /\
     ALL (nonoverlapping x) regions /\
     ALL (nonoverlapping x) (s2n_negw_known pc ka kl io iol) /\
     nonoverlapping x (conn,s2n_connection_size)
     ==> ALL (nonoverlapping x) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_negw_zone; ALL_APPEND; s2n_negw_cpieces; ALL] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
    X_GEN_TAC `b:int64#num` THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> can (find_term (fun t -> t = `live:H->(int64#num)list`))
                        (concl th) &&
                        (match concl th with
                           Comb(Comb(Const("ALL",_),_),_) -> true
                         | _ -> false))) THEN
    DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]);;

(* ======== the flag and the event are apart from the zone ======== *)

let S2N_NONOV_OFFSETS = prove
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

let S2N_NONOV_CONN_PIECE1 = prove
 (`!(conn:int64) k n.
     4114 <= k /\ k + n <= 4280
     ==> nonoverlapping (word_add conn (word k),n) (conn,4114)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `k:num`; `n:num`; `0`; `4114`]
               S2N_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_NONOV_CONN_PIECE2 = prove
 (`!(conn:int64) k n.
     4114 <= k /\ (k + n <= 4115 \/ 4216 <= k) /\ k + n <= 4280
     ==> nonoverlapping (word_add conn (word k),n)
                        (word_add conn (word 4115),101)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_NONOV_OFFSETS THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_ALL_NONOV_R = prove
 (`!(L:(int64#num)list) (w:int64#num) (z:int64#num).
     ALL (\x. nonoverlapping x z) L /\ contained w z
     ==> ALL (nonoverlapping w) L`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `z:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `z:int64#num` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_ZONE_APART_C = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) k n.
     4114 <= k /\ (k + n <= 4115 \/ 4216 <= k) /\ k + n <= 4280 /\
     PAIRWISE nonoverlapping (live h) /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\x. nonoverlapping x (conn,s2n_connection_size))
         (s2n_negw_known pc ka kl io iol)
     ==> ALL (nonoverlapping (word_add conn (word k),n))
             (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `contained (word_add (conn:int64) (word k),n)
                          (conn,s2n_connection_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC]) THEN
  REWRITE_TAC[s2n_negw_zone; ALL_APPEND; s2n_negw_cpieces; ALL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_NONOV_CONN_PIECE1 THEN ASM_ARITH_TAC;
         MATCH_MP_TAC S2N_NONOV_CONN_PIECE2 THEN ASM_ARITH_TAC;
         MATCH_MP_TAC S2N_ZONE_FILTER_CONN THEN ASM_REWRITE_TAC[];
         MATCH_MP_TAC S2N_ALL_NONOV_R THEN
         EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
         ASM_REWRITE_TAC[]]);;

(* ======== CFGSEP ======== *)

let S2N_NEGW_LIVE_PAIRWISE = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\ heap_repr h s
     ==> PAIRWISE nonoverlapping (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  ASM_MESON_TAC[]);;

(* the configuration block, a live block different from the connection, is
   apart from everything that the connection is apart from *)
let S2N_NEGW_CFGSEP_CORE = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate)
    (stackpointer:int64) sk pc (ea:int64) el (tlsb:int64) (eloc:int64)
    (conn:int64) (config:int64).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     MEM (conn,s2n_connection_size) (live h) /\
     MEM (config,s2n_config_size) (live h) /\
     ALL (nonoverlapping (word_sub stackpointer (word (sk + 131072)),
                          sk + 131072)) regions /\
     ALL (nonoverlapping (word pc:int64,libs2n_size)) regions /\
     ALL (nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size))
         regions /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) regions /\
     ALL (nonoverlapping (ea,el)) regions /\
     ALL (nonoverlapping (eloc,4)) regions /\
     sk + 131072 <= val stackpointer
     ==> s2n_negw_cfgsep pc stackpointer conn tlsb ea el eloc config`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_negw_cfgsep; ALL] THEN
  SUBGOAL_THEN `EX (contained (config:int64,s2n_config_size))
                   (regions:(int64#num)list)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_LIVE_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `h:H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,s2n_connection_size)
                               (config:int64,s2n_config_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_PAIRWISE_NONOV THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + 131072)),
                 sk + 131072)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

(* the configuration of the connection is a live block *)
let S2N_INT_HEAP_CONFIG = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* a block apart from the connection is not the connection *)
let S2N_NONOV_NE_CONN = prove
 (`!(d:int64) size (conn:int64).
     nonoverlapping (d,size) (conn,s2n_connection_size) /\ ~(size = 0)
     ==> ~((d,size) = (conn,s2n_connection_size))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(d:int64,size:num)`; `(conn:int64,s2n_connection_size)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL; SND] THEN ASM_MESON_TAC[]);;

(* the sub-list of a list of regions of the zone *)
let S2N_ZC_SUBLIST = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) F L.
     s2n_zc pc ka kl io iol conn live h F /\ ALL (\r. MEM r F) L
     ==> s2n_zc pc ka kl io iol conn live h L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_zc; GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ======== W is apart from the zone, from the environment ======== *)

let S2N_NEGW_ZONE_APART_STMT =
  let vs = wr_vs @ [`s:armstate`] in
  let hyp = mk_conj(wr_env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ = `s2n_zf pc ka kl io iol conn (live:H->(int64#num)list) (h:H)
                   (s2n_negw_win stackpointer conn tlsb eloc)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

(* the facts of the environment, unfolded *)
let negw_env_facts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_stack; s2n_srv_env_lib;
                          s2n_srv_apart_stack; s2n_srv_apart_fixed; ALLPAIRS;
                          ALL; ALL_APPEND] th)
    else NO_TAC) THEN STRIP_TAC;;

let negw_stack_sub_tac =
  MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
  MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;;

let S2N_NEGW_ZONE_APART = prove(S2N_NEGW_ZONE_APART_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL (wr_vs @ [`s:armstate`]) S2N_NEGW_GEOM_OF_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_geom; ALL] THEN STRIP_TAC] THEN
  negw_env_facts_tac THEN
  (SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`
     ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_PAIRWISE THEN
     MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
       `free:H->int64->H`; `s:armstate`] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
                  (s2n_negw_known pc ka kl io iol)` ASSUME_TAC THENL
    [REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN
     MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
     EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  REWRITE_TAC[s2n_zf; s2n_negw_win; ALL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ZONE_APART_X THEN
    EXISTS_TAC `regions:(int64#num)list` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
      EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + 131072)),
                   sk + 131072)` THEN ASM_REWRITE_TAC[] THEN
      negw_stack_sub_tac;
      MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
      EXISTS_TAC `(word_sub (stackpointer:int64) (word (sk + 131072)),
                   sk + 131072)` THEN CONJ_TAC THENL
       [REWRITE_TAC[s2n_negw_known; ALL] THEN ASM_REWRITE_TAC[];
        negw_stack_sub_tac];
      FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC S2N_ZONE_APART_C THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_ZONE_APART_C THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_ZONE_APART_X THEN
    EXISTS_TAC `regions:(int64#num)list` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN negw_acc_tac;
      negw_acc_tac];
    MATCH_MP_TAC S2N_ZONE_APART_X THEN
    EXISTS_TAC `regions:(int64#num)list` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_negw_known; ALL] THEN REPEAT CONJ_TAC THEN negw_acc_tac;
      negw_acc_tac]]);;

let S2N_WORD_ADD_NEST = prove
 (`!(c:int64) a b. word_add (word_add c (word a)) (word b) =
                   word_add c (word (a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

(* the regions of a list of fields of the connection *)
let S2N_ZC_FIELDS_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_ZC_FPL_FIELDS_NF = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_fields_nf conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_fields_nf]);;

let S2N_ZC_FPL_CB = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_cb conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_cb]);;

let S2N_ZC_FPL_HEAP = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_heap conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_heap]);;

let S2N_ZC_FPL_MISC = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_misc conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_misc]);;

let S2N_ZC_FPL_HIO = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_hio conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_hio]);;

let S2N_ZC_FPL_BUFS6 = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_bufs6 conn)`,
  REPEAT GEN_TAC THEN
  S2N_ZC_FIELDS_TAC [s2n_fpl_bufs6; s2n_fpl_bufs; s2n_fp_stuffer]);;

let S2N_ZC_FPL_SCHEME = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_scheme conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_scheme]);;

let S2N_ZC_FPL_POS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_pos conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_pos]);;

let S2N_ZC_FPL_IN_STATUS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_in_status conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_in_status]);;

let S2N_ZC_FPL_IO_RO = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_io_ro conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_io_ro]);;

(* ======== pointer facts and the classification of pointer fields ======== *)

let S2N_SRV_HEAP_PTRS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_srv_heap conn live h s
     ==> MEM (conn,s2n_connection_size) (live h) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__prf_space))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__prf_space))) s,
               s2n_prf_working_space_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__handshake__hashes))) s =
          word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s,
               s2n_handshake_hashes_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__initial))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s,
               s2n_crypto_parameters_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__secure))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s,
               s2n_crypto_parameters_size) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

(* a region (word_add P (word K), n) of a block pointed to by P, a pointer *)
(* that is NULL or a live block (the fact is among the assumptions)         *)
let S2N_ZC_PTR_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (p,_) = dest_binop `word_add:int64->int64->int64` a in
    let fact = find (fun (_,th) ->
      let c = concl th in
      (is_disj c && (try lhand(lhand c) = p with Failure _ -> false)) ||
      (try (let (m,_) = dest_comb c in
            let (mm,x) = dest_comb m in
            fst(dest_const mm) = "MEM" && (fst(dest_pair x) = p)) with _ ->
              false))
      asl in
    let c = concl(snd fact) in
    let mem = if is_disj c then rand c else c in
    let sz = snd(dest_pair(rand(rator mem))) in
    (DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_PTR_FIELD THEN EXISTS_TAC sz THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV) (asl,w);;

let S2N_ZC_FIELDS_PTR_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN
         CONV_TAC NUM_REDUCE_CONV;
         S2N_ZC_PTR_TAC];;

let S2N_ZC_FPL_REL_REC = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (s:armstate).
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_rel_rec conn s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o MATCH_MP
    S2N_SRV_HEAP_PTRS) THEN
  S2N_ZC_FIELDS_PTR_TAC [s2n_fpl_rel_rec]);;

(* ======== the known regions, and the lists that use them ======== *)

let S2N_ZC_KNOWN_ATOM_TAC : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_KNOWN THEN
  FIRST (map (fun b ->
    (EXISTS_TAC b THEN CONJ_TAC THENL
      [REWRITE_TAC[s2n_negw_known; MEM];
       FIRST [REWRITE_TAC[CONTAINED_REFL] THEN NO_TAC;
              MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN
              CONV_TAC NUM_REDUCE_CONV]]) THEN NO_TAC)
    [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
     `(word(pc + 1016080):int64,205832)`; `(ka:int64,kl:num)`;
     `(io:int64,iol:num)`]);;

let S2N_ZC_FPL_ENV = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_env pc)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_env; S2N_ZC_CONS; S2N_ZC_NIL] THEN
  S2N_ZC_KNOWN_ATOM_TAC);;

let S2N_ZC_FPL_IO = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_io io iol)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fpl_io; S2N_ZC_CONS; S2N_ZC_NIL] THEN
  S2N_ZC_KNOWN_ATOM_TAC);;

let S2N_ZC_KA = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h [ka,kl]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_ZC_CONS; S2N_ZC_NIL] THEN
  S2N_ZC_KNOWN_ATOM_TAC);;

(* ======== lists with pointers into the blocks of the connection ======== *)

let S2N_HL_LE = prove
 (`!c. tls_suite_hl c <= 48`,
  GEN_TAC THEN REWRITE_TAC[tls_suite_hl] THEN COND_CASES_TAC THEN ARITH_TAC);;

let S2N_ZC_ATOM_TAC : tactic =
  FIRST [DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN
         FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC; ASM_ARITH_TAC];
         S2N_ZC_PTR_TAC;
         S2N_ZC_KNOWN_ATOM_TAC];;

let S2N_ZC_LIST_TAC (defs:thm list) : tactic =
  REWRITE_TAC (defs @ [S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN S2N_ZC_ATOM_TAC;;

let S2N_ZC_FPL_AEAD = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (s:armstate).
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_aead ka kl conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o MATCH_MP S2N_SRV_HEAP_PTRS)
    THEN
  S2N_ZC_LIST_TAC [s2n_fpl_aead; s2n_fpl_aead_c]);;

let S2N_ZC_FPL_INT_OUT = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (s:armstate).
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_int_out conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o MATCH_MP S2N_SRV_HEAP_PTRS)
    THEN
  S2N_ZC_LIST_TAC [s2n_fpl_int_out; s2n_fp_stuffer]);;

let S2N_ZC_FPL_REL_KEYS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (s:armstate).
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_rel_keys ka kl conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o MATCH_MP S2N_SRV_HEAP_PTRS)
    THEN
  S2N_ZC_LIST_TAC [s2n_fpl_rel_keys]);;

let S2N_ZC_FPL_SECRETS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) ms.
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_secrets conn ms)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `tls_ms_suite ms` S2N_HL_LE) THEN DISCH_TAC THEN
  S2N_ZC_LIST_TAC [s2n_fpl_secrets; s2n_tls13_secret_slot_gcc13_O2]);;

(* ======== the foreign regions ======== *)

let S2N_ZC_FOREIGN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fp_foreign cfg conn ms s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o (fun l -> el (length l - 2) l) o CONJUNCTS) THEN
  REWRITE_TAC[s2n_zc] THEN
  DISCH_TAC THEN MATCH_MP_TAC ALL_MONO_LIST THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:int64#num` THEN BETA_TAC THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EX]) THEN
    STRIP_TAC THEN MATCH_MP_TAC S2N_ZONE_KNOWN THEN
    FIRST (map (fun b -> (EXISTS_TAC b THEN
        CONJ_TAC THENL [REWRITE_TAC[s2n_negw_known; MEM]; ASM_REWRITE_TAC[]])
        THEN NO_TAC)
      [`(word 0:int64,4096)`; `(word pc:int64,846976)`;
       `(word(pc + 1016080):int64,205832)`]);
    ASM_CASES_TAC `SND (r:int64#num) = 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM EX_MEM] o
      check (fun th -> match concl th with
          Comb(Comb(Const("EX",_),_),_) -> true | _ -> false)) THEN
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) = "s2n_owned"
                                  with Failure _ -> false)) (concl th) &&
         (match concl th with Comb(Comb(Const("ALL",_),_),_) -> true
                            | _ -> false)
      then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL]
        th)
      else NO_TAC) THEN
    MATCH_MP_TAC S2N_ZONE_LIVE THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`r:int64#num`; `(conn:int64,s2n_connection_size)`]
                 S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
    ASM_REWRITE_TAC[]]);;

(* ======== what the heap part gives to the classification ======== *)

let S2N_ZC_PARTS_OF_HEAP = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__config))) s,
              s2n_config_size) (live h) /\
         MEM (conn,s2n_connection_size) (live h) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__prf_space))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__prf_space))) s,
               s2n_prf_working_space_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__handshake__hashes))) s =
          word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s,
               s2n_handshake_hashes_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__initial))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s,
               s2n_crypto_parameters_size) (live h)) /\
         (read (memory :> bytes64
            (word_add conn (word s2n_connection__secure))) s = word 0 \/
          MEM (read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s,
               s2n_crypto_parameters_size) (live h)) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_config conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_cfg_rel cfg conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_cfg_ok conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_pol_regions conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_suite conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_kex conn s) /\
         s2n_zc pc ka kl io iol conn live h (s2n_fp_choice ms conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `cfg:tls_cfg`; `ms:(byte list)list`; `s:armstate`]
               S2N_ZC_FOREIGN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_fp_foreign; S2N_ZC_APPEND] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL(MATCH_MP S2N_SRV_HEAP_PTRS (ASSUME
    `s2n_srv_heap (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate)`)))
  THEN MP_TAC(MATCH_MP S2N_INT_HEAP_CONFIG (ASSUME
    `s2n_int_heap pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list)
       (h:H) (ms:(byte list)list) (s:armstate)`)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ======== read sets that follow the pointers of the configuration ======== *)

let S2N_ZC_HEAP_TAC (defs:thm list) : tactic =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o
             SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`] o
             MATCH_MP S2N_ZC_PARTS_OF_HEAP) THEN
  REWRITE_TAC (defs @ [S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
                       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF]) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ZC_ATOM_TAC];;

let S2N_ZC_FPL_CFG_REL = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_cfg_rel ka kl cfg conn
       s)`,
  REPEAT GEN_TAC THEN
  S2N_ZC_HEAP_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c]);;

let S2N_ZC_FPL_MAP = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_map conn s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o
             SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`] o
             MATCH_MP S2N_ZC_PARTS_OF_HEAP) THEN
  REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_ZC_APPEND; S2N_ZC_CONS;
              S2N_ZC_NIL] THEN
  CONJ_TAC THENL
   [S2N_ZC_ATOM_TAC;
    MATCH_MP_TAC S2N_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]]);;

let S2N_ZC_FPL_SUITE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_suite conn s)`,
  REPEAT GEN_TAC THEN
  S2N_ZC_HEAP_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fpl_pol;
                    s2n_fpl_polbase]);;

let S2N_ZC_FPL_CHOICE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_choice ms conn s)`,
  REPEAT GEN_TAC THEN
  S2N_ZC_HEAP_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_default_certs; MAP]);;

let S2N_ZC_FPL_KEX = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_kex ka kl conn s)`,
  REPEAT GEN_TAC THEN S2N_ZC_HEAP_TAC [s2n_fpl_kex]);;

(* ======== the blobs that the connection owns ======== *)

(* a block that is empty, NULL or a live block other than the connection *)
let s2n_blk_ok = new_definition
 `s2n_blk_ok (conn:int64) (live:H->(int64#num)list) (h:H)
             (d:int64) (size:num) <=>
    d = word 0 \/ size = 0 \/
    MEM (d,size) (live h) /\ ~((d,size) = (conn,s2n_connection_size))`;;

let S2N_BLK_OK_OF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (d:int64) size.
     (SND (s2n_fp_blk d size) = 0 \/ MEM (s2n_fp_blk d size) (live h)) /\
     nonoverlapping (conn,s2n_connection_size) (s2n_fp_blk d size)
     ==> s2n_blk_ok conn live h d size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blk_ok; s2n_fp_blk; SND] THEN
  ASM_CASES_TAC `d:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `size = 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`(conn:int64,s2n_connection_size)`;
                `(conn:int64,s2n_connection_size)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL; SND] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_INT_HEAP_OWN = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ALL (\off. bit 0 (read (memory :> bytes8
                    (word_add conn (word (off + 36)))) s)
                    ==> s2n_blk_ok conn live h
                         (read (memory :> bytes64
                           (word_add conn (word off))) s)
                         (val(read (memory :> bytes32
                           (word_add conn (word (off + 8)))) s)))
             [s2n_connection__header_in; s2n_connection__buffer_in;
              s2n_connection__in; s2n_connection__out;
              s2n_connection__alert_in] /\
         s2n_blk_ok conn live h
           (read (memory :> bytes64
             (word_add conn (word s2n_connection__handshake__io))) s)
           (val(read (memory :> bytes32
             (word_add conn (word (s2n_connection__handshake__io + 8)))) s)) /\
         s2n_blk_ok conn live h
           (read (memory :> bytes64 (word_add conn
             (word s2n_connection__client_hello__raw_message__data))) s)
           (val(read (memory :> bytes32 (word_add conn
             (word s2n_connection__client_hello__raw_message__size))) s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("PAIRWISE",_),_),_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL]
          (CONJUNCT1 (ONCE_REWRITE_RULE[PAIRWISE]
            (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))))
    | _ -> NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if (match concl th with Comb(Comb(Const("ALL",_),_),_) -> true
                          | _ -> false) &&
       can (find_term (fun t -> try fst(dest_const t) = "s2n_owned"
                                with Failure _ -> false)) (concl th) &&
       can (find_term (fun t -> t = `SND:int64#num->num`)) (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF;
                                  LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  TRY(DISCH_TAC THEN
      POP_ASSUM(fun c -> ASSUME_TAC c THEN
                         RULE_ASSUM_TAC(REWRITE_RULE[c]) THEN ASSUME_TAC c))
                           THEN
  MATCH_MP_TAC S2N_BLK_OK_OF THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ======== ranges inside a blob: the pending input, the output, ...
   ======== *)

let S2N_RD32_LT = prove
 (`!a (s:armstate). val(read (memory :> bytes32 a) s) < 2 EXP 32`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `read (memory :> bytes32 a) (s:armstate)`
                                    VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32]);;

let S2N_ZC_RANGE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (d:int64) size rc wc.
     rc <= wc /\ wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_blk_ok conn live h d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word rc),wc - rc))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blk_ok] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `size = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISJ1_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_LIVE THEN
    EXISTS_TAC `(d:int64,size:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 32` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]]);;

(* ======== the pending input and the other ranges ======== *)

let S2N_ZC_RANGE_OFF = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (d:int64) size k rc wc.
     rc <= wc /\ k + wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_blk_ok conn live h d size
     ==> wc - rc = 0 \/
         EX (contained (word_add d (word (k + rc)),wc - rc))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`; `d:int64`;
                `size:num`; `k + rc`; `k + wc`] S2N_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k + wc) - (k + rc) = wc - rc` SUBST1_TAC THENL
   [ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* the facts of the heap part, the buffers and the heap names, as
   assumptions *)
let S2N_ZC_FACTS_TAC : tactic =
  DISCH_THEN(fun th ->
    let (hp,bf,sh,rest) = (match CONJUNCTS th with
      hp::bf::sh::rest -> (hp,bf,sh,rest) | _ -> failwith "S2N_ZC_FACTS_TAC")
        in
    let shape = find (negw_has_head "s2n_int_shape")
                  (CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp)) in
    let shf = CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF;
                                      LET_END_DEF; S2N_WORD_ADD_NEST] shape) in
    let own = CONJUNCTS (REWRITE_RULE[ALL; S2N_WORD_ADD_NEST]
                           (MATCH_MP S2N_INT_HEAP_OWN hp)) in
    let bfs = CONJUNCTS (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL;
                           LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST] bf) in
    let ptrs = CONJUNCTS (MATCH_MP S2N_SRV_HEAP_PTRS sh) in
    let eq5 = find (fun t -> try (rand(concl t) = `word 5:int32`) with _ ->
      false) shf in
    let v5 = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
               (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
                  (AP_TERM `val:int32->num` eq5)) in
    let rest' = List.concat (map (fun th -> CONJUNCTS
      (REWRITE_RULE[s2n_srv_io_sending; LET_DEF; LET_END_DEF] th)) rest) in
    MAP_EVERY ASSUME_TAC (v5 :: shf @ own @ bfs @ ptrs @ rest')) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

(* a region (word_add D (word RC), WC - RC), D the data pointer of a stuffer *)
let S2N_ZC_RANGE_ATOM_TAC : tactic =
  fun (asl,w) ->
    let ex = rand w in
    let r = rand(rand(rator ex)) in
    let (a,_) = dest_pair r in
    let (d,_) = dest_binop `word_add:int64->int64->int64` a in
    let off = Num.int_of_num(dest_numeral(find_term is_numeral d)) in
    let rd32 ofs = parse_term ("val(read (memory :> bytes32 (word_add conn " ^
                             "(word " ^ string_of_int ofs ^ "))) s)") in
    (MATCH_MP_TAC S2N_ZC_RANGE THEN EXISTS_TAC (rd32 (off + 8)) THEN
     REPEAT CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rd32 (off + 32)) THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       REWRITE_TAC[S2N_RD32_LT];
       REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                    FIRST_ASSUM ACCEPT_TAC)]]) (asl,w);;

(* the atoms of a list with many assumptions: no ASM_ARITH_TAC *)
let S2N_ZC_ATOM2_TAC : tactic =
  FIRST [(DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN
          FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
                 FIRST_ASSUM(fun th -> MP_TAC th THEN ARITH_TAC)]) THEN NO_TAC;
         S2N_ZC_PTR_TAC THEN NO_TAC;
         S2N_ZC_KNOWN_ATOM_TAC THEN NO_TAC];;

(* the stuffer `in` is a view of buffer_in after the header *)
let S2N_ZC_IN_RANGE = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (ind:int64) (bd:int64) bsz insz irc iwc.
     irc <= iwc /\ iwc <= insz /\ bsz < 2 EXP 32 /\
     (ind = word 0 ==> insz = 0) /\
     (ind = word 0 \/ ind = word_add bd (word 5) /\ insz + 5 <= bsz) /\
     (bd = word 0 ==> bsz = 0) /\ s2n_blk_ok conn live h bd bsz
     ==> iwc - irc = 0 \/
         EX (contained (word_add ind (word irc),iwc - irc))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN SUBGOAL_THEN `insz = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[S2N_WORD_ADD_NEST] THEN
    MATCH_MP_TAC S2N_ZC_RANGE_OFF THEN EXISTS_TAC `bsz:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_ZC_FPL_PENDING_IN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_pending_in conn s)`,
  REPEAT GEN_TAC THEN S2N_ZC_FACTS_TAC THEN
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
  REWRITE_TAC[s2n_fpl_pending_in; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ZC_ATOM2_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[S2N_ZC_CONS; S2N_ZC_NIL] THENL
     [MATCH_MP_TAC S2N_ZC_IN_RANGE THEN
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
      S2N_ZC_RANGE_ATOM_TAC]]);;

(* ======== out, handshake.io: the ranges of the other stuffers ======== *)

let S2N_ZC_RANGE0 = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (d:int64) size wc.
     wc <= size /\ size < 2 EXP 32 /\
     (d = word 0 ==> size = 0) /\ s2n_blk_ok conn live h d size
     ==> wc = 0 \/
         EX (contained (d,wc)) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`; `d:int64`;
                `size:num`; `0`; `wc:num`] S2N_ZC_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD_0; SUB_0]]);;

let S2N_ZC_FPL_OUT = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_out conn s)`,
  REPEAT GEN_TAC THEN S2N_ZC_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_out; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ZC_ATOM2_TAC; S2N_ZC_RANGE_ATOM_TAC]);;

let S2N_ZC_FPL_HS_IN = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_hs_in conn s)`,
  REPEAT GEN_TAC THEN S2N_ZC_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_hs_in; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ZC_ATOM2_TAC; S2N_ZC_RANGE_ATOM_TAC]);;

(* ======== the message in flight, the state of handshake.io ======== *)

let S2N_ZC_FPL_IO_SENDING = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate) (m:byte list).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s /\ s2n_srv_io_sending conn m s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_io_sending conn m s)`,
  REPEAT GEN_TAC THEN S2N_ZC_FACTS_TAC THEN
  REWRITE_TAC[s2n_fpl_io_sending; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [S2N_ZC_ATOM2_TAC; S2N_ZC_ATOM2_TAC; S2N_ZC_ATOM2_TAC;
    FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `LENGTH (m:byte list)` with Failure _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_ZC_RANGE0 THEN
    EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1880))) s)`
      THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1904)))
                        (s:armstate))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_RD32_LT];
      REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                   FIRST_ASSUM ACCEPT_TAC)]]]);;

(* ======== the session id ======== *)

let S2N_RD8_LT = prove
 (`!a (s:armstate). val(read (memory :> bytes8 a) s) < 2 EXP 8`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `read (memory :> bytes8 a) (s:armstate)`
                                    VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8]);;

let S2N_ZC_FPL_SID = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (ms:(byte list)list) (s:armstate).
     s2n_int_sid conn ms s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_sid conn ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ch:tls_client_hello` ASSUME_TAC)
    (ISPEC `tls_ms_ch ms` (cases "option")) THENL
   [ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_ZC_CONS; S2N_ZC_NIL] THEN
    S2N_ZC_ATOM_TAC;
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [UNDISCH_TAC `tls_ms_ch ms = SOME (ch:tls_client_hello)` THEN
      ASM_REWRITE_TAC[tls_ms_ch; tls_last_dec; distinctness "option"];
      UNDISCH_TAC `s2n_int_sid conn ms (s:armstate)` THEN
      ASM_REWRITE_TAC[s2n_int_sid; tls_opt_all] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[s2n_fpl_sid; s2n_opt_fp; S2N_ZC_CONS; S2N_ZC_NIL] THEN
      CONJ_TAC THENL
       [S2N_ZC_ATOM_TAC;
        DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_CONN THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`word_add (conn:int64) (word
          s2n_connection__session_id_len)`;
                      `s:armstate`] S2N_RD8_LT) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC]]]);;

(* ======== the read set of s2n_cfg_ok in the zone ======== *)

(* generic: a list of the read sets of the elements of a list *)
let S2N_ZC_ITLIST = prove
 (`!(f:A->(int64#num)list) pc ka kl io iol (conn:int64)
    (live:H->(int64#num)list) (hh:H) (l:A list).
     (!p. MEM p l ==> s2n_zc pc ka kl io iol conn live hh (f p))
     ==> s2n_zc pc ka kl io iol conn live hh
           (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; S2N_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_ZC_APPEND] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

(* a region inside a region of a list in the zone *)
let S2N_ZC_MEM = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (R:(int64#num)list) (b:int64#num) (r:int64#num).
     s2n_zc pc ka kl io iol conn live h R /\ MEM b R /\ contained r b
     ==> SND r = 0 \/ EX (contained r)
                          (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_zc; GSYM ALL_MEM] THEN REPEAT STRIP_TAC
    THEN
  MATCH_MP_TAC S2N_ZC_SUB THEN EXISTS_TAC `b:int64#num` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN ASM_REWRITE_TAC[]]);;

(* the same for a region given as a pair (the form after SND is rewritten) *)
let S2N_ZC_MEM2 = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (R:(int64#num)list) (c:int64) (m:num) (a:int64) (n:num).
     s2n_zc pc ka kl io iol conn live h R /\ MEM (c,m) R /\
     contained (a,n) (c,m)
     ==> n = 0 \/ EX (contained (a,n))
                       (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `R:(int64#num)list`; `(c:int64,m:num)`; `(a:int64,n:num)`]
               S2N_ZC_MEM) THEN
  ASM_REWRITE_TAC[SND]);;

(* the chain-and-key struct and the private key of a default certificate    *)
(* are among the regions that s2n_cfg_rel reads (s2n_fp_certs)              *)
let S2N_CERTS_REL_FP_MEM = prove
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

(* the certificates of cfg_rel: the two regions of every default certificate *)
let S2N_CFG_REL_CERT_MEM = prove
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
    MP_TAC(MATCH_MP S2N_CERTS_REL_FP_MEM
      (CONJ c (ASSUME `MEM (p:num#int64)
        (s2n_default_certs (read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) (s:armstate))
          s)`)))) THEN
  REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]);;

(* the fields of the default certificates *)
let S2N_ZC_FPL_CFGOK_CERTS = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_cfgok_certs conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o
    SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`] o
    MATCH_MP S2N_ZC_PARTS_OF_HEAP) THEN
  REWRITE_TAC[s2n_fpl_cfgok_certs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
    `\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)` S2N_ZC_ITLIST)) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
               S2N_CFG_REL_CERT_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_cfgok_cert_fields; LET_DEF; LET_END_DEF; S2N_ZC_CONS;
              S2N_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_ZC_MEM2 THEN
  EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
  FIRST
   [EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV THEN
    NO_TAC;
    EXISTS_TAC `read (memory :> bytes64
                  (word_add (SND (p:num#int64))
                    (word s2n_cert_chain_and_key__private_key)))
                (s:armstate)` THEN
    EXISTS_TAC `48` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV]);;

(* s2n_cfg_ok *)
let S2N_ZC_FPL_CFG_OK = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms pkv
    (s:armstate).
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_cfg_ok pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_zc pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
      (s2n_fpl_cfgok_certs conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `cfg:tls_cfg`; `ms:(byte list)list`;
                  `pkv:num->int64->num option`; `s:armstate`]
                 S2N_ZC_FPL_CFGOK_CERTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o
    SPECL [`ka:int64`; `kl:num`; `io:int64`; `iol:num`] o
    MATCH_MP S2N_ZC_PARTS_OF_HEAP) THEN
  REWRITE_TAC[s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fpl_pol; s2n_fpl_polbase;
              s2n_fpl_env; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ZC_ATOM_TAC]);;

(* ======== s2n_int_fresh in the zone ======== *)

let S2N_POL_CURVE_MEM_REGIONS = prove
 (`!(conn:int64) (s:armstate) (cu:int64).
     MEM cu (s2n_pol_curve_list conn s)
     ==> MEM (s2n_fp_blk cu 8) (s2n_pol_regions conn s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (s2n_fp_blk (cu:int64) 8)
        (MAP (\cu. s2n_fp_blk cu 8)
             (s2n_pol_curve_list (conn:int64) (s:armstate)))`
   ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `cu:int64` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  ASM_REWRITE_TAC[]);;

(* a region at NULL in the first page *)
let S2N_ZC_NULL_REGION = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) n.
     n <= 4096
     ==> n = 0 \/
         EX (contained (word 0:int64,n))
            (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT STRIP_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_KNOWN THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [REWRITE_TAC[s2n_negw_known; MEM];
    MP_TAC(ISPECL [`word 0:int64`; `0`; `n:num`; `4096`]
                  S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC]]);;

(* a pointer to a curve of the policy, or NULL: the region of its code *)
let S2N_ZC_CURVE_PTR = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms0
    (s:armstate) (p:int64) (j:num).
     s2n_int_heap pc cfg conn live h ms0 s /\ s2n_srv_heap conn live h s /\
     (p = word 0 \/
      j < LENGTH (s2n_pol_curve_list conn s) /\
      p = EL j (s2n_pol_curve_list conn s))
     ==> 2 = 0 \/
         EX (contained (p,2)) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_ZC_NULL_REGION THEN
    ARITH_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_ZC_NULL_REGION THEN
      ARITH_TAC;
      MAP_EVERY ASSUME_TAC(CONJUNCTS(SPECL
        [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
        (MATCH_MP S2N_ZC_PARTS_OF_HEAP
          (CONJ (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
                           (live:H->(int64#num)list) (h:H)
                           (ms0:(byte list)list) (s:armstate)`)
                (ASSUME `s2n_srv_heap (conn:int64)
                           (live:H->(int64#num)list) (h:H)
                           (s:armstate)`))))) THEN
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
      MATCH_MP_TAC S2N_ZC_MEM2 THEN
      EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
      EXISTS_TAC `p:int64` THEN EXISTS_TAC `8` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`p:int64`; `0`; `2`; `8`] S2N_NEGW_CONTAINED_OFF) THEN
        REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]]]]);;

(* the pointers to the curves of the key exchange in s2n_int_fresh: NULL, or *)
(* the curve of the policy of their index                                    *)
let S2N_FRESH_CURVE_PTRS = prove
 (`!(conn:int64) (ms:(byte list)list) (s:armstate).
     s2n_int_fresh conn ms s
     ==> ALL (\j. read (memory :> bytes64 (word_add conn (word(
  s2n_connection__kex_params__mutually_supported_curves + 8 * j)))) s =
                  word 0 \/
                  j < LENGTH (s2n_pol_curve_list conn s) /\
                  read (memory :> bytes64 (word_add conn (word(
  s2n_connection__kex_params__mutually_supported_curves + 8 * j)))) s =
                  EL j (s2n_pol_curve_list conn s))
             [0;1;2;3]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                        (ms:(byte list)list) = []` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `FILTER (\m. ~(m = []) /\
        HD m = tls_msg_client_hello) (ms:(byte list)list) = []`; ALL]) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REPEAT CONJ_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(FILTER (\m. ~(m = []) /\
        HD m = tls_msg_client_hello) (ms:(byte list)list) = [])`; ALL]) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)) THEN
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]]);;

let fresh_curve_tac : tactic =
  FIRST (map (fun j ->
    MATCH_MP_TAC S2N_ZC_CURVE_PTR THEN
    MAP_EVERY EXISTS_TAC [`cfg:tls_cfg`; `ms0:(byte list)list`;
                          `s:armstate`; mk_small_numeral j] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) [0;1;2;3]);;

let S2N_ZC_FPL_FRESH = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms0 ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms0 s /\ s2n_srv_heap conn live h s /\
     s2n_int_fresh conn ms s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_fresh conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(SPECL
    [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
    (MATCH_MP S2N_ZC_PARTS_OF_HEAP
      (CONJ (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
                       (live:H->(int64#num)list) (h:H)
                       (ms0:(byte list)list) (s:armstate)`)
            (ASSUME `s2n_srv_heap (conn:int64) (live:H->(int64#num)list)
                       (h:H) (s:armstate)`))))) THEN
  MP_TAC(MATCH_MP S2N_FRESH_CURVE_PTRS
    (ASSUME `s2n_int_fresh (conn:int64) (ms:(byte list)list)
                           (s:armstate)`)) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
              s2n_fpl_fresh_curves; s2n_fpl_pol; s2n_fpl_polbase; MAP;
              S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND; S2N_WORD_ADD_NEST;
              LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; fresh_curve_tac; S2N_ZC_ATOM_TAC]);;

(* ======== the read set of s2n_int_heap in the zone ======== *)

(* a list of regions given by a function of the elements of a list *)
let S2N_ZC_MAP_LIST = prove
 (`!(f:A->int64#num) pc ka kl io iol (conn:int64)
    (live:H->(int64#num)list) (hh:H) (l:A list).
     (!p. MEM p l
          ==> SND (f p) = 0 \/
              EX (contained (f p))
                 (s2n_negw_zone pc ka kl io iol conn live hh))
     ==> s2n_zc pc ka kl io iol conn live hh (MAP f l)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; S2N_ZC_NIL] THEN
  DISCH_TAC THEN REWRITE_TAC[S2N_ZC_CONS] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[]]);;

(* the default certificates of the configuration are live blocks *)
let S2N_INT_HEAP_CERTS = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
                  MEM (read (memory :> bytes64
                        (word_add (SND p)
                          (word s2n_cert_chain_and_key__private_key))) s,48)
                      (live h))
             (s2n_default_certs
                (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the certificates of the read set of cfg_rel *)
let S2N_FP_CERTS_IN_CFG_REL = prove
 (`!cfg (conn:int64) (s:armstate).
     ALL (\r. MEM r (s2n_fp_cfg_rel cfg conn s))
         (s2n_fp_certs (s2n_default_certs
            (read (memory :> bytes64
              (word_add conn (word s2n_connection__config))) s) s)
            (tls_cfg_certs cfg) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; GSYM ALL_MEM;
              MEM_APPEND] THEN MESON_TAC[]);;

let S2N_ZC_FPL_HEAP_INT = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_srv_heap conn live h s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_heap_int cfg conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(SPECL
    [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
    (MATCH_MP S2N_ZC_PARTS_OF_HEAP
      (CONJ (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
                       (live:H->(int64#num)list) (h:H)
                       (ms:(byte list)list) (s:armstate)`)
            (ASSUME `s2n_srv_heap (conn:int64) (live:H->(int64#num)list)
                       (h:H) (s:armstate)`))))) THEN
  ASSUME_TAC(MATCH_MP S2N_ZC_FOREIGN (ASSUME
    `s2n_int_heap pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list)
       (h:H) (ms:(byte list)list) (s:armstate)`)) THEN
  ASSUME_TAC(MATCH_MP S2N_INT_HEAP_CERTS (ASSUME
    `s2n_int_heap pc (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list)
       (h:H) (ms:(byte list)list) (s:armstate)`)) THEN
  ASSUME_TAC(MP(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
    `conn:int64`; `live:H->(int64#num)list`; `h:H`; `cfg:tls_cfg`;
    `ms:(byte list)list`; `s:armstate`] S2N_ZC_FPL_MAP)
    (CONJ (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
                     (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
                     (s:armstate)`)
          (ASSUME `s2n_srv_heap (conn:int64) (live:H->(int64#num)list)
                     (h:H) (s:armstate)`))) THEN
  REWRITE_TAC[s2n_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_ZC_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_ZC_FIELDS_TAC [s2n_fpl_hi_c; s2n_fpl_hi_stuffer];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_ZC_NIL; S2N_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ZC_ATOM_TAC];
    (* the map *)
    ASM_REWRITE_TAC[];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_ZC_NIL; S2N_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_ZC_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `MEM (SND (p:num#int64),s2n_cert_chain_and_key_size)
          ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num#int64` (REWRITE_RULE[GSYM ALL_MEM]
        (MATCH_MP S2N_INT_HEAP_CERTS (ASSUME
          `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
             (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
             (s:armstate)`)))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SND] THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_PTR_FIELD THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    ASM_REWRITE_TAC[]]);;
