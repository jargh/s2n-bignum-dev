(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Carving a list of live blocks out of an allocator model (a generalization *)
(* of utils/alloc_inblock.ml, which carves one block, to the use of a        *)
(* theorem for the structures of several blocks, as the theorem of           *)
(* s2n_tls13_cert_verify_send: the connection, the hashes, the blob of       *)
(* handshake.io, the configuration, the chain and key and the private key    *)
(* are all apart from the regions of the allocator in that theorem, and all  *)
(* live blocks in the contract of the top-level statement).                  *)
(*                                                                           *)
(* Carving one block of a model keeps its contracts malloc_contract_ib and   *)
(* free_contract_ib (S2N_HSEE_CARVE_MALLOC_IB, S2N_HSEE_CARVE_FREE_IB: the   *)
(* proofs of ALLOC_IB_MALLOC_CARVE and ALLOC_IB_FREE_CARVE adapted to the    *)
(* conclusion of the new contracts), so it can be repeated: for a list bl of *)
(* blocks (s2n_hsee_carves_ok bl: not empty, not wrapping around the address *)
(* space), the model with all of them carved out is the nested one           *)
(* (S2N_HSEE_CARVES_MODEL). The regions apart from a region before are apart *)
(* from the carved ones (S2N_HSEE_CARVES_APART), the carved regions are in   *)
(* the original ones (S2N_HSEE_CARVES_EX), the blocks are apart from them    *)
(* (S2N_HSEE_CARVES_BLOCK); a state represents the memory in the carved      *)
(* model when it does in the original one and all the blocks are live (with  *)
(* distinct pointers: S2N_HSEE_CARVES_REPR), and the live blocks are the     *)
(* others (S2N_HSEE_CARVES_LIVE). The old contracts of the carved model      *)
(* follow from its new ones (ALLOC_IB_MALLOC_OLD, ALLOC_IB_FREE_OLD).        *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_inblock.ml";;

let S2N_HSEE_LIVE_C_SUB = prove
 (`!(live:H->(int64#num)list) b h x.
     EX (contained x) (alloc_ib_live live b h)
     ==> EX (contained x) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[alloc_ib_live; GSYM EX_MEM; MEM_FILTER] THEN
  MESON_TAC[]);;

let S2N_HSEE_CARVE_MALLOC_IB = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live alloc
    free b bn.
        allocator_model regions align heap_repr live alloc free /\
        malloc_contract_ib f ea el ev sk regions heap_repr live alloc /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        nonoverlapping (ea,el) (b,bn)
        ==> malloc_contract_ib f ea el ev sk (alloc_ib_carve b bn regions)
              (alloc_ib_repr heap_repr live b bn) (alloc_ib_live live b)
              alloc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[malloc_contract_ib] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `n:int64`; `kl:(int64#num)list`;
                       `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures; alloc_ib_repr] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (b:int64,bn:num)
        ((live:H->(int64#num)list)
         (SND((alloc:H->num->int64#H) h (val(n:int64)))))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `val(n:int64)`;
                  `FST((alloc:H->num->int64#H) h (val(n:int64)))`;
                  `SND((alloc:H->num->int64#H) h (val(n:int64)))`]
      ALLOCATOR_MODEL_ALLOC) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    ASM_CASES_TAC `FST((alloc:H->num->int64#H) h (val(n:int64))) = word 0` THEN
    ASM_SIMP_TAC[MEM];
    ALL_TAC] THEN
  ABBREV_TAC `w = (word_sub stackpointer (word sk):int64,sk)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `n:int64`;
    `APPEND kl (FILTER (\r. nonoverlapping r (w:int64#num))
                       (alloc_ib_bytes (b:int64) bn))`;
    `\r. if MEM r kl then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[malloc_contract_ib] o
    check (fun th -> can (term_match [] `malloc_contract_ib f ea el ev sk
      regions heap_repr live alloc`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(*** the code region and the owned regions ***)
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];

      (*** the window avoids the private memory ***)
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`;
                    `x:int64`] ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [MATCH_MP_TAC S2N_HSEE_LIVE_C_SUB THEN EXISTS_TAC `b:int64` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
        ASM_REWRITE_TAC[]];

      (*** the kept ranges ***)
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `ALL (\r. EX (contained r) (alloc_ib_live (live:H->(int64#num)list)
                                       (b:int64) (h:H)) /\
                   nonoverlapping r (w:int64#num)) kl` THEN
        MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC S2N_HSEE_LIVE_C_SUB THEN EXISTS_TAC `b:int64` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC ALLOC_IB_BYTES_APART THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_KEPT_POST THEN
    MAP_EVERY EXISTS_TAC
     [`FILTER (\r. nonoverlapping r (w:int64#num))
              (alloc_ib_bytes (b:int64) bn)`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FRAME_CARVE THEN
    MAP_EVERY EXISTS_TAC [`kl:(int64#num)list`; `cont:int64#num->num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSEE_CARVE_FREE_IB = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live alloc
    free b bn.
        allocator_model regions align heap_repr live alloc free /\
        free_contract_ib f ea el ev sk regions heap_repr live free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        nonoverlapping (ea,el) (b,bn)
        ==> free_contract_ib f ea el ev sk (alloc_ib_carve b bn regions)
              (alloc_ib_repr heap_repr live b bn) (alloc_ib_live live b)
              free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[free_contract_ib] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `p:int64`; `kl:(int64#num)list`;
                       `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures; alloc_ib_repr] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:int64 = b)` ASSUME_TAC THENL
   [UNDISCH_TAC `p = word 0 \/
                 (?n. MEM (p,n) (alloc_ib_live live (b:int64) (h:H)))` THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC `0 < val(b:int64)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p = word 0 \/ ?n. MEM (p,n) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p = word 0 \/
                 (?n. MEM (p,n) (alloc_ib_live live (b:int64) (h:H)))` THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (b:int64,bn:num)
        ((live:H->(int64#num)list) ((free:H->int64->H) h p)) /\
    (!x. MEM x ((live:H->(int64#num)list) ((free:H->int64->H) h p))
         ==> MEM x (live h))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(live:H->(int64#num)list) ((free:H->int64->H) h p) =
                  FILTER (\(q,n). ~(q = p)) (live h)` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
      EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MEM_FILTER] THEN
      CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `w = (word_sub stackpointer (word sk):int64,sk)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `p:int64`;
    `APPEND kl (FILTER (\r. nonoverlapping r (w:int64#num))
                       (alloc_ib_bytes (b:int64) bn))`;
    `\r. if MEM r kl then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[free_contract_ib] o
    check (fun th -> can (term_match [] `free_contract_ib f ea el ev sk
      regions heap_repr live free`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(*** the code region and the owned regions ***)
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];

      (*** the window avoids the private memory ***)
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`;
                    `x:int64`] ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [MATCH_MP_TAC S2N_HSEE_LIVE_C_SUB THEN EXISTS_TAC `b:int64` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
        ASM_REWRITE_TAC[]];

      (*** the kept ranges ***)
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `ALL (\r. EX (contained r)
                      (alloc_ib_live (live:H->(int64#num)list) (b:int64)
                        ((free:H->int64->H) (h:H) (p:int64))) /\
                   nonoverlapping r (w:int64#num)) kl` THEN
        MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC S2N_HSEE_LIVE_C_SUB THEN EXISTS_TAC `b:int64` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC ALLOC_IB_BYTES_APART THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_KEPT_POST THEN
    MAP_EVERY EXISTS_TAC
     [`FILTER (\r. nonoverlapping r (w:int64#num))
              (alloc_ib_bytes (b:int64) bn)`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FRAME_CARVE THEN
    MAP_EVERY EXISTS_TAC [`kl:(int64#num)list`; `cont:int64#num->num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[]]);;

let s2n_hsee_carves = define
 `(s2n_hsee_carves ([]:(int64#num)list) (R:(int64#num)list) = R) /\
  (s2n_hsee_carves (CONS x bl) R =
     alloc_ib_carve (FST x) (SND x) (s2n_hsee_carves bl R))`;;

let s2n_hsee_carves_live = define
 `(s2n_hsee_carves_live (live:H->(int64#num)list) ([]:(int64#num)list) =
    live) /\
  (s2n_hsee_carves_live live (CONS x bl) =
     alloc_ib_live (s2n_hsee_carves_live live bl) (FST x))`;;

let s2n_hsee_carves_repr = define
 `(s2n_hsee_carves_repr (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                  ([]:(int64#num)list) = heap_repr) /\
  (s2n_hsee_carves_repr heap_repr live (CONS x bl) =
     alloc_ib_repr (s2n_hsee_carves_repr heap_repr live bl)
                   (s2n_hsee_carves_live live bl) (FST x) (SND x))`;;

let s2n_hsee_carves_ok = define
 `(s2n_hsee_carves_ok ([]:(int64#num)list) <=> T) /\
  (s2n_hsee_carves_ok (CONS x bl) <=>
     0 < SND x /\ val(FST x) + SND x <= 2 EXP 64 /\ s2n_hsee_carves_ok bl)`;;

let S2N_HSEE_CARVES_APART = prove
 (`!(bl:(int64#num)list) (R:(int64#num)list) (c:int64) (k:num).
     ALL (nonoverlapping (word 0,1)) R /\ s2n_hsee_carves_ok bl /\
     ALL (nonoverlapping (c,k)) R
     ==> ALL (nonoverlapping (c,k)) (s2n_hsee_carves bl R)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_hsee_carves; s2n_hsee_carves_ok] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:(int64#num)list`; `c:int64`; `k:num`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ALLOC_IB_CARVE_APART THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSEE_CARVES_EX = prove
 (`!(bl:(int64#num)list) (R:(int64#num)list) (c:int64) (k:num).
     ALL (nonoverlapping (word 0,1)) R /\ s2n_hsee_carves_ok bl /\
     EX (contained (c,k)) (s2n_hsee_carves bl R)
     ==> EX (contained (c,k)) R`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_hsee_carves; s2n_hsee_carves_ok] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:(int64#num)list`; `c:int64`; `k:num`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
  MAP_EVERY EXISTS_TAC [`FST(h:int64#num)`; `SND(h:int64#num)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t:(int64#num)list`; `R:(int64#num)list`; `word 0:int64`;
                `1`] S2N_HSEE_CARVES_APART) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSEE_CARVES_ALL_EX = prove
 (`!(bl:(int64#num)list) (R:(int64#num)list).
     ALL (nonoverlapping (word 0,1)) R /\ s2n_hsee_carves_ok bl
     ==> ALL (\r. EX (contained r) R) (s2n_hsee_carves bl R)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `k:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bl:(int64#num)list`; `R:(int64#num)list`; `c:int64`;
                `k:num`] S2N_HSEE_CARVES_EX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(c:int64,k:num)` THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_HSEE_CARVES_HEAD = prove
 (`!(hb:int64) hn (R':(int64#num)list).
     ALL (nonoverlapping (word 0,1)) R' /\ 0 < hn /\ val hb + hn <= 2 EXP 64
     ==> ALL (nonoverlapping (hb,hn)) (alloc_ib_carve hb hn R')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_HSEE_CARVES_BLOCK = prove
 (`!(bl:(int64#num)list) (R:(int64#num)list) (b:int64) (bn:num).
     ALL (nonoverlapping (word 0,1)) R /\ s2n_hsee_carves_ok bl /\
     MEM (b,bn) bl
     ==> ALL (nonoverlapping (b,bn)) (s2n_hsee_carves bl R)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_hsee_carves; s2n_hsee_carves_ok; MEM] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`hb:int64`; `hn:num`; `R:(int64#num)list`;
                       `b:int64`; `bn:num`] THEN
  STRIP_TAC THEN
  FIRST
   [(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhand(concl th)))) THEN
     REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhand(concl th))))) THEN
     MATCH_MP_TAC S2N_HSEE_CARVES_HEAD THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC(SPECL [`t:(int64#num)list`; `R:(int64#num)list`;
                   `word 0:int64`; `1`] S2N_HSEE_CARVES_APART) THEN
     ASM_REWRITE_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC ALLOC_IB_CARVE_APART THEN REPEAT CONJ_TAC THENL
      [MP_TAC(SPECL [`t:(int64#num)list`; `R:(int64#num)list`;
                     `word 0:int64`; `1`] S2N_HSEE_CARVES_APART) THEN
       ASM_REWRITE_TAC[];
       FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
       FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN NO_TAC)]);;

let S2N_HSEE_CARVES_LIVE = prove
 (`!(bl:(int64#num)list) (live:H->(int64#num)list) (hh:H) (x:int64#num).
     MEM x (s2n_hsee_carves_live live bl hh) <=>
     MEM x (live hh) /\ ~MEM (FST x) (MAP FST bl)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_hsee_carves_live; MAP; MEM] THEN
  MAP_EVERY X_GEN_TAC [`live:H->(int64#num)list`; `hh:H`;
                       `x:int64#num`] THEN
  REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`xb:int64`; `xn:num`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`live:H->(int64#num)list`; `hh:H`;
                                `(xb:int64,xn:num)`]) THEN
  REWRITE_TAC[FST] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST] THEN CONV_TAC TAUT);;

let S2N_HSEE_ALL_NE_MEM = prove
 (`!(a:A) l. ALL (\y. ~(a = y)) l <=> ~MEM a l`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_HSEE_CARVES_REPR = prove
 (`!(bl:(int64#num)list) (repr:H->armstate->bool)
    (live:H->(int64#num)list) (hh:H) (s:armstate).
     PAIRWISE (\x y. ~(x = y)) (MAP FST bl)
     ==> (s2n_hsee_carves_repr repr live bl hh s <=>
          repr hh s /\ ALL (\x. MEM x (live hh)) bl)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_hsee_carves_repr; MAP; PAIRWISE; ALL] THEN
  MAP_EVERY X_GEN_TAC [`repr:H->armstate->bool`;
                       `live:H->(int64#num)list`; `hh:H`; `s:armstate`] THEN
  REWRITE_TAC[S2N_HSEE_ALL_NE_MEM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`repr:H->armstate->bool`;
                                `live:H->(int64#num)list`; `hh:H`;
                                `s:armstate`]) THEN
  ASM_REWRITE_TAC[alloc_ib_repr; S2N_HSEE_CARVES_LIVE; PAIR] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC TAUT);;

let S2N_HSEE_CARVES_MODEL = prove
 (`!(bl:(int64#num)list) f g ea el ev sk (R:(int64#num)list) align
    (repr:H->armstate->bool) (live:H->(int64#num)list) alloc free.
     allocator_model R align repr live alloc free /\
     malloc_contract_ib f ea el ev sk R repr live alloc /\
     free_contract_ib g ea el ev sk R repr live free /\
     ALL (nonoverlapping (word 0,1)) R /\ s2n_hsee_carves_ok bl /\
     ALL (nonoverlapping (ea,el)) bl
     ==> allocator_model (s2n_hsee_carves bl R) align
           (s2n_hsee_carves_repr repr live bl)
           (s2n_hsee_carves_live live bl) alloc free /\
         malloc_contract_ib f ea el ev sk (s2n_hsee_carves bl R)
           (s2n_hsee_carves_repr repr live bl)
           (s2n_hsee_carves_live live bl) alloc /\
         free_contract_ib g ea el ev sk (s2n_hsee_carves bl R)
           (s2n_hsee_carves_repr repr live bl)
           (s2n_hsee_carves_live live bl) free`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_hsee_carves; s2n_hsee_carves_live; s2n_hsee_carves_repr;
              s2n_hsee_carves_ok; ALL] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f:int64`; `g:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `R:(int64#num)list`; `align:num`;
    `repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`f:int64`; `g:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `R:(int64#num)list`; `align:num`;
    `repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (word 0,1)) (s2n_hsee_carves (t:(int64#num)list) R)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:(int64#num)list`; `R:(int64#num)list`;
                  `word 0:int64`; `1`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC S2N_HSEE_CARVE_MALLOC_IB THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC S2N_HSEE_CARVE_FREE_IB THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[PAIR]]);;
