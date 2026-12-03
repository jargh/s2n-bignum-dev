(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Structures inside live blocks of the allocator (a design study for the    *)
(* interface of utils/alloc_contract.ml).                                    *)
(*                                                                           *)
(* A heap-aware theorem, with allocator_model, malloc_contract and           *)
(* free_contract as hypotheses for any model, has the structure it writes    *)
(* apart from the owned regions. To use it for a structure (p,n) inside a    *)
(* live block (b,bn), it can be instantiated with a model in which (b,bn) is *)
(* handed over to the client: the regions with the block carved out          *)
(* (alloc_ib_carve), states represented only while (b,bn) is live            *)
(* (alloc_ib_repr) and the live blocks other than (b,bn) (alloc_ib_live).    *)
(* That is again an allocator model (ALLOC_IB_MODEL). Its contracts, though, *)
(* do not follow from the contracts of the original model: they quantify     *)
(* over every stack window apart from the carved regions, which includes     *)
(* windows inside (b,bn), and the original contracts say nothing about       *)
(* those (an allocator whose code diverges when its window meets its regions *)
(* meets them). The frames of the contracts, which include the live blocks,  *)
(* are no obstacle: the contracts keep the contents of all the live blocks,  *)
(* so a frame without (b,bn) follows byte by byte (ALLOC_IB_MAYCHANGE_NARROW *)
(* and ALLOC_IB_CONTRACT_FRAME_NARROW).                                      *)
(*                                                                           *)
(* malloc_contract_ib and free_contract_ib change the contracts in two       *)
(* places only: the stack window need only avoid the memory private to the   *)
(* allocator (owned bytes outside the blocks that stay live), and the        *)
(* contents kept are those of any list of ranges inside blocks that stay     *)
(* live and apart from the window. They give the old contracts               *)
(* (ALLOC_IB_MALLOC_OLD, ALLOC_IB_FREE_OLD), so the theorems proved with the *)
(* old contracts still apply, and the old contracts of the carved model      *)
(* (ALLOC_IB_MALLOC_CARVE, ALLOC_IB_FREE_CARVE), which makes the in-block    *)
(* form derivable from any heap-aware theorem.                               *)
(*                                                                           *)
(* With the contracts unchanged, a restricted form is derivable (the last    *)
(* section): when the bytes just before and after the structure are owned    *)
(* (a structure strictly inside its block), carve only the structure, keep   *)
(* the rest of the block frozen in the representation (alloc_ib_pin_repr,    *)
(* after the frozen blocks of s2n_server_key_share_send_gen_spec.ml), and    *)
(* use a stack window larger than the structure: no window apart from the    *)
(* carved regions can then meet the structure (ALLOC_IB_WINDOW_GUARD), so    *)
(* the old contracts give those of the carved model (ALLOC_IB_PIN_MALLOC,    *)
(* ALLOC_IB_PIN_FREE).                                                       *)
(*                                                                           *)
(* The other lemmas are for the instances: the carved regions, frames byte   *)
(* by byte, and the contents of the block at the end (alloc_ib_splice,       *)
(* ALLOC_IB_BLOCK_SPLICE). alloc_inblock_examples.ml has three instances.    *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Ranges of memory in val form. Address 0 outside a range (a,l) means that  *)
(* the range does not wrap around: it is the interval [val a,val a + l).     *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_CONTAINED_BYTE = prove
 (`!(x:int64) a k. contained (x,1) (a,k) <=> val(word_sub x a) < k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64; ARITH] THEN
  MP_TAC(ISPEC `word_sub x a:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

let ALLOC_IB_NOWRAP = prove
 (`!(a:int64) l.
        nonoverlapping (word 0,1) (a,l) <=>
        l = 0 \/ 0 < val a /\ val a + l <= 2 EXP 64`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; DIMINDEX_64; WORD_SUB_0; ARITH] THEN
  ARITH_TAC);;

let ALLOC_IB_CONTAINED_SIMPLE = prove
 (`!(p:int64) n a l.
        (l = 0 \/ 0 < val a /\ val a + l <= 2 EXP 64) /\
        contained (p,n) (a,l) /\ 0 < n
        ==> val a <= val p /\ val p + n <= val a + l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  ASM_CASES_TAC `l = 0` THEN ASM_REWRITE_TAC[] THENL
   [ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ALLOC_IB_NONOVERLAPPING_SIMPLE = prove
 (`!(p:int64) n b bn.
        val p + n <= 2 EXP 64 /\ val b + bn <= 2 EXP 64
        ==> (nonoverlapping (p,n) (b,bn) <=>
             n = 0 \/ bn = 0 \/ val p + n <= val b \/ val b + bn <= val p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Carving a block (b,bn) out of the owned regions: each region (a,l) is     *)
(* replaced by its parts below and above the block, either of which may be   *)
(* empty (alloc_ib_cut). For regions that do not wrap around, the parts lie  *)
(* in the region, apart from the block, and any range in the region apart    *)
(* from the block lies in one of them (ALLOC_IB_CUT).                        *)
(* ------------------------------------------------------------------------- *)

let alloc_ib_cut = define
 `alloc_ib_cut (b:int64) (bn:num) ((a:int64),(l:num)) =
    [a,(if val a <= val b then MIN l (val b - val a) else 0);
     (word(MAX (val a) (val b + bn)):int64),
     (val a + l) - MAX (val a) (val b + bn)]`;;

let alloc_ib_carve = define
 `(alloc_ib_carve (b:int64) (bn:num) [] = []) /\
  (alloc_ib_carve b bn (CONS r rs) =
   APPEND (alloc_ib_cut b bn r) (alloc_ib_carve b bn rs))`;;

let ALLOC_IB_CUT = prove
 (`!(b:int64) bn a l.
        nonoverlapping (word 0,1) (a,l) /\ 0 < bn /\ val b + bn <= 2 EXP 64
        ==> ALL (\r. contained r (a,l) /\ nonoverlapping r (b,bn))
                (alloc_ib_cut b bn (a,l)) /\
            (!p n. contained (p,n) (a,l) /\ nonoverlapping (p,n) (b,bn)
                   ==> EX (contained (p,n)) (alloc_ib_cut b bn (a,l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_NOWRAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[alloc_ib_cut; ALL; EX] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `m = MAX (val(a:int64)) (val(b:int64) + bn)` THEN
  SUBGOAL_THEN `(val(a:int64) + l) - m = 0 \/ val(word m:int64) = m`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(val(a:int64) + l) - m = 0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(*** The lower part is in the region ***)
    REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
    ARITH_TAC;

    (*** The lower part is apart from the block ***)
    REWRITE_TAC[NONOVERLAPPING_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;

    (*** The upper part is in the region ***)
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      is_disj(concl th) && is_eq(lhand(concl th)) &&
      free_in `m:num` (concl th))) THEN
    ASM_REWRITE_TAC[CONTAINED_TRIVIAL] THEN
    REWRITE_TAC[CONTAINED_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;

    (*** The upper part is apart from the block ***)
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      is_disj(concl th) && is_eq(lhand(concl th)) &&
      free_in `m:num` (concl th))) THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_TRIVIAL] THEN
    REWRITE_TAC[NONOVERLAPPING_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;

    (*** A range in the region and apart from the block is in a part ***)
    MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[CONTAINED_TRIVIAL] THEN
    MP_TAC(SPECL [`p:int64`; `n:num`; `a:int64`; `l:num`]
      ALLOC_IB_CONTAINED_SIMPLE) THEN
    ASM_REWRITE_TAC[LE_1] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:int64`; `n:num`; `b:int64`; `bn:num`]
      ALLOC_IB_NONOVERLAPPING_SIMPLE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [ASM_MESON_TAC[LT_REFL];
      DISJ1_TAC THEN
      REWRITE_TAC[CONTAINED_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISJ2_TAC THEN
      SUBGOAL_THEN `val(word m:int64) = m` ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[CONTAINED_QFREE; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* List lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_EX_APPEND = prove
 (`!P (l:A list) m. EX P (APPEND l m) <=> EX P l \/ EX P m`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; EX; DISJ_ACI]);;

let ALLOC_IB_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
        PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let ALLOC_IB_PAIRWISE_FILTER = prove
 (`!R P (l:A list). PAIRWISE R l ==> PAIRWISE R (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE; FILTER] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[PAIRWISE; ALL_FILTER] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    fst(strip_comb(concl th)) = `ALL:(A->bool)->A list->bool`)) THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let ALLOC_IB_FILTER_FILTER = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER Q (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  MAP_EVERY ASM_CASES_TAC [`(P:A->bool) h`; `(Q:A->bool) h`] THEN
  ASM_REWRITE_TAC[FILTER]);;

let ALLOC_IB_ALL_FILTER_IMP = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  SIMP_TAC[ALL_FILTER; GSYM ALL_MEM]);;

(* ------------------------------------------------------------------------- *)
(* Disjointness and containment byte by byte.                                *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_NONOVERLAPPING_BYTES = prove
 (`!(p:int64) m q n.
        nonoverlapping (p,m) (q,n) <=>
        ~(?x. contained (x,1) (p,m) /\ contained (x,1) (q,n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; CONTAINED] THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[WORD_ADD_0] THEN MESON_TAC[]);;

let ALLOC_IB_CONTAINED_BYTES = prove
 (`!(p:int64) m q n.
        contained (p,m) (q,n) <=>
        !x. contained (x,1) (p,m) ==> contained (x,1) (q,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[WORD_ADD_0] THEN MESON_TAC[]);;

let ALLOC_IB_BYTE_CASES = prove
 (`!(x:int64) b bn.
        contained (x,1) (b,bn) \/ nonoverlapping (x,1) (b,bn)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE; NONOVERLAPPING_QFREE; DIMINDEX_64] THEN
  MP_TAC(ISPEC `word_sub x b:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The carved regions. For regions apart from address 0 and a block of       *)
(* nonzero size that does not wrap around, the parts lie in the regions and  *)
(* apart from the block, and every range in a region apart from the block,   *)
(* in particular every byte of a region outside the block, lies in a part.   *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_CARVE = prove
 (`!(b:int64) bn regions.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64
        ==> ALL (\r. EX (contained r) regions /\ nonoverlapping r (b,bn))
                (alloc_ib_carve b bn regions) /\
            (!p n. EX (contained (p,n)) regions /\ nonoverlapping (p,n) (b,bn)
                   ==> EX (contained (p,n)) (alloc_ib_carve b bn regions))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[alloc_ib_carve; ALL; EX] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `a:int64`; `l:num`] ALLOC_IB_CUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALLOC_IB_EX_APPEND] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `alloc_ib_cut` (concl th) && not(is_forall(concl th))));
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `alloc_ib_carve` (concl th) && not(is_forall(concl th))));
    ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let ALLOC_IB_CARVE_APART = prove
 (`!(b:int64) bn regions c k.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        ALL (nonoverlapping (c,k)) regions
        ==> ALL (nonoverlapping (c,k)) (alloc_ib_carve b bn regions)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_CARVE_INSIDE = prove
 (`!(b:int64) bn regions c k.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        contained (c,k) (b,bn)
        ==> ALL (nonoverlapping (c,k)) (alloc_ib_carve b bn regions)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,bn:num)` THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_CARVE_BYTE = prove
 (`!(b:int64) bn regions x.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        EX (contained (x,1)) regions
        ==> EX (contained (x,1)) (alloc_ib_carve b bn regions) \/
            contained (x,1) (b,bn)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`x:int64`; `b:int64`; `bn:num`] ALLOC_IB_BYTE_CASES) THEN
  ASM_MESON_TAC[]);;

let ALLOC_IB_CARVE_BACK = prove
 (`!(b:int64) bn regions x.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        ALL (nonoverlapping x) (alloc_ib_carve b bn regions) /\
        nonoverlapping x (b,bn)
        ==> ALL (nonoverlapping x) regions`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `n:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int64` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`; `y:int64`]
    ALLOC_IB_CARVE_BYTE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(a:int64,l:num)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`EX (contained (y:int64,1)) (alloc_ib_carve b bn regions)`;
      `ALL (nonoverlapping (q:int64,n)) (alloc_ib_carve b bn regions)`] THEN
    REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM] THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:int64#num`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `contained (y:int64,1) r` THEN
    SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; ALLOC_IB_NONOVERLAPPING_BYTES] THEN
    ASM_MESON_TAC[];
    UNDISCH_TAC `nonoverlapping (q:int64,n) (b,bn)` THEN
    REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES] THEN ASM_MESON_TAC[]]);;

(* A block of nonzero size in a region apart from address 0 does not wrap    *)

let ALLOC_IB_BLOCK_NOWRAP = prove
 (`!(b:int64) bn regions.
        ALL (nonoverlapping (word 0,1)) regions /\
        EX (contained (b,bn)) regions /\ 0 < bn
        ==> 0 < val b /\ val b + bn <= 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(p1:int64,p2:num)`) THEN
  ASM_REWRITE_TAC[ALLOC_IB_NOWRAP] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `p1:int64`; `p2:num`]
    ALLOC_IB_CONTAINED_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `p1:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The carved model. A live block (b,bn) is handed over to the client: the   *)
(* owned regions are the carved ones, a state of the allocator represents    *)
(* the machine state only if (b,bn) is live in it (alloc_ib_repr), and the   *)
(* live blocks are those other than the one at b (alloc_ib_live). With the   *)
(* same alloc and free, this is again an allocator model (ALLOC_IB_MODEL).   *)
(* ------------------------------------------------------------------------- *)

let alloc_ib_repr = new_definition
 `alloc_ib_repr (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                (b:int64) (bn:num) (h:H) (s:armstate) <=>
    heap_repr h s /\ MEM (b,bn) (live h)`;;

let alloc_ib_live = new_definition
 `alloc_ib_live (live:H->(int64#num)list) (b:int64) (h:H) =
    FILTER (\(q,n). ~(q = b)) (live h)`;;

let ALLOC_IB_MODEL_TM =
  `allocator_model regions align (heap_repr:H->armstate->bool) live alloc
                   free`;;

(* Facts about the block and the other live blocks in a represented state    *)

let ALLOC_IB_LIVE_FACTS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s b bn.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        heap_repr h s /\ MEM (b,bn) (live h)
        ==> EX (contained (b,bn)) regions /\
            0 < val b /\ val b + bn <= 2 EXP 64 /\
            ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b,bn)) (live h) /\
            ALL (\(q,m). q = b ==> m = bn) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)` o
             REWRITE_RULE[GSYM ALL_MEM] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_BLOCK_NOWRAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:H`; `s:armstate`]
   (CONJUNCT1(REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN REPEAT DISCH_TAC THENL
   [MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                   `(live:H->(int64#num)list) h`;
                   `(q:int64,m:num)`; `(b:int64,bn:num)`]
       ALLOC_IB_PAIRWISE_MEM) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[NONOVERLAPPING_SYM];
    ASM_CASES_TAC `m:num = bn` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\(p:int64,m:num) (q:int64,n:num). ~(p = q)`;
                   `(live:H->(int64#num)list) h`;
                   `(q:int64,m:num)`; `(b:int64,bn:num)`]
       ALLOC_IB_PAIRWISE_MEM) THEN
    ASM_REWRITE_TAC[PAIR_EQ]]);;

let ALLOC_IB_MODEL = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free b bn.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn
        ==> allocator_model (alloc_ib_carve b bn regions) align
              (alloc_ib_repr heap_repr live b bn) (alloc_ib_live live b)
              alloc free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let facts_tac =
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `b:int64`; `bn:num`]
      ALLOC_IB_LIVE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC
  and ax n = funpow n CONJUNCT2 in
  let mth = REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM) in
  let ax1 = CONJUNCT1 mth and ax2 = CONJUNCT1(ax 1 mth)
  and ax3 = CONJUNCT1(ax 2 mth) and ax4 = CONJUNCT1(ax 3 mth)
  and ax5 = ax 4 mth in
  REWRITE_TAC[allocator_model; alloc_ib_repr; alloc_ib_live] THEN
  REPEAT CONJ_TAC THENL
   [(*** Well-formedness ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`] THEN STRIP_TAC THEN
    facts_tac THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`] ax1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALLOC_IB_PAIRWISE_FILTER; ALL_FILTER] THEN
    MAP_EVERY UNDISCH_TAC
     [`ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b:int64,bn:num))
          ((live:H->(int64#num)list) h)`;
      `ALL (\(p,n). ~(p = word 0) /\ aligned align p /\
                    EX (contained (p,n)) regions)
           ((live:H->(int64#num)list) h)`] THEN
    REWRITE_TAC[IMP_IMP; AND_ALL] THEN MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
      ALLOC_IB_CARVE) THEN
    ASM_SIMP_TAC[];

    (*** The frame property ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `s':armstate`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN facts_tac THEN
    MATCH_MP_TAC ax2 THEN
    EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ALLOC_IB_ALL_FILTER_IMP] THEN
    MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
      ALLOC_IB_CARVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (nonoverlapping (x:int64,1))
                     ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];

    (*** Successful alloc ***)
    MAP_EVERY X_GEN_TAC
     [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`] THEN
    STRIP_TAC THEN facts_tac THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`] ax3) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p:int64 = b) /\ nonoverlapping (p:int64,n:num) (b,bn)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ALL (\(q,m). ~(q = p) /\ nonoverlapping (p:int64,n:num) (q,m))
            ((live:H->(int64#num)list) h)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ALLOC_IB_ALL_FILTER_IMP; FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
      ALLOC_IB_CARVE) THEN
    ASM_SIMP_TAC[];

    (*** Failed alloc ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `n:num`; `h':H`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ax4 THEN
    MAP_EVERY EXISTS_TAC [`s:armstate`; `n:num`] THEN ASM_REWRITE_TAC[];

    (*** free ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `p:int64`] THEN
    REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN
    (SUBGOAL_THEN `(live:H->(int64#num)list) (free h p) =
                   FILTER (\(q,n). ~(q = p)) (live h)` SUBST1_TAC THENL
      [MATCH_MP_TAC ax5 THEN EXISTS_TAC `s:armstate` THEN
       ASM_MESON_TAC[];
       MATCH_ACCEPT_TAC ALLOC_IB_FILTER_FILTER])]);;

(* ------------------------------------------------------------------------- *)
(* Frames of ranges of memory, byte by byte. A frame MAYCHANGE over a list   *)
(* of ranges relates s to s' exactly when s' is s with its memory replaced   *)
(* by one that agrees with that of s outside the ranges                      *)
(* (ALLOC_IB_MAYCHANGE_MEMORY). So such a frame can be narrowed to a list of *)
(* ranges that covers all the bytes that changed                             *)
(* (ALLOC_IB_MAYCHANGE_NARROW).                                              *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_WRITE_BYTES_READ = prove
 (`!(a:int64) k (m:int64->byte) x.
        val(word_sub x a) < k
        ==> word(limb 8 (read (bytes(a,k)) m) (val(word_sub x a))) = m x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[limb; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (k - val(word_sub x a:int64)) 1 = 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_BYTES_1; WORD_VAL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_RULE);;

let ALLOC_IB_MEMORY_WRITE_READ = prove
 (`!s:armstate. write memory (read memory s) s = s`,
  MP_TAC(EXTENSIONALLY_VALID_COMPONENT_CONV
   `extensionally_valid_component
     (memory:(armstate,int64->byte)component)`) THEN
  SIMP_TAC[EXTENSIONALLY_VALID_COMPONENT]);;

let ALLOC_IB_MAYCHANGE_MEMORY = prove
 (`!L s s'.
        MAYCHANGE (MAP (\r. memory :> bytes r) L) s s' <=>
        write memory (read memory s') s = s' /\
        !x. ~EX (contained (x,1)) L ==> read memory s' x = read memory s x`,
  let vth = VALID_COMPONENT_CONV
   `valid_component (memory:(armstate,int64->byte)component)` in
  let rw = REWRITE_RULE[valid_component] vth in
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; EX] THENL
   [REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ALLOC_IB_MEMORY_WRITE_READ];
      REWRITE_TAC[GSYM FUN_EQ_THM; ETA_AX] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[ALLOC_IB_MEMORY_WRITE_READ]];
    ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[WRITE_COMPONENT_COMPOSE; rw] THEN
  REWRITE_TAC[WRITE_BYTES; ALLOC_IB_CONTAINED_BYTE; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64`) THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    EXISTS_TAC `read (bytes(a:int64,k)) (read memory (s':armstate))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ALLOC_IB_WRITE_BYTES_READ]]);;

let ALLOC_IB_MAYCHANGE_NARROW = prove
 (`!L1 L2 s s'.
        MAYCHANGE (MAP (\r. memory :> bytes r) L1) s s' /\
        (!x. EX (contained (x,1)) L1 /\ ~EX (contained (x,1)) L2
             ==> read memory s' x = read memory s x)
        ==> MAYCHANGE (MAP (\r. memory :> bytes r) L2) s s'`,
  REWRITE_TAC[ALLOC_IB_MAYCHANGE_MEMORY] THEN MESON_TAC[]);;

(* The frame of the allocator's contracts, narrowed to other regions         *)

let ALLOC_IB_REGS_PRESERVE_MEMORY = prove
 (`!s s'. (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X30]) s s'
          ==> read memory s' = read memory s`,
  ALLOC_FRAME_PRESERVES_TAC);;

let ALLOC_IB_CONTRACT_FRAME = prove
 (`!w L. MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X30] ,,
         MAYCHANGE [memory :> bytes w] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) L) =
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X30]) ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) (CONS w L))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let ALLOC_IB_SEQ_APPLY = prove
 (`!(A:S->S->bool) B s s'. (A ,, B) s s' <=> ?t. A s t /\ B t s'`,
  REWRITE_TAC[seq]);;

let ALLOC_IB_CONTRACT_FRAME_NARROW = prove
 (`!w L1 L2 s s'.
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X30] ,,
         MAYCHANGE [memory :> bytes w] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) L1)) s s' /\
        (!x. EX (contained (x,1)) (CONS w L1) /\
             ~EX (contained (x,1)) (CONS w L2)
             ==> read memory s' x = read memory s x)
        ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30] ,,
             MAYCHANGE [memory :> bytes w] ,,
             MAYCHANGE (MAP (\r. memory :> bytes r) L2)) s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_CONTRACT_FRAME] THEN
  ONCE_REWRITE_TAC[ALLOC_IB_SEQ_APPLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:armstate` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `t:armstate` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALLOC_IB_MAYCHANGE_NARROW THEN
  EXISTS_TAC `CONS (w:int64#num) L1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ALLOC_IB_REGS_PRESERVE_MEMORY) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The changed contracts. They differ from malloc_contract and free_contract *)
(* of utils/alloc_contract.ml in two places only:                            *)
(*                                                                           *)
(*  - The stack window may overlap the owned regions inside blocks that stay *)
(*    live (the blocks of h for malloc, of free h p for free), so it need    *)
(*    only avoid the memory private to the allocator, instead of all of the  *)
(*    owned regions.                                                         *)
(*                                                                           *)
(*  - The contents kept are those of any list kl of ranges inside blocks     *)
(*    that stay live and apart from the stack window, instead of the whole   *)
(*    live blocks.                                                           *)
(*                                                                           *)
(* With kl the live blocks and a window apart from the regions, they are the *)
(* old contracts (ALLOC_IB_MALLOC_OLD, ALLOC_IB_FREE_OLD), so every theorem  *)
(* proved with the old contracts can be used under the new ones. And they    *)
(* give the old contracts of the model with any live block carved out        *)
(* (ALLOC_IB_MALLOC_CARVE, ALLOC_IB_FREE_CARVE), which the old contracts do  *)
(* not: their stack windows are only required to avoid the carved regions,   *)
(* so they may lie in the carved block, where the old contracts say nothing. *)
(* ------------------------------------------------------------------------- *)

let malloc_contract_ib = new_definition
 `malloc_contract_ib (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
                     (regions:(int64#num)list)
                     (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                     (alloc:H->num->int64#H) <=>
    !h n kl cont stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (ea,el)) regions /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        (!x. contained (x,1) (word_sub stackpointer (word sk),sk) /\
             EX (contained (x,1)) regions
             ==> EX (contained (x,1)) (live h)) /\
        ALL (\r. EX (contained r) (live h) /\
                 nonoverlapping r (word_sub stackpointer (word sk),sk)) kl
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [n] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  heap_repr h s /\
                  ALL (\r. read (memory :> bytes r) s = cont r) kl)
             (\s. read PC s = returnaddress /\
                  C_RETURN s = FST(alloc h (val n)) /\
                  heap_repr (SND(alloc h (val n))) s /\
                  ALL (\r. read (memory :> bytes r) s = cont r) kl)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let free_contract_ib = new_definition
 `free_contract_ib (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
                   (regions:(int64#num)list)
                   (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                   (free:H->int64->H) <=>
    !h p kl cont stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (ea,el)) regions /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        (!x. contained (x,1) (word_sub stackpointer (word sk),sk) /\
             EX (contained (x,1)) regions
             ==> EX (contained (x,1)) (live(free h p))) /\
        ALL (\r. EX (contained r) (live(free h p)) /\
                 nonoverlapping r (word_sub stackpointer (word sk),sk)) kl /\
        (p = word 0 \/ ?n. MEM (p,n) (live h))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  heap_repr h s /\
                  ALL (\r. read (memory :> bytes r) s = cont r) kl)
             (\s. read PC s = returnaddress /\
                  heap_repr (free h p) s /\
                  ALL (\r. read (memory :> bytes r) s = cont r) kl)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The ranges of the single bytes of a block.                                *)
(* ------------------------------------------------------------------------- *)

let alloc_ib_bytes = define
 `(alloc_ib_bytes (b:int64) 0 = []) /\
  (alloc_ib_bytes b (SUC n) =
   CONS (word_add b (word n),1) (alloc_ib_bytes b n))`;;

let ALLOC_IB_MEM_BYTES = prove
 (`!(b:int64) n r.
        MEM r (alloc_ib_bytes b n) <=>
        ?i. i < n /\ r = (word_add b (word i),1)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[alloc_ib_bytes; MEM; LT] THEN
  MESON_TAC[]);;

let ALLOC_IB_BYTES_CONTAINED = prove
 (`!(b:int64) n r. MEM r (alloc_ib_bytes b n) ==> contained r (b,n)`,
  REWRITE_TAC[ALLOC_IB_MEM_BYTES] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTAINED_BYTE]);;

let ALLOC_IB_BYTES_COVER = prove
 (`!(b:int64) n x. contained (x,1) (b,n) ==> MEM (x,1) (alloc_ib_bytes b n)`,
  REWRITE_TAC[ALLOC_IB_MEM_BYTES; ALLOC_IB_CONTAINED_BYTE; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `val(word_sub x b:int64)` THEN
  ASM_REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_RULE);;

let ALLOC_IB_READ_BYTE = prove
 (`!(x:int64) s s'.
        read (memory :> bytes(x,1)) s' = read (memory :> bytes(x,1)) s
        ==> read memory s' x = read memory s x`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_1; VAL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The new contracts give the old ones.                                      *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_WINDOW_APART = prove
 (`!(w:int64#num) regions x.
        ALL (nonoverlapping w) regions /\
        contained (x,1) w /\ EX (contained (x,1)) regions
        ==> F`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:int64#num`) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`contained (x:int64,1) w`; `contained (x:int64,1) r`] THEN
  SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
  SPEC_TAC(`w:int64#num`,`w:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; ALLOC_IB_NONOVERLAPPING_BYTES] THEN
  MESON_TAC[]);;

let ALLOC_IB_LIVE_APART = prove
 (`!(w:int64#num) regions l.
        ALL (nonoverlapping w) regions /\ ALL (\b. EX (contained b) regions) l
        ==> ALL (\r. EX (contained r) l /\ nonoverlapping r w) l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM] THEN
  STRIP_TAC THEN X_GEN_TAC `y:int64#num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`y:int64#num`,`y:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL];
    FIRST_X_ASSUM(MP_TAC o SPEC `y:int64#num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:int64#num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `r:int64#num` THEN ASM_REWRITE_TAC[]]);;

let ALLOC_IB_MALLOC_OLD = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live
    alloc free.
        allocator_model regions align heap_repr live alloc free /\
        malloc_contract_ib f ea el ev sk regions heap_repr live alloc
        ==> malloc_contract f ea el ev sk regions heap_repr live alloc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[malloc_contract; malloc_contract_ib] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `n:int64`; `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  STRIP_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `n:int64`; `(live:H->(int64#num)list) h`; `cont:int64#num->num`;
    `stackpointer:int64`; `returnaddress:int64`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALLOC_IB_WINDOW_APART];
      MATCH_MP_TAC ALLOC_IB_LIVE_APART THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                    `alloc:H->num->int64#H`; `free:H->int64->H`;
                    `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ASM_REWRITE_TAC[]]);;

let ALLOC_IB_FREE_OLD = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live
    alloc free.
        allocator_model regions align heap_repr live alloc free /\
        free_contract_ib f ea el ev sk regions heap_repr live free
        ==> free_contract f ea el ev sk regions heap_repr live free`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_contract; free_contract_ib] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `p:int64`; `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `p:int64`; `(live:H->(int64#num)list) ((free:H->int64->H) h p)`;
    `cont:int64#num->num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALLOC_IB_WINDOW_APART];
      MATCH_MP_TAC ALLOC_IB_LIVE_APART THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                    `alloc:H->num->int64#H`; `free:H->int64->H`;
                    `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `(live:H->(int64#num)list) ((free:H->int64->H) h p) =
                    FILTER (\(q,n). ~(q = p)) (live h)` SUBST1_TAC THENL
       [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
          (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
        EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ALLOC_IB_ALL_FILTER_IMP]]];
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The new contracts give the old ones of the carved model. In the proofs,   *)
(* the call runs on the new contract with the kept ranges kl made of the     *)
(* live blocks other than (b,bn) and the bytes of (b,bn) outside the stack   *)
(* window, so the frame of the call can be narrowed to the carved regions.   *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_KEPT_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s b bn
    (w:int64#num) l.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        heap_repr h s /\ MEM (b,bn) (live h) /\
        ALL (nonoverlapping w) (alloc_ib_carve b bn regions) /\
        (!x. MEM x l ==> MEM x (live h))
        ==> ALL (\r. EX (contained r) l /\ nonoverlapping r w)
                (FILTER (\(q,n). ~(q = b)) l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(q:int64,m:num)` THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (q:int64,m:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `alloc_ib_carve b bn regions` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ALL (\b. EX (contained b) regions) ((live:H->(int64#num)list) h)`;
    `ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b:int64,bn:num))
         ((live:H->(int64#num)list) h)`] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `(q:int64,m:num)`) THEN
  ASM_REWRITE_TAC[]);;

(* The bytes of (b,bn) outside the window, and the kept contents             *)

let ALLOC_IB_BYTES_APART = prove
 (`!(b:int64) bn (w:int64#num) l.
        MEM (b,bn) l
        ==> ALL (\r. EX (contained r) l /\ nonoverlapping r w)
                (FILTER (\r. nonoverlapping r w) (alloc_ib_bytes b bn))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  X_GEN_TAC `r:int64#num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
  ASM_SIMP_TAC[ALLOC_IB_BYTES_CONTAINED]);;

let ALLOC_IB_KEPT_PRE = prove
 (`!(l:(int64#num)list) l' cont s.
        ALL (\b. read (memory :> bytes b) s = cont b) l
        ==> ALL (\r. read (memory :> bytes r) s =
                     (if MEM r l then cont r
                      else read (memory :> bytes r) s)) (APPEND l l')`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let ALLOC_IB_KEPT_POST = prove
 (`!(l:(int64#num)list) l' cont s s'.
        ALL (\r. read (memory :> bytes r) s' =
                 (if MEM r l then cont r
                  else read (memory :> bytes r) s)) (APPEND l l')
        ==> ALL (\b. read (memory :> bytes b) s' = cont b) l`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_SIMP_TAC[]);;

(* The frame of the call narrowed to the carved regions                      *)

let ALLOC_IB_FRAME_CARVE = prove
 (`!(b:int64) bn regions (w:int64#num) l cont s s'.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        ALL (\r. read (memory :> bytes r) s =
                 (if MEM r l then cont r else read (memory :> bytes r) s))
            (APPEND l (FILTER (\r. nonoverlapping r w)
                              (alloc_ib_bytes b bn))) /\
        ALL (\r. read (memory :> bytes r) s' =
                 (if MEM r l then cont r else read (memory :> bytes r) s))
            (APPEND l (FILTER (\r. nonoverlapping r w)
                              (alloc_ib_bytes b bn))) /\
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X30] ,,
         MAYCHANGE [memory :> bytes w] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'
        ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30] ,,
             MAYCHANGE [memory :> bytes w] ,,
             MAYCHANGE (MAP (\r. memory :> bytes r)
                            (alloc_ib_carve b bn regions))) s s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOC_IB_CONTRACT_FRAME_NARROW THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX; DE_MORGAN_THM] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ALLOC_IB_READ_BYTE THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`; `x:int64`]
    ALLOC_IB_CARVE_BYTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `MEM (x:int64,1) (APPEND l (FILTER (\r. nonoverlapping r w)
                                       (alloc_ib_bytes b bn)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEM_APPEND; MEM_FILTER] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[ALLOC_IB_BYTES_COVER] THEN
    MP_TAC(ISPECL [`x:int64`; `FST(w:int64#num)`; `SND(w:int64#num)`]
      ALLOC_IB_BYTE_CASES) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ALL (\r. read (memory :> bytes r) s =
              (if MEM r l then cont r else read (memory :> bytes r) s))
         (APPEND l (FILTER (\r. nonoverlapping r w)
                   (alloc_ib_bytes (b:int64) bn)))`;
    `ALL (\r. read (memory :> bytes r) s' =
              (if MEM r l then cont r else read (memory :> bytes r) s))
         (APPEND l (FILTER (\r. nonoverlapping r w)
                   (alloc_ib_bytes (b:int64) bn)))`] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:int64,1)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `(x:int64,1)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let ALLOC_IB_FREE_CARVE = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live alloc
    free b bn.
        allocator_model regions align heap_repr live alloc free /\
        free_contract_ib f ea el ev sk regions heap_repr live free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        nonoverlapping (ea,el) (b,bn)
        ==> free_contract f ea el ev sk (alloc_ib_carve b bn regions)
              (alloc_ib_repr heap_repr live b bn) (alloc_ib_live live b)
              free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[free_contract] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `p:int64`; `cont:int64#num->num`;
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
  ABBREV_TAC `lv = alloc_ib_live live (b:int64) ((free:H->int64->H) h p)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `p:int64`;
    `APPEND lv (FILTER (\r. nonoverlapping r (w:int64#num))
                       (alloc_ib_bytes (b:int64) bn))`;
    `\r. if MEM r lv then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[free_contract_ib] o
    check (fun th -> can (term_match [] `free_contract_ib f ea el ev sk
      regions heap_repr live free`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(*** The code region and the owned regions ***)
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];

      (*** The window avoids the private memory ***)
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`;
                    `x:int64`] ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [ASM_MESON_TAC[ALLOC_IB_WINDOW_APART];
        REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
        ASM_REWRITE_TAC[]];

      (*** The kept ranges ***)
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
       [EXPAND_TAC "lv" THEN REWRITE_TAC[alloc_ib_live] THEN
        MATCH_MP_TAC ALLOC_IB_KEPT_APART THEN
        MAP_EVERY EXISTS_TAC
         [`regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
          `bn:num`] THEN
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
    MAP_EVERY EXISTS_TAC [`lv:(int64#num)list`; `cont:int64#num->num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[]]);;

let ALLOC_IB_MALLOC_CARVE = prove
 (`!f ea el ev sk regions align (heap_repr:H->armstate->bool) live alloc
    free b bn.
        allocator_model regions align heap_repr live alloc free /\
        malloc_contract_ib f ea el ev sk regions heap_repr live alloc /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < bn /\
        nonoverlapping (ea,el) (b,bn)
        ==> malloc_contract f ea el ev sk (alloc_ib_carve b bn regions)
              (alloc_ib_repr heap_repr live b bn) (alloc_ib_live live b)
              alloc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[malloc_contract] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `n:int64`; `cont:int64#num->num`;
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
  ABBREV_TAC `lv = alloc_ib_live live (b:int64) (h:H)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `n:int64`;
    `APPEND lv (FILTER (\r. nonoverlapping r (w:int64#num))
                       (alloc_ib_bytes (b:int64) bn))`;
    `\r. if MEM r lv then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[malloc_contract_ib] o
    check (fun th -> can (term_match [] `malloc_contract_ib f ea el ev sk
      regions heap_repr live alloc`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(*** The code region and the owned regions ***)
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];

      (*** The window avoids the private memory ***)
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`;
                    `x:int64`] ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [ASM_MESON_TAC[ALLOC_IB_WINDOW_APART];
        REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(b:int64,bn:num)` THEN
        ASM_REWRITE_TAC[]];

      (*** The kept ranges ***)
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
       [EXPAND_TAC "lv" THEN REWRITE_TAC[alloc_ib_live] THEN
        MATCH_MP_TAC ALLOC_IB_KEPT_APART THEN
        MAP_EVERY EXISTS_TAC
         [`regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
          `bn:num`] THEN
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
    MAP_EVERY EXISTS_TAC [`lv:(int64#num)list`; `cont:int64#num->num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALLOC_IB_KEPT_PRE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lifting a theorem of the carved model to the block. The frame of a        *)
(* theorem for the carved model, R ,, MAYCHANGE (MAP ... L) with R not       *)
(* touching memory and L including the carved regions, is weakened to one    *)
(* with the owned regions (ALLOC_IB_FRAME_WEAKEN), and it keeps the bytes of *)
(* the block outside the structure (ALLOC_IB_FRAME_KEEPS), so the contents   *)
(* of the block at the end are its contents at the start with the bytes of   *)
(* the structure replaced (alloc_ib_splice, ALLOC_IB_BLOCK_SPLICE).          *)
(* ------------------------------------------------------------------------- *)

let alloc_ib_splice = new_definition
 `alloc_ib_splice c off n v =
    c MOD 2 EXP (8 * off) +
    2 EXP (8 * off) *
    (v MOD 2 EXP (8 * n) + 2 EXP (8 * n) * c DIV 2 EXP (8 * (off + n)))`;;

let ALLOC_IB_FRAME_WEAKEN = prove
 (`!(R:armstate->armstate->bool) L1 L2 s s'.
        (!x. EX (contained (x,1)) L1 ==> EX (contained (x,1)) L2) /\
        (R ,, MAYCHANGE (MAP (\r. memory :> bytes r) L1)) s s'
        ==> (R ,, MAYCHANGE (MAP (\r. memory :> bytes r) L2)) s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_SEQ_APPLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:armstate` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `t:armstate` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALLOC_IB_MAYCHANGE_NARROW THEN
  EXISTS_TAC `L1:(int64#num)list` THEN ASM_MESON_TAC[]);;

let ALLOC_IB_FRAME_KEEPS = prove
 (`!(R:armstate->armstate->bool) L s s' x.
        (!s s'. R s s' ==> read memory s' = read memory s) /\
        (R ,, MAYCHANGE (MAP (\r. memory :> bytes r) L)) s s' /\
        ~EX (contained (x,1)) L
        ==> read memory s' x = read memory s x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_SEQ_APPLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:armstate` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `t:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALLOC_IB_MAYCHANGE_MEMORY]) THEN
  ASM_MESON_TAC[]);;

(* The contents of the block at the end                                      *)

let ALLOC_IB_READ_BYTES_SAME = prove
 (`!(a:int64) k s s'.
        (!i. i < k ==> read memory s' (word_add a (word i)) =
                       read memory s (word_add a (word i)))
        ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ]);;

let ALLOC_IB_BLOCK_SPLICE = prove
 (`!(b:int64) bn off n s s'.
        off + n <= bn /\ bn < 2 EXP 64 /\
        (!x. contained (x,1) (b,bn) /\
             ~contained (x,1) (word_add b (word off),n)
             ==> read memory s' x = read memory s x)
        ==> read (memory :> bytes(b,bn)) s' =
            alloc_ib_splice (read (memory :> bytes(b,bn)) s) off n
                            (read (memory :> bytes(word_add b (word off),n))
                                  s')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `!i. i < (off + n) + d /\ ~(off <= i /\ i < off + n)
        ==> read memory s' (word_add b (word i)) =
            read memory s (word_add (b:int64) (word i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE;
                WORD_RULE `word_sub (word_add a x) a:int64 = x`;
                WORD_RULE `word_sub (word_add a x) (word_add a y):int64 =
                           word_sub x y`] THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `i MOD 2 EXP 64 = i /\ off MOD 2 EXP 64 = off`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; alloc_ib_splice] THEN
  ABBREV_TAC `m = read memory (s:armstate)` THEN
  ABBREV_TAC `m' = read memory (s':armstate)` THEN
  REWRITE_TAC[READ_BYTES_MOD; READ_BYTES_DIV; READ_BYTES_MOD_LEN] THEN
  REWRITE_TAC[ARITH_RULE `MIN ((off + n) + d) off = off`;
              ARITH_RULE `((off + n) + d) - (off + n) = d`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN
   `read (bytes(b:int64,off)) m' = read (bytes(b,off)) m /\
    read (bytes(word_add b (word(off + n)),d)) m' =
    read (bytes(word_add b (word(off + n)),d)) m`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[READ_BYTES_EQ] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i")) THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[EXP_ADD; LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_ASSOC;
                ARITH_RULE `8 * (a + b) = 8 * a + 8 * b`] THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Disjointness facts for the instances: ranges apart from the owned regions *)
(* are apart from the carved ones, ranges in a block apart from what the     *)
(* regions are apart from, and subranges inherit disjointness.               *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_CARVE_ALLPAIRS = prove
 (`!(b:int64) bn regions l.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        ALLPAIRS nonoverlapping l regions
        ==> ALLPAIRS nonoverlapping l (alloc_ib_carve b bn regions)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALLPAIRS] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ALLOC_IB_CARVE_APART THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_INSIDE_APART = prove
 (`!(b:int64) bn c k regions l.
        EX (contained (b,bn)) regions /\ contained (c,k) (b,bn) /\
        ALLPAIRS nonoverlapping l regions
        ==> ALL (nonoverlapping (c,k)) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM EX_MEM; GSYM ALLPAIRS_MEM; GSYM ALL_MEM] THEN
  REWRITE_TAC[EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `r1:int64` (X_CHOOSE_THEN `r2:num` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`x1:int64`; `x2:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x1:int64`; `x2:num`; `r1:int64`; `r2:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(r1:int64,r2:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let ALLOC_IB_ALL_SUBRANGE = prove
 (`!(a:int64) m c k l.
        contained (a,m) (c,k) /\ ALL (nonoverlapping (c,k)) l
        ==> ALL (nonoverlapping (a,m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(c:int64,k:num)` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_CONTAINED_PC = prove
 (`!pc a k b m.
        b <= a /\ a + k <= b + m
        ==> contained (word(pc + a):int64,k) (word(pc + b),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word(pc + a)) (word(pc + b)):int64 = word(a - b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add x y) (word_add x z):int64 =
                           word_sub y z`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`a - b:num`; `a - b:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Frames of the usual form: registers, then a list of ranges, then the      *)
(* owned regions, as one list of ranges after the registers.                 *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_FRAME_LIST2 = prove
 (`!(R1:armstate->armstate->bool) R2 a1 a2 L.
        R1 ,, R2 ,, MAYCHANGE [memory :> bytes a1; memory :> bytes a2] ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) L) =
        (R1 ,, R2) ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) (CONS a1 (CONS a2 L)))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let ALLOC_IB_FRAME_LIST3 = prove
 (`!(R1:armstate->armstate->bool) R2 a1 a2 a3 L.
        R1 ,, R2 ,,
        MAYCHANGE [memory :> bytes a1; memory :> bytes a2;
                   memory :> bytes a3] ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) L) =
        (R1 ,, R2) ,,
        MAYCHANGE (MAP (\r. memory :> bytes r)
                       (CONS a1 (CONS a2 (CONS a3 L))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let ALLOC_IB_REGS_X18_PRESERVE_MEMORY = prove
 (`!s s'. (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18]) s s'
          ==> read memory s' = read memory s`,
  ALLOC_FRAME_PRESERVES_TAC);;

(* Bytes of the carved regions and of the block                              *)

let ALLOC_IB_EX_CONTAINED_TRANS = prove
 (`!(c:int64) k b bn regions.
        contained (c,k) (b,bn) /\ EX (contained (b,bn)) regions
        ==> EX (contained (c,k)) regions`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_EX_CARVE_REGIONS = prove
 (`!(b:int64) bn regions c k.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\
        EX (contained (c,k)) (alloc_ib_carve b bn regions)
        ==> EX (contained (c,k)) regions`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `EX (contained (c:int64,k:num)) (alloc_ib_carve b bn regions)` THEN
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `r:int64#num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:int64#num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`contained (c:int64,k:num) r`; `contained (r:int64#num) y`] THEN
  SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
  SPEC_TAC(`y:int64#num`,`y:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

let ALLOC_IB_BLOCK_NOT_CARVED = prove
 (`!(b:int64) bn regions x.
        ALL (nonoverlapping (word 0,1)) regions /\
        0 < bn /\ val b + bn <= 2 EXP 64 /\ contained (x,1) (b,bn)
        ==> ~EX (contained (x,1)) (alloc_ib_carve b bn regions)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `bn:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `EX (contained (x:int64,1)) (alloc_ib_carve b bn regions)` THEN
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES] THEN ASM_MESON_TAC[]);;

let ALLOC_IB_BYTE_APART = prove
 (`!(x:int64) b bn c k.
        contained (x,1) (b,bn) /\ nonoverlapping (b,bn) (c,k)
        ==> ~contained (x,1) (c,k)`,
  REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Without changing the contracts: carving only the structure. If the bytes  *)
(* just before and just after the structure (p,n) are owned (for instance    *)
(* when it lies strictly inside its block), a stack window of more than n    *)
(* bytes apart from the regions carved around (p,n) cannot meet (p,n)        *)
(* (ALLOC_IB_WINDOW_GUARD), so it is apart from all the owned regions and    *)
(* the old contracts apply. The rest of the block then stays owned memory of *)
(* the carved model, frozen with its contents m0 (alloc_ib_pin_repr, after   *)
(* the frozen blocks of s2n_server_key_share_send_gen_spec.ml), so that the  *)
(* theorem of the carved model keeps it.                                     *)
(* ------------------------------------------------------------------------- *)

let ALLOC_IB_WINDOW_GUARD = prove
 (`!(a:int64) k (p:int64) n.
        n < k /\
        ~contained (word_sub p (word 1),1) (a,k) /\
        ~contained (word_add p (word n),1) (a,k)
        ==> nonoverlapping (a,k) (p,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE] THEN STRIP_TAC THEN
  REWRITE_TAC[ALLOC_IB_NONOVERLAPPING_BYTES; ALLOC_IB_CONTAINED_BYTE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int64` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(2 EXP 64 <= k) ==> k < 2 EXP 64`) THEN
    DISCH_TAC THEN UNDISCH_TAC
     `~(val(word_sub (word_sub p (word 1)) a:int64) < k)` THEN
    REWRITE_TAC[] THEN MP_TAC(ISPEC
     `word_sub (word_sub p (word 1)) a:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `i = val(word_sub y p:int64)` THEN
  ABBREV_TAC `t = val(word_sub y a:int64)` THEN
  SUBGOAL_THEN `y:int64 = word_add p (word i)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `i + 1 <= t` THENL
   [UNDISCH_TAC `~(val(word_sub (word_sub p (word 1)) a:int64) < k)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word_sub p (word 1)) a:int64 =
                  word_sub (word_sub (word_add p (word i)) a) (word(i + 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(i + 1) MOD 2 EXP 64 = i + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `~(val(word_sub (word_add p (word n)) a:int64) < k)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word_add p (word n)) a:int64 =
                  word_add (word_sub (word_add p (word i)) a) (word(n - i))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `word n:int64 = word_add (word i) (word(n - i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        CONV_TAC WORD_RULE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(n - i) MOD 2 EXP 64 = n - i /\
                  (t + (n - i)) MOD 2 EXP 64 = t + (n - i)`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC]);;

let alloc_ib_pin_repr = new_definition
 `alloc_ib_pin_repr (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                    (b:int64) (bn:num) (p:int64) (n:num) (m0:int64->byte)
                    (h:H) (s:armstate) <=>
    heap_repr h s /\ MEM (b,bn) (live h) /\
    !x. contained (x,1) (b,bn) /\ ~contained (x,1) (p,n)
        ==> read memory s x = m0 x`;;

let ALLOC_IB_CONTAINED_POS = prove
 (`!(p:int64) n b bn. contained (p,n) (b,bn) /\ 0 < n ==> 0 < bn`,
  REWRITE_TAC[CONTAINED] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

(* Facts about the block and the structure in a represented state            *)

let ALLOC_IB_PIN_FACTS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s b bn p n.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < n /\
        contained (p,n) (b,bn) /\ heap_repr h s /\ MEM (b,bn) (live h)
        ==> EX (contained (b,bn)) regions /\ EX (contained (p,n)) regions /\
            0 < bn /\ val b + bn <= 2 EXP 64 /\ val p + n <= 2 EXP 64 /\
            ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b,bn)) (live h) /\
            ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (p,n)) (live h) /\
            ALL (\(q,m). q = b ==> m = bn) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < bn` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALLOC_IB_CONTAINED_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EX (contained (p:int64,n:num)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:int64`; `n:num`; `regions:(int64#num)list`]
      ALLOC_IB_BLOCK_NOWRAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b:int64,bn:num))
                   ((live:H->(int64#num)list) h)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,bn:num)` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_BYTES8 = prove
 (`!(x:int64) s. read (memory :> bytes8 x) s = read memory s x`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT]);;

let ALLOC_IB_BLOCK_BYTE_LIVE = prove
 (`!(x:int64) b bn l.
        contained (x,1) (b,bn) /\
        ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b,bn)) l
        ==> ALL (nonoverlapping (x,1)) (FILTER (\(q,n). ~(q = b)) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_FILTER] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `q:int64`; `m:num`] ALLOC_IB_BYTE_CASES) THEN
  MATCH_MP_TAC(TAUT `~p ==> (p \/ q) ==> q`) THEN
  MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  ASM_REWRITE_TAC[]);;

let ALLOC_IB_PIN_MODEL = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free b bn p n
    m0.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < n /\
        contained (p,n) (b,bn)
        ==> allocator_model (alloc_ib_carve p n regions) align
              (alloc_ib_pin_repr heap_repr live b bn p n m0)
              (alloc_ib_live live b) alloc free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let facts_tac =
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `b:int64`; `bn:num`; `p:int64`;
                  `n:num`] ALLOC_IB_PIN_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:int64`; `n:num`; `regions:(int64#num)list`]
      ALLOC_IB_CARVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC
  and ax n = funpow n CONJUNCT2 in
  let mth = REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM) in
  let ax1 = CONJUNCT1 mth and ax2 = CONJUNCT1(ax 1 mth)
  and ax3 = CONJUNCT1(ax 2 mth) and ax4 = CONJUNCT1(ax 3 mth)
  and ax5 = ax 4 mth in
  let cover_th = `!p' n'. EX (contained (p',n')) regions /\
                          nonoverlapping (p',n') (p:int64,n:num)
                          ==> EX (contained (p',n'))
                                 (alloc_ib_carve p n regions)` in
  REWRITE_TAC[allocator_model; alloc_ib_pin_repr; alloc_ib_live] THEN
  REPEAT CONJ_TAC THENL
   [(*** Well-formedness ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`] THEN STRIP_TAC THEN
    facts_tac THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`] ax1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALLOC_IB_PAIRWISE_FILTER; ALL_FILTER] THEN
    MAP_EVERY UNDISCH_TAC
     [`ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (p:int64,n:num))
          ((live:H->(int64#num)list) h)`;
      `ALL (\(p,n). ~(p = word 0) /\ aligned align p /\
                    EX (contained (p,n)) regions)
           ((live:H->(int64#num)list) h)`] THEN
    REWRITE_TAC[IMP_IMP; AND_ALL] THEN MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th) cover_th))
    THEN ASM_SIMP_TAC[];

    (*** The frame property ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `s':armstate`] THEN
    REWRITE_TAC[ALLOC_IB_BYTES8] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN facts_tac THEN
    SUBGOAL_THEN
     `!x. EX (contained (x,1)) regions /\ ~contained (x,1) (p:int64,n:num) /\
          ALL (nonoverlapping (x,1)) (FILTER (\(q,n). ~(q = b))
                                       ((live:H->(int64#num)list) h))
          ==> read memory s' x = read memory s x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `s':armstate` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        aconv (concl th) cover_th)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x:int64`; `p:int64`; `n:num`] ALLOC_IB_BYTE_CASES) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ax2 THEN
      EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[ALLOC_IB_BYTES8] THEN
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ALLOC_IB_ALL_FILTER_IMP] THEN
      SUBGOAL_THEN `nonoverlapping (x:int64,1) (b,bn)` ASSUME_TAC THENL
       [UNDISCH_TAC `ALL (nonoverlapping (x:int64,1))
                         ((live:H->(int64#num)list) h)` THEN
        REWRITE_TAC[GSYM ALL_MEM] THEN
        DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC ALLOC_IB_BYTE_APART THEN
      MAP_EVERY EXISTS_TAC [`x:int64`; `1`] THEN
      REWRITE_TAC[CONTAINED_REFL] THEN
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(b:int64,bn:num)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `read memory (s:armstate) x` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `s':armstate` (concl th) &&
        free_in `p:int64` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
        MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ALLOC_IB_BLOCK_BYTE_LIVE THEN
        EXISTS_TAC `bn:num` THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `m0:int64->byte` (concl th))) THEN
      ASM_REWRITE_TAC[]];

    (*** Successful alloc ***)
    MAP_EVERY X_GEN_TAC
     [`h:H`; `s:armstate`; `n':num`; `p':int64`; `h':H`] THEN
    STRIP_TAC THEN facts_tac THEN
    MP_TAC(SPECL [`h:H`; `s:armstate`; `n':num`; `p':int64`; `h':H`] ax3) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p':int64 = b) /\ nonoverlapping (p':int64,n':num) (b,bn)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ALL (\(q,m). ~(q = p') /\ nonoverlapping (p':int64,n':num) (q,m))
            ((live:H->(int64#num)list) h)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ALLOC_IB_ALL_FILTER_IMP; FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th) cover_th))
    THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(b:int64,bn:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];

    (*** Failed alloc ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `n':num`; `h':H`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ax4 THEN
    MAP_EVERY EXISTS_TAC [`s:armstate`; `n':num`] THEN ASM_REWRITE_TAC[];

    (*** free ***)
    MAP_EVERY X_GEN_TAC [`h:H`; `s:armstate`; `p':int64`] THEN
    REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN
    (SUBGOAL_THEN `(live:H->(int64#num)list) (free h p') =
                   FILTER (\(q,n). ~(q = p')) (live h)` SUBST1_TAC THENL
      [MATCH_MP_TAC ax5 THEN EXISTS_TAC `s:armstate` THEN
       ASM_MESON_TAC[];
       MATCH_ACCEPT_TAC ALLOC_IB_FILTER_FILTER])]);;

let ALLOC_IB_CONTRACT_FRAME_NARROW2 = prove
 (`!w w' L1 L2 s s'.
        (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X30] ,,
         MAYCHANGE [memory :> bytes w] ,,
         MAYCHANGE (MAP (\r. memory :> bytes r) L1)) s s' /\
        (!x. EX (contained (x,1)) (CONS w L1) /\
             ~EX (contained (x,1)) (CONS w' L2)
             ==> read memory s' x = read memory s x)
        ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30] ,,
             MAYCHANGE [memory :> bytes w'] ,,
             MAYCHANGE (MAP (\r. memory :> bytes r) L2)) s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLOC_IB_CONTRACT_FRAME] THEN
  ONCE_REWRITE_TAC[ALLOC_IB_SEQ_APPLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:armstate` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `t:armstate` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALLOC_IB_MAYCHANGE_NARROW THEN
  EXISTS_TAC `CONS (w:int64#num) L1` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ALLOC_IB_REGS_PRESERVE_MEMORY) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

let ALLOC_IB_WINDOW_SUB = prove
 (`!(sp:int64) sk sk'.
        sk <= sk'
        ==> contained (word_sub sp (word sk),sk) (word_sub sp (word sk'),sk')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word sk)) (word_sub sp (word sk')):int64 =
    word(sk' - sk)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp x) (word_sub sp y):int64 = word_sub y x`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`sk' - sk:num`; `sk' - sk:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC]);;

let ALLOC_IB_READ_BYTES_BYTE = prove
 (`!(b:int64) bn x s s'.
        read (memory :> bytes(b,bn)) s' = read (memory :> bytes(b,bn)) s /\
        contained (x,1) (b,bn)
        ==> read memory s' x = read memory s x`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ;
              ALLOC_IB_CONTAINED_BYTE] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `val(word_sub x b:int64)`) THEN
  ASM_REWRITE_TAC[WORD_VAL; WORD_RULE `word_add b (word_sub x b):int64 = x`]);;

(* The structure and its two guard bytes in the block                        *)

let ALLOC_IB_GUARDS = prove
 (`!(p:int64) n b bn.
        contained (word_sub p (word 1),n + 2) (b,bn) /\ n + 2 < 2 EXP 64
        ==> contained (p,n) (b,bn) /\
            contained (word_sub p (word 1),1) (b,bn) /\
            contained (word_add p (word n),1) (b,bn) /\
            ~contained (word_sub p (word 1),1) (p,n) /\
            ~contained (word_add p (word n),1) (p,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`word_sub p (word 1):int64`; `n + 2`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub p (word_sub p (word 1)):int64 = word 1`;
                VAL_WORD_1] THEN ARITH_TAC;
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`word_sub p (word 1):int64`; `n + 2`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC;
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`word_sub p (word 1):int64`; `n + 2`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add p (word n)) (word_sub p (word 1))
                           :int64 = word(n + 1)`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`n + 1`; `n + 1`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ARITH_TAC;
    REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE;
                WORD_RULE `word_sub (word_sub p (word 1)) p:int64 =
                           word_neg(word 1)`] THEN
    REWRITE_TAC[VAL_WORD_NEG_CASES; VAL_WORD_1; DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE;
                WORD_RULE `word_sub (word_add p x) p:int64 = x`] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]]);;

(* Facts for a call in the carved model of a structure                       *)

let ALLOC_IB_PIN_CALL_FACTS = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s b bn p n
    a k ea el.
        allocator_model regions align heap_repr live alloc free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < n /\
        contained (word_sub p (word 1),n + 2) (b,bn) /\
        heap_repr h s /\ MEM (b,bn) (live h) /\ n < k /\
        ALL (nonoverlapping (a,k)) (alloc_ib_carve p n regions) /\
        ALL (nonoverlapping (ea,el)) (alloc_ib_carve p n regions) /\
        nonoverlapping (ea,el) (p,n)
        ==> contained (p,n) (b,bn) /\ EX (contained (b,bn)) regions /\
            0 < bn /\ 0 < val b /\ val b + bn <= 2 EXP 64 /\
            val p + n <= 2 EXP 64 /\
            ALL (\(q,m). ~(q = b) ==> nonoverlapping (q,m) (b,bn)) (live h) /\
            ALL (\(q,m). q = b ==> m = bn) (live h) /\
            nonoverlapping (a,k) (p,n) /\
            ALL (nonoverlapping (ea,el)) regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < bn` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALLOC_IB_CONTAINED_POS; ARITH_RULE `0 < n + 2`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`]
    ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `n + 2 < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `contained (word_sub p (word 1):int64,n + 2) (b,bn)` THEN
    REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
    MAP_EVERY UNDISCH_TAC
     [`0 < val(b:int64)`; `val(b:int64) + bn <= 2 EXP 64`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:int64`; `n:num`; `b:int64`; `bn:num`] ALLOC_IB_GUARDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`; `p:int64`;
                `n:num`] ALLOC_IB_PIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:int64`; `n:num`; `regions:(int64#num)list`]
    ALLOC_IB_CARVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. contained (x,1) (b,bn) /\ ~contained (x,1) (p:int64,n)
          ==> ~contained (x,1) (a:int64,k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOC_IB_WINDOW_APART THEN
      MAP_EVERY EXISTS_TAC [`(a:int64,k:num)`; `alloc_ib_carve p n regions`;
                            `x:int64`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
        MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`x:int64`; `p:int64`; `n:num`] ALLOC_IB_BYTE_CASES) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC ALLOC_IB_WINDOW_GUARD THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

let ALLOC_IB_KEPT_ANY = prove
 (`!(l:(int64#num)list) l' cont s.
        ALL (\b. read (memory :> bytes b) s = cont b) l
        ==> ALL (\r. read (memory :> bytes r) s =
                     (if MEM r l then cont r
                      else read (memory :> bytes r) s)) l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let ALLOC_IB_KEPT_SUB = prove
 (`!(l:(int64#num)list) l' cont s s'.
        (!x. MEM x l ==> MEM x l') /\
        ALL (\r. read (memory :> bytes r) s' =
                 (if MEM r l then cont r
                  else read (memory :> bytes r) s)) l'
        ==> ALL (\b. read (memory :> bytes b) s' = cont b) l`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_SIMP_TAC[]);;

let ALLOC_IB_PIN_FREE = prove
 (`!f ea el ev sk sk' regions align (heap_repr:H->armstate->bool) live alloc
    free b bn p n m0.
        allocator_model regions align heap_repr live alloc free /\
        free_contract f ea el ev sk regions heap_repr live free /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < n /\
        contained (word_sub p (word 1),n + 2) (b,bn) /\
        nonoverlapping (ea,el) (p,n) /\ sk <= sk' /\ n < sk'
        ==> free_contract f ea el ev sk' (alloc_ib_carve p n regions)
              (alloc_ib_pin_repr heap_repr live b bn p n m0)
              (alloc_ib_live live b) free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[free_contract] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `p0:int64`; `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures; alloc_ib_pin_repr] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`; `p:int64`;
                `n:num`; `word_sub stackpointer (word sk'):int64`; `sk':num`;
                `ea:int64`; `el:num`] ALLOC_IB_PIN_CALL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p0:int64 = b)` ASSUME_TAC THENL
   [UNDISCH_TAC `p0 = word 0 \/
                 (?n. MEM (p0,n) (alloc_ib_live live (b:int64) (h:H)))` THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC `0 < val(b:int64)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `p0 = word 0 \/ ?n. MEM (p0,n) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p0 = word 0 \/
                 (?n. MEM (p0,n) (alloc_ib_live live (b:int64) (h:H)))` THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (b:int64,bn:num)
        ((live:H->(int64#num)list) ((free:H->int64->H) h p0)) /\
    (!x. MEM x ((live:H->(int64#num)list) ((free:H->int64->H) h p0))
         ==> MEM x (live h))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(live:H->(int64#num)list) ((free:H->int64->H) h p0) =
                  FILTER (\(q,n). ~(q = p0)) (live h)` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        (REWRITE_RULE[allocator_model] (ASSUME ALLOC_IB_MODEL_TM)))))) THEN
      EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MEM_FILTER] THEN
      CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub stackpointer (word sk):int64,sk)
              (word_sub stackpointer (word sk'),sk')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_WINDOW_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `lv = alloc_ib_live live (b:int64) ((free:H->int64->H) h p0)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `p0:int64`;
    `\r. if MEM r lv then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[free_contract] o
    check (fun th -> can (term_match [] `free_contract f ea el ev sk
      regions heap_repr live free`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word_sub stackpointer (word sk'):int64,sk')` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
        MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word sk'):int64`;
                              `sk':num`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
        EXISTS_TAC `(word_sub stackpointer (word sk'):int64,sk')` THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC ALLOC_IB_KEPT_ANY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (memory :> bytes(b:int64,bn)) s' =
                read (memory :> bytes(b,bn)) s`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ALL (\r. read (memory :> bytes r) s' =
               (if MEM r lv then (cont:int64#num->num) r
                else read (memory :> bytes r) s))
          ((live:H->(int64#num)list) ((free:H->int64->H) h p0))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~MEM (b:int64,bn:num) lv` (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "lv" THEN REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `read memory (s:armstate) x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_READ_BYTES_BYTE THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `m0:int64->byte` (concl th))) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ALLOC_IB_KEPT_SUB THEN
    MAP_EVERY EXISTS_TAC
     [`(live:H->(int64#num)list) ((free:H->int64->H) h p0)`;
      `s:armstate`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "lv" THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN MESON_TAC[];
    MATCH_MP_TAC ALLOC_IB_CONTRACT_FRAME_NARROW2 THEN
    MAP_EVERY EXISTS_TAC
     [`(word_sub stackpointer (word sk):int64,sk)`;
      `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN
    REWRITE_TAC[EX; DE_MORGAN_THM] THEN STRIP_TAC THENL
     [UNDISCH_TAC `~contained (x:int64,1)
                    (word_sub stackpointer (word sk'),sk')` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word sk):int64`;
                            `sk:num`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_READ_BYTES_BYTE THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`p:int64`; `n:num`; `regions:(int64#num)list`; `x:int64`]
        ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[]]]);;

let ALLOC_IB_PIN_MALLOC = prove
 (`!f ea el ev sk sk' regions align (heap_repr:H->armstate->bool) live alloc
    free b bn p n m0.
        allocator_model regions align heap_repr live alloc free /\
        malloc_contract f ea el ev sk regions heap_repr live alloc /\
        ALL (nonoverlapping (word 0,1)) regions /\ 0 < n /\
        contained (word_sub p (word 1),n + 2) (b,bn) /\
        nonoverlapping (ea,el) (p,n) /\ sk <= sk' /\ n < sk'
        ==> malloc_contract f ea el ev sk' (alloc_ib_carve p n regions)
              (alloc_ib_pin_repr heap_repr live b bn p n m0)
              (alloc_ib_live live b) alloc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[malloc_contract] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `sz:int64`; `cont:int64#num->num`;
                       `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ensures; alloc_ib_pin_repr] THEN X_GEN_TAC `s:armstate` THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `b:int64`; `bn:num`; `p:int64`;
                `n:num`; `word_sub stackpointer (word sk'):int64`; `sk':num`;
                `ea:int64`; `el:num`] ALLOC_IB_PIN_CALL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MEM (b:int64,bn:num)
        ((live:H->(int64#num)list)
         (SND((alloc:H->num->int64#H) h (val(sz:int64)))))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `val(sz:int64)`;
                  `FST((alloc:H->num->int64#H) h (val(sz:int64)))`;
                  `SND((alloc:H->num->int64#H) h (val(sz:int64)))`]
      ALLOCATOR_MODEL_ALLOC) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    ASM_CASES_TAC
     `FST((alloc:H->num->int64#H) h (val(sz:int64))) = word 0` THEN
    ASM_SIMP_TAC[MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub stackpointer (word sk):int64,sk)
              (word_sub stackpointer (word sk'),sk')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_WINDOW_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `lv = alloc_ib_live live (b:int64) (h:H)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:H`; `sz:int64`;
    `\r. if MEM r lv then (cont:int64#num->num) r
         else read (memory :> bytes r) (s:armstate)`;
    `stackpointer:int64`; `returnaddress:int64`] o
    REWRITE_RULE[malloc_contract] o
    check (fun th -> can (term_match [] `malloc_contract f ea el ev sk
      regions heap_repr live alloc`) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word_sub stackpointer (word sk'):int64,sk')` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_CARVE_BACK THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALLOC_IB_ALL_SUBRANGE THEN
        MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word sk'):int64`;
                              `sk':num`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
        EXISTS_TAC `(word_sub stackpointer (word sk'):int64,sk')` THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC ALLOC_IB_KEPT_ANY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (memory :> bytes(b:int64,bn)) s' =
                read (memory :> bytes(b,bn)) s`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ALL (\r. read (memory :> bytes r) s' =
               (if MEM r lv then (cont:int64#num->num) r
                else read (memory :> bytes r) s))
          ((live:H->(int64#num)list) h)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(b:int64,bn:num)`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~MEM (b:int64,bn:num) lv` (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "lv" THEN REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `read memory (s:armstate) x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_READ_BYTES_BYTE THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `m0:int64->byte` (concl th))) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ALLOC_IB_KEPT_SUB THEN
    MAP_EVERY EXISTS_TAC
     [`(live:H->(int64#num)list) h`;
      `s:armstate`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "lv" THEN
    REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN MESON_TAC[];
    MATCH_MP_TAC ALLOC_IB_CONTRACT_FRAME_NARROW2 THEN
    MAP_EVERY EXISTS_TAC
     [`(word_sub stackpointer (word sk):int64,sk)`;
      `regions:(int64#num)list`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN
    REWRITE_TAC[EX; DE_MORGAN_THM] THEN STRIP_TAC THENL
     [UNDISCH_TAC `~contained (x:int64,1)
                    (word_sub stackpointer (word sk'),sk')` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`word_sub stackpointer (word sk):int64`;
                            `sk:num`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALLOC_IB_READ_BYTES_BYTE THEN
      MAP_EVERY EXISTS_TAC [`b:int64`; `bn:num`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`p:int64`; `n:num`; `regions:(int64#num)list`; `x:int64`]
        ALLOC_IB_CARVE_BYTE) THEN
      ASM_REWRITE_TAC[]]]);;

