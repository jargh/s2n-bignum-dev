(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Memory kept by a call, for the proofs of the tails I, P3 and the main     *)
(* theorem of s2n_process_client_hello_gen_spec.ml (prefix S2N_PGI_).        *)
(*                                                                           *)
(* A frame (a chain of MAYCHANGE of registers, flags and memory regions,     *)
(* possibly with the owned regions of the allocator) keeps every region that *)
(* is apart from the memory regions of the frame: S2N_PGI_MEMKEPT l s s'     *)
(* says that the bytes of every region apart from all the regions of the     *)
(* list l are those of s in s' (S2N_PGI_FRAME_MEMKEPT_TAC proves it from the *)
(* frame fact among the assumptions). S2N_PGI_KEPT r s s' is the equality of *)
(* the bytes of a region. A region inside a kept region is kept, the live    *)
(* blocks of the caller are kept by the snapshot of the allocator, and a     *)
(* region that the function reads through a pointer (S2N_CHV2_FOREIGN) is    *)
(* either apart from the frame (the image, the first page) or inside a block *)
(* of the caller. The facts of the allocator (the representation of the      *)
(* heap and the snapshot of the blocks) are kept by a frame apart from the   *)
(* regions of the allocator (S2N_PGI_HEAP_PLAIN).                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;

let S2N_PGI_EX_MEM = prove
 (`!(P:A->bool) l. EX P l <=> (?x. MEM x l /\ P x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_PGI_MEMKEPT = new_definition
 `S2N_PGI_MEMKEPT (l:(int64#num)list) (s:armstate) (s':armstate) <=>
    !a n. ALL (nonoverlapping (a,n)) l
          ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`;;

let S2N_PGI_KEPT = new_definition
 `S2N_PGI_KEPT (r:int64#num) (s:armstate) (s':armstate) <=>
    read (memory :> bytes r) s' = read (memory :> bytes r) s`;;

let S2N_PGI_MK_KEPT = prove
 (`!l (a:int64) n s s'.
     S2N_PGI_MEMKEPT l s s' /\ ALL (nonoverlapping (a,n)) l
     ==> S2N_PGI_KEPT (a,n) s s'`,
  REWRITE_TAC[S2N_PGI_MEMKEPT; S2N_PGI_KEPT] THEN MESON_TAC[]);;

let S2N_PGI_BYTES_SUB = prove
 (`!(x:int64) m (b:int64) n (mem:int64->byte) (mem':int64->byte).
     contained (x,m) (b,n) /\ read (bytes(b,n)) mem' = read (bytes(b,n)) mem
     ==> read (bytes(x,m)) mem' = read (bytes(x,m)) mem`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED; READ_BYTES_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "E")) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "C" (fun th ->
    X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC (MP (SPEC `i:num` th)
                                              (ASSUME `i < m`))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "E" (fun th -> ACCEPT_TAC(MP (SPEC `j:num` th)
                                       (ASSUME `j < n`))));;

let S2N_PGI_KEPT_SUB = prove
 (`!(x:int64) m (b:int64) n s s'.
     contained (x,m) (b,n) /\ S2N_PGI_KEPT (b,n) s s'
     ==> S2N_PGI_KEPT (x,m) s s'`,
  REWRITE_TAC[S2N_PGI_KEPT; READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_PGI_BYTES_SUB THEN MAP_EVERY EXISTS_TAC
   [`b:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_PGI_BLOCK_KEPT = prove
 (`!blocks (cont:int64#num->num) (b:int64#num) s s'.
     MEM b blocks /\
     ALL (\b. read (memory :> bytes b) s = cont b) blocks /\
     ALL (\b. read (memory :> bytes b) s' = cont b) blocks
     ==> S2N_PGI_KEPT b s s'`,
  REWRITE_TAC[S2N_PGI_KEPT; GSYM ALL_MEM] THEN MESON_TAC[]);;

(* the reads of the kinds of the atoms from a kept region *)
let S2N_PGI_KEPT_READS = prove
 (`(!(a:int64) s s'. S2N_PGI_KEPT (a,8) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!(a:int64) s s'. S2N_PGI_KEPT (a,4) s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
   (!(a:int64) s s'. S2N_PGI_KEPT (a,2) s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
   (!(a:int64) s s'. S2N_PGI_KEPT (a,1) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
   (!(a:int64) n s s'. S2N_PGI_KEPT (a,n) s s'
      ==> read (memory :> bytelist(a,n)) s' =
          read (memory :> bytelist(a,n)) s)`,
  REWRITE_TAC[S2N_PGI_KEPT] THEN
  REWRITE_TAC[GSYM VAL_EQ; READ_COMPONENT_COMPOSE; BYTES64_WBYTES;
              BYTES32_WBYTES; BYTES16_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_64; DIMINDEX_32; DIMINDEX_16;
              DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the frames with the owned regions: orthogonal to a region apart from them *)
let S2N_PGI_ORTH = prove
 (`!(a:int64) m b n.
     nonoverlapping (a,m) (b,n)
     ==> orthogonal_components (memory :> bytes(a,m)) (memory :> bytes(b,n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN
  CONJ_TAC THENL
   [CONV_TAC VALID_COMPONENT_CONV;
    ASM_REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; DIMINDEX_64;
                    GSYM nonoverlapping]]);;

let S2N_PGI_ORTH_MAP = prove
 (`!(a:int64) n (regions:(int64#num)list).
     ALL (nonoverlapping (a,n)) regions
     ==> ALL (orthogonal_components (memory :> bytes(a,n)))
             (MAP (\r. memory :> bytes r) regions)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`regions:(int64#num)list`,`l:(int64#num)list`)
  THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `?b m. h = (b:int64,m:num)` STRIP_ASSUME_TAC THENL
     [MESON_TAC[PAIR]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC S2N_PGI_ORTH THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the keep recipe: from a frame hypothesis to the equality of the reads of  *)
(* a component that is orthogonal to its regions                             *)
let S2N_PGI_KEEP_FRAME_TAC : tactic =
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,A)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      FIRST [MATCH_MP_TAC S2N_PGI_ORTH_MAP THEN FIRST_ASSUM ACCEPT_TAC;
             REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
             ORTHOGONAL_COMPONENTS_TAC]) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

(* MEMKEPT l s s' from a frame fact among the assumptions *)
let S2N_PGI_FRAME_MEMKEPT_TAC : tactic =
  REWRITE_TAC[S2N_PGI_MEMKEPT] THEN
  X_GEN_TAC `a:int64` THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL_APPEND; ALL] th))) THEN
  W(fun (asl,w) ->
    let s' = rand(lhs w) and s = rand(rhs w) and c = rand(rator(lhs w)) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(rel,x),y) -> x = s && y = s' && maychange_term rel
      | _ -> false) (map snd asl) in
    let rel = rator(rator(concl fh)) in
    let st = mk_var("s",`:armstate`) and st' = mk_var("s'",`:armstate`) in
    let gth = mk_forall(st,mk_forall(st',
      mk_imp(list_mk_comb(rel,[st;st']),
             mk_eq(list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st']),
                   list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st]))))) in
    (SUBGOAL_THEN gth (fun th -> ACCEPT_TAC(MP (SPECL [s;s'] th) fh)) THEN
     S2N_PGI_KEEP_FRAME_TAC));;

(* ------------------------------------------------------------------------- *)
(* Regions of pairs, the static regions, the blocks and the heap.            *)
(* ------------------------------------------------------------------------- *)

(* pair forms *)
let S2N_PGI_MK_KEPT2 = prove
 (`!l (x:int64#num) s s'.
     S2N_PGI_MEMKEPT l s s' /\ ALL (nonoverlapping x) l
     ==> S2N_PGI_KEPT x s s'`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[S2N_PGI_MK_KEPT]);;

let S2N_PGI_ALL_CONTAINED2 = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[S2N_ERGA_ALL_CONTAINED]);;

let S2N_PGI_KEPT_SUB2 = prove
 (`!(x:int64#num) (y:int64#num) s s'.
     contained x y /\ S2N_PGI_KEPT y s s' ==> S2N_PGI_KEPT x s s'`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[S2N_PGI_KEPT_SUB]);;

let S2N_PGI_CONTAINED_TRANS2 = prove
 (`!(x:int64#num) (y:int64#num) (z:int64#num).
     contained x y /\ contained y z ==> contained x z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

let S2N_PGI_STATIC_ALL = prove
 (`!pc (l:(int64#num)list) (r:int64#num).
     ALL (\y. ALL (nonoverlapping y) l)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size] /\
     EX (contained r)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size]
     ==> ALL (nonoverlapping r) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PGI_EX_MEM] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN EXISTS_TAC `x:int64#num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun u ->
    is_abs u)) (concl th))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `x:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM]);;

let S2N_PGI_FOREIGN_KEPT = prove
 (`!pc blocks (cont:int64#num->num) sec (r:int64#num) (x:int64#num) l s s'.
     S2N_CHV2_FOREIGN pc blocks sec r /\ contained x r /\
     ALL (\y. ALL (nonoverlapping y) l)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size] /\
     S2N_PGI_MEMKEPT l s s' /\
     ALL (\b. read (memory :> bytes b) s = cont b) blocks /\
     ALL (\b. read (memory :> bytes b) s' = cont b) blocks
     ==> S2N_PGI_KEPT x s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN] THEN STRIP_TAC THENL
   [MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `l:(int64#num)list` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN EXISTS_TAC `r:int64#num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGI_STATIC_ALL THEN
    EXISTS_TAC `pc:num` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `EX (contained (r:int64#num)) (blocks:(int64#num)list)` THEN
    REWRITE_TAC[S2N_PGI_EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC S2N_PGI_KEPT_SUB2 THEN EXISTS_TAC `b:int64#num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PGI_CONTAINED_TRANS2 THEN EXISTS_TAC `r:int64#num` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`blocks:(int64#num)list`; `cont:int64#num->num`;
                    `b:int64#num`; `s:armstate`; `s':armstate`]
                   S2N_PGI_BLOCK_KEPT) THEN ASM_REWRITE_TAC[]]]);;

(* heap facts across a frame apart from the allocator's regions *)
let S2N_PGI_REG_APART = prove
 (`!(x:int64#num) (regions:(int64#num)list) (l:(int64#num)list).
     EX (contained x) regions /\
     ALL (\y. ALL (nonoverlapping y) regions) l
     ==> ALL (nonoverlapping x) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `y:int64#num` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ALL_MEM]);;

let S2N_PGI_HEAP_FRAME = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H)
    (l:(int64#num)list) s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ S2N_PGI_MEMKEPT l s s' /\
     ALL (\y. ALL (nonoverlapping y) regions) l
     ==> heap_repr h s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[allocator_model]
    (ASSUME `allocator_model regions align (heap_repr:H->armstate->bool)
              live alloc free`)))) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (x:int64,1)) (l:(int64#num)list)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGI_REG_APART THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `(x:int64,1)`; `s:armstate`;
                `s':armstate`] S2N_PGI_MK_KEPT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ACCEPT_TAC(MATCH_MP (el 3 (CONJUNCTS S2N_PGI_KEPT_READS)) th)));;

let S2N_PGI_HEAP_PLAIN = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free (h:H) blocks
    (cont:int64#num->num) (l:(int64#num)list) s s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\b. read (memory :> bytes b) s = cont b) blocks /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     S2N_PGI_MEMKEPT l s s' /\
     ALL (\y. ALL (nonoverlapping y) regions) l
     ==> heap_repr h s' /\
         ALL (\b. read (memory :> bytes b) s' = cont b) blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
      `l:(int64#num)list`; `s:armstate`; `s':armstate`]
      S2N_PGI_HEAP_FRAME) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                      (blocks:(int64#num)list)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                   `s:armstate`; `blocks:(int64#num)list`]
                  S2N_ERGA_BLOCKS_CONTAINED) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:int64#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `EX (contained (b:int64#num)) (regions:(int64#num)list)`
      ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
    SUBGOAL_THEN `S2N_PGI_KEPT (b:int64#num) s s'` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `l:(int64#num)list` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGI_REG_APART THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes (b:int64#num)) s = cont b`
      ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
    UNDISCH_TAC `S2N_PGI_KEPT (b:int64#num) s s'` THEN
    REWRITE_TAC[S2N_PGI_KEPT] THEN ASM_REWRITE_TAC[]]);;
