(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* A wider stack window for the contracts of malloc and free.                *)
(*                                                                           *)
(* malloc_contract and free_contract (utils/alloc_contract.ml) say what the  *)
(* allocator does when it may use a window of sk bytes of stack below the    *)
(* stack pointer: the window is required apart from the code of the          *)
(* allocator and the regions that it owns, and is in its frame. The window   *)
(* of sk + n bytes below the same stack pointer contains the window of sk    *)
(* bytes, so the contract for the narrow window implies the contract for     *)
(* the wide one: the premises for the wide window give those for the narrow  *)
(* one, and the frame of the narrow window is subsumed by that of the wide   *)
(* one. There is no condition on n, nor on the stack pointer (the windows    *)
(* are compared modulo 2 EXP 64).                                            *)
(*                                                                           *)
(* The theorems of functions that call callbacks (the send callback of the   *)
(* connection) and the allocator state the stack region as the window of the *)
(* allocator, sk, plus the windows of the callees and the n bytes of the     *)
(* callback, which are used one after the other; a proof for the single      *)
(* window of sk + n bytes then gives the theorem for the contracts of sk.    *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* The window of a bytes is contained in that of b bytes (a <= b) *)

let S2N_ALW_WINDOW_CONTAINED = prove
 (`!(sp:int64) a b.
     a <= b
     ==> contained (word_sub sp (word a),a) (word_sub sp (word b),b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `d + i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ALW_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_ALW_NOV_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) (z:int64#num).
     contained x y /\ nonoverlapping y z ==> nonoverlapping x z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int64`; `m:num`; `b:int64`; `n:num`; `c:int64`; `k:num`] THEN
  STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`; `c:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_ALW_ALL_NOV_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ALW_NOV_CONTAINED THEN EXISTS_TAC `y:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The frames, as MAYCHANGE of a list that begins with the window *)

let S2N_ALW_WINDOW_SUBSUMED = prove
 (`!(sp:int64) a b (l:((armstate,num)component)list).
     a <= b
     ==> MAYCHANGE (CONS (memory :> bytes(word_sub sp (word a),a)) l)
         subsumed
         MAYCHANGE (CONS (memory :> bytes(word_sub sp (word b),b)) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAYCHANGE] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    MATCH_MP_TAC S2N_ALW_WINDOW_CONTAINED THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC SUBSUMED_REFL]);;

(* The premises of the narrow window from those of the wide one *)

let S2N_ALW_PREMISES = prove
 (`!(sp:int64) a b (ea:int64) el (regions:(int64#num)list).
     a <= b /\
     nonoverlapping (word_sub sp (word b),b) (ea,el) /\
     ALL (nonoverlapping (word_sub sp (word b),b)) regions
     ==> nonoverlapping (word_sub sp (word a),a) (ea,el) /\
         ALL (nonoverlapping (word_sub sp (word a),a)) regions`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC S2N_ALW_NOV_CONTAINED THEN
    EXISTS_TAC `(word_sub (sp:int64) (word b),b)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ALW_WINDOW_CONTAINED THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_ALW_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(word_sub (sp:int64) (word b),b)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ALW_WINDOW_CONTAINED THEN
    ASM_REWRITE_TAC[]]);;

(* The premises of the contracts for the narrow window, from the wide one *)

let S2N_ALW_NARROW_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_sub stackpointer (word sk),sk) (ea:int64,el) /\
    ALL (nonoverlapping (word_sub stackpointer (word sk),sk))
        (regions:(int64#num)list)`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`stackpointer:int64`; `sk:num`; `sk + m:num`;
                   `ea:int64`; `el:num`; `regions:(int64#num)list`]
                  S2N_ALW_PREMISES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[]]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* The frame of the narrow window is subsumed by that of the wide one *)

let S2N_ALW_FRAME_TAC th =
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (rand(concl th)) THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
            [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC]) THEN
    MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
     [ACCEPT_TAC
       (MP (ISPECL [`stackpointer:int64`; `sk:num`; `sk + m:num`;
                    `[]:((armstate,num)component)list`]
                   S2N_ALW_WINDOW_SUBSUMED)
           (ARITH_RULE `sk <= sk + m`));
      MATCH_ACCEPT_TAC SUBSUMED_REFL];
    ACCEPT_TAC th];;

let S2N_ALW_MALLOC_WIDE = prove
 (`!f ea el ev sk m (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) live (alloc:H->num->int64#H).
     malloc_contract f ea el ev sk regions heap_repr live alloc
     ==> malloc_contract f ea el ev (sk + m) regions heap_repr live alloc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[malloc_contract] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_ALW_NARROW_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC_ALL o check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> S2N_ALW_FRAME_TAC th)]);;

let S2N_ALW_FREE_WIDE = prove
 (`!f ea el ev sk m (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) live (free:H->int64->H).
     free_contract f ea el ev sk regions heap_repr live free
     ==> free_contract f ea el ev (sk + m) regions heap_repr live free`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_contract] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_ALW_NARROW_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC_ALL o check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> S2N_ALW_FRAME_TAC th)]);;
