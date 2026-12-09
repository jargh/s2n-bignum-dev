(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* LEMMAS ABOUT REGIONS OF MEMORY AND THE FRAME OF A CALLEE, for the proofs  *)
(* of the call of s2n_read_full_record in the read driver (the pieces        *)
(* S2N_RIO_RD_SPECIAL and S2N_RIO_RD_TLS): what a callee that changes only   *)
(* some regions keeps of the state of its caller.                            *)
(*                                                                           *)
(*  - apartness and containment of regions: a region apart from every        *)
(*    region of a list is apart from a region contained in one of them, a    *)
(*    region contained in a window is apart from what the window is apart    *)
(*    from;                                                                  *)
(*  - the window of the stack of the function (word_sub sp (word j) with     *)
(*    the numbers below the stack pointer): containment and apartness by     *)
(*    arithmetic;                                                            *)
(*  - bytes: the length of a list of bytes read, a doubleword as the bytes   *)
(*    of its region, the loaded code kept when its bytes are;                *)
(*  - S2N_RRS_K0G and S2N_RRS_K0RG: the bytes of a region apart from the     *)
(*    regions of the frame of a callee (the registers that the ABI lets it   *)
(*    change, the saved registers x19 to x23, x29, x30, SP, and the lists    *)
(*    of regions LL and regions2), and the registers x24 to x28, are the     *)
(*    same after the call.                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_entry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

(* ----------------------------------------------------------------------- *)
(* Apartness and containment of regions.                                   *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_ALL_EX_NOV = prove
 (`!(a:int64) k (regions:(int64#num)list) (b:int64) n.
     ALL (nonoverlapping (a,k)) regions /\ EX (contained (b,n)) regions
     ==> nonoverlapping (a,k) (b,n)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; EX] THEN
  MAP_EVERY X_GEN_TAC [`b:int64`; `n:num`] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `k:num`; `FST(h:int64#num)`; `SND(h:int64#num)`;
                  `a:int64`; `k:num`; `b:int64`; `n:num`]
           NONOVERLAPPING_SUBREGIONS) THEN
    REWRITE_TAC[CONTAINED_REFL; PAIR] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RRS_CONT_PREFIX = prove
 (`!(a:int64) m n. m <= n ==> contained (a,m) (a,n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTAINED] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `i:num` THEN ASM_ARITH_TAC);;

let S2N_RRS_NOV_SUB = prove
 (`!(a:int64) k (b:int64) n (c:int64) m.
     nonoverlapping (a,k) (b,n) /\ contained (c,m) (b,n)
     ==> nonoverlapping (a,k) (c,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `b:int64`; `n:num`; `a:int64`; `k:num`;
                 `c:int64`; `m:num`] NONOVERLAPPING_SUBREGIONS) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_RRS_NOV_VIA = prove
 (`!(a:int64) k (b:int64) n (c:int64) m.
     nonoverlapping (b,n) (a,k) /\ contained (c,m) (b,n)
     ==> nonoverlapping (c,m) (a,k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:int64`; `n:num`; `a:int64`; `k:num`; `c:int64`; `m:num`;
                 `a:int64`; `k:num`] NONOVERLAPPING_SUBREGIONS) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL]);;

let S2N_RRS_ALL_SUB = prove
 (`!(y:int64) yn (l:(int64#num)list) (c:int64) m.
     ALL (nonoverlapping (y,yn)) l /\ contained (c,m) (y,yn)
     ==> ALL (nonoverlapping (c,m)) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `m:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`y:int64`; `yn:num`; `FST(h:int64#num)`;
                   `SND(h:int64#num)`; `c:int64`; `m:num`; `FST(h:int64#num)`;
                   `SND(h:int64#num)`] NONOVERLAPPING_SUBREGIONS) THEN
    REWRITE_TAC[CONTAINED_REFL; PAIR] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RRS_EX_TRANS = prove
 (`!(x:int64) m (y:int64) n (l:(int64#num)list).
     contained (x,m) (y,n) /\ EX (contained (y,n)) l
     ==> EX (contained (x,m)) l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EX] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`x:int64`; `m:num`; `y:int64`; `n:num`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`]
                  CONTAINED_TRANS) THEN
    ASM_REWRITE_TAC[PAIR];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ----------------------------------------------------------------------- *)
(* The stack window of the function.                                       *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_VAL_SUB = prove
 (`!(sp:int64) j.
     j <= val sp ==> val(word_sub sp (word j):int64) = val sp - j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD] THEN
  SUBGOAL_THEN `j MOD 2 EXP dimindex(:64) = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_RRS_WIN_CONT = prove
 (`!(sp:int64) i W m.
     i + W <= m /\ m <= val sp
     ==> contained (word_sub (word_sub sp (word i)) (word W),W)
                   (word_sub sp (word m),m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[contained; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `i:num`] S2N_RRS_VAL_SUB) THEN
  MP_TAC(SPECL [`sp:int64`; `m:num`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`word_sub sp (word i):int64`; `W:num`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC);;

let S2N_RRS_WIN_CONT1 = prove
 (`!(sp:int64) j n m.
     n <= j /\ j <= m /\ m <= val sp
     ==> contained (word_sub sp (word j),n) (word_sub sp (word m),m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[contained; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `j:num`] S2N_RRS_VAL_SUB) THEN
  MP_TAC(SPECL [`sp:int64`; `m:num`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC);;

(* the window just below b is apart from the region from b on *)

let S2N_RRS_WIN_CONT3 = prove
 (`!(sp:int64) j n m l.
     j <= m /\ m + n <= j + l /\ m <= val sp
     ==> contained (word_sub sp (word j),n) (word_sub sp (word m),l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[contained; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `j:num`] S2N_RRS_VAL_SUB) THEN
  MP_TAC(SPECL [`sp:int64`; `m:num`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC);;

let S2N_RRS_NOV_ADJ = prove
 (`!(b:int64) n W.
     W <= val b /\ val b + n <= 2 EXP 64
     ==> nonoverlapping (b,n) (word_sub b (word W),W)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MP_TAC(SPECL [`b:int64`; `W:num`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ2_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RRS_NOV_STK = prove
 (`!(sp:int64). 112 <= val sp
     ==> nonoverlapping (word_sub sp (word 112),32) (word_sub sp (word 36),4)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MP_TAC(SPECL [`sp:int64`; `112`] S2N_RRS_VAL_SUB) THEN
  MP_TAC(SPECL [`sp:int64`; `36`] S2N_RRS_VAL_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN DISJ1_TAC THEN
  ASM_ARITH_TAC);;

(* the loaded code is kept when its bytes are *)

(* ----------------------------------------------------------------------- *)
(* Bytes.                                                                  *)
(* ----------------------------------------------------------------------- *)

let S2N_RRS_LENGTH_BYTELIST = prove
 (`!(a:int64) k (s:armstate). LENGTH (read (memory :> bytelist(a,k)) s) = k`,
  SUBGOAL_THEN
   `!k (a:int64) (m:int64->byte). LENGTH (read (bytelist(a,k)) m) = k`
   (fun th -> REWRITE_TAC[READ_COMPONENT_COMPOSE; th]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[bytelist_clauses; LENGTH]);;

let S2N_RRS_BYTELIST_0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* a region apart from every region of a list and a region contained in one *)
(* of them are apart *)

let S2N_RRS_B64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RRS_LOADED_KEPT = prove
 (`!(s:armstate) (s':armstate) (pc:int64) (l:byte list).
     read (memory :> bytes(pc,LENGTH l)) s' =
     read (memory :> bytes(pc,LENGTH l)) s /\
     aligned_bytes_loaded s pc l
     ==> aligned_bytes_loaded s' pc l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned_bytes_loaded; bytes_loaded] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the frame of a callee keeps: the frame is the registers that the ABI *)
(* lets a function change, the saved registers x19 to x23, x29, x30, SP, the *)
(* regions LL and the regions regions2 (a list of regions as the MAYCHANGE   *)
(* of the allocator's regions has them). The bytes of a region apart from    *)
(* LL and regions2, and the registers x24 to x28, are kept.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_reg_leaf =
    (REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
     REWRITE_TAC[GSYM SEQ_ASSOC] THEN
     PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC[ASSIGNS_THM] THEN
     REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     CONV_TAC(LAND_CONV(DEPTH_CONV
       COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
     REFL_TAC);;

let S2N_RRS_K0G = prove
 (`!(a:int64) k (LL:(int64#num)list) (regions2:(int64#num)list).
    ALL (nonoverlapping (a,k)) LL /\ ALL (nonoverlapping (a,k)) regions2
    ==> !(s:armstate) (s':armstate).
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) LL)) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions2)) s s'
         ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SEQ_PRESERVES THEN CONJ_TAC) THEN
  FIRST
   [s2n_rrs_reg_leaf;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[MAYCHANGE_REGIONS_PRESERVES]]);;

let S2N_RRS_K0RG = prove
 (`!(c:(armstate,int64)component) (LL:(int64#num)list)
    (regions2:(int64#num)list).
    (c = X24 \/ c = X25 \/ c = X26 \/ c = X27 \/ c = X28)
    ==> !(s:armstate) (s':armstate).
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          (MAYCHANGE [X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) LL)) ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions2)) s s'
         ==> read c s' = read c s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SEQ_PRESERVES THEN CONJ_TAC) THEN
  FIRST
   [(MATCH_MP_TAC MAYCHANGE_REGIONS_PRESERVES_ORTHOGONAL THEN
     CONV_TAC ORTHOGONAL_COMPONENTS_CONV THEN NO_TAC);
    s2n_rrs_reg_leaf]);;
