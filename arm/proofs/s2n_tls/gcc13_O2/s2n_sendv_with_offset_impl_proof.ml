(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_sendv_with_offset_impl_spec.ml.               *)
(*                                                                           *)
(* The paths with small frames (the connection is closed, QUIC is enabled,   *)
(* the pointer blocked is NULL) and those with a NULL configuration (the     *)
(* first call of s2n_flush fails, or the largest payload of a record cannot  *)
(* be computed) are run through the code with the handlers of the calls      *)
(* (S2N_SVO_SUBS). With a configuration, the loop is proved by lemmas whose  *)
(* statements are generated from the state of the loop (the first part of    *)
(* the generators below): the tail of an iteration (tailIT; from             *)
(* s2n_record_writev to the next round or the return, in the frame without   *)
(* the regions ws; tailIT2 is the same lemma without the loaded program in   *)
(* the post), the merge point after the choice of the length of the record   *)
(* (mp: the post-handshake messages, the tail, and the induction             *)
(* hypothesis), the loop head (lhm: by induction on the data left, the       *)
(* choice of the length) and the loop entry (tc). The main path of the       *)
(* function is run to the loop entry, with the case splits on the branches   *)
(* that the facts do not decide, and uses tc.                                *)
(*                                                                           *)
(* The calls of contracts with regions ws in the frame, and the uses of the  *)
(* lemmas with that frame, rebase the frame at the state after the call      *)
(* (S2N_SVO_MAPCALL, with the tactics of utils/alloc_call.ml): the frame of  *)
(* the path since the base state is then shown to be subsumed by the frame   *)
(* of the statement at each exit (S2N_SVO_FRAME_TAC). The contracts are the  *)
(* hypotheses of the statement and keep their labels (tsz, eds, mpl, psd,    *)
(* wvl) in the assumptions.                                                  *)
(*                                                                           *)
(* The contracts tsz, eds and psd are the corrected ones of the spec (the    *)
(* forms contract2, which the proofs of the callees meet). What they need    *)
(* beyond the first versions: the output address of total_size is a local    *)
(* of the frame, which is not NULL (S2N_SVO_OUT2_NZ); the fields of the      *)
(* connection that eds reads are those of the state at the call, with the    *)
(* ghosts htype, mn and hs12 of the statement for the bounded fields and the *)
(* tables; the regions ws are apart from the window of the callees           *)
(* (S2N_SVO_WS_FACT, from the window of the statement). Both facts are       *)
(* assumed at the start of the main path (S2N_SVO_NZ_PURE). The antecedent   *)
(* of psd mentions the regions ws, which S2N_SUBROUTINE_SIM_TAC cannot take  *)
(* from the assumptions: S2N_SVO_CALL_ANT proves it before the call (as it   *)
(* does for the antecedent of the contract of s2n_record_writev, whose       *)
(* conjunct about the data of the iovecs mentions a list).                   *)
(*                                                                           *)
(* The record layer. The version byte is 34 and the flags have kernel TLS    *)
(* off (the statement), so that the calls of s2n_flush and s2n_record_writev *)
(* are those of the theorems of the record layer. Their ghosts (the crypto   *)
(* parameters, the cipher suite, the record algorithm, the cipher, the key   *)
(* and the IV, AWS-LC's region) are constants of the loop: facts about them  *)
(* are in the state of every lemma (svo_rl_facts), and the regions ws of     *)
(* the post-handshake step are apart from them (the statement), except for   *)
(* AWS-LC's region (ka,kl), whose contents mst change with each record:      *)
(* its facts are carried with the ghost mst. The pointers client and server  *)
(* of the connection are swapped and restored by s2n_record_writev for a     *)
(* change_cipher_spec: the facts about them are recovered from the view of   *)
(* the record layer that the contracts restore (S2N_SVO_VIEW_BACK). The room *)
(* for the next record in the output buffer comes from the post of           *)
(* s2n_should_flush (its result 0) or from the empty buffer after a flush    *)
(* (S2N_SVO_ROOM_STEP).                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SVO_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_sendv_with_offset_impl"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the views of the records of the connection joined from their      *)
(* pieces, the stack pointer, the comparisons of the loop, the counters.     *)
(* ------------------------------------------------------------------------- *)

let S2N_SVO_BYTES64_VAL = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,8)) s = val(read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes64; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_BOUND]);;
let S2N_SVO_VIEW1_JOIN = prove
 (`!(conn:int64) cv1a lwe cv1b s.
     read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
     read (memory :> bytes64(word_add conn (word 112))) s = lwe /\
     read (memory :> bytes(word_add conn (word 120),1632)) s = cv1b
     ==> read (memory :> bytes(word_add conn (word 4),1748)) s =
         s2n_sendv_view1_gcc13_O2 cv1a lwe cv1b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_sendv_view1_gcc13_O2] THEN
  REWRITE_TAC[ARITH_RULE `1748 = 108 + 1640`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `1640 = 8 + 1632`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[S2N_SVO_BYTES64_VAL]);;

let S2N_SVO_VIEW2_JOIN = prove
 (`!(conn:int64) cv2a act cv2b s.
     read (memory :> bytes(word_add conn (word 1912),168)) s = cv2a /\
     read (memory :> bytes64(word_add conn (word 2080))) s = act /\
     read (memory :> bytes(word_add conn (word 2088),16)) s = cv2b
     ==> read (memory :> bytes(word_add conn (word 1912),192)) s =
         s2n_sendv_view2_gcc13_O2 cv2a act cv2b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_sendv_view2_gcc13_O2] THEN
  REWRITE_TAC[ARITH_RULE `192 = 168 + 24`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `24 = 8 + 16`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[S2N_SVO_BYTES64_VAL]);;
let S2N_SVO_VIEW1_PIECE_B = prove
 (`!(conn:int64) cv1a lwe cv1b s.
     read (memory :> bytes(word_add conn (word 4),1748)) s =
     s2n_sendv_view1_gcc13_O2 cv1a lwe cv1b /\
     read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
     read (memory :> bytes64(word_add conn (word 112))) s = lwe
     ==> read (memory :> bytes(word_add conn (word 120),1632)) s = cv1b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rand(concl th) = `s2n_sendv_view1_gcc13_O2 cv1a lwe cv1b`)) THEN
  REWRITE_TAC[s2n_sendv_view1_gcc13_O2] THEN
  REWRITE_TAC[ARITH_RULE `1748 = 108 + 1640`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ARITH_RULE `1640 = 8 + 1632`; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[S2N_SVO_BYTES64_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  ARITH_TAC);;

let S2N_SVO_BYTES8_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let S2N_SVO_BYTES32_VAL = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,4)) s = val(read (memory :> bytes32 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes32; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_BOUND]);;

let S2N_SVO_SP_LEMMA = prove
 (`!(sp:int64) nn. 144 + nn <= val sp /\ 4272 <= nn
     ==> 4272 <= val(word_sub sp (word 144):int64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SVO_OUT_NZ = prove
 (`!sp:int64. aligned 16 sp
     ==> ~(word_add (word_sub sp (word 144)) (word 126) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `aligned 16 (word_sub sp (word 144):int64)` ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`16`; `word_sub sp (word 144):int64`; `word 126:int64`]
         (CONJUNCT1 ALIGNED_WORD_ADD_EQ)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `~(16 divides 126)` MP_TAC THENL
   [CONV_TAC(RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `16 divides 18446744073709551616` MP_TAC THENL
   [CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `16 divides 0` MP_TAC THENL
   [REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  MESON_TAC[]);;

(* the address out of the call of s2n_sendv_with_offset_total_size (the
   local at sp + 128, in the frame of 144 bytes) is not NULL *)
let S2N_SVO_OUT2_NZ = prove
 (`!sp:int64 nn. 144 + nn <= val sp /\ 4272 <= nn
     ==> ~(word_add (word_sub sp (word 144)) (word 128) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word 144)) (word 128):int64 =
                word_sub sp (word 16)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_EQ_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* the regions ws apart from a region are apart from a region inside it, and
   in particular from the window of the callees below the frame *)
let S2N_SVO_NOV_SYM = prove
 (`!x y:int64#num. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC NONOVERLAPPING_SYM);;

let S2N_SVO_WS_SUB = prove
 (`!(a:int64) m (b:int64) n (ws:(int64#num)list).
     contained (a,m) (b,n) /\ ALL (nonoverlapping (b,n)) ws
     ==> ALL (nonoverlapping (a,m)) ws`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`ws:(int64#num)list`,`ws:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(b:int64),(n:num)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_SVO_NOV_SYM] THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_SVO_WS_FACT = prove
 (`!(sp:int64) nn (ws:(int64#num)list).
     ALL (nonoverlapping (word_sub sp (word(144 + nn)),144 + nn)) ws
     ==> ALL (nonoverlapping (word_sub (word_sub sp (word 144)) (word nn),nn))
             ws`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SVO_WS_SUB THEN
  MAP_EVERY EXISTS_TAC [`word_sub (sp:int64) (word(144 + nn))`;
                        `144 + nn`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 144)) (word nn) =
                word_sub sp (word(144 + nn))` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC);;

let S2N_SVO_CONT_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the regions apart from the window of the statement are apart from a
   window of m <= nn bytes below the frame of the function *)
let S2N_SVO_WS_FACT2 = prove
 (`!(sp:int64) nn m (ws:(int64#num)list).
     m <= nn /\ 144 + nn < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub sp (word(144 + nn)),144 + nn)) ws
     ==> ALL (nonoverlapping (word_sub (word_sub sp (word 144)) (word m),m))
             ws`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_SVO_WS_SUB THEN
  MAP_EVERY EXISTS_TAC [`word_sub (sp:int64) (word(144 + nn))`;
                        `144 + nn`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 144)) (word m) =
                word_sub sp (word(144 + m))` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MATCH_MP_TAC S2N_SVO_CONT_SUB THEN ASM_ARITH_TAC);;

(* a region inside a region that is apart from r is apart from r *)
let S2N_SVO_NOV_SUBFIELD = prove
 (`!(x:int64#num) (y:int64#num) (r:int64#num).
     contained x y /\ nonoverlapping y r ==> nonoverlapping x r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `y:int64#num` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[S2N_SVO_NOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_SVO_SP_RESTORE = prove
 (`!(x:int64) k. word_add (word_sub x (word k)) (word k) = x`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_SVO_GT = prove
 (`!m n:int64.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int64`; `n:int64`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int64` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int64` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int64` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int64)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int64)`,`x:int`) THEN SPEC_TAC(`ival(n:int64)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
   `!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;
let S2N_SVO_LE = prove
 (`!m n:int64.
     (val(word_sub m n) = 0 \/
      ~(ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival m <= ival n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m:int64`; `n:int64`] S2N_SVO_GT) THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN CONV_TAC TAUT);;

let S2N_SVO_HI31 = prove
 (`!a:int32. (&(val a) - &31:int = &(val(word_sub a (word 31))) /\
              ~(val(word_sub a (word 31)) = 0)) <=> 31 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 31:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;
let S2N_SVO_ZX8 = prove
 (`(!x:byte. val(word_zx x:int32) = val x) /\
   (!x:int16. val(word_zx x:int32) = val x) /\
   (!x:int32. val(word_zx x:int64) = val x) /\
   (!x:int16. val(word_zx x:int64) = val x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  ARITH_TAC);;
let S2N_SVO_HI31N = prove
 (`!a:int32. (&(val a) - &31:int = &(val(word_sub a (word 31))) /\
              ~(a = word 31)) <=> 31 < val a`,
  GEN_TAC THEN MP_TAC(SPEC `a:int32` S2N_SVO_HI31) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

let S2N_SVO_HI31B = prove
 (`!a:byte.
     (&(val a) - &31:int = &(val(word_sub (word_zx a:int32) (word 31))) /\
              ~((word_zx a:int32) = word 31)) <=> 31 < val a`,
  GEN_TAC THEN MP_TAC(SPEC `word_zx (a:byte):int32` S2N_SVO_HI31N) THEN
  REWRITE_TAC[S2N_SVO_ZX8]);;

let S2N_SVO_NOBIT31 = prove
 (`!k. k < 2 EXP 31 ==> ~bit 31 (word_zx (word k:int64):int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BIT_WORD_ZX; BIT_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `k DIV 2147483648 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ARITH_ODD]]);;

let S2N_SVO_SXTW2 = prove
 (`!k. k < 2 EXP 31
       ==> word_sxfrom 31 (word_subword (word k:int64) (0,32)):int64 = word k`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SXFROM; BIT_WORD_SUBWORD;
              BIT_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i <= 31` THENL
   [SUBGOAL_THEN `MIN 31 i = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `i < 32 /\ i < 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADD_CLAUSES]];
    SUBGOAL_THEN `MIN 31 i = 31` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `k DIV 2 EXP 31 = 0 /\ k DIV 2 EXP i = 0`
     (fun th -> REWRITE_TAC[th; ARITH_ODD; ADD_CLAUSES]) THEN
    CONJ_TAC THEN MATCH_MP_TAC DIV_LT THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 31` THEN
      ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]]);;

(* equality of a 64-bit word counter with a number below 2^64 *)
let S2N_SVO_WEQ = prove
 (`!(t:num) (c:int64) (k:num).
     t < 2 EXP 64 /\ val c + k < 2 EXP 64
     ==> ((word t:int64) = word_add c (word k) <=> t = val c + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add c (word k):int64 = word(val c + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  REWRITE_TAC[WORD_EQ; CONG; DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_SVO_GT0 = prove
 (`!m:int64. (~(m = word 0) /\
              (ival(word_sub m (word 0)) < &0 <=>
               ~(ival m - &0 = ival(word_sub m (word 0)))))
             <=> &0 < ival m`,
  GEN_TAC THEN REWRITE_TAC[WORD_SUB_0; INT_SUB_RZERO; GSYM IVAL_EQ_0] THEN
  INT_ARITH_TAC);;
let S2N_SVO_COND_TF = prove
 (`!p. (if p then true else false) <=> p`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SVO_IVAL_SMALL = prove
 (`!x:int64. val x < 2 EXP 63 ==> ival x = &(val x)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IVAL_EQ_VAL THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;
let S2N_SVO_IVAL_ADD = prove
 (`!c:int64 k. val c + k < 2 EXP 63
               ==> ival(word_add c (word k)) = &(val c + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add c (word k):int64 = word(val c + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  MP_TAC(ISPEC `word(val(c:int64) + k):int64` S2N_SVO_IVAL_SMALL) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(val(c:int64) + k) MOD 2 EXP 64 = val c + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SVO_VAL_ADD = prove
 (`!c:int64 k. val c + k < 2 EXP 64 ==> val(word_add c (word k)) = val c + k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add c (word k):int64 = word(val c + k)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;
let S2N_SVO_VAL_WORD32 = prove
 (`!a l:num. a + l < 2 EXP 32 ==> val(word(a + l):int32) = a + l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* the minimum of the payload and the data left (csel after cmp, signed) *)
let S2N_SVO_GT2 = prove
 (`!m n:int64.
     (~(m = n) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m:int64`; `n:int64`] S2N_SVO_GT) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;
let S2N_SVO_IVAL_PAY = prove
 (`!pay. pay < 65536
         ==> ival(word_zx(word_zx(word pay:int16):int32):int64) = &pay`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `word_zx(word_zx(word pay:int16):int32):int64`
           S2N_SVO_IVAL_SMALL) THEN
  REWRITE_TAC[S2N_SVO_ZX8] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
  SUBGOAL_THEN `pay MOD 2 EXP 16 = pay` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;
let S2N_SVO_IVAL_REM = prove
 (`!t c:int64. val c <= t /\ t < 2 EXP 63
               ==> ival(word_sub (word t:int64) c) = &(t - val c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word t:int64) c = word(t - val c)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
  MP_TAC(ISPEC `word(t - val(c:int64)):int64` S2N_SVO_IVAL_SMALL) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(t - val(c:int64)) MOD 2 EXP 64 = t - val c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_SVO_ZXPAY = prove
 (`!pay. pay < 65536
         ==> word_zx(word_zx(word pay:int16):int32):int64 = word pay`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_SVO_ZX8] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_64] THEN
  SUBGOAL_THEN `pay MOD 2 EXP 16 = pay` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(GSYM MOD_LT) THEN ASM_ARITH_TAC);;
let S2N_SVO_WSUB = prove
 (`!t c:int64. val c <= t ==> word_sub (word t:int64) c = word(t - val c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_SVO_IVAL_WORD = prove
 (`!n. n < 2 EXP 63 ==> ival(word n:int64) = &n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `word n:int64` S2N_SVO_IVAL_SMALL) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_SVO_PAY_BOUNDS = prove
 (`!(mfl:int16) (override:int32) e.
     ~(mfl = word 0) /\ ~(~(override = word 0) /\ val override <= e)
     ==> 0 < s2n_record_max_write_payload_gcc13_O2 mfl override e /\
         s2n_record_max_write_payload_gcc13_O2 mfl override e <= 16384`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_record_max_write_payload_gcc13_O2; GSYM VAL_EQ_0] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the bytes that a record adds, at most, are at least 22 (the header, the
   type and the tag of an AEAD record) *)
let S2N_SVO_EXTRA_GE = prove
 (`!htype:int32 v:byte. 22 <= s2n_record_max_write_extra_gcc13_O2 htype v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_max_write_extra_gcc13_O2] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* the value of a subtraction of a word *)
let S2N_SVO_VWSUB_A = prove
 (`!(a:int64) x. x <= val a ==> val(word_sub a (word x:int64)) = val a - x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `word x:int64`] VAL_WORD_SUB_CASES) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;
let S2N_SVO_VWSUB_A32 = prove
 (`!(a:int32) x. x <= val a ==> val(word_sub a (word x:int32)) = val a - x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int32`; `word x:int32`] VAL_WORD_SUB_CASES) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the room for the next record, from the result 0 of s2n_should_flush: the
   record of the rest of the data (at most mx bytes) and the bytes e that it
   adds fit after the write cursor ow + l *)
let S2N_SVO_ROOM_NEXT = prove
 (`!(osize:int32) (ow:num) (l:num) (cw:int64) (k:num) (tot:num) (mx:num)
    (e:num).
     ow + l <= val osize /\ val cw + k <= tot /\ tot < 2 EXP 63 /\ 22 <= e /\
     MIN mx (val(word_sub (word tot:int64) (word_add cw (word k)))) + e <=
     val(word_sub osize (word(ow + l):int32))
     ==> (ow + l) + MIN mx (tot - (val cw + k)) + 22 <= val osize`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(cw:int64) + k < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tot < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_add (cw:int64) (word k) = word(val cw + k)`
    ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word tot:int64) = tot` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`word tot:int64`; `val(cw:int64) + k`] S2N_SVO_VWSUB_A) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`osize:int32`; `ow + l`] S2N_SVO_VWSUB_A32) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `MIN`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = MIN mx (tot - (val(cw:int64) + k))` THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic tactics: the unfolding of the hypotheses, the calls, the values of  *)
(* the facts about states, the resolution of the program counter.            *)
(* ------------------------------------------------------------------------- *)

let S2N_SVO_STMT =
  S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SVO_HEAD name t =
  (match strip_comb t with (Const(n,_),_) -> n = name | _ -> false);;

let S2N_SVO_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; s2n_sendv_kept_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let pick nm = find (fun th -> S2N_SVO_HEAD nm (concl th)) ths in
    let unf d nm = REWRITE_RULE[d] (pick nm) in
    S2N_TLS_CONTRACTS_TAC (pick "tls_get_addr_contract") THEN
    LABEL_TAC "tsz" (unf s2n_sendv_total_size_contract2_gcc13_O2
                       "s2n_sendv_total_size_contract2_gcc13_O2") THEN
    LABEL_TAC "eds" (unf s2n_sendv_early_data_contract2_gcc13_O2
                       "s2n_sendv_early_data_contract2_gcc13_O2") THEN
    LABEL_TAC "mpl" (unf s2n_sendv_min_payload_contract_gcc13_O2
                       "s2n_sendv_min_payload_contract_gcc13_O2") THEN
    LABEL_TAC "psd" (unf s2n_sendv_psend_contract2_gcc13_O2
                       "s2n_sendv_psend_contract2_gcc13_O2") THEN
    MAP_EVERY ASSUME_TAC ths) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `LENGTH (iovs:(int64#int64)list) = n`));;

let S2N_SVO_LTH = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

(* the start of a path in a small frame, with the preserved registers *)
let S2N_SVO_START_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

(* the start of a path in the frame with the regions ws *)
let S2N_SVO_PRES_BIG =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x26_init" `X26` THEN
  ALLOC_PRESERVED_TAC "x27_init" `X27` THEN
  ALLOC_PRESERVED_TAC "x28_init" `X28`;;
let S2N_SVO_START_BIG =
  S2N_SVO_PRES_BIG THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_SVO_CS = S2N_CALCULATE_STACKTRACE_TAC S2N_SVO_EXEC;;

(* a call of an image function: the theorem th, the values of its variables
   (the term s stands for the state before the call), the state number k
   after the call *)
let S2N_SVO_SIM th = S2N_SUBROUTINE_SIM_TAC (S2N_SVO_LTH, S2N_SVO_EXEC, th);;

(* a call of a contract or a lemma of the assumptions, by its label *)
let S2N_SVO_CALL name ilist k =
  W(fun (asl,_) ->
    let th = snd(find (fun (l,_) -> l = name) asl) in
    S2N_SVO_SIM th ilist k);;

(* a call of a contract whose antecedent has facts about the regions ws (the
   regions of the callee's window and the image apart from them): the
   antecedent is proved first, the facts about ws from the assumptions once
   the lists are expanded and the others by the arithmetic of the regions
   (S2N_SUBROUTINE_SIM_TAC does the two in the other order, and gives up) *)
let S2N_SVO_CALL_ANT name ilist0 k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
  W(fun (asl,w) ->
    let cth = snd(find (fun (l,_) -> l = name) asl) in
    let value t =
      try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                            lhand(concl th) = t) asl)))
      with Failure _ -> t in
    let th2 = SPECL (map value ilist) cth in
    let ant = lhand(concl th2) in
    SUBGOAL_THEN ant ASSUME_TAC THENL
     [REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    S2N_SVO_SIM cth ilist0 k);;

(* the version byte of the connection: the variable actual before it is known
   to be that of TLS 1.3 (on the open paths), and then the byte 34 *)
let s2n_svo_actual = ref `actual:byte`;;

let S2N_SVO_IO k =
  S2N_SVO_SIM S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word 0:int32`; `rc:int32`; `wc:int32`; !s2n_svo_actual;
    `mode:int32`; `cpv:byte`; `spv:byte`; `pc:num`; `read X30 s`;
    `read SP s`] k;;

(* the fact read Wn sk = word_zx v from read Xn sk = v *)
let S2N_SVO_W k n =
  let sk = mk_var("s"^string_of_int k,`:armstate`) in
  let x = mk_comb(parse_term (Printf.sprintf "read X%d:armstate->int64" n),
                  sk)
  and w = mk_comb(parse_term (Printf.sprintf "read W%d:armstate->int32" n),
                  sk) in
  W(fun (asl,_) ->
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = x) asl))) in
    let tm = mk_eq(w,mk_comb(`word_zx:int64->int32`,v)) in
    SUBGOAL_THEN tm (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV
        (TRY_CONV WORD_REDUCE_CONV)) th)) THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[]; ALL_TAC]);;

(* the value v of the fact t = v among the assumptions *)
let S2N_SVO_VALUE asl t =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = t) asl)));;

let S2N_SVO_HI = prove
 (`!d e:int64. (val e <= val d /\ ~(d = e)) <=> val e < val d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC);;

(* resolve the program counter, a branch on a condition that the facts
   decide *)
let S2N_SVO_PCRES =
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; BIT_WORD_ZX;
             BIT_WORD_0; BIT_WORD_1; BIT_WORD; DIMINDEX_8; DIMINDEX_32;
             DIMINDEX_64; ARITH; WORD_ZX_0; VAL_WORD_0; S2N_WORD_HI_LEMMA;
             S2N_SVO_HI; S2N_SVO_GT; S2N_SVO_LE; S2N_SVO_HI31N;
             S2N_SVO_HI31B; S2N_SVO_ZX8; S2N_SVO_GT0; S2N_SVO_COND_TF;
             COND_ID];;

(* the end of a path in a small frame *)
let S2N_SVO_FINAL =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* the assumptions that the statement gives after the case splits *)
let S2N_SVO_USE ant =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = ant then
      MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]
    else failwith "S2N_SVO_USE");;
let S2N_SVO_RW tms = REWRITE_TAC(map ASSUME tms);;

(* the facts among the assumptions (by their statements), as hypotheses of
   an arithmetic goal *)
let S2N_SVO_USING tms tac =
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
     if concl th = t then MP_TAC th else
     failwith ("S2N_SVO_USING " ^ string_of_term t))) tms THEN tac;;

(* a handler of a call must leave only the goal of the program *)
let S2N_SVO_CHK name tac k = tac k THEN W(fun (asl,w) ->
  match w with
    Comb(Comb(Comb(Const("eventually",_),_),_),_) -> ALL_TAC
  | _ -> (Printf.printf "EXTRA GOAL after %s: %s\n%!" name
            (string_of_term w); ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* Frames with the regions ws: the subsumption of the frame of a path by the *)
(* frame of the statement, the calls of contracts with such frames.          *)
(* ------------------------------------------------------------------------- *)


let S2N_SVO_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_SVO_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_SVO_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;


(* a region in the free part of a buffer is contained in the buffer *)
let S2N_SVO_CONTAINED_TAIL = prove
 (`!(a:int64) m n. m <= n ==> contained (word_add a (word m),n - m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `m + i:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let S2N_SVO_SUBSUMED_LEAF_TAC =
  let mem_gen norm ctac =
    (if norm then CONV_TAC S2N_STACK_ADDR_CONV else ALL_TAC) THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN ctac in
  let mem_tac =
    mem_gen false (REWRITE_TAC[GSYM contained] THEN
                   (ALLOC_CONTAINED_TAC ORELSE
                    (MATCH_MP_TAC S2N_SVO_CONTAINED_TAIL THEN
                     FIRST_ASSUM ACCEPT_TAC))) ORELSE
    mem_gen true CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;
let S2N_SVO_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_SVO_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* the idempotence of a frame without regions in a MAP list: standard *)
let S2N_SVO_CONCRETE_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let th = prove(mk_eq(mk_binop seq_armstate tm tm,tm),
                 MAYCHANGE_IDEMPOT_TAC) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_SVO_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = (try S2N_SVO_FRAME_IDEMPOT_RULE f with Failure _ ->
             S2N_SVO_CONCRETE_IDEMPOT_RULE f) in
    ALL_TAC);;

(* the frame at the end of a path (up to the post) *)
let S2N_SVO_FRAME_TAC =
  S2N_SVO_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    W(fun (asl,w) ->
      let fsv = rand w in
      let f = rator(rator fsv) and sb = rand(rator fsv) in
      let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
      let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
      let t = rator(rator(concl tr_th)) in
      let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                          S2N_SVO_SUBSUMED_TAC idem_th) in
      CONJ_TAC THENL
       [ALL_TAC;
        ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]));;
let S2N_SVO_FINAL_BIG =
  S2N_SVO_FRAME_TAC THEN REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC WORD_RULE);;

let S2N_SVO_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_SVO_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* the call of a contract (or a lemma) whose frame has the regions ws, with
   the facts ths about the case rewritten into its theorem; the frame is
   rebased at the state after the call, and only then the cases of the
   postcondition are split (the rebase is done once, not once per case) *)
let S2N_SVO_MAPCALL2 name ilist0 k ths =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
  S2N_SVO_IDEMPOT_TAC THEN
  W(fun (asl,w) ->
    let cth = snd(find (fun (l,_) -> l = name) asl) in
    let value t =
      try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                            lhand(concl th) = t) asl)))
      with Failure _ -> t in
    let value t =
      let v = value t in
      try rhs(concl(REWRITE_CONV[S2N_SVO_SP_RESTORE] v))
      with Failure _ -> v in
    let th2 = SPECL (map value ilist) cth in
    let ant = lhand(concl th2) in
    SUBGOAL_THEN ant ASSUME_TAC THENL
     [REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      W(fun (_,w) ->
        Printf.printf "S2N_SVO_MAPCALL2 antecedent left: %s\n%!"
          (string_of_term w); ALL_TAC) THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE([MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
             MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
             MODIFIABLE_UPPER_SIMD_REGS] @ ths) (MP th2 (ASSUME ant)))) THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[S2N_SVO_SP_RESTORE] THEN
    W(fun (_,w) ->
      Printf.printf "S2N_SVO_MAPCALL2 precondition left: %s\n%!"
        (string_of_term w); ALL_TAC) THEN
    FAIL_TAC "S2N_SVO_MAPCALL2: precondition";
    ALL_TAC] THEN
  X_GEN_TAC sv' THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "svo_post") ASSUME_TAC) THEN
  S2N_SVO_REBASE_TAC sv sv' THEN
  ALLOC_CALL_UPDATE_TAC S2N_SVO_EXEC sv sv' THEN
  ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
  DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
  REMOVE_THEN "svo_post" STRIP_ASSUME_TAC;;


let S2N_SVO_MAPCALL name ilist k = S2N_SVO_MAPCALL2 name ilist k [];;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls of the function, for the run of the code.       *)
(* ------------------------------------------------------------------------- *)

(* the configuration pointer of the paths (a NULL configuration is a case) *)
let s2n_svo_cfg = ref `cfg:int64`;;

let S2N_SVO_QUIC k =
  let sv = mk_var("s"^string_of_int (k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `read (memory :> bytes8 (conn:int64)) s = word_zx(cfl:int32):byte`)
   ASSUME_TAC THENL
   [REWRITE_TAC[S2N_SVO_BYTES8_32] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SVO_SIM S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word_zx(cfl:int32):byte`; !s2n_svo_cfg; `fflags:byte`;
    `pc:num`; `read X30 s`] k;;

(* the arguments of a call of s2n_flush, in the order of the variables of its
   statement: the values of the facts about the call state (the term s stands
   for the state before the call), the contents of the flags cfl, the byte
   fflags of the configuration, the byte w, the cursors orc and owc, the
   pending bytes p, the counter wbo, the view cv1 of the record layer and the
   state mst of AWS-LC's region *)
let svo_flush_ilist cfl cfgt fflags w orc owc p wbo cv1 mst =
  [`conn:int64`; `blocked:int64`; cfl; cfgt; fflags; w; `odata:int64`;
   `osize:int32`; orc; owc; p; wbo; `sendf:int64`; `ctx:int64`; cv1;
   `mx:num`; `rcd:num->byte->byte list->byte list`;
   `nxt:num->byte->byte list->num`; `sa:int64`; `8`;
   `read (memory :> bytes((sa:int64),8)) s`;
   `read (memory :> bytes((io:int64),(iol:num))) s`;
   `override:int32`; `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`;
   `ip:int64`; `cp:int64`; `spp:int64`; `cpar:int64`; `cs:int64`; `ra:int64`;
   `cip:int64`; `flg:int32`; `cty:int32`; `fiv:byte`; `riv:byte`; `tag:byte`;
   `ivp:int64`; `ivb:byte list`; `keyp:int64`; `actx:int64`; `encf:int64`;
   `aal:num`; `akey:byte list`; mst; `ka:int64`; `kl:num`;
   `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`;
   `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
   `eloc:int64`; `mmf:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`; `io:int64`; `iol:num`; `outp:num->byte list`;
   `intr:num->num`];;

(* the facts that the call of s2n_flush needs about the record layer, from the
   hypotheses of the statement: the instance of the contract of s2n_record_
   writev for the content type of an alert, at the view cv1 *)
let S2N_SVO_FLUSH_HYP cv1 =
  W(fun (asl,_) ->
    let th = snd(find (fun (_,th) -> is_forall(concl th) &&
      can (find_term (fun t -> match t with
        Const("s2n_record_write_writev_contract2_gcc13_O2",_) -> true
      | _ -> false)) (concl th)) asl) in
    ASSUME_TAC(SPEC cv1 th));;

(* the first call of flush, with the view of the records of the connection
   joined from its pieces; afterwards the pointers client and server and the
   piece of the view that the call forgets *)
let S2N_SVO_VIEW_BACK =
  W(fun (asl,w) ->
    let s = rand w in
    let view_at s' = vsubst [s',`s:armstate`]
      `read (memory :> bytes(word_add conn (word 4),1748)) s` in
    let vf = snd(find (fun (_,th) ->
      let c = concl th in is_eq c && lhand c = view_at s) asl) in
    let cv = rand(concl vf) in
    let vp = snd(find (fun (_,th) ->
      let c = concl th in
      try fst(dest_const(fst(strip_comb c))) = "s2n_rwh_view_pointers" &&
          el 0 (snd(strip_comb c)) = cv
      with Failure _ -> false) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_RWH_VIEW_BACK (CONJ vp vf)));;

let S2N_SVO_FLUSH1 k =
  let sv = mk_var("s"^string_of_int (k-1),`:armstate`) in
  let cv1 = `s2n_sendv_view1_gcc13_O2 cv1a lwe cv1b` in
  MP_TAC(SPECL [`conn:int64`; `cv1a:num`; `lwe:int64`; `cv1b:num`; sv]
               S2N_SVO_VIEW1_JOIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; cv1; `cp:int64`; `spp:int64`; sv]
               S2N_RWH_VIEW_GHOST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_SVO_FLUSH_HYP cv1 THEN
  S2N_SVO_SIM S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (svo_flush_ilist `cfl:int32` !s2n_svo_cfg `fflags:byte`
     `read (memory :> bytes8(word_add conn
        (word s2n_connection__reader_warning_out))) s`
     `orc:int32` `owc:int32`
     `read (memory :> bytelist(word_add (odata:int64) (word(val(orc:int32))),
        val(owc:int32) - val(orc:int32))) s`
     `read (memory :> bytes64(word_add conn
        (word s2n_connection__wire_bytes_out))) s`
     cv1 `mst:num`) k THEN
  TRY(let sk = mk_var("s"^string_of_int k,`:armstate`) in
      S2N_SVO_VIEW_BACK THEN
      MP_TAC(SPECL [`conn:int64`; `cv1a:num`; `lwe:int64`; `cv1b:num`; sk]
                   S2N_SVO_VIEW1_PIECE_B) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC]);;

let S2N_SVO_MAXP k =
  S2N_SVO_SIM
    S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word_add (read SP s) (word 126):int64`; !s2n_svo_cfg;
    `mfl:int16`; `override:int32`; `htype:int32`; `word 34:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] k;;

(* the callee has a case: before the call, split on its conditions *)
let S2N_SVO_MAXP_NZ k =
  ASM_CASES_TAC `mfl:int16 = word 0` THENL
   [S2N_SVO_MAXP k;
    ASM_CASES_TAC `~(override:int32 = word 0) /\
                   val override <= s2n_record_max_write_extra_gcc13_O2
                                    htype (word 34)` THENL
     [S2N_SVO_MAXP k; S2N_SVO_MAXP k]];;

let S2N_SVO_TSZ k =
  S2N_SVO_CALL "tsz"
   [`offs:int64`; `word_add (read SP s) (word 128):int64`; `read X30 s`;
    `read SP s`] k;;

(* the fields of the connection that the contract needs, with the ghosts: the
   ones the statement gives (htype, mn, hs12) and the contents at the call *)
let S2N_SVO_EDS k =
  S2N_SVO_W (k-1) 1 THEN
  S2N_SVO_CALL "eds"
   [`conn:int64`; `read W1 s`;
    `read (memory :> bytes32 conn) s`;
    `read (memory :> bytes32 (word_add conn (word s2n_connection__mode))) s`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__early_data_state))) s`;
    `read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s`;
    `htype:int32`; `mn:int32`; `hs12:num`;
    `read X30 s`; `read SP s`] k;;

let S2N_SVO_MPL k =
  S2N_SVO_CALL "mpl"
   [`conn:int64`; `word_add (read SP s) (word 136):int64`; `read X30 s`;
    `read SP s`] k;;

let S2N_SVO_TIMER k =
  S2N_SVO_SIM S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`cfg:int64`; `word_add conn (word 104):int64`;
    `word_add (read SP s) (word 136):int64`; `clk:int64`; `cctx:int64`;
    `time0:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`;
    `cgf:int64`] k;;

(* ------------------------------------------------------------------------- *)
(* The run of the code: from the current state to a branch that the facts do *)
(* not decide, or to the return, or to the address s2n_svo_stop. The calls   *)
(* of the table subs (keyed by the entry addresses) are made, the calls of   *)
(* __tls_get_addr through the PLT and the ADRPs also.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_svo_stop = ref 0;;

let S2N_SVO_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SVO_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_SVO_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SVO_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if n = !s2n_svo_stop then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_SVO_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_SVO_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_SVO_SUBS =
  [layout "s2n_calculate_stacktrace",
   S2N_SVO_CHK "stacktrace" (fun k -> S2N_SVO_CS [`pc:num`; `read X30 s`] k);
   layout "s2n_connection_check_io_status",
   S2N_SVO_CHK "io" (fun k -> S2N_SVO_W (k-1) 1 THEN S2N_SVO_IO k);
   layout "s2n_connection_is_quic_enabled", S2N_SVO_CHK "quic" S2N_SVO_QUIC;
   layout "s2n_flush", S2N_SVO_CHK "flush1" S2N_SVO_FLUSH1;
   layout "s2n_record_max_write_payload_size",
   S2N_SVO_CHK "maxp" S2N_SVO_MAXP_NZ;
   layout "s2n_sendv_with_offset_total_size", S2N_SVO_CHK "tsz" S2N_SVO_TSZ;
   layout "s2n_early_data_validate_send", S2N_SVO_CHK "eds" S2N_SVO_EDS;
   layout "s2n_timer_elapsed", S2N_SVO_CHK "timer" S2N_SVO_TIMER];;

let S2N_SVO_RUN = S2N_SVO_RUN_TAC (S2N_SVO_EXEC, S2N_SVO_SUBS);;

(* run, resolving the branches by the facts, up to n times *)
let rec S2N_SVO_GO n =
  S2N_SVO_RUN THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let v = S2N_SVO_VALUE asl pct in
    if v = `returnaddress:int64` || n = 0 then ALL_TAC
    else S2N_SVO_PCRES THEN S2N_SVO_GO (n-1));;

(* run, resolving the branches by the facts or else by the case terms ts, in
   the order of the branches, until the return or the address s2n_svo_stop;
   with stop true the run ends quietly at a branch with no case term left *)
let rec S2N_SVO_GOS_GEN stop ts =
  S2N_SVO_RUN THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let v = S2N_SVO_VALUE asl pct in
    if v = `returnaddress:int64` then ALL_TAC
    else if (match v with
               Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),m))
                 when is_numeral m -> dest_small_numeral m = !s2n_svo_stop
             | _ -> false) then ALL_TAC
    else
      S2N_SVO_PCRES THEN
      W(fun (asl,w) ->
        let v' = S2N_SVO_VALUE asl pct in
        if is_cond v' then
          (match ts with
             t::rest -> ASM_CASES_TAC t THEN S2N_SVO_PCRES THEN
                        S2N_SVO_GOS_GEN stop rest
           | [] -> if stop then ALL_TAC else
                   (Printf.printf "S2N_SVO_GOS: no case term for %s\n%!"
                      (string_of_term v');
                    failwith "S2N_SVO_GOS: no case term"))
        else S2N_SVO_GOS_GEN stop ts));;
let S2N_SVO_GOS ts = S2N_SVO_GOS_GEN false ts;;

(* ------------------------------------------------------------------------- *)
(* The paths: the error paths with small frames, the first calls.           *)
(* ------------------------------------------------------------------------- *)


(* the small-frame paths: closed, quic, blocked = 0 *)
let t_open0 = `s2n_sendv_open_gcc13_O2 conn rc wc actual mode cpv spv`;;
(* the same, once the version byte is known to be that of TLS 1.3 *)
let t_open = `s2n_sendv_open_gcc13_O2 conn rc wc (word 34:byte) mode cpv spv`;;
let S2N_SVO_PATH n =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_SVO_START_TAC THEN S2N_SVO_GO n THEN S2N_SVO_FINAL;;
(* closed: not open *)
let S2N_SVO_CLOSED_TAC =
  W(fun _ -> s2n_svo_actual := `actual:byte`; ALL_TAC) THEN
  S2N_SVO_RW [mk_neg t_open0] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [S2N_SVO_PATH 3;
    SUBGOAL_THEN `~(s2n_io_status_gcc13_O2 (word 0) (~(rc:int32 = word 0))
                     (~(wc:int32 = word 0))
                     (s2n_connection_protocol_version_gcc13_O2 actual mode
                       cpv spv))` ASSUME_TAC THENL
     [UNDISCH_TAC
       `~s2n_sendv_open_gcc13_O2 conn rc wc actual mode cpv spv` THEN
      ASM_REWRITE_TAC[s2n_sendv_open_gcc13_O2]; ALL_TAC] THEN
    S2N_SVO_USE `~(conn:int64 = word 0)` THEN S2N_SVO_PATH 3];;

(* the contract of s2n_record_writev for an alert among the assumptions *)
let s2n_svo_has_const name th =
  can (find_term (fun t -> match t with
        Const(n,_) -> n = name | _ -> false)) (concl th);;
let s2n_svo_contract2_hyp asl =
  snd(find (fun (_,th) -> is_forall(concl th) &&
    s2n_svo_has_const "s2n_record_write_writev_contract2_gcc13_O2" th) asl);;

(* the equation of the largest payload (mx = ..., not an assumption: it would
   rewrite mx in the contracts) *)
let s2n_svo_mx_eq = ref TRUTH;;

(* the facts about the record layer that the contract gives: 0 < mx and mx <
   2^16, the length 8 of the sequence number (substituted), the fields of the
   crypto parameters *)
let S2N_SVO_CTX_TAC =
  W(fun (asl,_) ->
    let th = SPEC `0` (s2n_svo_contract2_hyp asl) in
    let ctxparts,_,_ = s2n_rwh_parts th in
    s2n_svo_mx_eq := find (fun th -> let c = concl th in
                             is_eq c && lhand c = `mx:num`) ctxparts;
    let asm,sub,_ = s2n_rwh_assume_all th in
    asm THEN sub);;

(* the fields of the crypto parameters (the sequence number at sa, the IV at
   ivp, the AEAD context pointer at keyp + 8) are apart from what the
   crypto parameters are apart from *)
let S2N_SVO_FIELD_FACTS =
  W(fun (asl,_) ->
    let cpar_reg r =
      (try fst(dest_pair r) = `cpar:int64` with Failure _ -> false) in
    let fields = filter_map (fun (_,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("contained",_),x),y) when cpar_reg y &&
          rand y = mk_small_numeral 952 -> Some(x,y,th)
      | _ -> None) asl in
    let novs = filter_map (fun (_,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("nonoverlapping",_),a),b) -> Some(a,b,th)
      | _ -> None) asl in
    let have c = exists (fun (_,th) -> concl th = c) asl in
    let nov x r = list_mk_icomb "nonoverlapping" [x;r] in
    let tacs = flat(map (fun (x,y,cth) ->
      filter_map (fun (a,b,nth) ->
        if aconv a y && not (aconv b y) then
          (if have (nov x b) then None else
           Some(ASSUME_TAC(MATCH_MP S2N_SVO_NOV_SUBFIELD (CONJ cth nth))))
        else if aconv b y && not (aconv a y) then
          (if have (nov x a) then None else
           Some(ASSUME_TAC(MATCH_MP S2N_SVO_NOV_SUBFIELD
            (CONJ cth (EQ_MP (ISPECL [a;b] S2N_SVO_NOV_SYM) nth)))))
        else None) novs) fields) in
    MAP_EVERY (fun tac -> tac) tacs);;

(* the open branch: conn <> 0, io status fine; split on cfg *)
let S2N_SVO_OPEN_PRE =
  W(fun _ -> s2n_svo_actual := `word 34:byte`; ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_sendv_open_gcc13_O2]) THEN
  S2N_SVO_USE `~(conn:int64 = word 0)` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `actual = word 34:byte`)) THEN
  S2N_SVO_CTX_TAC THEN S2N_SVO_FIELD_FACTS;;
let S2N_SVO_CFG0 =
  W(fun _ -> s2n_svo_cfg := `word 0:int64`; ALL_TAC) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `cfg:int64 = word 0`)) THEN
  REWRITE_TAC[];;
let S2N_SVO_CFGNZ =
  W(fun _ -> s2n_svo_cfg := `cfg:int64`; ALL_TAC) THEN
  S2N_SVO_RW [`~(cfg:int64 = word 0)`] THEN
  S2N_SVO_USE `~(cfg:int64 = word 0)`;;
let t_quic0 = `bit 2 (cfl:int32)`;;
let t_quic1 = `bit 2 (cfl:int32) \/ bit 1 (fflags:byte)`;;
(* the quic path, with the case term q *)
let S2N_SVO_QUIC_PATH q =
  W(fun _ -> s2n_svo_actual := `word 34:byte`; ALL_TAC) THEN
  S2N_SVO_RW [t_open; q] THEN S2N_SVO_PATH 4;;
(* blocked = 0: the first flush reports NULL *)
let S2N_SVO_BLK0_PATH q =
  W(fun _ -> s2n_svo_actual := `word 34:byte`; ALL_TAC) THEN
  S2N_SVO_RW [t_open; mk_neg q; `blocked:int64 = word 0`] THEN
  S2N_SVO_PATH 4;;
(* facts used by every path that calls flush: the stack pointer *)
let S2N_SVO_FLUSH_PURE =
  ASSUME_TAC(MATCH_MP S2N_SVO_OUT_NZ
              (ASSUME `aligned 16 (stackpointer:int64)`)) THEN
  SUBGOAL_THEN `val(stackpointer:int64) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  SUBGOAL_THEN `nn < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    UNDISCH_TAC `144 + nn <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `nn:num`] S2N_SVO_SP_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* the facts about the frame of the main path that the contracts of the
   callees need: the output address of total_size is not NULL, and the
   regions ws are apart from the window of the callees *)
let S2N_SVO_NZ_PURE =
  ASSUME_TAC(MATCH_MP S2N_SVO_OUT2_NZ
    (CONJ (ASSUME `144 + nn <= val(stackpointer:int64)`)
          (ASSUME `4272 <= nn`))) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `ALL (nonoverlapping (word_sub (stackpointer:int64)
                         (word(144 + nn)),144 + nn)) ws`
    then ASSUME_TAC(MATCH_MP S2N_SVO_WS_FACT th)
    else failwith "S2N_SVO_NZ_PURE") THEN
  SUBGOAL_THEN `144 + nn < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    UNDISCH_TAC `144 + nn <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `4096 <= nn` ASSUME_TAC THENL
   [UNDISCH_TAC `4272 <= nn` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `ALL (nonoverlapping (word_sub (stackpointer:int64)
                         (word(144 + nn)),144 + nn))
                    (s2n_sendv_data_gcc13_O2 iovs)`
    then ASSUME_TAC(MATCH_MP
      (SPECL [`stackpointer:int64`; `nn:num`; `4096`;
              `s2n_sendv_data_gcc13_O2 iovs`] S2N_SVO_WS_FACT2)
      (CONJ (ASSUME `4096 <= nn`) (CONJ (ASSUME `144 + nn < 2 EXP 64`) th)))
    else failwith "S2N_SVO_NZ_PURE: data") THEN
  (* the fields of the crypto parameters are apart from the regions ws, like
     the crypto parameters *)
  W(fun (asl,_) ->
    let cpws = snd(find (fun (_,th) ->
      concl th = list_mk_icomb "ALL"
        [mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                 mk_pair(`cpar:int64`,mk_small_numeral 952));
         `ws:(int64#num)list`])
      asl) in
    let conts = filter_map (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("contained",_),_),y)
          when (try fst(dest_pair y) = `cpar:int64` with Failure _ -> false)
          -> Some th
      | _ -> None) asl in
    MAP_EVERY (fun cth ->
      ASSUME_TAC(MATCH_MP S2N_SVO_WS_SUB (CONJ cth cpws))) conts);;

(* the facts that the call of s2n_flush needs, with the output stuffer that
   has a buffer and room for an alert *)
let S2N_SVO_B2_PURE =
  SUBGOAL_THEN `val(odata:int64) + 5 < 2 EXP 64` ASSUME_TAC THENL
   [S2N_SVO_USING [`24 <= val(osize:int32)`;
                   `val(odata:int64) + val(osize:int32) <= 2 EXP 64`]
      ARITH_TAC; ALL_TAC];;

let S2N_SVO_FIN_IF_DONE =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    if S2N_SVO_VALUE asl pct = `returnaddress:int64`
    then S2N_SVO_FINAL_BIG else ALL_TAC);;

let S2N_SVO_CFG0_BIG =
  W(fun _ -> s2n_svo_actual := `word 34:byte`; ALL_TAC) THEN
  S2N_SVO_RW [t_open; mk_neg t_quic0; mk_neg `blocked:int64 = word 0`] THEN
  S2N_SVO_START_BIG THEN S2N_SVO_GO 6 THEN S2N_SVO_FIN_IF_DONE;;

(* ------------------------------------------------------------------------- *)
(* The statements of the lemmas of the loop, generated as strings from the   *)
(* pieces that they share: the state of the loop (registers, the stack, the  *)
(* environment, the connection), the facts about the exit.                   *)
(* ------------------------------------------------------------------------- *)

let svo_sp = "(word_sub stackpointer (word 144))";;
let svo_slot k = if k = 0 then svo_sp
                 else Printf.sprintf "(word_add %s (word %d))" svo_sp k;;
let svo_tot = "(s2n_sendv_total_gcc13_O2 iovs - val offs)";;
let svo_mem64 a v = Printf.sprintf "read (memory :> bytes64 %s) s = %s" a v;;
let svo_mem32 a v = Printf.sprintf "read (memory :> bytes32 %s) s = %s" a v;;
let svo_mem16 a v = Printf.sprintf "read (memory :> bytes16 %s) s = %s" a v;;
let svo_mem8 a v = Printf.sprintf "read (memory :> bytes8 %s) s = %s" a v;;
let svo_conn off = Printf.sprintf "(word_add conn (word %d))" off;;
let svo_conj fs = String.concat " /\\ " fs;;

(* the saved registers in the frame of the function *)
let svo_saved_facts =
  [svo_mem64 (svo_slot 0) "x29_init"; svo_mem64 (svo_slot 8) "returnaddress";
   svo_mem64 (svo_slot 16) "x19_init"; svo_mem64 (svo_slot 24) "x20_init";
   svo_mem64 (svo_slot 32) "x21_init"; svo_mem64 (svo_slot 40) "x22_init";
   svo_mem64 (svo_slot 48) "x23_init"; svo_mem64 (svo_slot 56) "x24_init";
   svo_mem64 (svo_slot 64) "x25_init"; svo_mem64 (svo_slot 72) "x26_init";
   svo_mem64 (svo_slot 80) "x27_init"; svo_mem64 (svo_slot 88) "x28_init"];;

(* the facts about the record layer that nothing in the function changes (the
   regions of the callees that write are apart from them): the fields of the
   connection, the crypto parameters, the cipher suite, the record
   algorithm and the cipher, the null cipher and the GOT slots of the
   record layer *)
let svo_rl_facts =
  [svo_mem32 "conn" "cfl";
   svo_mem32 "(word_add cfg (word 500))" "override";
   svo_mem16 (svo_conn 2064) "mfl"; svo_mem32 (svo_conn 2028) "htype";
   svo_mem32 (svo_conn 92) "mode"; svo_mem8 (svo_conn 162) "spv";
   svo_mem64 (svo_conn 168) "ip"; svo_mem64 (svo_conn 576) "cp";
   svo_mem64 (svo_conn 584) "spp";
   svo_mem64 "cpar" "cs"; svo_mem64 "(word_add cs (word 48))" "ra";
   svo_mem64 "ra" "cip";
   svo_mem32 "(word_add ra (word 8))" "word 0";
   svo_mem32 "(word_add ra (word 12))" "flg";
   svo_mem64 "(word(pc + got_s2n_null_cipher))"
     "word(pc + data_s2n_null_cipher)";
   svo_mem32 "(word(pc + data_s2n_null_cipher))" "word 0";
   svo_mem64 "(word_add (word(pc + data_s2n_null_cipher)) (word 16))"
     "word(pc + s2n_stream_cipher_null_endecrypt)";
   svo_mem64 "(word(pc + got_s2n_unknown_protocol_version))"
     "word(pc + data_s2n_unknown_protocol_version)";
   svo_mem8 "(word(pc + data_s2n_unknown_protocol_version))" "word 0";
   svo_mem32 "cip" "cty";
   svo_mem8 "(word_add cip (word 8))" "fiv";
   svo_mem8 "(word_add cip (word 9))" "riv";
   svo_mem8 "(word_add cip (word 10))" "tag";
   svo_mem64 "(word_add cip (word 24))" "encf";
   "read (memory :> bytelist(ivp,12)) s = ivb";
   svo_mem64 "(word_add keyp (word 8))" "actx";
   svo_mem64 "(word(pc + got_EVP_AEAD_CTX_seal))" "slf"];;

(* facts about the memory of the environment that no callee changes *)
let svo_env_facts =
  ["read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga";
   "read (memory :> bytes64(word(pc + got_errno_location))) s = errf";
   "read (memory :> bytes64(word(pc + got_memmove))) s = mmf";
   "read (memory :> bytes64(word(pc + got_clock_gettime))) s = cgf";
   "read (memory :> bytes8" ^
   "(word(pc + data_s_s2n_stack_traces_enabled))) s = word 0";
   "read (memory :> bytes(ea,el)) s = ev";
   "read (memory :> bytes(bufs,16 * LENGTH iovs)) s = " ^
   "s2n_sendv_words_gcc13_O2 iovs";
   svo_mem64 (svo_conn 8) "cfg";
   svo_mem64 (svo_conn 48) "sendf"; svo_mem64 (svo_conn 64) "ctx";
   svo_mem64 (svo_conn 1752) "odata"; svo_mem32 (svo_conn 1760) "osize";
   svo_mem8 (svo_conn 163) "word 34";
   svo_mem32 (svo_conn 2068) "rth";
   "read (memory :> bytes (word_add conn (word 2112),2168)) s = v3"] @
  svo_rl_facts;;

(* the state of AWS-LC's region, and the fact about it that the contracts of
   s2n_record_writev need *)
let svo_mst_fact mst = "read (memory :> bytes(ka,kl)) s = " ^ mst;;
let svo_aead_fact mst =
  "(~(cip:int64 = word(pc + data_s2n_null_cipher)) ==> " ^
  "(aeadv:num->int64->(num#byte list)option) " ^ mst ^ " (actx:int64) = " ^
  "SOME((aal:num),(akey:byte list)))";;

(* the registers common to the loop and its tail, and the locals *)
let svo_loop_regs ~cw ~dw ~aw =
  ["read X19 s = word " ^ svo_tot; "read X20 s = blocked";
   "read X21 s = bufs"; "read X22 s = word(LENGTH iovs)";
   "read X23 s = offs"; "read X24 s = " ^ dw; "read X25 s = x25v";
   "read X26 s = x26v"; "read X28 s = conn";
   "read X29 s = " ^ svo_sp; "read SP s = " ^ svo_sp;
   Printf.sprintf "read (memory :> bytes16 %s) s = word mx" (svo_slot 126);
   svo_mem64 (svo_slot 128) ("word " ^ svo_tot);
   svo_mem64 (svo_slot 104) (Printf.sprintf "word_add %s (word 136)" svo_sp)];;
let svo_loop_regs0 ~cw ~dw ~aw =
  let l = svo_loop_regs ~cw ~dw ~aw in
  fst(chop_list (length l - 1) l);;

(* the state of the connection: the counters, the cursors, the views of the
   records and the pieces of them *)
let svo_conn_facts ~cw ~aw ~lw ~orc ~owc ~v1a ~v1b ~v2a ~v2b =
  [svo_mem64 (svo_conn 1800) cw; svo_mem64 (svo_conn 2080) aw;
   svo_mem64 (svo_conn 112) lw;
   svo_mem32 (svo_conn 1776) orc; svo_mem32 (svo_conn 1780) owc;
   "read (memory :> bytes(word_add conn (word 4),1748)) s = " ^
   Printf.sprintf "s2n_sendv_view1_gcc13_O2 (%s) (%s) (%s)" v1a lw v1b;
   "read (memory :> bytes(word_add conn (word 1912),192)) s = " ^
   Printf.sprintf "s2n_sendv_view2_gcc13_O2 (%s) (%s) (%s)" v2a aw v2b;
   Printf.sprintf "read (memory :> bytes(word_add conn (word 4),108)) s = %s"
     v1a;
   Printf.sprintf
     "read (memory :> bytes(word_add conn (word 1912),168)) s = %s" v2a;
   Printf.sprintf
     "read (memory :> bytes(word_add conn (word 2088),16)) s = %s" v2b];;

let svo_post_preserved =
  ["read SP s = stackpointer"; "read X29 s = x29_init";
   "read X19 s = x19_init"; "read X20 s = x20_init"; "read X21 s = x21_init";
   "read X22 s = x22_init"; "read X23 s = x23_init"; "read X24 s = x24_init";
   "read X25 s = x25_init"; "read X26 s = x26_init"; "read X27 s = x27_init";
   "read X28 s = x28_init"];;

(* the outcomes at the return: failure, success, partial progress *)
let svo_exit_post =
  "read PC s = returnaddress /\\ " ^
  "(read X0 s = word 0xffffffffffffffff \\/ " ^
  "read X0 s = word " ^ svo_tot ^ " /\\ " ^
  svo_mem64 (svo_conn 1800) "word 0" ^ " /\\ " ^
  "read (memory :> bytes32 blocked) s = word 0 \\/ " ^
  "(?r d. &0 < ival r /\\ ival r <= ival d /\\ ival d <= &" ^ svo_tot ^
  " /\\ read X0 s = r /\\ " ^
  svo_mem64 (svo_conn 1800) "word_sub d r" ^ " /\\ " ^
  "read (memory :> bytes32 blocked) s = word 2 /\\ " ^
  "read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s = " ^
  "word S2N_ERR_IO_BLOCKED)) /\\ " ^ svo_conj svo_post_preserved;;

(* the program counters: the loop head, the tail of the iteration, the merge
   point after the choice of the length, the loop entry *)
let svo_head_pc = 544188 and svo_it_pc = 544272 and svo_mp_pc = 544220
and svo_tc_pc = 544168;;

let svo_ghost_decl =
  "!(cw:int64) (dw:int64) (aw:int64) (lw:int64) (orcl:int32) (owcl:int32) \
   (v1a:num) (v1b:num) (v2a:num) (v2b:num) (v3:num) (ln:num) (ms:num) \
   (x25v:int64) (x26v:int64)";;
let svo_tot_n = "(s2n_sendv_total_gcc13_O2 iovs - val offs)";;

(* the pure facts about the record layer of every lemma: the pointers client
   and server in the view of the connection, the AEAD context *)
let svo_rl_pure =
  svo_conj
   ["s2n_rwh_view_pointers (s2n_sendv_view1_gcc13_O2 v1a lw v1b) cp spp";
    svo_aead_fact "ms"];;

(* the state of an iteration at the pc pcv, with the length ln in X27 *)
let svo_pre_at pcv =
  "aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\ " ^
  Printf.sprintf "read PC s = word(pc + %d) /\\ read X27 s = word ln /\\ "
    pcv ^
  svo_conj (svo_loop_regs ~cw:"cw" ~dw:"dw" ~aw:"aw" @ svo_saved_facts @
            svo_env_facts @
            svo_conn_facts ~cw:"cw" ~aw:"aw" ~lw:"lw" ~orc:"orcl" ~owc:"owcl"
              ~v1a:"v1a" ~v1b:"v1b" ~v2a:"v2a" ~v2b:"v2b" @
            [svo_mst_fact "ms"]);;

(* the state at the loop head, with the ghosts of the next round; with or
   without the program loaded (the call tactic takes it for the old state) *)
let svo_head_facts_gen abl ~cw ~dw ~aw ~orc ~owc ~mst =
  Printf.sprintf "read PC s = word(pc + %d) /\\ read X0 s = %s /\\ "
    svo_head_pc cw ^
  (if abl then
     "aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\ "
   else "") ^
  svo_conj (svo_loop_regs ~cw ~dw ~aw @ svo_saved_facts @ svo_env_facts @
            svo_conn_facts ~cw ~aw ~lw:"lw" ~orc ~owc ~v1a:"v1a" ~v1b:"v1b"
              ~v2a:"v2a" ~v2b:"v2b" @
            [svo_mst_fact mst]);;

let svo_it_pure =
  svo_conj
   ["vw v1a v1b v2a v2b v3";
    "val orcl <= val owcl /\\ val owcl <= val osize";
    "0 < ln /\\ ln <= mx /\\ 0 < mx /\\ mx <= 16384";
    "val cw + ln <= " ^ svo_tot; "val dw <= val cw";
    "s2n_sendv_total_valid_gcc13_O2 bufs iovs offs";
    "val owcl + ln + 22 <= val osize"; svo_rl_pure];;

(* the tail of the iteration: exit, or the head of the next round *)
let svo_it_loopback abl =
  "?(k:num) (l:num) (fl:bool) (mst2:num). 0 < k /\\ k <= ln /\\ " ^
  "val owcl + l <= val osize /\\ val cw + k < " ^ svo_tot ^ " /\\ " ^
  svo_aead_fact "mst2" ^ " /\\ " ^
  "(if fl then 0 else val owcl + l) + " ^
  "MIN mx (" ^ svo_tot_n ^ " - (val cw + k)) + 22 <= val osize /\\ " ^
  svo_head_facts_gen abl ~cw:"word_add cw (word k)"
    ~dw:"(if fl then word_add cw (word k) else dw)"
    ~aw:"word_add aw (word k)"
    ~orc:"(if fl then word 0 else orcl)"
    ~owc:"(if fl then word 0 else word(val owcl + l))"
    ~mst:"mst2";;
let svo_it_stmt abl =
  svo_ghost_decl ^ ". " ^ svo_it_pure ^ " ==> ensures arm (\\s. " ^
  svo_pre_at svo_it_pc ^ ") (\\s. (" ^ svo_exit_post ^ ") \\/ (" ^
  svo_it_loopback abl ^ ")) (C:armstate->armstate->bool)";;
let svo_it_tm = parse_term (svo_it_stmt true);;
let svo_it2_tm = parse_term (svo_it_stmt false);;

(* the merge point after the choice of the length: the induction on the data
   left, measured by the hypothesis on the left of the conjunction *)
let svo_mp_stmt =
  svo_ghost_decl ^ ". (" ^ svo_tot_n ^ " - val cw <= SUC m /\\ " ^
  svo_it_pure ^ ") ==> ensures arm (\\s. " ^ svo_pre_at svo_mp_pc ^
  ") (\\s. " ^ svo_exit_post ^ ") (C:armstate->armstate->bool)";;
let svo_mp_tm = parse_term svo_mp_stmt;;

(* the loop head *)
let svo_lh_ghost_decl =
  "!(cw:int64) (dw:int64) (aw:int64) (lw:int64) (orcl:int32) (owcl:int32) \
   (v1a:num) (v1b:num) (v2a:num) (v2b:num) (v3:num) (ms:num) \
   (x25v:int64) (x26v:int64)";;
let svo_lh_pure =
  svo_conj
   ["vw v1a v1b v2a v2b v3";
    "val orcl <= val owcl /\\ val owcl <= val osize";
    "0 < mx /\\ mx <= 16384";
    "val cw < " ^ svo_tot_n; "val dw <= val cw";
    "s2n_sendv_total_valid_gcc13_O2 bufs iovs offs";
    "val owcl + MIN mx (" ^ svo_tot_n ^ " - val cw) + 22 <= val osize";
    svo_rl_pure];;
let svo_lh_stmt =
  "!(m:num). " ^ svo_lh_ghost_decl ^ ". (" ^ svo_tot_n ^
  " - val cw <= m /\\ " ^ svo_lh_pure ^ ") ==> ensures arm (\\s. " ^
  svo_head_facts_gen true ~cw:"cw" ~dw:"dw" ~aw:"aw" ~orc:"orcl"
    ~owc:"owcl" ~mst:"ms" ^ ") (\\s. " ^ svo_exit_post ^
  ") (C:armstate->armstate->bool)";;
let svo_lh_tm = parse_term svo_lh_stmt;;

(* the loop entry: nothing to send, or the loop head *)
let svo_tc_pre =
  "aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\ " ^
  Printf.sprintf "read PC s = word(pc + %d) /\\ " svo_tc_pc ^
  svo_conj (svo_loop_regs0 ~cw:"cw" ~dw:"dw" ~aw:"aw" @ svo_saved_facts @
            svo_env_facts @
            svo_conn_facts ~cw:"cw" ~aw:"aw" ~lw:"lw" ~orc:"orcl" ~owc:"owcl"
              ~v1a:"v1a" ~v1b:"v1b" ~v2a:"v2a" ~v2b:"v2b" @
            [svo_mst_fact "ms"]);;
let svo_tc_pure =
  svo_conj
   ["vw v1a v1b v2a v2b v3";
    "val orcl <= val owcl /\\ val owcl <= val osize";
    "0 < mx /\\ mx <= 16384";
    "val cw <= " ^ svo_tot_n; "val dw <= val cw";
    "s2n_sendv_total_valid_gcc13_O2 bufs iovs offs";
    "val owcl + MIN mx (" ^ svo_tot_n ^ " - val cw) + 22 <= val osize";
    svo_rl_pure];;
let svo_tc_stmt =
  svo_lh_ghost_decl ^ ". " ^ svo_tc_pure ^ " ==> ensures arm (\\s. " ^
  svo_tc_pre ^ ") (\\s. " ^ svo_exit_post ^ ") (C:armstate->armstate->bool)";;
let svo_tc_tm = parse_term svo_tc_stmt;;

(* the frame of a lemma of the loop that calls no function with the regions
   ws: the frame of the statement without them *)
let svo_seq_leaves tm =
  let rec go tm = match tm with
      Comb(Comb(Const(",,",_),a),b) -> a :: go b
    | _ -> [tm] in go tm;;
let svo_seq_build l =
  let rec go l = match l with
      [a] -> a
    | a::t -> mk_binop seq_armstate a (go t)
    | [] -> failwith "svo_seq_build" in go l;;
let svo_frame_concrete f =
  let l = svo_seq_leaves f in
  svo_seq_build (fst(chop_list (length l - 1) l));;

(* the frame of the main goal, kept for the lemmas declared inside others *)
let s2n_svo_main_frame = ref `T`;;

(* a lemma of the proof: the statement stm_tm, with the frame placeholder C
   replaced by the frame of the statement (concrete: without the regions),
   proved by tac and kept in the assumptions with the label name *)
let S2N_SVO_LEMMA name stm_tm ~concrete tac =
  W(fun (asl,w) ->
    let f = (match w with
               Comb(Comb(Comb(Comb(Const("ensures",_),_),_),_),f) ->
                 s2n_svo_main_frame := f; f
             | _ -> !s2n_svo_main_frame) in
    let f' = if concrete then svo_frame_concrete f else f in
    let stm = vsubst [f',`C:armstate->armstate->bool`] stm_tm in
    SUBGOAL_THEN stm (LABEL_TAC name) THENL [tac; ALL_TAC]);;


(* ----------------------------------------------------------------------- *)
(* The corollary of the spec of s2n_should_flush used by the loop.         *)
(* ----------------------------------------------------------------------- *)

(* corollary of the spec of s2n_should_flush: the outcome 1, or 0 with the
   room for the record of the rest of the data (the connection has a buffer),
   and the union frame (the TLS block is written in some cases) *)
let S2N_SVO_SF_COR =
  let th0 = S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,_ = strip_forall (concl th0) in
  let th = SPEC_ALL th0 in
  let hyps,ens = dest_imp (concl th) in
  let hd,args = strip_comb ens in
  let arm = el 0 args and pre = el 1 args and post = el 2 args
  and frame = el 3 args in
  let post' = `\s. read PC s = returnaddress /\
                   (read X0 s = word 1 \/
                    read X0 s = word 0 /\
                    MIN (s2n_record_max_write_payload_gcc13_O2 (mfl:int16)
                           (override:int32)
                           (s2n_record_max_write_extra_gcc13_O2
                             (htype:int32) (version:byte)))
                        (val(word_sub (len:int64) (consumed:int64))) +
                    s2n_record_max_write_extra_gcc13_O2 htype version <=
                    val(word_sub (osize:int32) (owc:int32)))` in
  let frame' = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X18] ,,
                MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),
                                           144);
                           memory :> bytes(tlsb,libs2n_tls_size)]` in
  let ens' = list_mk_comb(hd,[arm;pre;post';frame']) in
  GENL vs (prove(mk_imp(mk_conj(hyps,`~(odata:int64 = word 0)`),ens'),
    DISCH_THEN(fun th2 ->
      let h1,h2 = CONJ_PAIR th2 in ASSUME_TAC h2 THEN
      MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
      CONJ_TAC THENL
       [COND_CASES_TAC THEN
         REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
         SUBSUMED_MAYCHANGE_TAC; ALL_TAC] THEN
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN
      CONJ_TAC THENL
       [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
         [REWRITE_TAC[]; ALL_TAC] THEN
        DISJ2_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_neg(concl th) && can (find_term (fun t ->
            t = `s2n_should_flush_gcc13_O2`)) (concl th))) THEN
        REWRITE_TAC[s2n_should_flush_gcc13_O2] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          concl th = `~(odata:int64 = word 0)`)) THEN
        REWRITE_TAC[DE_MORGAN_THM; NOT_LT] THEN
        CONV_TAC TAUT;
        ACCEPT_TAC (MP th h1)])));;


(* ----------------------------------------------------------------------- *)
(* The tail of an iteration (after the post-handshake messages).           *)
(* ----------------------------------------------------------------------- *)

(* ---- the proof of the tail IT ---- *)
let svo_find_hv cname (asl,_) =
  snd(find (fun (_,th) -> let c = concl th in is_forall c &&
    can (find_term (fun t -> match t with Const(n,_) -> n = cname
                                        | _ -> false)) c) asl);;

(* the contracts for the view of the tail, as assumptions: wvl is the
   unfolded contract of s2n_record_writev for the view (v1a, lw, v1b), and
   the contract for an alert at the same view (for the call of s2n_flush) *)
let S2N_SVO_HV_TAC =
  W(fun (asl,_) ->
    let cv1 = `s2n_sendv_view1_gcc13_O2 v1a lw v1b` in
    let mvh = snd(find (fun (_,th) -> is_forall(concl th) &&
      s2n_svo_has_const "s2n_sendv_writev_contract2_gcc13_O2" th) asl) in
    let th = REWRITE_RULE[s2n_sendv_writev_contract2_gcc13_O2]
               (SPEC cv1 mvh) in
    LABEL_TAC "wvl" (CONJUNCT2(CONJUNCT2 th)) THEN
    S2N_SVO_FLUSH_HYP cv1);;

let S2N_SVO_IT_INTRO =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_SVO_HV_TAC;;

let S2N_SVO_TOT_FACTS =
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th)
      else failwith "no") THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 64`
    ASSUME_TAC THENL
   [S2N_SVO_USING
      [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`]
      ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(cw:int64) + k <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
    ASSUME_TAC THENL
   [S2N_SVO_USING [`k <= ln`;
      `val(cw:int64) + ln <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
      ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(cw:int64) + k < 2 EXP 63` ASSUME_TAC THENL
   [S2N_SVO_USING
      [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`;
       `val(cw:int64) + k <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
      ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(cw:int64) + k < 2 EXP 64` ASSUME_TAC THENL
   [S2N_SVO_USING [`val(cw:int64) + k < 2 EXP 63`] ARITH_TAC; ALL_TAC];;

(* the case split on the end of the data after an iteration: the word
   equation of the loop test holds, or does not *)
let S2N_SVO_TOT_CASES eqtac neqtac =
  S2N_SVO_TOT_FACTS THEN
  MP_TAC(SPECL [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
                `cw:int64`; `k:num`] S2N_SVO_WEQ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun weq ->
    ASM_CASES_TAC `val(cw:int64) + k =
                   s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)` THENL
     [SUBGOAL_THEN
        `word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64 =
         word_add cw (word k)` ASSUME_TAC THENL
       [REWRITE_TAC[weq] THEN
        S2N_SVO_USING [`val(cw:int64) + k =
                        s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
          ARITH_TAC; ALL_TAC] THEN eqtac;
      SUBGOAL_THEN
        `~(word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64 =
           word_add cw (word k))` ASSUME_TAC THENL
       [REWRITE_TAC[weq] THEN
        S2N_SVO_USING [`~(val(cw:int64) + k =
                          s2n_sendv_total_gcc13_O2 iovs - val(offs:int64))`]
          ARITH_TAC; ALL_TAC] THEN neqtac]);;

(* the outcome n of the exit post: 1 failure, 2 success *)
let S2N_SVO_EXIT_TAC n =
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  (if n = 1 then TRY DISJ1_TAC
   else if n = 2 then TRY(DISJ2_TAC THEN DISJ1_TAC)
   else TRY(DISJ2_TAC THEN DISJ2_TAC)) THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE);;

(* the partial progress exit: r = x24 (dw), d = the counter *)
let S2N_SVO_PARTIAL_TAC =
  S2N_SVO_TOT_FACTS THEN
  SUBGOAL_THEN `ival(word_add (cw:int64) (word k)) = &(val cw + k)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(dw:int64) = &(val dw)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_SMALL THEN
    S2N_SVO_USING [`val(dw:int64) <= val(cw:int64)`;
                   `val(cw:int64) + k < 2 EXP 63`] ARITH_TAC; ALL_TAC] THEN
  S2N_SVO_FRAME_TAC THEN
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  TRY(DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `dw:int64` THEN
      EXISTS_TAC `word_add cw (word k):int64` THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) THEN
  TRY(REWRITE_TAC[INT_OF_NUM_LE] THEN
      FIRST [S2N_SVO_USING [`val(dw:int64) <= val(cw:int64)`] ARITH_TAC;
             S2N_SVO_USING
              [`val(cw:int64) + k <=
                s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`] ARITH_TAC]);;

let S2N_SVO_FAIL_TAC = S2N_SVO_FRAME_TAC THEN S2N_SVO_EXIT_TAC 1;;
let S2N_SVO_SUCC_TAC = S2N_SVO_FRAME_TAC THEN S2N_SVO_EXIT_TAC 2;;

(* ---- the proof of the tail IT, from the start ---- *)
let S2N_SVO_EXIT_DISPATCH =
  W(fun (asl,w) ->
    let gt = exists (fun (_,th) -> concl th = `&0 < ival(dw:int64)`) asl
    and eb = exists (fun (_,th) ->
               let c = concl th in
               is_eq c && rand c = `word 201326592:int32`) asl in
    if gt && eb then S2N_SVO_PARTIAL_TAC else S2N_SVO_FAIL_TAC);;

(* the facts before the call of s2n_record_writev *)
let S2N_SVO_IT_W3 =
  SUBGOAL_THEN `read W3 s8 = word(LENGTH(iovs:(int64#int64)list)):int32`
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN
    (SUBGOAL_THEN `LENGTH(iovs:(int64#int64)list) < 2 EXP 64` MP_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP MOD_LT th]) THEN
     REWRITE_TAC[WORD_MOD_SIZE; DIMINDEX_32]);
    ALL_TAC] THEN
  SUBGOAL_THEN `read (W1 :> bottom_16 :> bottom_8) s8 = word 23:byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `read X4 s8 = word(val(offs:int64) + val(cw:int64)):int64`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(val(offs:int64) + val(cw:int64)) + ln <=
                s2n_sendv_total_gcc13_O2 iovs` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th)
      else failwith "no") THEN
    S2N_SVO_USING
     [`val(cw:int64) + ln <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
     ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(iovs:(int64#int64)list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(val(offs:int64) + val(cw:int64)) + ln <=
                 s2n_sendv_total_gcc13_O2 iovs` THEN
    ASM_REWRITE_TAC[s2n_sendv_total_gcc13_O2] THEN
    UNDISCH_TAC `0 < ln` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bufs:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th))
      else failwith "no") THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(owcl:int32) + MIN ln mx +
                (if cip:int64 = word(pc + data_s2n_null_cipher)
                 then 5 else 22) <= val(osize:int32)` ASSUME_TAC THENL
   [COND_CASES_TAC THEN
    S2N_SVO_USING [`val(owcl:int32) + ln + 22 <= val(osize:int32)`;
                   `ln <= mx`] ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(odata:int64) + val(owcl:int32) + 5 < 2 EXP 64`
    ASSUME_TAC THENL
   [S2N_SVO_USING [`val(owcl:int32) + ln + 22 <= val(osize:int32)`;
                   `0 < ln`;
                   `val(odata:int64) + val(osize:int32) <= 2 EXP 64`]
      ARITH_TAC; ALL_TAC];;

(* ---- the proof of the tail IT ---- *)
let S2N_SVO_SPLIT_RHS =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_cond (rand c) &&
       free_in `eloc:int64` (fst(dest_cond (rand c))) then
      let (b,_) = dest_cond (rand c) in
      ASM_CASES_TAC b THENL
       [ASSUME_TAC(REWRITE_RULE[ASSUME b] th);
        ASSUME_TAC(REWRITE_RULE[ASSUME (mk_neg b)] th)]
    else failwith "S2N_SVO_SPLIT_RHS");;

(* the state of AWS-LC's region at the end of a path *)
let S2N_SVO_MST2 =
  W(fun (asl,w) ->
    let sv = hd(filter (fun v -> type_of v = `:armstate`) (frees w)) in
    let tm = vsubst [sv,`s:armstate`] `read (memory :> bytes(ka,kl)) s` in
    EXISTS_TAC (S2N_SVO_VALUE asl tm));;

let S2N_SVO_LOOPBACK_TAC fl =
  S2N_SVO_FRAME_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `k:num` THEN EXISTS_TAC `l:num` THEN
  EXISTS_TAC fl THEN S2N_SVO_MST2 THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(S2N_SVO_USING
   [`val(cw:int64) + k <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
    `~(val(cw:int64) + k = s2n_sendv_total_gcc13_O2 iovs - val(offs:int64))`]
   ARITH_TAC) THEN
  TRY(S2N_SVO_USING [`22 + mx <= val(osize:int32)`] ARITH_TAC);;

(* the end of the data test after the iteration (at the cmp, x19 with the
   counter): exit with success, or loop back with the flag fl *)
let S2N_SVO_IT_END fl =
  S2N_SVO_TOT_CASES
    (S2N_SVO_PCRES THEN S2N_SVO_GOS [] THEN S2N_SVO_SUCC_TAC)
    (S2N_SVO_PCRES THEN S2N_SVO_LOOPBACK_TAC fl);;

(* the flush after the iteration: PC 544348 with X0 = 1 *)
let S2N_SVO_IT_FLUSH =
  ARM_STEPS_TAC S2N_SVO_EXEC [22] THEN S2N_SVO_PCRES THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (23--25) THEN
  SUBGOAL_THEN `val(word(val(owcl:int32) + l):int32) = val owcl + l`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_SVO_USING [`val(owcl:int32) + l <= val(osize:int32)`] ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(orcl:int32) <= val(word(val(owcl:int32) + l):int32) /\
                val(word(val(owcl:int32) + l):int32) <= val(osize:int32)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `val(word(val(owcl:int32) + l):int32) = val owcl + l`
      then REWRITE_TAC[th] else failwith "no") THEN
    S2N_SVO_USING [`val(owcl:int32) + l <= val(osize:int32)`;
                   `val(orcl:int32) <= val(owcl:int32)`] ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(orcl:int32) <= val(word(val(owcl:int32) + l):int32) /\
                   val(word(val(owcl:int32) + l):int32) <= val(osize:int32)`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else failwith "no") THEN
  S2N_SVO_SIM S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    (svo_flush_ilist `cfl:int32` `cfg:int64` `read (memory :> bytes8 cfg) s`
      `read (memory :> bytes8(word_add conn
         (word s2n_connection__reader_warning_out))) s`
      `orcl:int32` `word(val(owcl:int32) + l):int32`
      `read (memory :> bytelist(word_add (odata:int64) (word(val(orcl:int32))),
         val(word(val(owcl:int32) + l):int32) - val(orcl:int32))) s`
      `read (memory :> bytes64(word_add conn
         (word s2n_connection__wire_bytes_out))) s`
      `s2n_sendv_view1_gcc13_O2 v1a lw v1b`
      `read (memory :> bytes(ka,kl)) s`) 26 THENL
   [(* the flush succeeded *)
    S2N_SVO_VIEW_BACK THEN
    ARM_STEPS_TAC S2N_SVO_EXEC [27] THEN S2N_SVO_PCRES THEN
    ARM_STEPS_TAC S2N_SVO_EXEC (28--32) THEN S2N_SVO_IT_END `T`;
    (* it failed, with errno from errno of the callback *)
    S2N_SVO_SPLIT_RHS THEN
    ARM_STEPS_TAC S2N_SVO_EXEC [27] THEN S2N_SVO_PCRES THEN
    S2N_SVO_GOS [`&0 < ival(dw:int64)`] THEN S2N_SVO_EXIT_DISPATCH;
    (* it failed in the alert, errno unknown *)
    SUBGOAL_THEN
     `?e. read (memory :> bytes32 (word_add tlsb (word 32)))
               (s26:armstate) = e`
     STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `read (memory :> bytes32 (word_add tlsb (word 32)))
                       (s26:armstate)` THEN REFL_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC S2N_SVO_EXEC [27] THEN S2N_SVO_PCRES THEN
    S2N_SVO_GOS [`&0 < ival(dw:int64)`; `e = word 201326592:int32`] THEN
    S2N_SVO_EXIT_DISPATCH];;

(* the room for the record of the data left, from the result 0 of
   s2n_should_flush *)
let S2N_SVO_ROOM_STEP =
  S2N_SVO_TOT_FACTS THEN
  W(fun (asl,_) ->
    let tot = `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)` in
    let e = `s2n_record_max_write_extra_gcc13_O2 htype (word 34:byte)` in
    let payload_eq =
      REWRITE_RULE[s2n_record_writev_payload_gcc13_O2] !s2n_svo_mx_eq in
    let (_,sf) = find (fun (_,th) -> let c = concl th in
      can (find_term (fun t -> t = `s2n_record_max_write_payload_gcc13_O2`))
        c &&
      (match c with Comb(Comb(Const("<=",_),_),_) -> true | _ -> false))
      asl in
    let sf' = REWRITE_RULE[GSYM payload_eq] sf in
    let ge = ISPECL [`htype:int32`; `word 34:byte`] S2N_SVO_EXTRA_GE in
    let rn = SPECL [`osize:int32`; `val(owcl:int32)`; `l:num`; `cw:int64`;
                    `k:num`; tot; `mx:num`; e] S2N_SVO_ROOM_NEXT in
    MP_TAC rn THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [ACCEPT_TAC sf'; FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC ge];
      DISCH_TAC]);;

(* no flush after the iteration: PC 544348 with X0 = 0 *)
let S2N_SVO_IT_NOFLUSH =
  ARM_STEPS_TAC S2N_SVO_EXEC [22] THEN S2N_SVO_PCRES THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (23--25) THEN
  S2N_SVO_ROOM_STEP THEN S2N_SVO_IT_END `F`;;

(* after the call of writev: it succeeded with k bytes *)
let S2N_SVO_IT_SUCC =
  S2N_SVO_VIEW_BACK THEN
  ARM_STEPS_TAC S2N_SVO_EXEC [10] THEN
  SUBGOAL_THEN `k < 2 EXP 31` ASSUME_TAC THENL
   [S2N_SVO_USING [`k <= ln`; `ln <= mx`; `mx <= 16384`] ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `k < 2 EXP 31`
    then ASSUME_TAC(MATCH_MP S2N_SVO_NOBIT31 th) else failwith "no") THEN
  S2N_SVO_PCRES THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (11--20) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `k < 2 EXP 31`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_SVO_SXTW2 th])
    else failwith "no") THEN
  S2N_SVO_SIM S2N_SVO_SF_COR
    [`conn:int64`;
     `word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64`;
     `cfl:int32`; `word_add cw (word k):int64`;
     `cfg:int64`; `mfl:int16`; `override:int32`; `htype:int32`;
     `word 34:byte`; `osize:int32`; `word(val(owcl:int32) + l):int32`;
     `odata:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 21 THEN
  (MP_TAC(SPECL [`conn:int64`; `v2a:num`; `word_add aw (word k):int64`;
                 `v2b:num`; `s21:armstate`] S2N_SVO_VIEW2_JOIN) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THENL
   [S2N_SVO_IT_FLUSH; S2N_SVO_IT_NOFLUSH];;

let S2N_SVO_IT_TAC =
  S2N_SVO_IT_INTRO THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (1--8) THEN
  S2N_SVO_IT_W3 THEN
  S2N_SVO_CALL_ANT "wvl"
   [`val(offs:int64) + val(cw:int64)`; `ln:num`;
    `read (memory :> bytes32 conn) s`; `odata:int64`;
    `osize:int32`; `orcl:int32`; `owcl:int32`;
    `read (memory :> bytes((sa:int64),8)) s`; `ms:num`;
    `read X30 s`; `read SP s`] 9 THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL];
    S2N_SVO_GOS [] THEN S2N_SVO_FAIL_TAC; S2N_SVO_IT_SUCC];;

let S2N_SVO_POST_MONO = prove
 (`(!x. Q x ==> Q' x) ==> (ensures step P Q C ==> ensures step P Q' C)`,
  MESON_TAC[ENSURES_POSTCONDITION_THM]);;
let S2N_SVO_IT2_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun pure ->
    USE_THEN "tailIT" (fun th -> MP_TAC(MP (SPEC_ALL th) pure)) THEN
    MATCH_MP_TAC S2N_SVO_POST_MONO THEN
    GEN_TAC THEN BETA_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN EXISTS_TAC `k:num` THEN EXISTS_TAC `l:num` THEN
      EXISTS_TAC `fl:bool` THEN EXISTS_TAC `mst2:num` THEN
      ASM_REWRITE_TAC[]]);;



(* ----------------------------------------------------------------------- *)
(* The merge point after the choice of the length of the record.           *)
(* ----------------------------------------------------------------------- *)

(* the leaves of the loop head lemmas *)
let S2N_SVO_EXIT_BODY n =
  REPEAT CONJ_TAC THEN
  (if n = 1 then TRY DISJ1_TAC
   else if n = 2 then TRY(DISJ2_TAC THEN DISJ1_TAC)
   else TRY(DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `r:int64` THEN
            EXISTS_TAC `d:int64`)) THEN
  REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE);;

(* an exit at the return, after IT or IH: the facts say which outcome *)
let S2N_SVO_EXIT_LEAF =
  W(fun (asl,w) ->
    let has t = exists (fun (_,th) -> concl th = t) asl in
    if has `&0 < ival(r:int64)` then
      S2N_SVO_FRAME_TAC THEN S2N_SVO_EXIT_BODY 3
    else if exists (fun (_,th) -> let c = concl th in
                      is_eq c && rand c = `word 18446744073709551615:int64`)
                        asl
    then S2N_SVO_FRAME_TAC THEN S2N_SVO_EXIT_BODY 1
    else S2N_SVO_FRAME_TAC THEN S2N_SVO_EXIT_BODY 2);;

(* name the result X0 of the callee in the state sv before a step that uses it
   (the facts that mention the old state are not carried across a step) *)
let S2N_SVO_GHOST_X0 sv_name =
  let sv = mk_var(sv_name,`:armstate`) in
  let rd = mk_comb(`read X0:armstate->int64`,sv) in
  SUBGOAL_THEN (mk_exists(`x0n:int64`,mk_eq(rd,`x0n:int64`))) MP_TAC THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0n:int64` (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th));;

let S2N_SVO_PSEND_FAIL_X =
  ARM_STEPS_TAC S2N_SVO_EXEC [8] THEN S2N_SVO_PCRES THEN
  S2N_SVO_GOS [] THEN S2N_SVO_EXIT_LEAF;;

(* the loop-back leaf with the ghosts of the iteration renamed by sub
   (the new pieces of the record view after a post-handshake message) *)
let S2N_SVO_LOOP_IH_G sub =
  let t x = vsubst sub x in
  let facts =
    S2N_SVO_TOT_FACTS THEN
    SUBGOAL_THEN `val(word_add (cw:int64) (word k)) = val cw + k` ASSUME_TAC
      THENL
     [MATCH_MP_TAC S2N_SVO_VAL_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
      val(word_add (cw:int64) (word k)) <= m` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_add (cw:int64) (word k)) = val cw + k`
        then REWRITE_TAC[th] else failwith "no") THEN
      S2N_SVO_USING
       [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) - val(cw:int64) <=
         SUC m`; `0 < k`] ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word_add (cw:int64) (word k)) <
      s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_add (cw:int64) (word k)) = val cw + k`
        then REWRITE_TAC[th] else failwith "no") THEN
      S2N_SVO_USING
       [`val(cw:int64) + k < s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
       ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `val(dw:int64) <= val(word_add (cw:int64) (word k))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `val(word_add (cw:int64) (word k)) = val cw + k`
        then REWRITE_TAC[th] else failwith "no") THEN
      S2N_SVO_USING [`val(dw:int64) <= val(cw:int64)`] ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `val(word_add (cw:int64) (word k)) = val cw + k`)) in
  let args dw orc owc =
    [`word_add cw (word k):int64`; dw; `word_add aw (word k):int64`;
     t `lw:int64`; orc; owc;
     t `v1a:num`; t `v1b:num`; t `v2a:num`; t `v2b:num`; t `v3:num`;
     `mst2:num`; `x25v:int64`; `x26v:int64`] in
  let fl_t =
    FIRST_X_ASSUM(SUBST_ALL_TAC o EQT_INTRO o
                  check (fun th -> concl th = `fl:bool`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
                [REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL]; ALL_TAC])
     [`val(word 0:int32) <= val(word 0:int32)`;
      `val(word 0:int32) <= val(osize:int32)`;
      `val(word_add (cw:int64) (word k)) <= val(word_add cw (word k))`] THEN
    SUBGOAL_THEN
     `val(word 0:int32) +
      MIN mx (s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
              val(word_add (cw:int64) (word k))) + 22 <= val(osize:int32)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0] THEN
      S2N_SVO_USING [`22 + mx <= val(osize:int32)`] ARITH_TAC; ALL_TAC] THEN
    S2N_SVO_MAPCALL "ih"
     (args `word_add cw (word k):int64` `word 0:int32` `word 0:int32`) 10 in
  let fl_f =
    let owcl = t `owcl:int32` and orcl = t `orcl:int32` in
    let wv = mk_comb(`word:num->int32`,
               mk_binop `(+):num->num->num` (mk_comb(`val:int32->num`,owcl))
                 `l:num`) in
    let c1 = mk_eq(mk_comb(`val:int32->num`,wv),
                   mk_binop `(+):num->num->num`
                     (mk_comb(`val:int32->num`,owcl))
                     `l:num`)
    and c2 = mk_conj(mk_binop `(<=):num->num->bool`
                       (mk_comb(`val:int32->num`,orcl))
                       (mk_comb(`val:int32->num`,wv)),
                     mk_binop `(<=):num->num->bool`
                       (mk_comb(`val:int32->num`,wv))
                       `val(osize:int32)`)
    and c3 = mk_binop `(<=):num->num->bool`
               (mk_binop `(+):num->num->num` (mk_comb(`val:int32->num`,owcl))
                  `l:num`) `val(osize:int32)`
    and c4 = mk_binop `(<=):num->num->bool`
               (mk_comb(`val:int32->num`,orcl))
                 (mk_comb(`val:int32->num`,owcl)) in
    FIRST_X_ASSUM(SUBST_ALL_TAC o EQF_INTRO o
                  check (fun th -> concl th = `~fl`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    SUBGOAL_THEN c1 ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SVO_VAL_WORD32 THEN
      MP_TAC(ISPEC `osize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_SVO_USING [c3] ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN c2 ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = c1 then REWRITE_TAC[th] else failwith "no") THEN
      S2N_SVO_USING [c3; c4] ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if concl th = c2 then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else failwith "no") THEN
    SUBGOAL_THEN
     (mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num` (mk_comb(`val:int32->num`,wv))
           (mk_binop `(+):num->num->num`
              (mk_binop `MIN` `mx:num`
                 (mk_binop `(-):num->num->num`
                    `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
                    `val(word_add (cw:int64) (word k))`))
              `22`))
        `val(osize:int32)`) ASSUME_TAC THENL
     [MP_TAC(SPECL [`cw:int64`; `k:num`] S2N_SVO_VAL_ADD) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
    S2N_SVO_MAPCALL "ih" (args `dw:int64` orcl wv) 10 in
  facts THEN ASM_CASES_TAC `fl:bool` THENL [fl_t; fl_f];;

(* ---- the merge point lemma mp: after the choice of the payload length ----
   the post-handshake messages, then the tail of the iteration *)
let svo_sub_new =
  [`lw2:int64`,`lw:int64`;
   `cv1a':num`,`v1a:num`; `cv1b':num`,`v1b:num`; `cv2a':num`,`v2a:num`;
   `cv2b':num`,`v2b:num`; `cv3':num`,`v3:num`];;

(* the call of the tail lemma and the leaves: three exits, and the loop back *)
let S2N_SVO_MP_IT sub args =
  S2N_SVO_CALL "tailIT2" args 9 THENL
   [S2N_SVO_EXIT_LEAF; S2N_SVO_EXIT_LEAF; S2N_SVO_EXIT_LEAF;
    S2N_SVO_LOOP_IH_G sub THEN S2N_SVO_EXIT_LEAF];;

let S2N_SVO_PSEND_FAIL =
  S2N_SVO_GHOST_X0 "s7" THEN
  ARM_STEPS_TAC S2N_SVO_EXEC [8] THEN S2N_SVO_PCRES THEN
  S2N_SVO_GOS [] THEN S2N_SVO_EXIT_LEAF;;

let S2N_SVO_PSEND_ARGS =
  [`word 34:byte`; `v1a:num`; `lw:int64`; `v1b:num`; `v2a:num`;
   `aw:int64`; `v2b:num`; `v3:num`; `osize:int32`; `orcl:int32`;
   `owcl:int32`; `read X30 s`; `read SP s`];;

let S2N_SVO_PIECE_B =
  MP_TAC(SPECL [`conn:int64`; `v1a:num`; `lw:int64`; `v1b:num`;
                `s6:armstate`] S2N_SVO_VIEW1_PIECE_B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* the version byte 34 (TLS 1.3): the post-handshake messages *)
let S2N_SVO_V34A = prove
 (`(val(word 34:byte) <= 33) <=> F`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_SVO_V34B = prove
 (`(33 < val(word 34:byte)) <=> T`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the call of s2n_post_handshake_send leaves the cursors of out alone (they
   are among the regions that its frame avoids): the ghost v of the
   postcondition is the value that the fact before the call had *)
let S2N_SVO_MERGE_GHOST v =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let th1 = find (fun th -> let c = concl th in
                      is_eq c && rand c = v && is_comb(lhand c) &&
                      (match lhand c with
                         Comb(Comb(Const("read",_),_),_) -> true
                       | _ -> false)) ths in
    let l = lhand(concl th1) in
    let th2 = find (fun th -> let c = concl th in
                      is_eq c && lhand c = l && not (rand c = v)) ths in
    SUBST_ALL_TAC(TRANS (SYM th1) th2));;

(* the call of s2n_post_handshake_send: the call may change the view of the
   records (the version is 34) *)
let S2N_SVO_MP_NEW =
  S2N_SVO_PIECE_B THEN
  S2N_SVO_MAPCALL2 "psd" S2N_SVO_PSEND_ARGS 7
   [S2N_SVO_V34A; S2N_SVO_V34B] THENL
   [S2N_SVO_PSEND_FAIL;
    S2N_SVO_GHOST_X0 "s7" THEN
    ASM_CASES_TAC `bit 31 (x0n:int64)` THENL
     [S2N_SVO_PSEND_FAIL_X;
      ARM_STEPS_TAC S2N_SVO_EXEC [8] THEN S2N_SVO_PCRES THEN
      SUBGOAL_THEN
       `?lw2. read (memory :> bytes64 (word_add conn (word 112)))
                   (s8:armstate) = (lw2:int64)` STRIP_ASSUME_TAC THENL
       [EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 112)))
                         (s8:armstate)` THEN REFL_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`conn:int64`; `cv1a':num`; `lw2:int64`; `cv1b':num`;
                    `s8:armstate`] S2N_SVO_VIEW1_JOIN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(SPECL [`conn:int64`; `cv2a':num`; `aw:int64`; `cv2b':num`;
                    `s8:armstate`] S2N_SVO_VIEW2_JOIN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(SPECL [`conn:int64`;
                    `s2n_sendv_view1_gcc13_O2 cv1a' lw2 cv1b'`; `cp:int64`;
                    `spp:int64`; `s8:armstate`] S2N_RWH_VIEW_GHOST) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      S2N_SVO_MERGE_GHOST `orc':int32` THEN
      S2N_SVO_MERGE_GHOST `owc':int32` THEN
      S2N_SVO_MP_IT svo_sub_new
       [`cw:int64`; `dw:int64`; `aw:int64`; `lw2:int64`; `orcl:int32`;
        `owcl:int32`; `cv1a':num`; `cv1b':num`; `cv2a':num`; `cv2b':num`;
        `cv3':num`; `ln:num`; `ms:num`; `x25v:int64`; `x26v:int64`]]];;

let S2N_SVO_MP_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (1--3) THEN S2N_SVO_PCRES THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (4--6) THEN
  S2N_SVO_MP_NEW;;


(* ----------------------------------------------------------------------- *)
(* The loop head.                                                          *)
(* ----------------------------------------------------------------------- *)

(* the length ln = min(mx, data left) in X27 after the first eight steps of
   the loop head (state s8) *)
let svo_tn = `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;;
let S2N_SVO_LH_LN =
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th)
      else failwith "no") THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(cw:int64) <= s2n_sendv_total_gcc13_O2 iovs -
    val(offs:int64)`
    ASSUME_TAC THENL
   [S2N_SVO_USING [`val(cw:int64) < s2n_sendv_total_gcc13_O2 iovs -
     val(offs:int64)`]
      ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `mx < 65536` ASSUME_TAC THENL
   [S2N_SVO_USING [`mx <= 16384`] ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_zx(word_zx(word mx:int16):int32):int64) = &mx`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_PAY THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(word_sub (word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64)
                  cw) =
    &(s2n_sendv_total_gcc13_O2 iovs - val offs - val cw)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_REM THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word_zx(word mx:int16):int32):int64 = word mx`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_ZXPAY THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64) cw =
    word(s2n_sendv_total_gcc13_O2 iovs - val offs - val cw)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_WSUB THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,_) ->
    let fact t = snd(find (fun (_,th) -> concl th = t) asl) in
    let x27 = snd(find (fun (_,th) -> let c = concl th in
                  is_eq c && lhand c = `read X27 (s8:armstate)`) asl) in
    let ivp = fact `ival(word_zx(word_zx(word mx:int16):int32):int64) = &mx`
    and ivr = fact `ival(word_sub (word(s2n_sendv_total_gcc13_O2 iovs -
                                        val(offs:int64)):int64) cw) =
                    &(s2n_sendv_total_gcc13_O2 iovs - val offs - val cw)`
    and eqp = fact `word_zx(word_zx(word mx:int16):int32):int64 = word mx`
    and eqr = fact `word_sub (word(s2n_sendv_total_gcc13_O2 iovs -
                                   val(offs:int64)):int64) cw =
                    word(s2n_sendv_total_gcc13_O2 iovs - val offs - val cw)` in
    SUBGOAL_THEN
     `read X27 (s8:armstate) =
      (if mx <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
        val(cw:int64)
       then word mx
       else word(s2n_sendv_total_gcc13_O2 iovs - val offs - val cw)):int64`
     ASSUME_TAC THENL
     [REWRITE_TAC[x27] THEN
      REWRITE_TAC[S2N_SVO_GT; ivp; ivr; INT_OF_NUM_LT; NOT_LT; eqp; eqr];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl x27)) THEN
    SUBGOAL_THEN `?ln. read X27 (s8:armstate) = word ln /\ 0 < ln /\ ln <= mx
      /\
                       val(cw:int64) + ln <=
                       s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
      STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `mx <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
                     val(cw:int64)` THENL
       [EXISTS_TAC `mx:num` THEN
        ASM_REWRITE_TAC[] THEN
        TRY(S2N_SVO_USING
         [`mx <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
                  val(cw:int64)`; `0 < mx`] ARITH_TAC);
        EXISTS_TAC `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
                    val(cw:int64)` THEN
        ASM_REWRITE_TAC[] THEN
        TRY(S2N_SVO_USING
         [`~(mx <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) -
                     val(cw:int64))`;
          `val(cw:int64) < s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
          `0 < mx`] ARITH_TAC)];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `read X27 (s8:armstate)` && is_cond(rand(concl
        th))))) THEN
  SUBGOAL_THEN `val(owcl:int32) + ln + 22 <= val(osize:int32)` ASSUME_TAC THENL
   [S2N_SVO_USING
     [`val(owcl:int32) + MIN mx (s2n_sendv_total_gcc13_O2 iovs -
                                 val(offs:int64) - val(cw:int64)) + 22 <=
       val(osize:int32)`;
      `ln <= mx`;
      `val(cw:int64) + ln <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`]
     ARITH_TAC; ALL_TAC];;

(* ---- the loop head, after the lemma mp for the merge point ---- *)
let S2N_SVO_LH_MPCALL lnt k =
  S2N_SVO_MAPCALL "mp"
   [`cw:int64`; `dw:int64`; `aw:int64`; `lw:int64`; `orcl:int32`;
    `owcl:int32`; `v1a:num`; `v1b:num`; `v2a:num`; `v2b:num`; `v3:num`;
    lnt; `ms:num`; `x25v:int64`; `x26v:int64`] k THEN
  S2N_SVO_EXIT_LEAF;;

(* the length after the minimum with the payload size of the record: ln' *)
let S2N_SVO_LH_LN2 =
  SUBGOAL_THEN `v < 65536` ASSUME_TAC THENL
   [S2N_SVO_USING [`v <= 1500`] ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ln < 2 EXP 63` ASSUME_TAC THENL
   [S2N_SVO_USING [`ln <= mx`; `mx <= 16384`] ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_zx(word_zx(word v:int16):int32):int64) = &v`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_PAY THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(word ln:int64) = &ln` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_WORD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_zx(word_zx(word v:int16):int32):int64 = word v`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_ZXPAY THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,_) ->
    let fact t = snd(find (fun (_,th) -> concl th = t) asl) in
    let x27 = snd(find (fun (_,th) -> let c = concl th in
                  is_eq c && lhand c = `read X27 (s18:armstate)`) asl) in
    let ivb = fact `ival(word_zx(word_zx(word v:int16):int32):int64) = &v`
    and iva = fact `ival(word ln:int64) = &ln`
    and eqb = fact `word_zx(word_zx(word v:int16):int32):int64 = word v` in
    SUBGOAL_THEN
     `read X27 (s18:armstate) = (if ln <= v then word ln else word v):int64`
     ASSUME_TAC THENL
     [REWRITE_TAC[x27] THEN REWRITE_TAC[S2N_SVO_GT] THEN
      REWRITE_TAC[iva; ivb; INT_OF_NUM_LT; NOT_LT; eqb];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl x27)) THEN
    SUBGOAL_THEN `?ln2. read X27 (s18:armstate) = word ln2 /\ 0 < ln2 /\
                        ln2 <= ln /\ ln2 <= mx /\
                        val(cw:int64) + ln2 <=
                        s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
      STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `ln <= v` THENL
       [EXISTS_TAC `ln:num` THEN ASM_REWRITE_TAC[] THEN
        TRY(S2N_SVO_USING [`0 < ln`; `ln <= mx`;
         `val(cw:int64) + ln <= s2n_sendv_total_gcc13_O2 iovs -
           val(offs:int64)`]
          ARITH_TAC);
        EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN
        TRY(S2N_SVO_USING [`0 < v`; `~(ln <= v)`; `ln <= mx`;
         `val(cw:int64) + ln <= s2n_sendv_total_gcc13_O2 iovs -
           val(offs:int64)`]
          ARITH_TAC)];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `read X27 (s18:armstate)` && is_cond(rand(concl
        th))))) THEN
  SUBGOAL_THEN `val(owcl:int32) + ln2 + 22 <= val(osize:int32)` ASSUME_TAC
    THENL
   [S2N_SVO_USING
     [`val(owcl:int32) + ln + 22 <= val(osize:int32)`; `ln2 <= mx`;
      `ln2 <= ln`]
     ARITH_TAC; ALL_TAC];;

(* branch: the output buffer is below the resize threshold: the minimum
   payload size of the record is taken into account *)
let S2N_SVO_LH_MPL =
  ARM_STEPS_TAC S2N_SVO_EXEC (9--12) THEN
  S2N_SVO_MPL 13 THENL
   [ARM_STEPS_TAC S2N_SVO_EXEC [14] THEN S2N_SVO_PCRES THEN
    ARM_STEPS_TAC S2N_SVO_EXEC (15--18) THEN
    S2N_SVO_LH_LN2 THEN S2N_SVO_LH_MPCALL `ln2:num` 19;
    ARM_STEPS_TAC S2N_SVO_EXEC [14] THEN S2N_SVO_PCRES THEN
    S2N_SVO_GOS [] THEN S2N_SVO_EXIT_LEAF];;

(* the step of the induction: the loop head, then the lemma mp *)
let S2N_SVO_LH_STEP =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (1--8) THEN
  S2N_SVO_LH_LN THEN
  ASM_CASES_TAC `val(aw:int64) < val(word_zx(rth:int32):int64)` THENL
   [S2N_SVO_PCRES THEN S2N_SVO_LH_MPL;
    S2N_SVO_PCRES THEN S2N_SVO_LH_MPCALL `ln:num` 9];;

(* the loop head lemma, by induction on the data left *)
let S2N_SVO_LH_TAC =
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    S2N_SVO_USING
     [`val(cw:int64) < s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
      `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) - val(cw:int64) <= 0`]
     ARITH_TAC;
    POP_ASSUM(LABEL_TAC "ih") THEN
    S2N_SVO_LEMMA "mp" svo_mp_tm ~concrete:false S2N_SVO_MP_TAC THEN
    S2N_SVO_LH_STEP];;


(* ----------------------------------------------------------------------- *)
(* The loop entry.                                                         *)
(* ----------------------------------------------------------------------- *)

(* ---- the loop entry: nothing to send, or the loop head ---- *)
let S2N_SVO_WEQ0 = prove
 (`!t c:int64. t < 2 EXP 64 ==> ((word t:int64) = c <=> t = val c)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
  REWRITE_TAC[WORD_EQ; CONG; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(c:int64) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `c:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SVO_TC_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_SVO_EXEC (1--5) THEN
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th)
      else failwith "no") THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 64`
    ASSUME_TAC THENL
   [S2N_SVO_USING [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP
     63`]
      ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
                `cw:int64`] S2N_SVO_WEQ0) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun weq ->
    ASM_CASES_TAC `val(cw:int64) = s2n_sendv_total_gcc13_O2 iovs -
      val(offs:int64)` THENL
     [SUBGOAL_THEN
        `word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64 = cw`
        ASSUME_TAC THENL
       [REWRITE_TAC[weq] THEN
        S2N_SVO_USING [`val(cw:int64) = s2n_sendv_total_gcc13_O2 iovs -
          val(offs:int64)`]
          ARITH_TAC; ALL_TAC] THEN
      S2N_SVO_PCRES THEN S2N_SVO_GOS [] THEN S2N_SVO_EXIT_LEAF;
      SUBGOAL_THEN
        `~(word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64 = cw)`
        ASSUME_TAC THENL
       [REWRITE_TAC[weq] THEN
        S2N_SVO_USING [`~(val(cw:int64) = s2n_sendv_total_gcc13_O2 iovs -
          val(offs:int64))`]
          ARITH_TAC; ALL_TAC] THEN
      S2N_SVO_PCRES THEN
      SUBGOAL_THEN
       `val(cw:int64) < s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
        ASSUME_TAC THENL
       [S2N_SVO_USING
         [`val(cw:int64) <= s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`;
          `~(val(cw:int64) = s2n_sendv_total_gcc13_O2 iovs - val(offs:int64))`]
         ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) - val(cw:int64) <=
        s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) - val(cw:int64)`
        ASSUME_TAC THENL [REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      S2N_SVO_MAPCALL "lhm"
       [`s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) - val(cw:int64)`;
        `cw:int64`; `dw:int64`; `aw:int64`; `lw:int64`; `orcl:int32`;
        `owcl:int32`; `v1a:num`; `v1b:num`; `v2a:num`; `v2b:num`; `v3:num`;
        `ms:num`; `x25v:int64`; `x26v:int64`] 6 THEN
      S2N_SVO_EXIT_LEAF]);;

(* ------------------------------------------------------------------------- *)
(* The main path of the function (a nonzero configuration, not QUIC, a       *)
(* blocked pointer): the exits of the prefix, the loop entry.                *)
(* ------------------------------------------------------------------------- *)


(* the exits of the main goal: PC at the return; the postcondition has
   been simplified by the case facts (a disjunction of the outcomes: -1,
   all the data sent, partial progress), or still has bit 17 and the
   validity in front *)
let S2N_SVO_MAIN_EXIT =
  REPEAT CONJ_TAC THEN
  TRY(FIRST
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ2_TAC THEN DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `r:int64` THEN
    EXISTS_TAC `d:int64` THEN REPEAT CONJ_TAC THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      FIRST [DISJ1_TAC THEN REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
             NO_TAC;
             DISJ2_TAC THEN EXISTS_TAC `r:int64` THEN EXISTS_TAC `d:int64` THEN
             REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC]]]) THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE);;
let S2N_SVO_MAIN_LEAF = S2N_SVO_FRAME_TAC THEN S2N_SVO_MAIN_EXIT;;

(* ---- the main path: the leaves at the loop entry ---- *)
let svo_rt64 off =
  vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes64 (word_add (conn:int64) (word off)))`;;
let svo_rt32 off =
  vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes32 (word_add (conn:int64) (word off)))`;;
let svo_rtb off len =
  vsubst [mk_small_numeral off,`off:num`; mk_small_numeral len,`len:num`]
    `read (memory :> bytes(word_add (conn:int64) (word off),len))`;;

(* the facts of the lemma tc about the consumed counter: val c0 <= tot *)
let S2N_SVO_LEAF_C0 =
  SUBGOAL_THEN `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64) < 2 EXP 63`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if S2N_SVO_HEAD "s2n_sendv_total_valid_gcc13_O2" (concl th)
      then MP_TAC(REWRITE_RULE[s2n_sendv_total_valid_gcc13_O2] th)
      else failwith "no") THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(word(s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64) =
    &(s2n_sendv_total_gcc13_O2 iovs - val offs)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_WORD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(c0:int64) = &(val c0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVO_IVAL_SMALL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,_) ->
    let fact t = snd(find (fun (_,th) -> concl th = t) asl) in
    let iw = fact `ival(word(s2n_sendv_total_gcc13_O2 iovs -
      val(offs:int64)):int64) =
                   &(s2n_sendv_total_gcc13_O2 iovs - val offs)`
    and ic = fact `ival(c0:int64) = &(val c0)`
    and cs = fact `~(ival(word(s2n_sendv_total_gcc13_O2 iovs -
                              val(offs:int64)):int64) < ival(c0:int64))` in
    SUBGOAL_THEN `val(c0:int64) <=
                  s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
      ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[iw; ic; INT_OF_NUM_LT; NOT_LT] cs); ALL_TAC]);;

(* the loop entry with the facts of the iteration: the lemma tc *)
let S2N_SVO_LEAF_TC =
  W(fun (asl,w) ->
    let sv = rand w in
    let payload_eq =
      REWRITE_RULE[s2n_record_writev_payload_gcc13_O2] !s2n_svo_mx_eq in
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM payload_eq]) THEN
    W(fun (asl,w) ->
    let value t = S2N_SVO_VALUE asl (mk_comb(t,sv)) in
    let cw = value (svo_rt64 1800) and aw = value (svo_rt64 2080)
    and lw = value (svo_rt64 112)
    and dw = value `read X24:armstate->int64`
    and orcl = value (svo_rt32 1776) and owcl = value (svo_rt32 1780)
    and v1a = value (svo_rtb 4 108) and v1b = value (svo_rtb 120 1632)
    and v2a = value (svo_rtb 1912 168) and v2b = value (svo_rtb 2088 16)
    and v3 = value (svo_rtb 2112 2168)
    and mst = value `read (memory :> bytes(ka,kl)):armstate->num`
    and x25v = value `read X25:armstate->int64`
    and x26v = value `read X26:armstate->int64` in
    let k = int_of_string(String.sub (fst(dest_var sv)) 1
                (String.length (fst(dest_var sv)) - 1)) + 1 in
    let le64 a b = mk_binop `(<=):num->num->bool`
                     (mk_comb(`val:int64->num`,a))
                       (mk_comb(`val:int64->num`,b))
    and le32 a b = mk_binop `(<=):num->num->bool`
                     (mk_comb(`val:int32->num`,a))
                       (mk_comb(`val:int32->num`,b)) in
    let view1 = list_mk_icomb "s2n_sendv_view1_gcc13_O2" [v1a; lw; v1b] in
    let room =
      mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num`
           (mk_comb(`val:int32->num`,owcl))
           (mk_binop `(+):num->num->num`
              (mk_binop `MIN` `mx:num`
                 (mk_binop `(-):num->num->num`
                    `s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)`
                    (mk_comb(`val:int64->num`,cw))))
              `22`))
        `val(osize:int32)` in
    MP_TAC(SPECL [`conn:int64`; v1a; lw; v1b; sv] S2N_SVO_VIEW1_JOIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; v2a; aw; v2b; sv] S2N_SVO_VIEW2_JOIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`conn:int64`; view1; `cp:int64`; `spp:int64`; sv]
                 S2N_RWH_VIEW_GHOST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`mfl:int16`; `override:int32`;
                  `s2n_record_max_write_extra_gcc13_O2 htype (word 34:byte)`]
                 S2N_SVO_PAY_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];
                    DISCH_THEN(STRIP_ASSUME_TAC o
                               REWRITE_RULE[GSYM payload_eq])] THEN
    S2N_SVO_LEAF_C0 THEN
    MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
                [REWRITE_TAC[VAL_WORD_0; LE_0; LE_REFL] THEN
                 TRY(ASM_REWRITE_TAC[]); ALL_TAC])
      [le32 orcl owcl; le32 owcl `osize:int32`; le64 dw cw] THEN
    SUBGOAL_THEN room ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0] THEN
      S2N_SVO_USING [`22 + mx <= val(osize:int32)`] ARITH_TAC; ALL_TAC] THEN
    S2N_SVO_MAPCALL "tc" [cw;dw;aw;lw;orcl;owcl;v1a;v1b;v2a;v2b;v3;mst;
                          x25v;x26v] k THEN
    S2N_SVO_MAIN_LEAF));;

(* the case terms of the prefix, in the order of the branches *)
let svo_main_cases =
  [`mode:int32 = word 1`;
   `ival (word (s2n_sendv_total_gcc13_O2 iovs - val(offs:int64)):int64) <
    ival(c0:int64)`;
   `~(word_zx(tth:int16):int32 = word 0)`;
   `val (word (0 + val(tth:int16) * 1000000000):int64) <
    val (word_sub (word_sub (t:int64) time0) lwe)`];;

(* at the end of a path: the exit, or the loop entry *)
let S2N_SVO_MAIN_DISPATCH =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let v = S2N_SVO_VALUE asl pct in
    if v = `returnaddress:int64` then S2N_SVO_MAIN_LEAF
    else S2N_SVO_LEAF_TC);;

let S2N_SVO_MAIN_BODY =
  W(fun _ -> s2n_svo_actual := `word 34:byte`; ALL_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  W(fun _ -> s2n_svo_stop := 544168; ALL_TAC) THEN
  S2N_SVO_GOS_GEN true svo_main_cases THEN S2N_SVO_MAIN_DISPATCH;;

(* ------------------------------------------------------------------------- *)
(* The proof. The paths with small frames (the connection is closed, QUIC is *)
(* enabled, the pointer blocked is NULL) and the paths with a NULL           *)
(* configuration (which fail in s2n_record_max_write_payload_size) are run;  *)
(* with a configuration the lemmas of the loop are proved and used by the    *)
(* main path.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SVO_PROOF_NZ =
  S2N_SVO_NZ_PURE THEN
  S2N_SVO_LEMMA "tailIT" svo_it_tm ~concrete:true S2N_SVO_IT_TAC THEN
  S2N_SVO_LEMMA "tailIT2" svo_it2_tm ~concrete:true S2N_SVO_IT2_TAC THEN
  S2N_SVO_LEMMA "lhm" svo_lh_tm ~concrete:false S2N_SVO_LH_TAC THEN
  S2N_SVO_LEMMA "tc" svo_tc_tm ~concrete:false S2N_SVO_TC_TAC THEN
  S2N_SVO_MAIN_BODY;;

let S2N_SVO_PROOF =
  S2N_SVO_INTRO_TAC THEN
  ASM_CASES_TAC t_open0 THENL [S2N_SVO_OPEN_PRE; S2N_SVO_CLOSED_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THENL
   [S2N_SVO_CFG0 THEN
    ASM_CASES_TAC t_quic0 THENL [S2N_SVO_QUIC_PATH t_quic0; ALL_TAC] THEN
    ASM_CASES_TAC `blocked:int64 = word 0` THENL
     [S2N_SVO_FLUSH_PURE THEN S2N_SVO_BLK0_PATH t_quic0; ALL_TAC] THEN
    S2N_SVO_USE `~(conn:int64 = word 0) /\ ~(blocked:int64 = word 0)` THEN
    S2N_SVO_B2_PURE THEN S2N_SVO_FIELD_FACTS THEN
    S2N_SVO_FLUSH_PURE THEN S2N_SVO_CFG0_BIG;
    S2N_SVO_CFGNZ THEN
    ASM_CASES_TAC t_quic1 THENL [S2N_SVO_QUIC_PATH t_quic1; ALL_TAC] THEN
    ASM_CASES_TAC `blocked:int64 = word 0` THENL
     [S2N_SVO_FLUSH_PURE THEN S2N_SVO_BLK0_PATH t_quic1; ALL_TAC] THEN
    S2N_SVO_USE `~(conn:int64 = word 0) /\ ~(blocked:int64 = word 0)` THEN
    S2N_SVO_USE `~(cfg:int64 = word 0)` THEN
    S2N_SVO_B2_PURE THEN S2N_SVO_FIELD_FACTS THEN
    S2N_SVO_FLUSH_PURE THEN
    S2N_SVO_RW [t_open; mk_neg t_quic1; mk_neg `blocked:int64 = word 0`] THEN
    S2N_SVO_PRES_BIG THEN S2N_SVO_PROOF_NZ];;

let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
        S2N_SVO_PROOF);;
