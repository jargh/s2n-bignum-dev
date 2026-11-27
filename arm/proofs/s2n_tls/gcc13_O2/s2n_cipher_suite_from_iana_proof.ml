(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_cipher_suite_from_iana_spec.ml: the three     *)
(* error reports before the search (a NULL out, a NULL iana and a length     *)
(* other than 2), and the binary search. The search is proved by the lemma   *)
(* S2N_CSFI_LOOP about the loop from its header (the label loop1), for any   *)
(* bounds lo <= hi such that the entries below lo are less than v and those  *)
(* above hi greater, by induction on the number hi + 1 - lo of entries left: *)
(* an iteration either finds v at the middle entry, or ends the search with  *)
(* the error report, or comes back to the header with new bounds and fewer   *)
(* entries left, from where the induction hypothesis is used as a big step.  *)
(* That the table is sorted is checked by evaluation.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_cipher_suite_from_iana"; "plt_tls_get_addr"; "plt_memcmp"];;

(* ------------------------------------------------------------------------- *)
(* The table: its length, its order (the IANA values increase), the          *)
(* structure that ASSOC gives for the IANA value of an entry, and the        *)
(* membership of a value.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CSFI_LENGTH = prove
 (`LENGTH s2n_all_cipher_suites_gcc13_O2 = 36`,
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_CSFI_SORTED_STEP = prove
 (`!i. i < 35
       ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) <
           val(FST(EL (i + 1) s2n_all_cipher_suites_gcc13_O2))`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSFI_SORTED = prove
 (`!i j. i < j /\ j < 36
         ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) <
             val(FST(EL j s2n_all_cipher_suites_gcc13_O2))`,
  SUBGOAL_THEN
   `!d i. i + d + 1 < 36
          ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) <
              val(FST(EL (i + d + 1) s2n_all_cipher_suites_gcc13_O2))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      MATCH_MP_TAC(REWRITE_RULE[ADD1] S2N_CSFI_SORTED_STEP) THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC LT_TRANS THEN
      EXISTS_TAC
       `val(FST(EL (i + d + 1) s2n_all_cipher_suites_gcc13_O2))` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[ARITH_RULE `i + SUC d + 1 = (i + d + 1) + 1`] THEN
        MATCH_MP_TAC S2N_CSFI_SORTED_STEP THEN ASM_ARITH_TAC]];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j - i - 1`; `i:num`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `i < j ==> i + (j - i - 1) + 1 = j`]]);;

let S2N_CSFI_ASSOC = prove
 (`!i. i < 36
       ==> ASSOC (FST(EL i s2n_all_cipher_suites_gcc13_O2))
                 s2n_all_cipher_suites_gcc13_O2 =
           SND(EL i s2n_all_cipher_suites_gcc13_O2)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST; SND] THEN
  REWRITE_TAC[ASSOC; FST; SND] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_CSFI_MEM = prove
 (`!v. MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2) <=>
       ?i. i < 36 /\ FST(EL i s2n_all_cipher_suites_gcc13_O2) = v`,
  REWRITE_TAC[MEM_EXISTS_EL; LENGTH_MAP; S2N_CSFI_LENGTH] THEN
  MESON_TAC[EL_MAP; S2N_CSFI_LENGTH]);;

(* A value that is above the entries below k and below those from k on is    *)
(* not in the table; the entries from (up to) one above (below) v are above  *)
(* (below) it.                                                               *)

let S2N_CSFI_NOTMEM = prove
 (`!k v. (!i. i < k
              ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) <
                  val(v:int16)) /\
         (!i. k <= i /\ i < 36
              ==> val v < val(FST(EL i s2n_all_cipher_suites_gcc13_O2)))
         ==> ~MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)`,
  REWRITE_TAC[S2N_CSFI_MEM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_CASES_TAC `i < k` THENL
   [ASM_MESON_TAC[LT_REFL]; ASM_MESON_TAC[NOT_LT; LT_REFL]]);;

let S2N_CSFI_ABOVE = prove
 (`!m v. m < 36 /\
         val(v:int16) < val(FST(EL m s2n_all_cipher_suites_gcc13_O2))
         ==> !i. m <= i /\ i < 36
                 ==> val v < val(FST(EL i s2n_all_cipher_suites_gcc13_O2))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = m` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_TRANS THEN
  EXISTS_TAC `val(FST(EL m s2n_all_cipher_suites_gcc13_O2))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CSFI_SORTED THEN ASM_ARITH_TAC);;

let S2N_CSFI_BELOW = prove
 (`!m v. m < 36 /\
         val(FST(EL m s2n_all_cipher_suites_gcc13_O2)) < val(v:int16)
         ==> !i. i <= m
                 ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) < val v`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = m` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_TRANS THEN
  EXISTS_TAC `val(FST(EL m s2n_all_cipher_suites_gcc13_O2))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CSFI_SORTED THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two bytes of a 16-bit value (tls_u16) and the comparison of two such  *)
(* pairs by their first differing byte, which is that of the values; then    *)
(* the contract of memcmp for two bytes, with the result as a ghost r of X0  *)
(* (whose low half is the int result).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CSFI_BYTE_MOD = prove
 (`!n. word(n MOD 256):byte = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CSFI_TLS_U16 = prove
 (`!w:int16. tls_u16 w = [word(val w DIV 256); word(val w)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[S2N_CSFI_BYTE_MOD]);;

let S2N_CSFI_LEX2 = prove
 (`!a b:int16.
     (tls_u16 a = tls_u16 b <=> a = b) /\
     (~(word(val a DIV 256):byte = word(val b DIV 256))
      ==> (val(word(val a DIV 256):byte) < val(word(val b DIV 256):byte) <=>
           val a < val b)) /\
     (word(val a DIV 256):byte = word(val b DIV 256) /\
      ~(word(val a):byte = word(val b))
      ==> (val(word(val a):byte) < val(word(val b):byte) <=>
           val a < val b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CSFI_TLS_U16; CONS_11] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `a:int16` VAL_BOUND) THEN
  MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(b:int16)`,`y:num`) THEN SPEC_TAC(`val(a:int16)`,`x:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `x DIV 256 < 256 /\ y DIV 256 < 256` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  MP_TAC(SPECL [`x:num`; `256`] DIVISION) THEN
  MP_TAC(SPECL [`y:num`; `256`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THENL
   [EQ_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC; ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SPEC_TAC(`x DIV 256`,`p:num`) THEN SPEC_TAC(`x MOD 256`,`q:num`) THEN
  SPEC_TAC(`y DIV 256`,`r:num`) THEN SPEC_TAC(`y MOD 256`,`t:num`) THEN
  ARITH_TAC);;

let S2N_CSFI_MEMCMP2 = prove
 (`!f ea el ev.
     s2n_cipher_suite_from_iana_memcmp_contract f ea el ev
     ==> !p q a b returnaddress.
           ensures arm
            (\s. read PC s = f /\
                 read X30 s = returnaddress /\
                 C_ARGUMENTS [p; q; word 2] s /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytelist(p,2)) s = tls_u16 a /\
                 read (memory :> bytelist(q,2)) s = tls_u16 b)
            (\s. read PC s = returnaddress /\
                 ?r. read X0 s = r /\
                     (val(word_zx r:int32) = 0 <=> a = b) /\
                     (ival(word_zx r:int32) < &0 <=> val a < val b))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30])`,
  REWRITE_TAC[s2n_cipher_suite_from_iana_memcmp_contract] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p:int64`; `q:int64`; `word 2:int64`; `tls_u16 a`; `tls_u16 b`;
    `returnaddress:int64`]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  SPEC_TAC(`read X0 s`,`r:int64`) THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL S2N_CSFI_LEX2)] THEN
  REWRITE_TAC[S2N_CSFI_TLS_U16; LT] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[UNWIND_THM1; VAL_EQ_0] THEN
  MP_TAC(REWRITE_RULE[S2N_CSFI_TLS_U16; CONS_11]
          (CONJUNCT1(SPECL [`a:int16`; `b:int16`] S2N_CSFI_LEX2))) THEN
  MP_TAC(CONJUNCT2(SPECL [`a:int16`; `b:int16`] S2N_CSFI_LEX2)) THEN
  ASM_CASES_TAC `a:int16 = b` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[IVAL_WORD_0; INT_LT_REFL; LT_REFL];
    ASM_CASES_TAC
     `word(val(a:int16) DIV 256):byte = word(val(b:int16) DIV 256)` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The 32-bit arithmetic of the loop on the bounds and the middle index,     *)
(* which are small numbers: the middle index lo + (hi - lo) DIV 2 that SUB   *)
(* and ADD with ASR compute, the address of the slot that LDR with an SXTW   *)
(* offset loads, the new bounds mid - 1 and mid + 1, the condition GT of a   *)
(* signed comparison, and the signed values of the operands.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CSFI_ZX_64_32 = prove
 (`!n. word_zx (word n:int64):int32 = word n`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSFI_ZX_32_64 = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_CSFI_IVAL_WORD = prove
 (`!n. n < 2 EXP 31 ==> ival(word n:int32) = &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_IWORD] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_CSFI_ISHR1 = prove
 (`!n. n < 2 EXP 31 ==> word_ishr (word n:int32) 1 = word(n DIV 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  ASM_SIMP_TAC[S2N_CSFI_IVAL_WORD] THEN
  REWRITE_TAC[INT_POW_1; INT_OF_NUM_DIV; GSYM WORD_IWORD]);;

let S2N_CSFI_SX_32_64 = prove
 (`!n. n < 2 EXP 31 ==> word_sx (word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  ASM_SIMP_TAC[S2N_CSFI_IVAL_WORD] THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_CSFI_MID = prove
 (`!lo hi. lo <= hi /\ hi < 36
           ==> word_zx (word_add (word_zx (word lo:int64):int32)
                 (word_ishr (word_zx (word_zx (word_sub
                    (word_zx (word hi:int64):int32)
                    (word_zx (word lo:int64):int32)):int64):int32) 1)):int64 =
               word(lo + (hi - lo) DIV 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CSFI_ZX_64_32; WORD_ZX_ZX_32_64] THEN
  SUBGOAL_THEN `word_sub (word hi) (word lo):int32 = word(hi - lo)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `word_ishr (word(hi - lo):int32) 1 = word((hi - lo) DIV 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CSFI_ISHR1 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN MATCH_MP_TAC S2N_CSFI_ZX_32_64 THEN
  MP_TAC(SPECL [`hi - lo`; `2`] DIV_LE) THEN ASM_ARITH_TAC);;

let S2N_CSFI_SLOT_ADDR = prove
 (`!pc m. m < 36
          ==> word_add (word (pc + data_s2n_all_cipher_suites))
               (word (8 * val (word_sx (word_zx (word_zx (word m:int64):int32)
                                         :int32):int64))) =
              word(pc + data_s2n_all_cipher_suites + 8 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CSFI_ZX_64_32; WORD_ZX_TRIVIAL] THEN
  SUBGOAL_THEN `word_sx (word m:int32):int64 = word m` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_CSFI_SX_32_64 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word m:int64) = m` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_CSFI_ZX_SUB1 = prove
 (`!n. 1 <= n /\ n < 2 EXP 32
       ==> word_zx(word_sub (word_zx (word n:int64):int32) (word 1)):int64 =
           word(n - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CSFI_ZX_64_32] THEN
  SUBGOAL_THEN `word_sub (word n) (word 1):int32 = word(n - 1)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_CSFI_ZX_32_64 THEN ASM_ARITH_TAC);;

let S2N_CSFI_ZX_ADD1 = prove
 (`!n. n + 1 < 2 EXP 32
       ==> word_zx(word_add (word_zx (word n:int64):int32) (word 1)):int64 =
           word(n + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CSFI_ZX_64_32; GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_CSFI_ZX_32_64 THEN ASM_REWRITE_TAC[]);;

let S2N_CSFI_IVAL_SUB1 = prove
 (`!n. n < 2 EXP 31 ==> ival(word_sub (word n) (word 1):int32) = &n - &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_SUB] THEN
  MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let S2N_CSFI_IVAL_ADD1 = prove
 (`!n. n + 1 < 2 EXP 31
       ==> ival(word_add (word n) (word 1):int32) = &n + &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC S2N_CSFI_IVAL_WORD THEN ASM_REWRITE_TAC[]);;

let S2N_CSFI_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

(* The condition GT (Z clear and N = V) after CMP m, n: ival n < ival m      *)

let S2N_CSFI_GT = prove
 (`!m n:int32.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CSFI_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header with the bounds lo and hi in w20 and w21, the   *)
(* key at iana in x22, the table in x23, out in x24 (where the function has  *)
(* stored NULL) and the saved registers in the frame at sp, to the return.   *)
(* The table is given by the contents mem0 of the memory, which the loop     *)
(* does not write before it ends.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CSFI_LOOP_STMT =
 `!pc iana out v sp tga mcf tlsb ea el ev mem0
   x29v x30v x19v x20v x21v x22v x23v x24v x25v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memcmp),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          sp,80; out,8] /\
     ALL (nonoverlapping (out,8)) [word pc,libs2n_size; sp,80] /\
     (!s i. read memory s = mem0 /\ i < 36
            ==> read (memory :> bytes64
                       (word(pc + data_s2n_all_cipher_suites + 8 * i))) s =
                word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2)) /\
                read (memory :> bytelist
                  (word(pc + SND(EL i s2n_all_cipher_suites_gcc13_O2) +
                        s2n_cipher_suite__iana_value),2)) s =
                tls_u16(FST(EL i s2n_all_cipher_suites_gcc13_O2)))
     ==> !n lo hi.
           lo <= hi /\ hi < 36 /\ hi + 1 <= lo + n /\
           (!i. i < lo
                ==> val(FST(EL i s2n_all_cipher_suites_gcc13_O2)) < val v) /\
           (!i. hi < i /\ i < 36
                ==> val v < val(FST(EL i s2n_all_cipher_suites_gcc13_O2)))
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc)
                   s2n_tls_libs2n_gcc13_O2_mc /\
                 read PC s = word(pc + s2n_cipher_suite_from_iana_loop1) /\
                 read SP s = sp /\
                 read X20 s = word lo /\ read X21 s = word hi /\
                 read X22 s = iana /\
                 read X23 s = word(pc + data_s2n_all_cipher_suites) /\
                 read X24 s = out /\
                 read memory s = mem0 /\
                 read (memory :> bytelist(iana,2)) s = tls_u16 v /\
                 read (memory :> bytes64 out) s = word 0 /\
                 read (memory :> bytes64 sp) s = x29v /\
                 read (memory :> bytes64(word_add sp (word 8))) s = x30v /\
                 read (memory :> bytes64(word_add sp (word 16))) s = x19v /\
                 read (memory :> bytes64(word_add sp (word 24))) s = x20v /\
                 read (memory :> bytes64(word_add sp (word 32))) s = x21v /\
                 read (memory :> bytes64(word_add sp (word 40))) s = x22v /\
                 read (memory :> bytes64(word_add sp (word 48))) s = x23v /\
                 read (memory :> bytes64(word_add sp (word 56))) s = x24v /\
                 read (memory :> bytes64(word_add sp (word 64))) s = x25v /\
                 read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                 tga /\
                 read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
                 read (memory :> bytes8
                        (word(pc + data_s_s2n_stack_traces_enabled))) s =
                 word 0 /\
                 read (memory :> bytes(ea,el)) s = ev)
            (\s. read PC s = x30v /\
                 read SP s = word_add sp (word 80) /\
                 read X29 s = x29v /\ read X30 s = x30v /\
                 read X19 s = x19v /\ read X20 s = x20v /\
                 read X21 s = x21v /\ read X22 s = x22v /\
                 read X23 s = x23v /\ read X24 s = x24v /\
                 read X25 s = x25v /\
                 (if MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2) then
                    read (memory :> bytes64 out) s =
                    word(pc + ASSOC v s2n_all_cipher_suites_gcc13_O2) /\
                    read W0 s = word 0
                  else
                    read (memory :> bytes64 out) s = word 0 /\
                    read X0 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_CIPHER_NOT_SUPPORTED))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X29; X30;
                        SP] ,,
             (if MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)
              then MAYCHANGE [memory :> bytes(out,8)]
              else MAYCHANGE [memory :> bytes(out,8);
                              memory :> bytes(tlsb,libs2n_tls_size)]))`;;

(* The induction hypothesis, for the new bounds tm1 and tm2                  *)

let S2N_CSFI_IH_TAC tm1 tm2 =
  FIRST_ASSUM(MP_TAC o SPECL [tm1; tm2] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
        (concl th)));;

let S2N_CSFI_LOOP = prove
 (S2N_CSFI_LOOP_STMT,
  let ex = S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  (* Back at the header: the induction hypothesis as a big step *)
  let continue_tac =
    ASM_CASES_TAC `MEM (v:int16) (MAP FST s2n_all_cipher_suites_gcc13_O2)` THEN
    POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
    ARM_BIGSTEP_TAC ex "s19" THEN S2N_FINAL_TAC
  and cond_tac =
    S2N_PC_TAC[S2N_CSFI_GT; WORD_ZX_ZX_32_64; S2N_CSFI_ZX_64_32] in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memcmp" (MATCH_MP S2N_CSFI_MEMCMP2 mcc) THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lo:num`; `hi:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `mid = lo + (hi - lo) DIV 2` THEN
  SUBGOAL_THEN `lo <= mid /\ mid <= hi /\ mid < 36` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mid" THEN MP_TAC(SPECL [`hi - lo`; `2`] DIV_LE) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The slot and the IANA value of the middle entry *)
  FIRST_ASSUM(MP_TAC o SPECL [`s0:armstate`; `mid:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `mem0:int64->byte`)) (concl th) &&
    not(can (find_term (fun t -> is_const t &&
                          fst(dest_const t) = "ensures")) (concl th)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ARM_STEPS_TAC ex (1--4) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `read X19 s4`)) THEN
  ASM_SIMP_TAC[S2N_CSFI_MID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word (pc + data_s2n_all_cipher_suites))
      (word (8 * val (word_sx (word_zx (word_zx (word mid:int64):int32)
                                 :int32):int64))))) s4 =
    word(pc + SND(EL mid s2n_all_cipher_suites_gcc13_O2))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[S2N_CSFI_SLOT_ADDR]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (5--7) THEN
  SUBGOAL_THEN
   `read (memory :> bytelist
      (word_add (word (pc + SND(EL mid s2n_all_cipher_suites_gcc13_O2)))
                (word 24),2)) s7 =
    tls_u16(FST(EL mid s2n_all_cipher_suites_gcc13_O2))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]; ALL_TAC] THEN
  (* The comparison of the two bytes by memcmp *)
  S2N_PLT_TAC ex 7 THEN
  S2N_CALL_TAC "memcmp" ex
   [`read X0 s`; `iana:int64`; `FST(EL mid s2n_all_cipher_suites_gcc13_O2)`;
    `v:int16`; `read X30 s`] 12 THEN
  ARM_STEPS_TAC ex (13--14) THEN
  ASM_CASES_TAC `FST(EL mid s2n_all_cipher_suites_gcc13_O2) = v` THENL
   [(* The middle entry is v: its structure is stored at out *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (15--21) THEN
    SUBGOAL_THEN `MEM v (MAP FST s2n_all_cipher_suites_gcc13_O2)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[S2N_CSFI_MEM] THEN EXISTS_TAC `mid:num` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ASSOC v s2n_all_cipher_suites_gcc13_O2 =
                  SND(EL mid s2n_all_cipher_suites_gcc13_O2)` SUBST1_TAC THENL
     [UNDISCH_TAC `FST(EL mid s2n_all_cipher_suites_gcc13_O2) = v` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC S2N_CSFI_ASSOC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[GSYM VAL_EQ_0];
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [15] THEN
  ASM_CASES_TAC
   `val(v:int16) < val(FST(EL mid s2n_all_cipher_suites_gcc13_O2))` THENL
   [(* The middle entry is above v: the high bound becomes mid - 1 *)
    SUBGOAL_THEN
     `~(val(FST(EL mid s2n_all_cipher_suites_gcc13_O2)) < val(v:int16))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `val(v:int16) < val(FST(EL mid s2n_all_cipher_suites_gcc13_O2))` THEN
      ARITH_TAC; ALL_TAC] THEN
    S2N_PC_TAC[WORD_SUB_0; INT_SUB_RZERO] THEN
    ARM_STEPS_TAC ex (16--18) THEN
    SUBGOAL_THEN `ival(word_sub (word mid) (word 1):int32) = &mid - &1 /\
                  ival(word lo:int32) = &lo /\ ival(word mid:int32) = &mid`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_CSFI_IVAL_SUB1;
        MATCH_MP_TAC S2N_CSFI_IVAL_WORD;
        MATCH_MP_TAC S2N_CSFI_IVAL_WORD] THEN
      MAP_EVERY UNDISCH_TAC [`lo <= mid`; `mid < 36`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `lo:num = mid` THENL
     [(* The search ends: v is not in the table *)
      SUBGOAL_THEN `&mid - &1:int < &mid` ASSUME_TAC THENL
       [INT_ARITH_TAC; ALL_TAC] THEN
      cond_tac THEN run THEN
      SUBGOAL_THEN `~MEM (v:int16) (MAP FST s2n_all_cipher_suites_gcc13_O2)`
       (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC S2N_CSFI_NOTMEM THEN EXISTS_TAC `mid:num` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `lo:num = mid` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC S2N_CSFI_ABOVE THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      S2N_FINAL_TAC;
      (* The search goes on with lo and mid - 1 *)
      SUBGOAL_THEN `~(&mid - &1:int < &lo)` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`lo <= mid`; `~(lo:num = mid)`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ] THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      cond_tac THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read X21 s18`)) THEN
      SUBGOAL_THEN `1 <= mid /\ mid < 2 EXP 32` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`lo <= mid`; `~(lo:num = mid)`; `mid < 36`] THEN
        ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_CSFI_ZX_SUB1 th])] THEN
      DISCH_TAC THEN
      S2N_CSFI_IH_TAC `lo:num` `mid - 1` THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`lo <= mid`; `~(lo:num = mid)`] THEN
          ARITH_TAC;
          UNDISCH_TAC `mid < 36` THEN ARITH_TAC;
          MAP_EVERY UNDISCH_TAC [`lo <= mid`; `~(lo:num = mid)`; `mid <= hi`;
                                 `hi + 1 <= lo + SUC n`] THEN ARITH_TAC;
          ASM_REWRITE_TAC[];
          MP_TAC(SPECL [`mid:num`; `v:int16`] S2N_CSFI_ABOVE) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN STRIP_TAC THEN
                               MATCH_MP_TAC th) THEN
          ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC
           [`mid - 1 < i`; `lo <= mid`; `~(lo:num = mid)`] THEN
          ARITH_TAC];
        continue_tac]];
    (* The middle entry is below v: the low bound becomes mid + 1 *)
    SUBGOAL_THEN
     `val(FST(EL mid s2n_all_cipher_suites_gcc13_O2)) < val(v:int16)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(val(v:int16) < val(FST(EL mid s2n_all_cipher_suites_gcc13_O2)))` THEN
      UNDISCH_TAC
       `~(FST(EL mid s2n_all_cipher_suites_gcc13_O2) = v:int16)` THEN
      REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    S2N_PC_TAC[WORD_SUB_0; INT_SUB_RZERO] THEN
    ARM_STEPS_TAC ex (16--18) THEN
    SUBGOAL_THEN `ival(word_add (word mid) (word 1):int32) = &mid + &1 /\
                  ival(word hi:int32) = &hi`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_CSFI_IVAL_ADD1 THEN UNDISCH_TAC `mid < 36` THEN
        ARITH_TAC;
        MATCH_MP_TAC S2N_CSFI_IVAL_WORD THEN UNDISCH_TAC `hi < 36` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `mid + 1 <= hi` THENL
     [(* The search goes on with mid + 1 and hi *)
      SUBGOAL_THEN `~(&hi:int < &mid + &1)` ASSUME_TAC THENL
       [UNDISCH_TAC `mid + 1 <= hi` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      cond_tac THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read X20 s18`)) THEN
      SUBGOAL_THEN `mid + 1 < 2 EXP 32` MP_TAC THENL
       [UNDISCH_TAC `mid < 36` THEN ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_CSFI_ZX_ADD1 th])] THEN
      DISCH_TAC THEN
      S2N_CSFI_IH_TAC `mid + 1` `hi:num` THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          MAP_EVERY UNDISCH_TAC [`lo <= mid`; `hi + 1 <= lo + SUC n`] THEN
          ARITH_TAC;
          MP_TAC(SPECL [`mid:num`; `v:int16`] S2N_CSFI_BELOW) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                               MATCH_MP_TAC th) THEN
          UNDISCH_TAC `i < mid + 1` THEN ARITH_TAC;
          ASM_REWRITE_TAC[]];
        continue_tac];
      (* The search ends: v is not in the table *)
      SUBGOAL_THEN `&hi:int < &mid + &1` ASSUME_TAC THENL
       [UNDISCH_TAC `~(mid + 1 <= hi)` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      cond_tac THEN run THEN
      SUBGOAL_THEN `~MEM (v:int16) (MAP FST s2n_all_cipher_suites_gcc13_O2)`
       (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC S2N_CSFI_NOTMEM THEN EXISTS_TAC `mid + 1` THEN
        CONJ_TAC THENL
         [MP_TAC(SPECL [`mid:num`; `v:int16`] S2N_CSFI_BELOW) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                               MATCH_MP_TAC th) THEN
          UNDISCH_TAC `i < mid + 1` THEN ARITH_TAC;
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `hi < (i:num)`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`mid + 1 <= i`; `~(mid + 1 <= hi)`] THEN
          ARITH_TAC];
        ALL_TAC] THEN
      S2N_FINAL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let preserve regs =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    MAP_EVERY (fun (n,r) -> ENSURES_PRESERVED_TAC n r) regs in
  let x29 = "x29_init",`X29` and x19 = "x19_init",`X19`
  and x20 = "x20_init",`X20` and x21 = "x21_init",`X21`
  and x22 = "x22_init",`X22` and x23 = "x23_init",`X23`
  and x24 = "x24_init",`X24` and x25 = "x25_init",`X25` in
  (* An error report before the search *)
  let error_tac regs =
    STRIP_TAC THEN preserve regs THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  (* The hypotheses of S2N_CSFI_LOOP at the header *)
  let loop_hyps_tac =
    ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      if is_forall w then
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
        UNDISCH_TAC `i < 36` THEN SPEC_TAC(`i:num`,`i:num`) THEN
        CONV_TAC EXPAND_CASES_CONV THEN
        REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
        CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST; SND] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]
      else if is_comb w && is_comb(rator w) &&
              rator(rator w) = `aligned:num->int64->bool` then
        ALIGNED_WORD_TAC
      else NONOVERLAPPING_TAC) in
  (* The search: the steps to the header, then the loop *)
  let search_tac =
    STRIP_TAC THEN
    preserve [x29; x19; x20; x21; x22; x23; x24; x25] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `s0:armstate`)) (concl th))) THEN
    CONV_TAC(LAND_CONV
     (EXPAND_CASES_CONV THENC
      REWRITE_CONV[s2n_all_cipher_suites_gcc13_O2] THENC
      DEPTH_CONV EL_CONV THENC REWRITE_CONV[FST; SND] THENC
      NUM_REDUCE_CONV)) THEN
    STRIP_TAC THEN
    ARM_STEPS_TAC ex (1--11) THEN ARM_STEPS_TAC ex [12] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (13--18) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `read X23 s18`)) THEN
    CONV_TAC(LAND_CONV(RAND_CONV(REWR_CONV(GSYM WORD_ADD)))) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL
     [`pc:num`; `iana:int64`; `out:int64`; `v:int16`;
      `word_sub stackpointer (word 80):int64`; `tga:int64`; `mcf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `read memory s18`;
      `x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
      `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
      `x23_init:int64`; `x24_init:int64`; `x25_init:int64`] S2N_CSFI_LOOP) THEN
    ANTS_TAC THENL [loop_hyps_tac; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`36`; `0`; `35`]) THEN
    ANTS_TAC THENL [REWRITE_TAC[LT] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC ex "s19" THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`iana:int64`; `len:int64`; `out:int64`; `v:int16`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mcf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mcc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL out *) error_tac [x29]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `iana:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL iana *) error_tac [x29; x21; x22; x23; x24];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(iana:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `len:int64 = word 2` THEN ASM_REWRITE_TAC[] THENL
   [(* The search, with a frame by the result *)
    ASM_CASES_TAC `MEM (v:int16) (MAP FST s2n_all_cipher_suites_gcc13_O2)` THEN
    ASM_REWRITE_TAC[] THEN search_tac;
    (* A length other than 2 *)
    SUBGOAL_THEN `~(val(word_sub len (word 2):int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
    error_tac [x29; x21; x22; x23; x24]]);;
