(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_sendv_with_offset_total_size_spec.ml: the two *)
(* error reports of a NULL out and of a NULL array with a positive count,    *)
(* the empty array, and the loop over the entries, which is the lemma        *)
(* S2N_SVTS_LOOP from its header (the label loop1) by induction on the list  *)
(* of the entries left: an entry updates the total and the remaining offset  *)
(* (a carry out of the total is the error block of S2N_SVTS_E5), and after   *)
(* the last entry S2N_SVTS_EXIT checks that the offset is used up and the    *)
(* total is not negative as a signed number. The array is read entry by      *)
(* entry from the number of its words (S2N_SVTS_HEAD).                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_total_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_sendv_with_offset_total_size"; "plt_tls_get_addr"];;

let svts_ex = S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_EXEC;;
let svts_cs = S2N_CALCULATE_STACKTRACE_TAC svts_ex;;
let svts_run = S2N_RUN_TAC
  (svts_ex, [layout "s2n_calculate_stacktrace",
             (fun k -> svts_cs [`pc:num`; `read X30 s`] k)]);;

(* ------------------------------------------------------------------------ *)
(* The bytes of the array of iovecs: the length of an entry, and the head   *)
(* and the tail of the array, from the number of its words.                 *)
(* ------------------------------------------------------------------------ *)

let S2N_SVTS_DIV_ADD = prove
 (`!x y c. x < c ==> (x + c * y) DIV c = y /\ (x + c * y) MOD c = x`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `x:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `y:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let S2N_SVTS_WORDS_ELEM = prove
 (`!(l:(int64#int64)list) i.
     i < LENGTH l
     ==> (s2n_svts_words_gcc13_O2 l DIV 2 EXP (128 * i + 64)) MOD 2 EXP 64 =
         val(SND(EL i l))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  SPEC_TAC(`h:int64#int64`,`h:int64#int64`) THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int64`; `len:int64`] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; EL; HD; TL; MULT_CLAUSES; ADD_CLAUSES;
                s2n_svts_words_gcc13_O2; SND] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
    MP_TAC(ISPEC `len:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `val(b:int64) + 2 EXP 64 * val(len:int64) +
      2 EXP 128 * s2n_svts_words_gcc13_O2 t =
      val b + 2 EXP 64 * (val len + 2 EXP 64 * s2n_svts_words_gcc13_O2 t)`
     SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`val(b:int64)`; `val(len:int64) +
                   2 EXP 64 * s2n_svts_words_gcc13_O2 t`; `2 EXP 64`]
           S2N_SVTS_DIV_ADD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`val(len:int64)`; `s2n_svts_words_gcc13_O2 t`; `2 EXP 64`]
           S2N_SVTS_DIV_ADD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LENGTH; EL; HD; TL; LT_SUC; s2n_svts_words_gcc13_O2; SND] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
    MP_TAC(ISPEC `len:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(val(b:int64) + 2 EXP 64 * val(len:int64) +
       2 EXP 128 * s2n_svts_words_gcc13_O2 t) DIV 2 EXP (128 * SUC i + 64) =
      s2n_svts_words_gcc13_O2 t DIV 2 EXP (128 * i + 64)` SUBST1_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `2 EXP (128 * SUC i + 64) = 2 EXP 128 * 2 EXP (128 * i + 64)`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM DIV_DIV] THEN
    MP_TAC(SPECL [`val(b:int64) + 2 EXP 64 * val(len:int64)`;
                  `s2n_svts_words_gcc13_O2 t`; `2 EXP 128`]
           S2N_SVTS_DIV_ADD) THEN ANTS_TAC THENL
     [UNDISCH_TAC `val(len:int64) < 2 EXP 64` THEN
      UNDISCH_TAC `val(b:int64) < 2 EXP 64` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC]) THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_SVTS_READ_BYTES64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 = 8 * 8`; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 8 = MIN 8 8` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SVTS_ELEM = prove
 (`!(iovs:(int64#int64)list) (bufs:int64) s i.
     read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
     s2n_svts_words_gcc13_O2 iovs /\ i < LENGTH iovs
     ==> read (memory :> bytes64(word_add bufs (word(16 * i + 8)))) s =
         SND(EL i iovs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`bufs:int64`; `16 * LENGTH(iovs:(int64#int64)list)`;
                `s2n_svts_words_gcc13_O2 iovs`; `16 * i + 8`; `s:armstate`]
         S2N_SVTS_READ_BYTES64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`iovs:(int64#int64)list`; `i:num`] S2N_SVTS_WORDS_ELEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN REWRITE_TAC[DIMINDEX_64] THEN
  SUBGOAL_THEN `8 * (16 * i + 8) = 128 * i + 64` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_VAL]);;

let S2N_SVTS_HEAD = prove
 (`!(ba:int64) b len (t:(int64#int64)list) s.
     read (memory :> bytes(ba,16 * LENGTH (CONS (b,len) t))) s =
     s2n_svts_words_gcc13_O2 (CONS (b,len) t)
     ==> read (memory :> bytes64(word_add ba (word 8))) s = len /\
         read (memory :> bytes(word_add ba (word 16),16 * LENGTH t)) s =
         s2n_svts_words_gcc13_O2 t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`CONS ((b:int64),(len:int64)) (t:(int64#int64)list)`;
                  `ba:int64`; `s:armstate`; `0`] S2N_SVTS_ELEM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[LENGTH; LT_0]; ALL_TAC] THEN
    REWRITE_TAC[EL; HD; SND; MULT_CLAUSES; ADD_CLAUSES];
    SUBGOAL_THEN
     `read (memory :> bytes(ba,16 * LENGTH (CONS ((b:int64),(len:int64))
                                                  (t:(int64#int64)list)))) s
      DIV 2 EXP (8 * 16) =
      read (memory :> bytes(word_add ba (word 16),16 * LENGTH t)) s`
    MP_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; LENGTH] THEN
      REWRITE_TAC[ARITH_RULE `16 * SUC k - 16 = 16 * k`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_svts_words_gcc13_O2] THEN
    REWRITE_TAC[ARITH_RULE `8 * 16 = 128`] THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN
    MP_TAC(ISPEC `len:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`val(b:int64) + 2 EXP 64 * val(len:int64)`;
                  `s2n_svts_words_gcc13_O2 (t:(int64#int64)list)`;
                  `2 EXP 128`]
           S2N_SVTS_DIV_ADD) THEN ANTS_TAC THENL
     [UNDISCH_TAC `val(len:int64) < 2 EXP 64` THEN
      UNDISCH_TAC `val(b:int64) < 2 EXP 64` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------ *)
(* Signed and unsigned comparisons, sums and differences of 64-bit words,   *)
(* the loop test and the count as a signed number.                          *)
(* ------------------------------------------------------------------------ *)

let S2N_SVTS_GT0 = prove
 (`!m:int64. (~(val(word_sub m (word 0)) = 0) /\
              (ival(word_sub m (word 0)) < &0 <=>
               ~(ival m - &0 = ival(word_sub m (word 0)))))
             <=> &0 < ival m`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_SUB_0; INT_SUB_RZERO; VAL_EQ_0; GSYM IVAL_EQ_0] THEN
  INT_ARITH_TAC);;

let S2N_SVTS_IVAL_POS = prove
 (`!x:int64. &0 < ival x <=> 0 < val x /\ val x < 2 EXP 63`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` MSB_VAL) THEN
  MP_TAC(ISPEC `x:int64` IVAL_VAL) THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `bit 63 (x:int64)` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN REPEAT DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT; INT_OF_NUM_ADD;
              INT_OF_NUM_MUL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* The loop test (cmp x1, x5): n - (i + 1) = 0                              *)
let S2N_SVTS_CMP_N = prove
 (`!n i. n < 2 EXP 31 /\ i < n
         ==> (val(word_sub (word n:int64) (word_add (word i) (word 1))) = 0
              <=> n = i + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `word n:int64 = word(i + 1) <=> n = i + 1` MP_TAC THENL
   [REWRITE_TAC[WORD_EQ; CONG; DIMINDEX_64] THEN
    SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ (i + 1) MOD 2 EXP 64 = i + 1`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[]]);;

(* The unsigned comparison HI of cmp x2, x4                                 *)
let S2N_SVTS_HI = prove
 (`!a b:int64. (val b <= val a /\ ~(val(word_sub a b) = 0)) <=> val b < val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  ARITH_TAC);;

(* The value of a difference and of a sum of 64-bit words                   *)
let S2N_SVTS_VAL_SUB = prove
 (`!a b:int64. val b <= val a ==> val(word_sub a b) = val a - val b`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; ARITH_RULE `x <= y ==> ~(y < x)`] THEN
  ASM_SIMP_TAC[LE_REFL] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SVTS_VAL_ADD = prove
 (`!a b:int64. val a + val b < 2 EXP 64 ==> val(word_add a b) = val a + val b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_SVTS_BIT63 = prove
 (`!x:int64. bit 63 x <=> 2 EXP 63 <= val x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` MSB_VAL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The count as a signed number                                             *)
let S2N_SVTS_CNT_GT = prove
 (`!n. n < 2 EXP 31 ==> (&0 < ival(word n:int64) <=> 0 < n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SVTS_IVAL_POS] THEN
  SUBGOAL_THEN `val(word n:int64) = n` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------ *)
(* The scan of the entries left, from the accumulated total acc and the     *)
(* remaining offset r: valid if r < 2^63, r is at most the total of the     *)
(* entries left and the total less r added to acc is below 2^63. The        *)
(* statements of the loop, of the error block of the carry (the label       *)
(* loop1_exit2) and of the exit of the loop (the label loop1_exit1).        *)
(* ------------------------------------------------------------------------ *)

let s2n_svts_ok_gcc13_O2 = new_definition
 `s2n_svts_ok_gcc13_O2 (l:(int64#int64)list) (acc:int64) (r:int64) <=>
    val r < 2 EXP 63 /\ val r <= s2n_svts_total_gcc13_O2 l /\
    val acc + (s2n_svts_total_gcc13_O2 l - val r) < 2 EXP 63`;;

let S2N_SVTS_LOOP_STMT =
 `!(n:num) bufs out pc returnaddress stackpointer x29v tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ n < 2 EXP 31 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; bufs,16 * n] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * n] /\
     ~(out = word 0) /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; word_sub stackpointer (word 16),16;
          tlsb,libs2n_tls_size; bufs,16 * n]
     ==> !(l:(int64#int64)list) i acc r.
          ~(l = []) /\ i + LENGTH l = n
          ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_sendv_with_offset_total_size_loop1) /\
               read X30 s = returnaddress /\
               read SP s = word_sub stackpointer (word 16) /\
               read X29 s = word_sub stackpointer (word 16) /\
               read (memory :> bytes64(word_sub stackpointer (word 16))) s =
               x29v /\
               read (memory :> bytes64(word_add (word_sub stackpointer
                      (word 16)) (word 8))) s = returnaddress /\
               read X0 s = acc /\ read X1 s = word n /\
               read X2 s = r /\ read X3 s = out /\
               read X5 s = word i /\ read X7 s = word_add bufs (word 8) /\
               read (memory :> bytes(word_add bufs (word(16 * i)),
                                     16 * LENGTH l)) s =
               s2n_svts_words_gcc13_O2 l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = returnaddress /\
               (if s2n_svts_ok_gcc13_O2 l acc r then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word(val acc + s2n_svts_total_gcc13_O2 l - val r)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ARGUMENT))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(out,8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SVTS_E5_STMT =
 `!pc returnaddress stackpointer x29v tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_sendv_with_offset_total_size_loop1_exit2) /\
               read X30 s = returnaddress /\
               read SP s = word_sub stackpointer (word 16) /\
               read X29 s = word_sub stackpointer (word 16) /\
               read (memory :> bytes64(word_sub stackpointer (word 16))) s =
               x29v /\
               read (memory :> bytes64(word_add (word_sub stackpointer
                      (word 16)) (word 8))) s = returnaddress /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_INVALID_ARGUMENT)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SVTS_EXIT_STMT =
 `!pc returnaddress stackpointer x29v out acc r tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ~(out = word 0) /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_sendv_with_offset_total_size_loop1_exit1) /\
               read X30 s = returnaddress /\
               read SP s = word_sub stackpointer (word 16) /\
               read X29 s = word_sub stackpointer (word 16) /\
               read (memory :> bytes64(word_sub stackpointer (word 16))) s =
               x29v /\
               read (memory :> bytes64(word_add (word_sub stackpointer
                      (word 16)) (word 8))) s = returnaddress /\
               read X0 s = acc /\ read X2 s = r /\ read X3 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = returnaddress /\
               (if s2n_svts_ok_gcc13_O2 [] acc r then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word(val acc + s2n_svts_total_gcc13_O2 [] - val r)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ARGUMENT))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(out,8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------ *)
(* The proofs of the error block of the carry and of the exit of the loop:  *)
(* the offset left over (E3), the negative total (E4) and the store.        *)
(* ------------------------------------------------------------------------ *)

let S2N_SVTS_ENV_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest);;

let S2N_SVTS_EXIT_PROOF =
  S2N_SVTS_ENV_TAC THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `r:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ASM_CASES_TAC `bit 63 (acc:int64)` THENL
     [(* the total is negative as a signed number: the error of E4 *)
      SUBGOAL_THEN `~(s2n_svts_ok_gcc13_O2 [] acc (word 0))`
       (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(SPEC `acc:int64` S2N_SVTS_BIT63) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2;
                    VAL_WORD_0] THEN ARITH_TAC;
        ALL_TAC] THEN
      svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
      (* the total is valid: it is stored *)
      SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 [] acc (word 0)`
       (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(SPEC `acc:int64` S2N_SVTS_BIT63) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2;
                    VAL_WORD_0] THEN ARITH_TAC;
        ALL_TAC] THEN
      svts_run THEN S2N_FINAL_TAC THEN
      REWRITE_TAC[s2n_svts_total_gcc13_O2; VAL_WORD_0; ADD_CLAUSES; SUB_0;
                  WORD_VAL] THEN CONV_TAC WORD_RULE];
    (* the offset is not used up: the error of E3 *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `~(val(r:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(s2n_svts_ok_gcc13_O2 [] acc r)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
      UNDISCH_TAC `~(val(r:int64) = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE];;

let S2N_SVTS_EXIT = prove(S2N_SVTS_EXIT_STMT, S2N_SVTS_EXIT_PROOF);;

let S2N_SVTS_E5 = prove
 (S2N_SVTS_E5_STMT,
  S2N_SVTS_ENV_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE);;

(* The lemmas with the frame of the registers expanded, to be used by big    *)
(* steps.                                                                    *)

let S2N_SVTS_E5_X =
  REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] S2N_SVTS_E5;;

let S2N_SVTS_EXIT_X =
  REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] S2N_SVTS_EXIT;;

(* ------------------------------------------------------------------------ *)
(* The loop: the tactics of the step (the loop test, the exit and the       *)
(* induction hypothesis), the three paths by the remaining offset and the   *)
(* comparison of the entry with it, and the lemma.                          *)
(* ------------------------------------------------------------------------ *)

let S2N_SVTS_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* BIGSTEP with the lemma already in the goal: the state name is the next *)
let S2N_SVTS_BIGSTEP_TAC =
  W(fun (asl,w) ->
    let sv = rand(rand w) in
    let sn = fst(dest_var sv) in
    let k = int_of_string(String.sub sn 1 (String.length sn - 1)) in
    ARM_BIGSTEP_TAC svts_ex ("s" ^ string_of_int(k + 1)));;

(* drop assumptions *)
let S2N_SVTS_DROP tms =
  MAP_EVERY (fun tm ->
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = tm))) tms;;

let S2N_SVTS_LOOP_PREFIX =
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL
   [UNDISCH_TAC `i + LENGTH (CONS ((b:int64),(len:int64))
                            (t:(int64#int64)list)) = n` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`word_add bufs (word(16 * i)):int64`; `b:int64`; `len:int64`;
                `t:(int64#int64)list`; `s0:armstate`] S2N_SVTS_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (word_add bufs (word 8))
                  (word_shl (word i:int64) 4))) s0 = len` ASSUME_TAC THENL
   [SUBGOAL_THEN `word_add (word_add bufs (word 8))
                          (word_shl (word i:int64) 4) =
                  word_add (word_add (bufs:int64) (word(16 * i))) (word 8)`
      SUBST1_TAC THENL [CONV_TAC WORD_RULE; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ARM_STEPS_TAC svts_ex (1--5);;

(* the end of a leaf that ends with a lemma or the induction hypothesis: the
   postcondition in the assumptions (an if) gives the goal, by the
   equivalence F1 (used by S2N_FINAL_TAC) and the equation of the values F2 *)
let S2N_SVTS_OKFINISH okt =
  ASM_CASES_TAC okt THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];;

(* the tail: the loop test, then the exit (the lemma EXIT) or the next
   iteration (the induction hypothesis), for the accumulator accn and the
   remaining offset rn *)
let S2N_SVTS_TAIL_START =
  svts_run THEN
  MP_TAC(SPECL [`n:num`; `i:num`] S2N_SVTS_CMP_N) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `i + 1 = n`;;

let S2N_SVTS_OKTERM l accn rn =
  list_mk_comb(`s2n_svts_ok_gcc13_O2`,[l; accn; rn]);;

let S2N_SVTS_TAIL_LAST accn rn =
  SUBGOAL_THEN `t:(int64#int64)list = []` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `LENGTH(t:(int64#int64)list) = 0` MP_TAC THENL
     [UNDISCH_TAC `i + LENGTH (CONS ((b:int64),(len:int64))
                               (t:(int64#int64)list)) = n` THEN
      UNDISCH_TAC `i + 1 = n` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      REWRITE_TAC[LENGTH_EQ_NIL]];
    ALL_TAC] THEN
  S2N_PC_TAC [] THEN
  MP_TAC(SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                `x29v:int64`; `out:int64`; accn; rn; `tga:int64`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
         S2N_SVTS_EXIT_X) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SVTS_BIGSTEP_TAC THEN S2N_FINAL_TAC THEN
  S2N_SVTS_OKFINISH (S2N_SVTS_OKTERM `[]:(int64#int64)list` accn rn);;

let S2N_SVTS_TAIL_CONT accn rn =
  SUBGOAL_THEN `~(t:(int64#int64)list = [])` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(LENGTH(t:(int64#int64)list) = 0)` MP_TAC THENL
     [UNDISCH_TAC `i + LENGTH (CONS ((b:int64),(len:int64))
                               (t:(int64#int64)list)) = n` THEN
      UNDISCH_TAC `~(i + 1 = n)` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      REWRITE_TAC[LENGTH_EQ_NIL]];
    ALL_TAC] THEN
  S2N_PC_TAC [] THEN
  SUBGOAL_THEN `word_add (word_add (bufs:int64) (word (16 * i))) (word 16) =
                word_add bufs (word (16 * (i + 1)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ARITH_RULE `16 * (i + 1) = 16 * i + 16`; WORD_ADD] THEN
    CONV_TAC WORD_RULE; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
  FIRST_X_ASSUM(MP_TAC o
                REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] o
                SPECL [`i + 1`; accn; rn] o
                check S2N_SVTS_IS_ENSURES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i + LENGTH (CONS ((b:int64),(len:int64))
                            (t:(int64#int64)list)) = n` THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_SVTS_BIGSTEP_TAC THEN S2N_FINAL_TAC THEN
  S2N_SVTS_OKFINISH (S2N_SVTS_OKTERM `t:(int64#int64)list` accn rn);;

let S2N_SVTS_NOT_2P64 =
  SUBGOAL_THEN `~(2 EXP 64 <= val(acc:int64))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `acc:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ARITH_TAC; ALL_TAC];;

(* the error block of the carry, for the offset r and the total l *)
let S2N_SVTS_CARRY_TAC =
  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
   (SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`;
           `x29v:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
           `ev:num`] S2N_SVTS_E5)) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SVTS_BIGSTEP_TAC THEN S2N_FINAL_TAC;;

let S2N_SVTS_PATH_A1 =
  SUBGOAL_THEN `val(len:int64) < val(r:int64)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:int64`; `len:int64`] S2N_SVTS_HI) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub r len:int64) = val r - val len` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVTS_VAL_SUB THEN
    UNDISCH_TAC `val(len:int64) < val(r:int64)` THEN ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC svts_ex (6--11) THEN
  S2N_SVTS_NOT_2P64 THEN
  S2N_PC_TAC [ADD_CLAUSES] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (CONS ((b:int64),(len:int64))
                  (t:(int64#int64)list)) acc r <=>
                s2n_svts_ok_gcc13_O2 t acc (word_sub r len)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (t:(int64#int64)list) acc
                  (word_sub r len) ==>
                val acc + s2n_svts_total_gcc13_O2 (CONS ((b:int64),(len:int64))
                                                    t) - val r =
                val acc + s2n_svts_total_gcc13_O2 t - val(word_sub r len)`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_SVTS_DROP [`val(len:int64) < val(r:int64)`;
                 `val(word_sub r len:int64) = val r - val len`;
                 `~(2 EXP 64 <= val(acc:int64))`; `0 < val(r:int64)`;
                 `val(r:int64) < 2 EXP 63`] THEN
  S2N_SVTS_TAIL_START THENL
   [S2N_SVTS_TAIL_LAST `acc:int64` `word_sub r len:int64`;
    S2N_SVTS_TAIL_CONT `acc:int64` `word_sub r len:int64`];;

let S2N_SVTS_PATH_A2 =
  SUBGOAL_THEN `val(r:int64) <= val(len:int64)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:int64`; `len:int64`] S2N_SVTS_HI) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC svts_ex (6--11) THEN
  SUBGOAL_THEN `val(word_sub len r:int64) = val len - val r` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SVTS_VAL_SUB THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP 64 <= val(acc:int64) + val(word_sub len r:int64)` THENL
   [(* the carry *)
    SUBGOAL_THEN `~s2n_svts_ok_gcc13_O2 (CONS ((b:int64),(len:int64))
                    (t:(int64#int64)list)) acc r`
     ASSUME_TAC THENL
     [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
      S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_PC_TAC [] THEN S2N_SVTS_CARRY_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC [] THEN
  SUBGOAL_THEN `val(word_add acc (word_sub len r:int64):int64) =
                val acc + val len - val r` ASSUME_TAC THENL
   [MP_TAC(SPECL [`acc:int64`; `word_sub len r:int64`] S2N_SVTS_VAL_ADD) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(2 EXP 64 <= val(acc:int64) +
                                 val(word_sub len r:int64))` THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (CONS ((b:int64),(len:int64))
                  (t:(int64#int64)list)) acc r <=>
                s2n_svts_ok_gcc13_O2 t (word_add acc (word_sub len r))
                  (word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2; VAL_WORD_0] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (t:(int64#int64)list)
                  (word_add acc (word_sub len r)) (word 0) ==>
                val acc + s2n_svts_total_gcc13_O2 (CONS ((b:int64),(len:int64))
                                                    t) - val r =
                val(word_add acc (word_sub len r)) +
                s2n_svts_total_gcc13_O2 t - val(word 0:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2; VAL_WORD_0] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_SVTS_DROP [`val(r:int64) <= val(len:int64)`;
                 `val(word_sub len r:int64) = val len - val r`;
                 `val(word_add acc (word_sub len r:int64):int64) =
                  val acc + val len - val r`;
                 `0 < val(r:int64)`; `val(r:int64) < 2 EXP 63`;
                 `~(2 EXP 64 <= val(acc:int64) +
                                val(word_sub len r:int64))`] THEN
  S2N_SVTS_TAIL_START THENL
   [S2N_SVTS_TAIL_LAST `word_add acc (word_sub len r):int64` `word 0:int64`;
    S2N_SVTS_TAIL_CONT `word_add acc (word_sub len r):int64` `word 0:int64`];;

let S2N_SVTS_B_ARITH =
  FIRST_ASSUM(MP_TAC o check (fun th ->
    concl th = `val(r:int64) = 0 \/ 2 EXP 63 <= val(r:int64)`)) THEN
  S2N_VAL_ARITH_TAC;;

let S2N_SVTS_PATH_B =
  MP_TAC(SPEC `r:int64` S2N_SVTS_IVAL_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(r:int64) = 0 \/ 2 EXP 63 <= val(r:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(0 < val(r:int64) /\ val r < 2 EXP 63)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC svts_ex (6--7) THEN
  ASM_CASES_TAC `2 EXP 64 <= val(acc:int64) + val(len:int64)` THENL
   [(* the carry *)
    SUBGOAL_THEN `~s2n_svts_ok_gcc13_O2 (CONS ((b:int64),(len:int64))
                    (t:(int64#int64)list)) acc r`
     ASSUME_TAC THENL
     [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
      S2N_SVTS_B_ARITH; ALL_TAC] THEN
    S2N_PC_TAC [] THEN S2N_SVTS_CARRY_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC [] THEN
  SUBGOAL_THEN `val(word_add acc len:int64) = val acc + val len`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`acc:int64`; `len:int64`] S2N_SVTS_VAL_ADD) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(2 EXP 64 <= val(acc:int64) + val(len:int64))` THEN
      ARITH_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (CONS ((b:int64),(len:int64))
                  (t:(int64#int64)list)) acc r <=>
                s2n_svts_ok_gcc13_O2 t (word_add acc len) r` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN S2N_SVTS_B_ARITH; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_svts_ok_gcc13_O2 (t:(int64#int64)list)
                  (word_add acc len) r ==>
                val acc + s2n_svts_total_gcc13_O2 (CONS ((b:int64),(len:int64))
                                                    t) - val r =
                val(word_add acc len) + s2n_svts_total_gcc13_O2 t - val r`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN S2N_SVTS_B_ARITH; ALL_TAC] THEN
  S2N_SVTS_DROP [`~(0 < val(r:int64) /\ val r < 2 EXP 63)`;
                 `val(r:int64) = 0 \/ 2 EXP 63 <= val(r:int64)`;
                 `val(word_add acc len:int64) = val acc + val len`;
                 `~(2 EXP 64 <= val(acc:int64) + val(len:int64))`] THEN
  S2N_SVTS_TAIL_START THENL
   [S2N_SVTS_TAIL_LAST `word_add acc len:int64` `r:int64`;
    S2N_SVTS_TAIL_CONT `word_add acc len:int64` `r:int64`];;

let S2N_SVTS_STEP =
  S2N_SVTS_LOOP_PREFIX THEN
  ASM_CASES_TAC `&0 < ival(r:int64)` THENL
   [S2N_PC_TAC [S2N_SVTS_GT0] THEN
    MP_TAC(SPEC `r:int64` S2N_SVTS_IVAL_POS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `val(len:int64) <= val(r:int64) /\
                   ~(val(word_sub r len) = 0)` THENL
     [S2N_SVTS_PATH_A1; S2N_SVTS_PATH_A2];
    S2N_PC_TAC [S2N_SVTS_GT0] THEN S2N_SVTS_PATH_B];;

let S2N_SVTS_LOOP_PROOF =
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let len,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC len THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  LIST_INDUCT_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`h:int64#int64`,`h:int64#int64`) THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int64`; `len:int64`; `i:num`; `acc:int64`;
                       `r:int64`] THEN
  STRIP_TAC THEN S2N_SVTS_STEP;;

let S2N_SVTS_LOOP = prove(S2N_SVTS_LOOP_STMT, S2N_SVTS_LOOP_PROOF);;

(* ------------------------------------------------------------------------ *)
(* The proof of the theorem: a NULL out, an empty array (the offset must    *)
(* be 0), a NULL array with a positive count, and otherwise the loop.       *)
(* ------------------------------------------------------------------------ *)

let S2N_SVTS_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`bufs:int64`; `iovs:(int64#int64)list`;
    `offs:int64`; `out:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let len,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC len THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest);;

let S2N_SVTS_PRES_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29`;;

let S2N_SVTS_OK_VALID = prove
 (`!(iovs:(int64#int64)list) offs.
     s2n_svts_ok_gcc13_O2 iovs (word 0) offs <=>
     s2n_svts_valid_gcc13_O2 iovs offs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_svts_ok_gcc13_O2; s2n_svts_valid_gcc13_O2; VAL_WORD_0;
              ADD_CLAUSES] THEN CONV_TAC TAUT);;

let S2N_SVTS_MAIN_PROOF =
  S2N_SVTS_SETUP_TAC THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* a NULL out *)
    S2N_SVTS_PRES_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  S2N_SVTS_PRES_TAC THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `iovs:(int64#int64)list = []` THENL
   [(* an empty array *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN svts_run THEN
    S2N_PC_TAC [LENGTH; WORD_SUB_0; VAL_WORD_0; COND_ID; NOT_CLAUSES;
                AND_CLAUSES] THEN
    svts_run THEN
    S2N_PC_TAC [LENGTH; WORD_SUB_0; VAL_WORD_0; COND_ID; NOT_CLAUSES;
                AND_CLAUSES] THEN
    svts_run THEN
    ASM_CASES_TAC `offs:int64 = word 0` THENL
     [SUBGOAL_THEN `s2n_svts_valid_gcc13_O2 [] offs`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REWRITE_TAC[s2n_svts_valid_gcc13_O2; s2n_svts_total_gcc13_O2;
                        VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val(offs:int64) = 0` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
      S2N_PC_TAC [] THEN svts_run THEN S2N_FINAL_TAC THEN
      REWRITE_TAC[s2n_svts_total_gcc13_O2; SUB_0] THEN CONV_TAC WORD_RULE;
      SUBGOAL_THEN `~s2n_svts_valid_gcc13_O2 [] offs`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[s2n_svts_valid_gcc13_O2; s2n_svts_total_gcc13_O2] THEN
        UNDISCH_TAC `~(offs:int64 = word 0)` THEN
        REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(val(offs:int64) = 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
      S2N_PC_TAC [] THEN svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < LENGTH(iovs:(int64#int64)list)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `iovs:(int64#int64)list` LENGTH_EQ_NIL) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ival(word(LENGTH(iovs:(int64#int64)list)):int64)`
   ASSUME_TAC THENL
   [MP_TAC(SPEC `LENGTH(iovs:(int64#int64)list)` S2N_SVTS_CNT_GT) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `bufs:int64 = word 0` THENL
   [(* a NULL array with a positive count *)
    SUBGOAL_THEN `val(word_sub bufs (word 0):int64) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB_0; VAL_WORD_0]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN svts_run THEN
    S2N_PC_TAC [COND_ID; S2N_SVTS_GT0] THEN
    svts_run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* the loop *)
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN svts_run THEN
  S2N_PC_TAC [WORD_SUB_0; VAL_EQ_0] THEN
  ARM_STEPS_TAC svts_ex (7--11) THEN
  S2N_PC_TAC [S2N_SVTS_GT0] THEN
  ARM_STEPS_TAC svts_ex [12] THEN
  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
   (SPECL [`LENGTH(iovs:(int64#int64)list)`; `bufs:int64`; `out:int64`;
           `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
           `x29_init:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
           `ev:num`] S2N_SVTS_LOOP)) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES] o
    SPECL [`iovs:(int64#int64)list`; `0`; `word 0:int64`; `offs:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_SVTS_BIGSTEP_TAC THEN S2N_FINAL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SVTS_OK_VALID; VAL_WORD_0; ADD_CLAUSES]) THEN
  ASM_CASES_TAC `s2n_svts_valid_gcc13_O2 iovs offs` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

let S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_SVTS_MAIN_PROOF);;
