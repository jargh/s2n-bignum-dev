(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_writev_bytes_spec.ml. The loop over   *)
(* the iovecs is proved by the lemma S2N_SWB_LOOP, from its header (0x3c8a0) *)
(* to the return, by induction on the number k of iovecs left: an iovec is   *)
(* skipped (its length is at most the bytes still to skip), or it ends the   *)
(* function with an error report (a remaining length of 2^32 or more, or a   *)
(* NULL base), or bytes are copied from it by s2n_ensure_memmove_trace (none *)
(* when no bytes are left to copy); then the function returns, when no bytes *)
(* are left or it was the last iovec, or comes back to the header, where the *)
(* induction hypothesis is used as a big step. The lemma carries the bytes   *)
(* copied so far (pre, d bytes at dst) and has the frame of the whole        *)
(* destination. The array of iovecs and their buffers are given by a         *)
(* predicate CT of the state that the frame preserves (for this function,    *)
(* s2n_swb_iovs_gcc13_O2, preserved by S2N_SWB_IOVS_PRESERVED), with the     *)
(* assumption CT s0: at the header, the frame of the path so far gives CT    *)
(* there. The main proof has the error reports before the loop (a NULL       *)
(* stuffer, a NULL iov, a failed s2n_stuffer_reserve_space and a NULL data   *)
(* pointer with a nonzero size), the stores of the cursors and the flags,    *)
(* and the entry to the loop, for a NULL data pointer with a size of 0 (no   *)
(* copy) or the data pointer at the write cursor. The calls of               *)
(* s2n_blob_validate cannot fail. The stack pointer is rebased so that the   *)
(* frames of the function and of its callees are at offsets from one        *)
(* variable.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_writev_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITEV_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_writev_bytes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the loop: values of 64-bit words, the conditions of the    *)
(* branches (HI after a SUBS or CMP, the test of the count), the next iovec, *)
(* differences, non-NULL addresses, adjacent regions and the bytes copied.   *)
(* ------------------------------------------------------------------------- *)

let S2N_SWB_VAL_WORD = prove
 (`!n. n < 2 EXP 64 ==> val(word n:int64) = n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let S2N_SWB_HI = prove
 (`!(x:int64) k.
     k < 2 EXP 64
     ==> (k <= val x /\ ~(val(word_sub x (word k)) = 0) <=> k < val x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; S2N_SWB_VAL_WORD] THEN
  ASM_CASES_TAC `k <= val(x:int64)` THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_SWB_HI2 = prove
 (`!x y:int64. val y <= val x /\ ~(val(word_sub x y) = 0) <=> val y < val x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_CASES_TAC `val(y:int64) <= val(x:int64)` THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_SWB_HI32 = prove
 (`!(x:int64).
     4294967295 <= val x /\ ~(val(word_sub x (word 4294967295)) = 0) <=>
     2 EXP 32 <= val x`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x:int64`; `4294967295`] S2N_SWB_HI) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let S2N_SWB_COUNT_EQ = prove
 (`!(count:int64) i.
     i + 1 <= val count
     ==> (val(word_sub count (word_add (word i) (word 1))) = 0 <=>
          i + 1 = val count)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  MP_TAC(ISPEC `count:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word(i + 1):int64) = i + 1` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SWB_VAL_WORD THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC);;

let S2N_SWB_COUNT_EQ2 = prove
 (`!(count:int64) i.
     i + 1 <= val count
     ==> (val(word_sub count (word(i + 1))) = 0 <=> i + 1 = val count)`,
  REWRITE_TAC[WORD_ADD; S2N_SWB_COUNT_EQ]);;

let S2N_SWB_NEXT = prove
 (`!(iov:int64) i.
     word_add (word_add iov (word (16 * i))) (word 16) =
     word_add iov (word (16 * (i + 1)))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `16 * (i + 1) = 16 * i + 16`]);;

let S2N_SWB_SUB_WORD = prove
 (`!(n:int64) k. val n <= k ==> word_sub (word k) n = word(k - val n)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
  ASM_SIMP_TAC[WORD_SUB]);;

let S2N_SWB_SUB_WORD2 = prove
 (`!(n:int64) k. k <= val n ==> word_sub n (word k) = word(val n - k)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  ASM_SIMP_TAC[WORD_SUB]);;

let S2N_SWB_ADD_SUB = prove
 (`!(x:int64) k. word_sub (word_add x (word k)) (word k) = x`,
  CONV_TAC WORD_RULE);;

let S2N_SWB_AVAIL = prove
 (`!(n:int64) skip. skip < val n
                    ==> val(word_sub n (word skip):int64) = val n - skip`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `n:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
  SUBGOAL_THEN `skip < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; S2N_SWB_VAL_WORD; LT_IMP_LE]);;

let S2N_SWB_NONNULL = prove
 (`!(a:int64) d t.
     ~(a = word 0) /\ val a + t <= 2 EXP 64 /\ d < t
     ==> ~(word_add a (word d) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d MOD 2 EXP 64 = d /\
                (val(a:int64) + d) MOD 2 EXP 64 = val a + d`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SWB_ADJ = prove
 (`!(a:int64) d m. d + m <= 2 EXP 64
                   ==> nonoverlapping (a,d) (word_add a (word d),m)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let S2N_SWB_SHIFT = prove
 (`!pre d x a v.
     pre + 2 EXP (8 * d) * (x + 2 EXP (8 * a) * v) =
     (pre + 2 EXP (8 * d) * x) + 2 EXP (8 * (d + a)) * v`,
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC; ADD_ASSOC]);;

let S2N_SWB_ADDR = prove
 (`!(a:int64) d e. word_add (word_add a (word d)) (word e) =
                   word_add a (word(d + e))`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_SWB_READ_BYTES = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (N DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_SWB_JOIN = prove
 (`!(a:int64) d m s.
     read (memory :> bytes(a,d + m)) s =
     read (memory :> bytes(a,d)) s +
     2 EXP (8 * d) * read (memory :> bytes(word_add a (word d),m)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;


(* ------------------------------------------------------------------------- *)
(* The loop, from its header to the return, for the k iovecs from the index  *)
(* i, skip bytes still to skip, left bytes still to copy, the destination    *)
(* dst of total bytes, of which the d first ones have been written with the  *)
(* value pre, the pointer p for the next ones (dst + d if left is not 0) and *)
(* the saved registers in the frame. CT gives the iovecs.                    *)
(* ------------------------------------------------------------------------- *)

let s2n_swb_frame_gcc13_O2 = new_definition
 `s2n_swb_frame_gcc13_O2 (stackpointer:int64) (dst:int64) (total:num)
                         (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160);
              memory :> bytes(dst,total);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_SWB_LOOP_STMT =
 `!pc iov count base len cont CT dst total stackpointer tga mmf tlsb ea el ev
   x19v x20v x21v x22v x23v x24v x25v x26v x29v x30v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     (!s s'. CT s /\ s2n_swb_frame_gcc13_O2 stackpointer dst total tlsb s s'
             ==> CT s') /\
     (!s. CT s
          ==> !j. j < val(count:int64)
                  ==> read (memory :> bytes64(word_add iov (word(16 * j)))) s =
                      base j /\
                      read (memory :> bytes64(word_add iov (word(16 * j + 8))))
                           s = len j /\
                      read (memory :> bytes(base j,val(len j))) s = cont j) /\
     (!j. j < val count
          ==> val(base j:int64) + val(len j:int64) <= 2 EXP 64 /\
              nonoverlapping (base j,val(len j))
                             (word_sub stackpointer (word 160),160)) /\
     total < 2 EXP 32 /\ val(dst:int64) + total <= 2 EXP 64 /\
     (~(total = 0) ==> ~(dst = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (dst,total))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; ea,el]
     ==> !k i skip left d p pre.
           i + k = val count /\ 0 < k /\ skip < 2 EXP 64 /\
           d + left <= total /\
           (~(left = 0) ==> p = word_add dst (word d))
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + 0x3c8a0) /\
                     read SP s = word_sub stackpointer (word 80) /\
                     read X20 s = word_add iov (word(16 * i)) /\
                     read X22 s = count /\ read X24 s = word i /\
                     read X1 s = word skip /\ read X21 s = word left /\
                     read X26 s = p /\ read X25 s = word 4294967295 /\
                     read X23 s = word 0 /\
                     read (memory :> bytes64(word_sub stackpointer (word 80)))
                          s = x29v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 8))) s = x30v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 16))) s =
                     x19v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 24))) s =
                     x20v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 32))) s =
                     x21v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 40))) s =
                     x22v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 48))) s =
                     x23v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 56))) s =
                     x24v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 64))) s =
                     x25v /\
                     read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 80)) (word 72))) s =
                     x26v /\
                     CT s /\
                     read (memory :> bytes(dst,d)) s = pre /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_memmove))) s =
                     mmf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\ read SP s = stackpointer /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X23 s = x23v /\ read X24 s = x24v /\
                     read X25 s = x25v /\ read X26 s = x26v /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     (if FST(s2n_stuffer_writev_result_gcc13_O2 base len cont
                              k i skip left) = 0 then
                        read X0 s = word 0 /\
                        read (memory :> bytes(dst,
                               d + FST(SND(s2n_stuffer_writev_result_gcc13_O2
                                            base len cont k i skip left)))) s =
                        pre + 2 EXP (8 * d) *
                        SND(SND(s2n_stuffer_writev_result_gcc13_O2 base len
                                 cont k i skip left))
                      else
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word(FST(s2n_stuffer_writev_result_gcc13_O2 base len
                                  cont k i skip left))))
                (s2n_swb_frame_gcc13_O2 stackpointer dst total tlsb)`;;

(* The facts of the iovec i at s, from CT s                                  *)

let S2N_SWB_CT_FACTS_TAC s =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `CT:armstate->bool`)) (concl th) &&
       not(can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "s2n_swb_frame_gcc13_O2")) (concl th))
    then MP_TAC(SPEC s th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* CT at the current state, from CT s0 and the frame so far                  *)

let S2N_SWB_CT_NOW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_comb(`CT:armstate->bool`,s)) ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_swb_frame_gcc13_O2")) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_swb_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    S2N_SWB_ADD_SUB] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC]);;

(* The induction hypothesis, for the new values tms                          *)

let S2N_SWB_IH_TAC tms =
  FIRST_ASSUM(MP_TAC o SPECL tms o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
        (concl th)));;

let S2N_SWB_LOOP = prove
 (S2N_SWB_LOOP_STMT,
  let ex = S2N_STUFFER_WRITEV_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let mtargs dstp srcp lent xt =
    [dstp; srcp; lent; xt; `pc:num`;
     `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] in
  MAP_EVERY X_GEN_TAC [`pc:num`; `iov:int64`; `count:int64`;
    `base:num->int64`; `len:num->int64`; `cont:num->num`;
    `CT:armstate->bool`; `dst:int64`; `total:num`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT_REFL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `skip:num`; `left:num`; `d:num`;
                       `p:int64`; `pre:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `i < val(count:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "nonoverlapping"))
      (concl th) &&
    not(can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ensures"))
      (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_stuffer_writev_result_gcc13_O2] THEN
  REWRITE_TAC[s2n_swb_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ABBREV_TAC `b = (base:num->int64) i` THEN
  ABBREV_TAC `n = (len:num->int64) i` THEN
  ABBREV_TAC `c = (cont:num->num) i` THEN
  SUBGOAL_THEN `left < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `d + left <= total` THEN UNDISCH_TAC `total < 2 EXP 32` THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(n:int64) <= skip` THEN ASM_REWRITE_TAC[] THENL
   [(* The iovec is skipped *)
    SUBGOAL_THEN `~(skip < val(n:int64))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `k = 0` THENL
     [(* and it is the last one *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `i + 1 = val(count:int64)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[s2n_stuffer_writev_result_gcc13_O2; ADD_CLAUSES;
                  MULT_CLAUSES] THEN
      ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
      S2N_SWB_CT_FACTS_TAC `s0:armstate` THEN
      ARM_STEPS_TAC ex (1--4) THEN
      S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `skip < 2 EXP 64`);
                 MATCH_MP S2N_SWB_HI (ASSUME `skip < 2 EXP 64`)] THEN
      ARM_STEPS_TAC ex (5--9) THEN
      S2N_PC_TAC[MATCH_MP S2N_SWB_COUNT_EQ
       (MATCH_MP (ARITH_RULE `i + 1 = c ==> i + 1 <= c`)
        (ASSUME `i + 1 = val(count:int64)`))] THEN
      ARM_STEPS_TAC ex (10--17) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      (* back to the header for the next one *)
      SUBGOAL_THEN `i + 1 < val(count:int64) /\ ~(i + 1 = val count) /\
                    (i + 1) + k = val count /\ 0 < k /\
                    skip - val(n:int64) < 2 EXP 64`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
      S2N_SWB_CT_FACTS_TAC `s0:armstate` THEN
      ARM_STEPS_TAC ex (1--4) THEN
      S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `skip < 2 EXP 64`);
                 MATCH_MP S2N_SWB_HI (ASSUME `skip < 2 EXP 64`)] THEN
      ARM_STEPS_TAC ex (5--9) THEN
      S2N_PC_TAC[MATCH_MP S2N_SWB_COUNT_EQ
       (MATCH_MP (ARITH_RULE `i + 1 < c ==> i + 1 <= c`)
        (ASSUME `i + 1 < val(count:int64)`))] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_SWB_NEXT; GSYM WORD_ADD;
        MATCH_MP S2N_SWB_SUB_WORD (ASSUME `val(n:int64) <= skip`)]) THEN
      S2N_SWB_CT_NOW_TAC THEN
      S2N_SWB_IH_TAC [`i + 1`; `skip - val(n:int64)`; `left:num`;
                         `d:num`; `p:int64`; `pre:num`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[s2n_swb_frame_gcc13_O2;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  S2N_SWB_ADD_SUB] THEN
      ARM_BIGSTEP_TAC ex "s10" THEN S2N_FINAL_TAC];
    ALL_TAC] THEN
  (* Bytes are taken from this iovec: the test of its remaining length *)
  SUBGOAL_THEN `skip < val(n:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_SWB_CT_FACTS_TAC `s0:armstate` THEN
  ARM_STEPS_TAC ex (1--4) THEN
  S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `skip < 2 EXP 64`);
             MATCH_MP S2N_SWB_HI (ASSUME `skip < 2 EXP 64`)] THEN
  ARM_STEPS_TAC ex (5--6) THEN
  ASM_CASES_TAC `2 EXP 32 <= val(n:int64) - skip` THEN
  ASM_REWRITE_TAC[] THEN
  S2N_PC_TAC[S2N_SWB_HI32; MATCH_MP S2N_SWB_AVAIL
              (ASSUME `skip < val(n:int64)`)] THENL
   [(* A remaining length of 2^32 or more *)
    run THEN S2N_FINAL_TAC THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (7--12) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SWB_HI2;
    MATCH_MP S2N_SWB_AVAIL (ASSUME `skip < val(n:int64)`);
    MATCH_MP S2N_SWB_VAL_WORD (ASSUME `left < 2 EXP 64`); NOT_LT]) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  S2N_PC_TAC[VAL_EQ_0] THENL
   [(* A NULL base *)
    run THEN S2N_FINAL_TAC THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `left <= val(n:int64) - skip` THEN ASM_REWRITE_TAC[] THENL
   [(* The bytes left are in this iovec *)
    ASM_CASES_TAC `left = 0` THENL
     [(* none *)
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ARM_STEPS_TAC ex [13] THEN S2N_PC_TAC[VAL_WORD_0] THEN
      ARM_STEPS_TAC ex (14--17) THEN
      S2N_PC_TAC[WORD_SUB_REFL; VAL_WORD_0; WORD_ADD_0] THEN
      ARM_STEPS_TAC ex (18--24) THEN S2N_FINAL_TAC THEN
      REWRITE_TAC[MULT_CLAUSES; EXP; MOD_1; ADD_CLAUSES] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the copy of the bytes left, and the return *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_imp(concl th) && lhand(concl th) = `~(left = 0)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `d < total` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`d + left <= total`; `~(left = 0)`] THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `skip + left <= val(n:int64)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`left <= val(n:int64) - skip`;
                             `skip < val(n:int64)`] THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(dst:int64 = word 0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `~(total = 0)`)) THEN
      UNDISCH_TAC `d < total` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(word_add (dst:int64) (word d) = word 0)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC S2N_SWB_NONNULL THEN EXISTS_TAC `total:num` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(word_add (b:int64) (word skip) = word 0)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC S2N_SWB_NONNULL THEN EXISTS_TAC `val(n:int64)` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `c:num`)) THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP S2N_SWB_READ_BYTES
      (CONJ th (ASSUME `skip + left <= val(n:int64)`)))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `left <= val(n:int64) - skip`]) THEN
    SUBGOAL_THEN `nonoverlapping (dst:int64,d) (word_add dst (word d),left)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SWB_ADJ THEN
      MAP_EVERY UNDISCH_TAC [`d + left <= total`; `total < 2 EXP 32`] THEN
      ARITH_TAC; ALL_TAC] THEN
    ARM_STEPS_TAC ex [13] THEN
    S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `left < 2 EXP 64`)] THEN
    ARM_STEPS_TAC ex [14] THEN
    ASSUME_TAC(MATCH_MP S2N_SWB_VAL_WORD (ASSUME `left < 2 EXP 64`)) THEN
    mt (mtargs `word_add dst (word d):int64` `word_add b (word skip):int64`
               `word left:int64`
               `(c DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * left)`) 15 THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `val(word left:int64) = left`)) THEN
    ARM_STEPS_TAC ex [16] THEN S2N_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (17--20) THEN
    S2N_PC_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
    ARM_STEPS_TAC ex (21--27) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_SWB_JOIN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The whole rest of this iovec is copied *)
  ABBREV_TAC `a = val(n:int64) - skip` THEN
  SUBGOAL_THEN `a < 2 EXP 32 /\ 0 < a /\ a < left /\
                skip + a <= val(n:int64) /\ ~(left = 0) /\ a <= left /\
                a < 2 EXP 64 /\ left - a < 2 EXP 64 /\ ~(left - a = 0) /\
                ~(a = 0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(n:int64) - skip = a`; `skip < val(n:int64)`;
      `~(2 EXP 32 <= a)`; `~(left <= a)`; `left < 2 EXP 64`] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (n:int64) (word skip) = word a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC S2N_SWB_SUB_WORD2 THEN
    UNDISCH_TAC `skip < val(n:int64)` THEN ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(left <= a)`;
    ASSUME `word_sub (n:int64) (word skip) = word a`]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     is_imp(concl th) && lhand(concl th) = `~(left = 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `d < total /\ d + a < total /\ (d + a) + (left - a) <= total`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`d + left <= total`; `a < left`] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(dst:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(total = 0)`)) THEN
    UNDISCH_TAC `d < total` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (dst:int64) (word d) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SWB_NONNULL THEN EXISTS_TAC `total:num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add (b:int64) (word skip) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SWB_NONNULL THEN EXISTS_TAC `val(n:int64)` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `c:num`)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP S2N_SWB_READ_BYTES
    (CONJ th (ASSUME `skip + a <= val(n:int64)`)))) THEN
  SUBGOAL_THEN `nonoverlapping (dst:int64,d) (word_add dst (word d),a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SWB_ADJ THEN
    MAP_EVERY UNDISCH_TAC [`d + a < total`; `total < 2 EXP 32`] THEN
    ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC ex [13] THEN
  S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `a < 2 EXP 64`)] THEN
  ARM_STEPS_TAC ex [14] THEN
  ASSUME_TAC(MATCH_MP S2N_SWB_VAL_WORD (ASSUME `a < 2 EXP 64`)) THEN
  mt (mtargs `word_add dst (word d):int64` `word_add b (word skip):int64`
             `word a:int64`
             `(c DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * a)`) 15 THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `val(word a:int64) = a`)) THEN
  ARM_STEPS_TAC ex [16] THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (17--20) THEN
  SUBGOAL_THEN `word_sub (word left) (word a):int64 = word(left - a)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  S2N_PC_TAC[MATCH_MP S2N_SWB_VAL_WORD (ASSUME `left - a < 2 EXP 64`)] THEN
  ARM_STEPS_TAC ex (21--24) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SWB_NEXT; GSYM WORD_ADD;
    S2N_SWB_ADDR]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `word_sub (word left) (word a):int64 = word(left - a)`]) THEN
  ASM_CASES_TAC `k = 0` THENL
   [(* and it was the last one *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `i + 1 = val(count:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `i + SUC 0 = val(count:int64)` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_PC_TAC[MATCH_MP S2N_SWB_COUNT_EQ2
     (MATCH_MP (ARITH_RULE `i + 1 = c ==> i + 1 <= c`)
      (ASSUME `i + 1 = val(count:int64)`))] THEN
    ARM_STEPS_TAC ex (25--31) THEN
    REWRITE_TAC[s2n_stuffer_writev_result_gcc13_O2; ADD_CLAUSES;
                MULT_CLAUSES] THEN
    S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_SWB_JOIN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* back to the header for the next one, with the bytes so far *)
  SUBGOAL_THEN `i + 1 < val(count:int64) /\ ~(i + 1 = val count) /\
                (i + 1) + k = val count /\ 0 < k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`i + SUC k = val(count:int64)`; `~(k = 0)`] THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_PC_TAC[MATCH_MP S2N_SWB_COUNT_EQ2
     (MATCH_MP (ARITH_RULE `i + 1 < c ==> i + 1 <= c`)
      (ASSUME `i + 1 < val(count:int64)`))] THEN
  S2N_SWB_CT_NOW_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(dst,d + a)) s24 =
    pre + 2 EXP (8 * d) * (c DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_SWB_JOIN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC; S2N_SWB_SHIFT] THEN
  S2N_SWB_IH_TAC [`i + 1`; `0`; `left - a`; `d + a`;
    `word_add dst (word(d + a)):int64`;
    `pre + 2 EXP (8 * d) * (c DIV 2 EXP (8 * skip)) MOD 2 EXP (8 * a)`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[s2n_swb_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              S2N_SWB_ADD_SUB] THEN
  ARM_BIGSTEP_TAC ex "s25" THEN S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The iovecs as a predicate of the state, and its preservation by a frame   *)
(* that writes the stack, the cursors and flags of the stuffer, the          *)
(* destination and the thread-local block, which contains that of the loop. *)
(* ------------------------------------------------------------------------- *)

let s2n_swb_iovs_gcc13_O2 = new_definition
 `s2n_swb_iovs_gcc13_O2 (iov:int64) (count:int64) (base:num->int64)
     (len:num->int64) (cont:num->num) (s:armstate) <=>
    !j. j < val count
        ==> read (memory :> bytes64(word_add iov (word(16 * j)))) s =
            base j /\
            read (memory :> bytes64(word_add iov (word(16 * j + 8)))) s =
            len j /\
            read (memory :> bytes(base j,val(len j))) s = cont j`;;

(* A read over the writes of a frame, with the nonoverlapping facts of the   *)
(* assumptions                                                               *)

let S2N_SWB_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_SWB_IOVS_PRESERVED = prove
 (`!iov count base len cont sp stuffer dst total tlsb.
     ALL (nonoverlapping (iov,16 * val count))
         [word_sub sp (word 160),160; word_add stuffer (word 28),9;
          dst,total; tlsb,libs2n_tls_size] /\
     (!j. j < val count
          ==> ALL (nonoverlapping (base j,val(len j)))
               [word_sub sp (word 160),160; word_add stuffer (word 28),9;
                dst,total; tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_swb_iovs_gcc13_O2 iov count base len cont s /\
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X29; X30;
                       SP] ,,
            MAYCHANGE [memory :> bytes(word_sub sp (word 160),160);
                       memory :> bytes(word_add stuffer (word 28),9);
                       memory :> bytes(dst,total);
                       memory :> bytes(tlsb,libs2n_tls_size)]) s s'
           ==> s2n_swb_iovs_gcc13_O2 iov count base len cont s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_swb_iovs_gcc13_O2] THEN DISCH_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `cont:num->num`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `16 * j + 16 <= 16 * val(count:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `j < val(count:int64)` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t = (base:num->int64) j` THEN
  ABBREV_TAC `m = (len:num->int64) j` THEN
  REPEAT CONJ_TAC THEN S2N_SWB_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_SWB_LOOP_FRAME_SUB = prove
 (`!sp stuffer dst total tlsb s s'.
     s2n_swb_frame_gcc13_O2 sp dst total tlsb s s'
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X29; X30;
                     SP] ,,
          MAYCHANGE [memory :> bytes(word_sub sp (word 160),160);
                     memory :> bytes(word_add stuffer (word 28),9);
                     memory :> bytes(dst,total);
                     memory :> bytes(tlsb,libs2n_tls_size)]) s s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_swb_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_TAC THEN S2N_MONOTONE_MAYCHANGE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rest of the arithmetic of the function: the destination (in range,   *)
(* and the write cursor recomputed from the new one), the high water mark    *)
(* that CSEL computes, the flags with the tainted bit, and the zero          *)
(* extensions of the 32-bit arguments.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SWB_DST_BOUND = prove
 (`!(b:int64) (w:int32) (s:int32) (bs:int32).
     val w + val s <= val bs /\ val b + val bs <= 2 EXP 64
     ==> val(word_add b (word(val w))) + val s <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `w:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(w:int32) MOD 2 EXP 64 = val w` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(b:int64) + val(w:int32) < 2 EXP 64` THENL
   [ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(b:int64) + val(w:int32) = 2 EXP 64 /\ val(s:int32) = 0`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[MOD_REFL] THEN ARITH_TAC);;

let S2N_SWB_CURSOR = prove
 (`!wc n:int32.
     val wc + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n wc):int64) (word_zx n) =
         word(val wc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_SWB_CURSOR2 = prove
 (`!wc n:int32.
     val wc + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n wc):int64) (word(val n)) =
         word(val wc)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`wc:int32`; `n:int32`] S2N_SWB_CURSOR) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [word_zx] THEN
  REWRITE_TAC[]);;

let S2N_SWB_HWM = prove
 (`!(hwm:int32) (x:int32) (wc:int32).
     val wc + val x < 2 EXP 32
     ==> (if &(val hwm) - &(val (word_add x wc)):int =
             &(val (word_sub hwm (word_add x wc)))
          then hwm else word_add x wc) =
         word(MAX (val hwm) (val wc + val x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NOCARRY_WORD_SUB] THEN
  SUBGOAL_THEN `val(word_add (x:int32) wc) = val wc + val x` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
    ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THENL
     [SUBGOAL_THEN `val(wc:int32) + val(x:int32) = val(hwm:int32)`
      SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[WORD_VAL]];
      REWRITE_TAC[WORD_VAL]];
    COND_CASES_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE;
      ASM_ARITH_TAC]]);;

let S2N_SWB_FLAGS = prove
 (`!fl:byte. word_zx(word_or (word_zx fl:int32) (word 4)):byte =
             word_or fl (word 4)`,
  CONV_TAC WORD_BLAST);;

let S2N_SWB_ZX4 = prove
 (`!x:int64. word_zx(word_zx(word_zx(word_zx x:int32):int64):int32):int64 =
             word(val(word_zx x:int32))`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  GEN_REWRITE_TAC LAND_CONV [word_zx] THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The loop lemma for the frame of the function: the destination at the     *)
(* write cursor, of the size bytes, and the stack pointer rebased.           *)
(* ------------------------------------------------------------------------- *)

let S2N_SWB_LOOP_AT =
  let th1 = SPECL [`pc:num`; `iov:int64`; `count:int64`; `base:num->int64`;
    `len:num->int64`; `cont:num->num`;
    `s2n_swb_iovs_gcc13_O2 iov count base len cont`;
    `word_add bdata (word(val(wc:int32))):int64`;
    `val(word_zx(x4:int64):int32)`] S2N_SWB_LOOP in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
             (WORD_FORALL_OFFSET_RULE 160 th1) in
  SPECL [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`; `x23_init:int64`; `x24_init:int64`;
    `x25_init:int64`; `x26_init:int64`; `x29_init:int64`;
    `returnaddress:int64`] th2;;

(* The fact read Wn s = v from that about Xn                                 *)

let S2N_SWB_W_TAC r s v =
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(
      `read:(armstate,int32)component->armstate->int32`,r),s),v))
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The main proof.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITEV_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rs = sim S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let bvargs = [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and rsargs = [`stuffer:int64`; `word_zx (x4:int64):int32`; `bsize:int32`;
                `wc:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate", (fun k -> bv bvargs k);
    layout "s2n_stuffer_reserve_space", (fun k -> rs rsargs k)]) in
  let preserve regs =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    MAP_EVERY (fun (n,r) -> ENSURES_PRESERVED_TAC n r) regs in
  let x29 = "x29_init",`X29` and x19 = "x19_init",`X19`
  and x20 = "x20_init",`X20` and x21 = "x21_init",`X21`
  and x22 = "x22_init",`X22` and x23 = "x23_init",`X23`
  and x24 = "x24_init",`X24` and x25 = "x25_init",`X25`
  and x26 = "x26_init",`X26` in
  (* For a stuffer and an iov that are not NULL: the path to the return of *)
  (* s2n_stuffer_reserve_space, with offs and size the low halves of X3    *)
  (* and X4, and the iovecs as the predicate at s0                         *)
  let prefix =
    preserve [x29; x19; x20; x21; x22; x23; x24; x25; x26] THEN
    GHOST_INTRO_TAC `x3:int64` `read X3` THEN
    GHOST_INTRO_TAC `x4:int64` `read X4` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `offs:int32` `x3:int64` THEN
    S2N_WARG_TAC `size:int32` `x4:int64` THEN
    SUBGOAL_THEN `s2n_swb_iovs_gcc13_O2 iov count base len cont s0`
    ASSUME_TAC THENL
     [REWRITE_TAC[s2n_swb_iovs_gcc13_O2] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--12) THEN bv bvargs 13 THEN
    ARM_STEPS_TAC ex (14--19) THEN bv bvargs 20 THEN
    ARM_STEPS_TAC ex (21--24) THEN
    S2N_SWB_W_TAC `W1` `s24:armstate` `word_zx (x4:int64):int32` THEN
    rs rsargs 25
  (* The stored cursor, high water mark and flags in their final forms *)
  and stuffer_tac =
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_SWB_FLAGS;
      MATCH_MP S2N_SWB_HWM
       (ASSUME `val(wc:int32) + val(word_zx(x4:int64):int32) < 2 EXP 32`)])
  and close_tac =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL; GSYM VAL_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) in
  (* No iovecs *)
  let exit_tac =
    S2N_PC_TAC[VAL_WORD_0] THEN ARM_STEPS_TAC ex (44--51) THEN
    ASM_REWRITE_TAC[VAL_WORD_0; s2n_stuffer_writev_result_gcc13_O2] THEN
    close_tac
  (* The predicate of the iovecs at the header of the loop *)
  and ct_head_tac =
    SUBGOAL_THEN `s2n_swb_iovs_gcc13_O2 iov count base len cont s43`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s2n_swb_iovs_gcc13_O2`)) (concl th) &&
        can (find_term ((=) `stuffer:int64`)) (concl th))) THEN
      EXISTS_TAC `s0:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    S2N_SWB_ADD_SUB] THEN
        S2N_MONOTONE_MAYCHANGE_TAC];
      ALL_TAC]
  (* The hypotheses of the loop lemma *)
  and loophyps_tac =
    REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s2n_swb_iovs_gcc13_O2`)) (concl th) &&
        can (find_term ((=) `stuffer:int64`)) (concl th))) THEN
      EXISTS_TAC `s:armstate` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_SWB_LOOP_FRAME_SUB THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[s2n_swb_iovs_gcc13_O2] THEN NO_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th) &&
        can (find_term ((=) `tlsb:int64`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPEC `word_zx (x4:int64):int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN NO_TAC;
      DISCH_TAC THEN MATCH_MP_TAC S2N_SWB_NONNULL THEN
      EXISTS_TAC `val(bsize:int32)` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(wc:int32) + val(word_zx (x4:int64):int32) <= val(bsize:int32)`;
        `~(val(word_zx (x4:int64):int32) = 0)`] THEN ARITH_TAC;
      DISCH_TAC THEN ASM_MESON_TAC[]]
  (* The conditions of its instance *)
  and loopconds_tac =
    REWRITE_TAC[ADD_CLAUSES; LE_0; LE_REFL] THEN REPEAT CONJ_TAC THEN
    TRY(UNDISCH_TAC `~(count:int64 = word 0)` THEN
        REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC) THEN
    TRY(MP_TAC(ISPEC `word_zx (x3:int64):int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) in
  (* The loop as a big step, with left bytes to copy from the pointer pt   *)
  let loop_tac leftt pt =
    S2N_PC_TAC[VAL_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_SWB_ZX4]) THEN
    ct_head_tac THEN
    MP_TAC S2N_SWB_LOOP_AT THEN ANTS_TAC THENL
     [loophyps_tac; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`val(count:int64)`; `0`;
       `val(word_zx (x3:int64):int32)`; leftt; `0`; pt; `0`]) THEN
    ANTS_TAC THENL [loopconds_tac; ALL_TAC] THEN
    REWRITE_TAC[s2n_swb_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; S2N_SWB_ADD_SUB;
                MULT_CLAUSES; ADD_CLAUSES; EXP; WORD_ADD_0;
                READ_MEMORY_BYTES_TRIVIAL] THEN
    ARM_BIGSTEP_TAC ex "s44"
  (* Case facts in the assumptions, keeping them *)
  and subst_case_tac ths =
    MAP_EVERY (fun th -> MP_TAC th) ths THEN
    RULE_ASSUM_TAC(REWRITE_RULE(WORD_ADD_0::ths)) THEN
    REPEAT DISCH_TAC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `iov:int64`; `count:int64`;
    `offs:int32`; `size:int32`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `base:num->int64`; `len:num->int64`;
    `cont:num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN preserve [x29; x23; x24] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `iov:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL iov *)
    STRIP_TAC THEN preserve [x29; x19; x20; x21; x22; x23; x24] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(iov:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The size bytes do not fit: the error of the NULL pointer *)
    SUBGOAL_THEN `~(val(size:int32) = 0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    prefix THEN ARM_STEPS_TAC ex (26--29) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* They fit: the facts about the destination and the iovecs that the   *)
  (* loop needs                                                          *)
  SUBGOAL_THEN `val(wc:int32) + val(size:int32) <= val(bsize:int32) /\
                   val(wc:int32) + val(size:int32) < 2 EXP 32`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word_add (bdata:int64) (word(val(wc:int32)))) + val(size:int32) <=
      2 EXP 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SWB_DST_BOUND THEN EXISTS_TAC `bsize:int32` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ALL (nonoverlapping (word_add (bdata:int64) (word(val(wc:int32))),
                           val(size:int32)))
       [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
        word(pc + got_memmove),8;
        word(pc + data_s_s2n_stack_traces_enabled),1;
        stackpointer:int64,160; tlsb:int64,libs2n_tls_size; ea:int64,el] /\
      nonoverlapping (word_add (bdata:int64) (word(val(wc:int32))),
                      val(size:int32)) (iov:int64,16 * val(count:int64)) /\
      nonoverlapping (word_add (bdata:int64) (word(val(wc:int32))),
                      val(size:int32)) (stuffer:int64,40)`
    MP_TAC THENL
     [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `!s s'. s2n_swb_iovs_gcc13_O2 (iov:int64) (count:int64)
               (base:num->int64) (len:num->int64) (cont:num->num) s /\
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X29; X30;
                         SP] ,,
              MAYCHANGE [memory :> bytes(word_sub (word_add
                                           (stackpointer:int64)
                                           (word 160)) (word 160),160);
                         memory :> bytes(word_add (stuffer:int64) (word 28),9);
                         memory :> bytes(word_add (bdata:int64)
                                          (word(val(wc:int32))),
                                         val(size:int32));
                         memory :> bytes(tlsb:int64,libs2n_tls_size)]) s s'
             ==> s2n_swb_iovs_gcc13_O2 iov count base len cont s'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_SWB_IOVS_PRESERVED THEN
      REWRITE_TAC[ALL; S2N_SWB_ADD_SUB] THEN CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `t = (base:num->int64) j` THEN
      ABBREV_TAC `m = (len:num->int64) j` THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
  prefix THEN ARM_STEPS_TAC ex (26--36) THEN stuffer_tac THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [(* A NULL data pointer: the error for a nonzero size, otherwise the  *)
    (* loop with no bytes to copy                                        *)
    S2N_PC_TAC[VAL_EQ_0] THEN ARM_STEPS_TAC ex (37--39) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    ASM_CASES_TAC `val(word_zx(x4:int64):int32) = 0` THENL
     [S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (40--43) THEN
      ASM_CASES_TAC `count:int64 = word 0` THENL
       [exit_tac;
        loop_tac `0` `word 0:int64` THEN
        subst_case_tac [ASSUME `bdata:int64 = word 0`;
                        ASSUME `val(word_zx (x4:int64):int32) = 0`] THEN
        close_tac THEN REWRITE_TAC[ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_RULE];
      S2N_PC_TAC[] THEN run THEN close_tac];
    (* The data pointer at the write cursor, and the loop *)
    S2N_PC_TAC[VAL_EQ_0] THEN ARM_STEPS_TAC ex (37--43) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_SWB_ZX4]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_SWB_CURSOR2
     (ASSUME `val(wc:int32) + val(word_zx(x4:int64):int32) < 2 EXP 32`)]) THEN
    ASM_CASES_TAC `count:int64 = word 0` THENL
     [exit_tac;
      loop_tac `val(word_zx (x4:int64):int32)`
               `word_add bdata (word(val(wc:int32))):int64` THEN
      close_tac]]);;
