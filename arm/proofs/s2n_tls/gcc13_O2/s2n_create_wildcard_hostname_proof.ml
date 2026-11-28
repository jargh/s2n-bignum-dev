(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_create_wildcard_hostname_spec.ml: the call of *)
(* s2n_stuffer_skip_to_char, the return when there is no dot, and otherwise  *)
(* the calls of s2n_stuffer_write_uint8 and s2n_stuffer_copy. For the copy,  *)
(* the read cursor frc of hostname, the length len and the write cursor twc  *)
(* of wildcard are abbreviated, the facts that the callee's precondition     *)
(* needs about them are stated before the call (the equations for their      *)
(* values would be used to rewrite the callee's statement), and the bytes    *)
(* written are put together with the "*" at the end.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_create_wildcard_hostname_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_create_wildcard_hostname"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the index of the dot is at most the length; lists of bytes in     *)
(* memory, their lengths and their suffixes; subregions of disjoint regions; *)
(* the comparison of the cursors (cmp w2, w1).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CWH_INDEX_LE = prove
 (`!c (l:byte list). s2n_stc_index c l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_stc_index; LENGTH; LE_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_CWH_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CWH_BYTELIST_DROP = prove
 (`!(a:int64) (l:byte list) d s.
     read (memory :> bytelist(a,LENGTH l)) s = l /\ d <= LENGTH l
     ==> read (memory :> bytelist(word_add a (word d),LENGTH l - d)) s =
         SUB_LIST(d,LENGTH l - d) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `LENGTH(SUB_LIST(0,d) (l:byte list)) = d /\
    LENGTH(SUB_LIST(d,LENGTH l - d) l) = LENGTH l - d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(INST [`SUB_LIST(0,d) (l:byte list)`,`l1:byte list`;
               `SUB_LIST(d,LENGTH l - d) (l:byte list)`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[SUB_LIST_TOPSPLIT; GSYM READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC);;

let S2N_CWH_SUBREGION = prove
 (`!(a:int64) n m k c p.
     nonoverlapping (a,n) (c,p) /\ m + k <= n
     ==> nonoverlapping (word_add a (word m),k) (c,p)`,
  REWRITE_TAC[NONOVERLAPPING; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MESON_TAC[ARITH_RULE `m + k <= n /\ i < k ==> m + i < n`]);;

let S2N_CWH_SUBREGION_SYM = prove
 (`!(a:int64) n m k c p.
     nonoverlapping (c,p) (a,n) /\ m + k <= n
     ==> nonoverlapping (word_add a (word m),k) (c,p)`,
  MESON_TAC[S2N_CWH_SUBREGION; NONOVERLAPPING_SYM]);;

let S2N_CWH_CMP = prove
 (`!(wc:int32) n.
     n < 2 EXP 32
     ==> (val(word_sub (word_zx(word_zx wc:int64):int32)
                       (word_zx(word_zx(word n:int32):int64):int32)) = 0 <=>
          n = val wc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT] THEN MESON_TAC[]);;

(* The low byte of w1 after mov w1, #k, for the byte arguments of the calls  *)

let S2N_CWH_W1_TAC k s =
  SUBGOAL_THEN
   (subst [mk_var(s,`:armstate`),`s:armstate`;
           mk_comb(`word:num->byte`,mk_small_numeral k),`b:byte`]
     `read (W1 :> bottom_16 :> bottom_8) s = b`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* The end of the path with the copy: S2N_FINAL_TAC, with the values of the  *)
(* cursors abbreviated as numbers for the frame (whose arithmetic ignores    *)
(* facts about val)                                                          *)

let S2N_CWH_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
    GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ABBREV_TAC `nwc = val(wwc:int32)` THEN
      ABBREV_TAC `ntwc = val(twc:int32)` THEN
      ABBREV_TAC `nlen = val(len:int32)` THEN
      ABBREV_TAC `nhwc = val(hwc:int32)` THEN
      ABBREV_TAC `nhrc = val(hrc:int32)` THEN
      S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  (* Linear arithmetic with the facts about the cursors only *)
  let arith_tac =
    MAP_EVERY UNDISCH_TAC
     [`d <= val(hwc:int32) - val(hrc:int32)`;
      `val(wwc:int32) + 1 + (val(hwc:int32) - val(hrc:int32)) <=
       val(wsize:int32)`;
      `~(val(hrc:int32) + d = val(hwc:int32))`;
      `val(hrc:int32) + d <= val(hwc:int32)`;
      `val(hrc:int32) <= val(hwc:int32)`] THEN
    ARITH_TAC in
  let nonzero_tac =
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN arith_tac in
  (* The bytes of the name from the dot, at the read cursor frc *)
  let bytes_tac =
    MP_TAC(ISPECL [`word_add hdata (word(val(hrc:int32))):int64`;
                   `l:byte list`; `d:num`; `s23:armstate`]
      S2N_CWH_BYTELIST_DROP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if is_eq(concl th) && rand(concl th) = `l:byte list` &&
             vfree_in `s23:armstate` (concl th)
          then MP_TAC th else NO_TAC) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES; GSYM WORD_ADD_ASSOC;
                GSYM WORD_ADD] THEN
    EXPAND_TAC "x" THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[] in
  (* The values of the abbreviations frc, len and twc *)
  let vals_tac =
    MAP_EVERY EXPAND_TAC ["len"; "frc"; "twc"] THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN
     `val(hrc:int32) + d < 2 EXP 32 /\ val(wwc:int32) + 1 < 2 EXP 32 /\
      val hrc + d <= val(hwc:int32)`
    MP_TAC THENL
     [MP_TAC(ISPEC `wsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(hrc:int32) + d < 2 EXP 32`;
        `val(hrc:int32) + d <= val(hwc:int32)`;
        `val(wwc:int32) + 1 + (val(hwc:int32) - val(hrc:int32)) <=
         val(wsize:int32)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `LENGTH(l:byte list) = val(hwc:int32) - val(hrc:int32)` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    UNDISCH_TAC `val(hrc:int32) + d <= val(hwc:int32)` THEN ARITH_TAC in
  MAP_EVERY X_GEN_TAC [`h:int64`; `w:int64`; `hdata:int64`; `hrc:int32`;
    `hwc:int32`; `l:byte list`; `wdata:int64`; `wsize:int32`; `wwc:int32`;
    `whwm:int32`; `wfl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The search for the dot *)
  ARM_STEPS_TAC ex (1--7) THEN S2N_CWH_W1_TAC 46 "s7" THEN
  sim S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`h:int64`; `word 46:byte`; `hdata:int64`; `hrc:int32`; `hwc:int32`;
    `l:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 8 THEN
  ABBREV_TAC `d = s2n_stc_index (word 46) (l:byte list)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CWH_LENGTH o check (fun th ->
    is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
  MP_TAC(ISPECL [`word 46:byte`; `l:byte list`] S2N_CWH_INDEX_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(hrc:int32) + d < 2 EXP 32 /\ val(hrc:int32) + d <= val(hwc:int32)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `hwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC
     [`d <= val(hwc:int32) - val(hrc:int32)`;
      `val(hrc:int32) <= val(hwc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (9--13) THEN
  ASM_CASES_TAC `val(hrc:int32) + d = val(hwc:int32)` THENL
   [(* No dot: the result is 0 *)
    S2N_PC_TAC[MATCH_MP S2N_CWH_CMP
      (ASSUME `val(hrc:int32) + d < 2 EXP 32`)] THEN
    ARM_STEPS_TAC ex (14--16) THEN S2N_FINAL_TAC THEN
    SUBGOAL_THEN `d = val(hwc:int32) - val(hrc:int32)`
     (fun th -> REWRITE_TAC[th; WORD_VAL]) THENL
     [UNDISCH_TAC `val(hrc:int32) + d = val(hwc:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The "*" *)
  S2N_PC_TAC[MATCH_MP S2N_CWH_CMP
    (ASSUME `val(hrc:int32) + d < 2 EXP 32`)] THEN
  ARM_STEPS_TAC ex (14--16) THEN S2N_CWH_W1_TAC 42 "s16" THEN
  SUBGOAL_THEN
   `val(wwc:int32) <= val(wsize:int32) /\ ~(val wsize < val wwc + 1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `val(wwc:int32) + 1 + (val(hwc:int32) - val(hrc:int32)) <=
                 val(wsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  sim S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`w:int64`; `word 42:byte`; `wdata:int64`; `wsize:int32`; `wwc:int32`;
    `whwm:int32`; `wfl:byte`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] 17 THEN
  (* The rest of the name from the dot *)
  ARM_STEPS_TAC ex (18--23) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ABBREV_TAC `frc:int32 = word(val(hrc:int32) + d)` THEN
  ABBREV_TAC `len:int32 = word_sub hwc frc` THEN
  ABBREV_TAC `twc:int32 = word_add wwc (word 1)` THEN
  ABBREV_TAC `x = num_of_bytelist(SUB_LIST(d,LENGTH l - d) (l:byte list))` THEN
  SUBGOAL_THEN
   `val(frc:int32) = val(hrc:int32) + d /\
    val(len:int32) = LENGTH(l:byte list) - d /\
    val(twc:int32) = val(wwc:int32) + 1 ==>
    val frc <= val(hwc:int32) /\ val twc <= val(wsize:int32) /\
    ~(val hwc < val frc + val len) /\ ~(val wsize < val twc + val len) /\
    val frc + val len <= val hwc /\ val twc + val len <= val wsize /\
    ~(len = word 0) /\
    read (memory :> bytes(word_add hdata (word(val frc)),val len)) s23 =
    x /\
    nonoverlapping (word_add hdata (word(val frc)),val len)
                   (word_sub stackpointer (word 192),192) /\
    nonoverlapping (word_add hdata (word(val frc)),val len)
                   (tlsb,libs2n_tls_size) /\
    nonoverlapping (word_add hdata (word(val frc)),val len) (h,40) /\
    nonoverlapping (word_add hdata (word(val frc)),val len) (w,40) /\
    nonoverlapping (word_add wdata (word(val twc)),val len)
                   (word pc,libs2n_size) /\
    nonoverlapping (word_add wdata (word(val twc)),val len)
                   (word_sub stackpointer (word 192),192) /\
    nonoverlapping (word_add wdata (word(val twc)),val len) (ea,el) /\
    nonoverlapping (word_add wdata (word(val twc)),val len) (h,40) /\
    nonoverlapping (word_add wdata (word(val twc)),val len) (w,40) /\
    nonoverlapping (word_add wdata (word(val twc)),val len)
                   (word_add wdata (word(val wwc)),1)`
  MP_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [arith_tac THEN NO_TAC; NONOVERLAPPING_TAC THEN NO_TAC;
           nonzero_tac THEN NO_TAC; bytes_tac THEN NO_TAC];
    ALL_TAC] THEN
  ANTS_TAC THENL [vals_tac; STRIP_TAC] THEN
  SUBGOAL_THEN `read W2 s23 = len` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
    ALL_TAC] THEN
  sim S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`h:int64`; `w:int64`; `len:int32`; `hdata:int64`; `frc:int32`;
    `hwc:int32`; `x:num`; `wdata:int64`; `wsize:int32`; `twc:int32`;
    `word(MAX (val(whwm:int32)) (val(wwc:int32) + 1)):int32`; `wfl:byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 24 THEN
  ARM_STEPS_TAC ex (25--28) THEN
  (* The results: the values of the abbreviations again *)
  SUBGOAL_THEN
   `val(frc:int32) = val(hrc:int32) + d /\
    val(len:int32) = LENGTH(l:byte list) - d /\
    val(twc:int32) = val(wwc:int32) + 1`
  STRIP_ASSUME_TAC THENL [vals_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(s2n_cwh_wildcard_gcc13_O2 l) = SUC(LENGTH(l:byte list) - d)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_cwh_wildcard_gcc13_O2; LENGTH; LENGTH_SUB_LIST] THEN
    REWRITE_TAC[MIN] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_CWH_FINAL_TAC THEN
  SUBGOAL_THEN `~(d = val(hwc:int32) - val(hrc:int32))`
   (fun th -> REWRITE_TAC[th]) THENL [arith_tac; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* The read cursor of hostname *)
    REWRITE_TAC[GSYM(ASSUME `word_sub hwc frc = len:int32`)] THEN
    CONV_TAC WORD_RULE;
    (* The write cursor of wildcard *)
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_MOD_REFL; ADD1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN arith_tac;
    (* The bytes written: the "*" and the copy *)
    REWRITE_TAC[s2n_cwh_wildcard_gcc13_O2; READ_COMPONENT_COMPOSE;
                bytelist_clauses; CONS_11] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `word 42:byte`)) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT];
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; READ_BYTELIST_EQ_BYTES;
                      LENGTH_SUB_LIST] THEN
      REWRITE_TAC[MIN; LE_REFL] THEN
      SUBGOAL_THEN
       `word_add (word_add wdata (word (val(wwc:int32)))) (word 1):int64 =
        word_add wdata (word(val(twc:int32)))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN `val(hwc:int32) - val(hrc:int32) - d = val(len:int32)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `x:num` &&
           vfree_in `s28:armstate` (concl th)
        then REWRITE_TAC[th] else NO_TAC) THEN
      EXPAND_TAC "x" THEN
      REWRITE_TAC[ASSUME
       `LENGTH(l:byte list) = val(hwc:int32) - val(hrc:int32)`] THEN
      ASM_REWRITE_TAC[]];
    CONV_TAC WORD_RULE]);;
