(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_blob_char_to_lower_spec.ml: the error report  *)
(* for a NULL b, the return for a size 0, and the loop over the bytes, by    *)
(* ENSURES_WHILE_UP_TAC from the call of __ctype_tolower_loc (through the    *)
(* PLT, with its contract) to the header of the loop (the label loop1) and   *)
(* its test (loop1_test). The invariant after i bytes gives the first i      *)
(* bytes, in lower case, and the others, unchanged, as two lists in memory;  *)
(* in each iteration the byte i and the rest after it are taken apart before *)
(* the store, and the store is put back as the last byte of the first list. *)
(* The pointer to the table and its entries come from the contract, in each  *)
(* state in which the environment (ea,el) is unchanged.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_char_to_lower_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_blob_char_to_lower"; "plt_tls_get_addr"; "plt_ctype_tolower_loc"];;

(* ------------------------------------------------------------------------- *)
(* Lists: the prefixes and suffixes of a list one element longer; lists of   *)
(* bytes in memory, their lengths, their first byte and the extension of one *)
(* by a byte after it.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_BCTL_SUB_LIST_SNOC = prove
 (`!(l:A list) i. i < LENGTH l
       ==> SUB_LIST(0,SUC i) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; APPEND; LT_SUC; LT_0] THEN
  ASM_SIMP_TAC[]);;

let S2N_BCTL_SUB_LIST_CONS = prove
 (`!(l:A list) i. i < LENGTH l
       ==> SUB_LIST(i,LENGTH l - i) l =
           CONS (EL i l) (SUB_LIST(SUC i,LENGTH l - SUC i) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[LT_SUC; LT_0; SUB_SUC; SUB_0; EL; HD; TL] THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; SUB_LIST_LENGTH];
    DISCH_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN ASM_SIMP_TAC[]]);;

let S2N_BCTL_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_BCTL_BYTELIST_HEAD = prove
 (`!(a:int64) k s.
     read (memory :> bytelist(a,SUC k)) s =
     CONS (read (memory :> bytes8 a) s)
          (read (memory :> bytelist(word_add a (word 1),k)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT]);;

let S2N_BCTL_BYTELIST_1 = prove
 (`!(x:int64) m. read (bytelist(x,SUC 0)) m = [m x]`,
  REWRITE_TAC[bytelist_clauses]);;

let S2N_BCTL_BYTELIST_SNOC = prove
 (`!(a:int64) (p:byte list) c s.
     read (memory :> bytelist(a,LENGTH p)) s = p /\
     read (memory :> bytes8(word_add a (word(LENGTH p)))) s = c
     ==> read (memory :> bytelist(a,SUC(LENGTH p))) s = APPEND p [c]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`p:byte list`,`l1:byte list`; `[c:byte]`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES; S2N_BCTL_BYTELIST_1] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `c:byte`)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  SIMP_TAC[]);;

(* The value of the size and the stored byte, after their zero extensions   *)

let S2N_BCTL_VAL_ZX = prove
 (`!c:byte. val(word_zx(word_zx c:int32):int64) = val c`,
  GEN_TAC THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_BCTL_STORED_BYTE = prove
 (`!c:byte.
     word_zx(word_zx(word_zx(word(val c):int32):int64):int32):byte = c`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(c:byte) < 2 EXP 32 /\ val c < 2 EXP 64` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

(* The condition HI of the test of the next index against the size          *)

let S2N_BCTL_HI = prove
 (`!i (n:int32).
     i <= val n
     ==> (val(word i:int64) <= val(word_zx n:int64) /\
          ~(val(word_sub (word_zx n:int64) (word i)) = 0) <=>
          i < val n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC [`i <= val(n:int32)`; `val(n:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop after i bytes, at its header (the label loop1)  *)
(* and at the reload of the size before its test (S2N_BCTL_PC2, at offset   *)
(* 0x40 of the function).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_BCTL_PC2 =
  mk_binop `(+):num->num->num` `pc:num`
   (mk_small_numeral(layout "s2n_blob_char_to_lower" + 0x40));;

let s2n_bctl_inv = `\i s.
    read X0 s = tl /\ read X1 s = word i /\ read X19 s = b /\
    read SP s = word_sub stackpointer (word 32) /\
    read X29 s = word_sub stackpointer (word 32) /\
    read (memory :> bytes64 (word_sub stackpointer (word 32))) s =
    x29_init /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 32))
                                      (word 8))) s = returnaddress /\
    read (memory :> bytes64 (word_add (word_sub stackpointer (word 32))
                                      (word 16))) s = x19_init /\
    read (memory :> bytes64 b) s = bdata /\
    read (memory :> bytes32 (word_add b (word 8))) s = bsize /\
    read (memory :> bytes(ea,el)) s = ev /\
    LENGTH l = val bsize /\
    read (memory :> bytelist(bdata,i)) s =
    MAP s2n_bctl_tolower (SUB_LIST(0,i) l) /\
    read (memory :> bytelist(word_add bdata (word i),val(bsize:int32) - i))
         s = SUB_LIST(i,val bsize - i) (l:byte list)`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  (* The facts of the contract about the table in the state s0 *)
  let table_tac =
    REMOVE_THEN "tolower_mem" (fun th ->
      MP_TAC(SPEC `s0:armstate` th) THEN LABEL_TAC "tolower_mem" th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] in
  MAP_EVERY X_GEN_TAC [`b:int64`; `bdata:int64`; `bsize:int32`;
    `l:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlf:int64`; `tl:int64`; `tt:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let tlc,rest = CONJ_PAIR rest in
    let tlmem,tlens =
      CONJ_PAIR(REWRITE_RULE[s2n_bctl_tolower_loc_contract] tlc) in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "tolower_mem" tlmem THEN LABEL_TAC "tolower" tlens THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THENL
   [(* A NULL b *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) = 0` THENL
   [(* The size 0: nothing to do *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BCTL_LENGTH o check (fun th ->
      is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
    SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--7) THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
    ARM_STEPS_TAC ex (8--11) THEN S2N_FINAL_TAC THEN
    SUBGOAL_THEN `l:byte list = []` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MAP; READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `val(bsize:int32)`
   `pc + s2n_blob_char_to_lower_loop1` S2N_BCTL_PC2 s2n_bctl_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    (* From the entry to the header: the call of __ctype_tolower_loc *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BCTL_LENGTH o check (fun th ->
      is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
    SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--7) THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
    ARM_STEPS_TAC ex [8] THEN S2N_PLT_TAC ex 8 THEN
    S2N_CALL_TAC "tolower" ex [`read X30 s`] 13 THEN
    ARM_STEPS_TAC ex (14--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUB_0; SUB_LIST_CLAUSES; MAP; READ_COMPONENT_COMPOSE;
                bytelist_clauses] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    SUBGOAL_THEN `SUB_LIST(0,val(bsize:int32)) (l:byte list) = l`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `LENGTH(l:byte list)`
        then REWRITE_TAC[GSYM th; SUB_LIST_LENGTH] else NO_TAC);
      ASM_REWRITE_TAC[]];
    (* An iteration: the byte i *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN table_tac THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `val(EL i (l:byte list))` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `tt:int64`)) (concl th))) THEN
    MP_TAC(ISPEC `EL i (l:byte list)` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; WORD_VAL]) THEN DISCH_TAC THEN
    (* The byte i and the bytes after it *)
    SUBGOAL_THEN
     `read (memory :> bytes8 (word_add bdata (word i))) s0 =
      EL i (l:byte list) /\
      read (memory :> bytelist(word_add bdata (word(i + 1)),
                               val(bsize:int32) - (i + 1))) s0 =
      SUB_LIST(i + 1,val bsize - (i + 1)) l`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `SUB_LIST(i,val(bsize:int32) - i)
                                     (l:byte list)`)) (concl th))) THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `LENGTH(l:byte list)`
        then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      SUBGOAL_THEN `i < LENGTH(l:byte list)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[S2N_BCTL_SUB_LIST_CONS] THEN
      SUBGOAL_THEN `val(bsize:int32) - i = SUC(val bsize - (i + 1))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `i < val(bsize:int32)` THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[S2N_BCTL_BYTELIST_HEAD; CONS_11] THEN
      REWRITE_TAC[ADD1; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
      ALL_TAC] THEN
    (* The entry of the table for the byte, at the address of the load *)
    SUBGOAL_THEN
     `read (memory :> bytes32 (word_add tt
        (word (4 * val (word_zx(word_zx(EL i (l:byte list)):int32):int64)))))
        s0 = word(val(s2n_bctl_tolower(EL i l)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[S2N_BCTL_VAL_ZX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--6) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_BCTL_STORED_BYTE]) THEN
    (* The byte stored after the first i, as the last of i + 1 *)
    SUBGOAL_THEN
     `LENGTH(MAP s2n_bctl_tolower (SUB_LIST(0,i) (l:byte list))) = i`
    ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; SUB_0] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i < val(bsize:int32)` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`bdata:int64`;
                   `MAP s2n_bctl_tolower (SUB_LIST(0,i) (l:byte list))`;
                   `s2n_bctl_tolower(EL i (l:byte list))`; `s6:armstate`]
      S2N_BCTL_BYTELIST_SNOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `i < LENGTH(l:byte list)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM ADD1] THEN
      ASM_SIMP_TAC[S2N_BCTL_SUB_LIST_SNOC; MAP_APPEND; MAP];
      ABBREV_TAC `n = val(bsize:int32)` THEN S2N_MONOTONE_MAYCHANGE_TAC];
    (* Back to the header while i < size *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `i <= val(bsize:int32)` ASSUME_TAC THENL
     [UNDISCH_TAC `i < val(bsize:int32)` THEN ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--3) THEN
    S2N_PC_TAC[MATCH_MP S2N_BCTL_HI (ASSUME `i <= val(bsize:int32)`)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* The exit after the last byte *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--3) THEN
    MP_TAC(SPECL [`val(bsize:int32)`; `bsize:int32`] S2N_BCTL_HI) THEN
    REWRITE_TAC[LE_REFL; LT_REFL] THEN DISCH_TAC THEN
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (4--7) THEN S2N_FINAL_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `LENGTH(l:byte list)`
        then REWRITE_TAC[GSYM th; SUB_LIST_LENGTH] else NO_TAC);
      CONV_TAC WORD_RULE]]);;
