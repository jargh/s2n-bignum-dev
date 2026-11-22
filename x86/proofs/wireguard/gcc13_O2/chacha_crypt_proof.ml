(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of chacha_crypt_spec.ml, as for AArch64: the zeroing *)
(* of the block buffer, the loop over the n DIV 64 whole blocks (each a call *)
(* of chacha_block_generic, simulated with its theorem, and an inner loop of *)
(* 8 xors of 64-bit words, simulated step by step), then, if n MOD 64 is not *)
(* zero, another block and __crypto_xor of the rest. The block buffer is at  *)
(* stackpointer + 208; the remaining size and the output pointer are kept on *)
(* the stack.                                                                *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/chacha_crypt_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/chacha_common.ml";;

let WIREGUARD_CHACHA_CRYPT_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "chacha_crypt"];;

let CC_EXEC = WIREGUARD_CHACHA_CRYPT_GCC13_O2_EXEC;;

let CC_BLOCK_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let CC_XOR_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,CC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_CRYPTO_XOR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the arithmetic of the block indices and of the number of blocks   *)
(* used.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CC_MOD_DIV_64 = prove
 (`!j r. r < 64 ==> (64 * j + r) MOD 64 = r /\ (64 * j + r) DIV 64 = j`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ; MOD_LT; DIV_LT;
               ADD_CLAUSES]);;

let CC_CEIL_DIV = prove
 (`!n. (n + 63) DIV 64 = if n MOD 64 = 0 then n DIV 64 else n DIV 64 + 1`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `64`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `q = n DIV 64` THEN ABBREV_TAC `r = n MOD 64` THEN
  STRIP_TAC THEN UNDISCH_TAC `n = q * 64 + r` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN SIMP_TAC[DIV_MULT_ADD; ARITH_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; EQ_ADD_LCANCEL] THEN
  MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r - 1` THEN ASM_ARITH_TAC);;

let CC_WORD_SUB_ADD = WORD_RULE
  `word_sub (word_add (x:int64) a) (word_add x b) = word_sub a b`;;

let CC_LOW32 = prove
 (`!len:int64. val len < 2 EXP 32
     ==> word_subword len (0,32):int32 = word(val len)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  UNDISCH_TAC `val(len:int64) < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT]);;

let CC_TAIL_LENGTH32 = prove
 (`!len:int64. val len < 2 EXP 32
     ==> word_and (word_subword len (0,32):int32) (word 63) =
         word(val len MOD 64)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_subword (len:int64) (0,32):int32`; `6`]
    (CONJUNCT1 WORD_AND_MASK_WORD)) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_64; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  UNDISCH_TAC `val(len:int64) < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT]);;

(* The number of bytes of whole blocks, as the code computes it from the     *)
(* 32-bit size.                                                              *)

let CC_NBLOCKS_BYTES = prove
 (`!len:int64. 64 <= val len /\ val len < 2 EXP 32
     ==> word_shl (word_zx (word_add (word_ushr (word_add
            (word_subword len (0,32):int32) (word 4294967232)) 6) (word 1))
            :int64) 6 =
         word(64 * (val len DIV 64))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_USHR;
              VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  ABBREV_TAC `m = val(len:int64)` THEN
  SUBGOAL_THEN `m MOD 4294967296 = m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `m < 2 EXP 32` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m + 4294967232) MOD 4294967296 = m - 64` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    MAP_EVERY UNDISCH_TAC [`64 <= m`; `m < 2 EXP 32`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(m - 64) DIV 64 + 1 = m DIV 64` SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x = y + 1 ==> y + 1 = x`) THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `(m - 64) MOD 64` THEN
    MP_TAC(SPECL [`m - 64`; `64`] DIVISION) THEN UNDISCH_TAC `64 <= m` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m DIV 64 < 4294967296 /\ 64 * m DIV 64 < 18446744073709551616`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `m < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
    `m DIV 64 < 4294967296 ==> m DIV 64 < 18446744073709551616`] THEN
  REWRITE_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The setup: the source as the function fs, the output as cf, n the size.   *)
(* ------------------------------------------------------------------------- *)

let CC_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `dst:int64`; `src:int64`; `len:int64`; `xs:num->int32`;
    `sl:byte list`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 320 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`); ("r15_init",`R15`)] THEN
  REWRITE_TAC[WG_NUM_OF_BYTELIST_SEQ] THEN
  ASM_SIMP_TAC[WG_BYTES_OF_LIST] THEN
  ABBREV_TAC `cf = \i. word_xor (EL i (sl:byte list))
                        (EL (i MOD 64) (chacha20_kblock xs (i DIV 64)))` THEN
  ABBREV_TAC `fs = \i. EL i (sl:byte list)` THEN
  SUBGOAL_THEN
   `!i. (cf:num->byte) i =
        word_xor (fs i) (EL (i MOD 64) (chacha20_kblock xs (i DIV 64)))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cf"; "fs"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = val(len:int64)`;;

(* ------------------------------------------------------------------------- *)
(* The frame (the saved registers and the return address above the 136      *)
(* bytes of the frame, the stack pointer after the entry being               *)
(* stackpointer + 184 here), the invariant of the loop over the blocks after *)
(* j of them, and the state at join1 (after the whole blocks). The size, the *)
(* output pointer and the number of bytes of whole blocks are at             *)
(* stackpointer + 188, + 192 and + 200.                                      *)
(* ------------------------------------------------------------------------- *)

let cc_slots =
  map (fun (k,v) -> vsubst [mk_small_numeral k,`k:num`; v,`v:int64`]
        `read (memory :> bytes64 (word_add stackpointer (word k))) s = v`)
   [272,`rbx_init:int64`; 280,`rbp_init:int64`; 288,`r12_init:int64`;
    296,`r13_init:int64`; 304,`r14_init:int64`; 312,`r15_init:int64`;
    320,`returnaddress:int64`];;

let cc_loop_tm aa =
  let body = list_mk_conj(
    [`read RSP s = word_add stackpointer (word 184)`;
     `read RBX s = st`; `read RBP s = word 20`; `(read DF s <=> F)`;
     `read R15 s = word_add stackpointer (word 208)`;
     subst [aa,`aa:int64`] `read R13 s = word_add aa (word(64 * (n DIV 64)))`;
     subst [aa,`aa:int64`] `read R14 s = word_add aa (word(64 * j))`;
     `read R12 s = word_add dst (word(64 * j))`;
     `read (memory :> bytes32 (word_add stackpointer (word 188))) s =
      word_subword (len:int64) (0,32)`;
     `read (memory :> bytes64 (word_add stackpointer (word 192))) s = dst`;
     `read (memory :> bytes64 (word_add stackpointer (word 200))) s =
      word(64 * (n DIV 64))`] @ cc_slots @
    [`!i. i < 16 ==> read (memory :> bytes32 (word_add st (word(4 * i)))) s =
                     chacha20_ctr xs j i`;
     `read (memory :> bytes(dst,64 * j)) s = wg_bytes (cf:num->byte) (64 * j)`;
     subst [aa,`aa:int64`]
      `read (memory :> bytes(word_add aa (word(64 * j)),n - 64 * j)) s =
       wg_bytes (\i. (fs:num->byte)(64 * j + i)) (n - 64 * j)`]) in
  list_mk_abs([`j:num`; `s:x86state`],
    mk_conj(body,`read ZF s <=> j = n DIV 64`));;

let cc_join_tm aa =
  let body = list_mk_conj(
    [`read RSP s = word_add stackpointer (word 184)`;
     `read RBX s = st`; `read RBP s = word 20`; `(read DF s <=> F)`;
     `read R15 s = word_add stackpointer (word 208)`;
     subst [aa,`aa:int64`] `read R13 s = word_add aa (word(64 * (n DIV 64)))`;
     `read (memory :> bytes32 (word_add stackpointer (word 188))) s =
      word(n MOD 64)`;
     `read (memory :> bytes64 (word_add stackpointer (word 192))) s =
      word_add dst (word(64 * (n DIV 64)))`] @ cc_slots @
    [`!i. i < 16 ==> read (memory :> bytes32 (word_add st (word(4 * i)))) s =
                     chacha20_ctr xs (n DIV 64) i`;
     `read (memory :> bytes(dst,64 * (n DIV 64))) s =
      wg_bytes (cf:num->byte) (64 * (n DIV 64))`;
     subst [aa,`aa:int64`]
      `read (memory :> bytes(word_add aa (word(64 * (n DIV 64))),n MOD 64)) s =
       wg_bytes (\i. (fs:num->byte)(64 * (n DIV 64) + i)) (n MOD 64)`]) in
  mk_abs(`s:x86state`,body);;

(* ------------------------------------------------------------------------- *)
(* Common steps: the state words as 16 facts, and back; the 32-bit size; the *)
(* direction flag; the state words after a block (with the counter one       *)
(* more); the block and the state after chacha_block_generic for the counter *)
(* advanced by jt, the block as a function.                                  *)
(* ------------------------------------------------------------------------- *)

let CC_STATE_EXPAND_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `st:int64`)) (concl th))) THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC;;

let CC_STATE_FORALL_TAC =
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let CC_STATE_POST_TAC =
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[chacha20_ctr; WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let CC_CTR_NORM_RULE =
  CONV_RULE(REWRITE_CONV[chacha20_ctr] THENC NUM_REDUCE_CONV THENC
            REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let CC_STATE_NEXT_TAC =
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[chacha20_ctr] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th ->
    let th' = CC_CTR_NORM_RULE th in
    if is_eq(concl th') then ACCEPT_TAC th' else failwith "CC_STATE_NEXT_TAC");;

let CC_ZX_TAC =
  SUBGOAL_THEN
   `val(word_zx (word_zx (word_subword (len:int64) (0,32):int32):int64):int32)
    = n`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_SUBWORD; DIMINDEX_32;
                DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
    REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN
    SUBGOAL_THEN `n < 4294967296` ASSUME_TAC THENL
     [UNDISCH_TAC `n < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[];
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE
        `n < 4294967296 ==> n < 18446744073709551616`]];
    ALL_TAC];;

let cc_be63 =
  MP (SPECL [`word_zx (word_zx (word_subword (len:int64) (0,32):int32):int64)
              :int32`; `63`] WG_VAL_BE_COND32)
     (ARITH_RULE `63 < 2 EXP 32`);;

let CC_DF_NORM_TAC =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("DF",_)),_)),
           Const("F",_)) -> REWRITE_RULE[] th
    | _ -> th);;

let CC_BLOCK_POST_AT_TAC s jt =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
     can (find_term ((=) s)) (concl th))) THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> t = `chacha20_words`)) (concl th) &&
       can (find_term ((=) s)) (concl th)
    then ASSUME_TAC(REWRITE_RULE[GSYM chacha20_kblock] th)
    else failwith "") THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> t = `chacha20_kblock`)) (concl th) &&
       can (find_term ((=) s)) (concl th) && is_eq (concl th)
    then ASSUME_TAC(REWRITE_RULE[MATCH_MP WG_BYTES_OF_LIST
           (ISPECL [`xs:num->int32`; jt] LENGTH_CHACHA20_KBLOCK)] th)
    else failwith "");;

(* ------------------------------------------------------------------------- *)
(* The loop body for block j: the 8 words of the source (at aa) and of the   *)
(* block (at stackpointer + 208) as memory words, and the rest of the        *)
(* source; the facts they come from are then dropped, since each of the      *)
(* stores of the inner loop is checked against all the memory facts. Then    *)
(* the 8 words stored at dst as arrays of 8 bytes of cf, and these appended  *)
(* to the output so far.                                                     *)
(* ------------------------------------------------------------------------- *)

let cc_src64 aa =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,aa),`word(64 * j):int64`);;

let cc_srcf = `\i. (fs:num->byte)(64 * j + i)`;;

let cc_srcaddr aa m =
  if m = 0 then cc_src64 aa else
  mk_comb(mk_comb(`word_add:int64->int64->int64`,aa),
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `64 * j` (mk_small_numeral(8*m))));;

let cc_strf = `\i. EL i (chacha20_kblock xs j)`;;

let cc_straddr m =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral(208 + 8*m)));;

let CC_CHUNKS_TAC aa s =
  MAP_EVERY (fun m ->
    WG_BYTES_FUN_SUB_TAC (cc_src64 aa) cc_srcf `n - 64 * j` s
                         (mk_small_numeral(8*m)) `8` THEN
    WG_WORD_FACT_AT_TAC (cc_srcaddr aa m) s 8 THEN
    WG_BYTES_FUN_SUB_TAC `word_add stackpointer (word 208):int64` cc_strf `64`
                         s (mk_small_numeral(8*m)) `8` THEN
    WG_WORD_FACT_AT_TAC (cc_straddr m) s 8) (0--7) THEN
  WG_BYTES_FUN_SUB_TAC (cc_src64 aa) cc_srcf `n - 64 * j` s `64`
                       `n - (64 * j + 64)`;;

let CC_DROP_TAC aa s =
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes",_),pr))),s')),_) when s' = s ->
        let a,l = dest_pair pr in
        l = `8` || (l = `64` && a = `word_add stackpointer (word 208):int64`) ||
        a = cc_src64 aa
    | _ -> false);;

let cc_dstaddr m = cc_srcaddr `dst:int64` m;;

let cc_cffun m =
  if m = 0 then `\i. (cf:num->byte)(64 * j + i)` else
  mk_abs(`i:num`,mk_comb(`cf:num->byte`,
    mk_binop `(+):num->num->num` `64 * j`
             (mk_binop `(+):num->num->num` (mk_small_numeral(8*m)) `i:num`)));;

let cc_low m =
  if m = 0 then `i:num` else
  mk_binop `(+):num->num->num` (mk_small_numeral(8*m)) `i:num`;;

let CC_CHUNK_OUT_TAC s m =
  let tm = vsubst [cc_dstaddr m,`x:int64`; s,`s:x86state`;
                   cc_cffun m,`g:num->byte`]
             `read (memory :> bytes(x,8)) s = wg_bytes g 8` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 WG_READ_BYTES_OF_WORDS) THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) &&
         lhand(concl th) = vsubst [cc_dstaddr m,`x:int64`; s,`s:x86state`]
                             `read (memory :> bytes64 x) s`
        then REWRITE_TAC[th] else failwith "CC_CHUNK_OUT_TAC") THEN
      REWRITE_TAC[CONJUNCT1 WG_XOR_BYTES_FUN] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC WG_BYTES_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`j:num`; cc_low m] CC_MOD_DIV_64) THEN
      ANTS_TAC THENL [UNDISCH_TAC `i < 8` THEN ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `cf:num->byte`)) (concl th)
         then REWRITE_TAC[th] else failwith "CC_CHUNK_OUT_TAC") THEN
      REWRITE_TAC[ADD_ASSOC] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; WG_BYTES_BOUND]];
    ALL_TAC];;

let CC_COMBINE_TAC s m =
  let k = if m = 0 then `64 * j` else
          mk_binop `(+):num->num->num` `64 * j` (mk_small_numeral(8*m)) in
  MP_TAC(SPECL [`dst:int64`; `cf:num->byte`; k; `8`; s]
               WG_READ_BYTES_FUN_COMBINE) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* From the entry to join1: the entry (with the zeroing of the block buffer  *)
(* by REP STOSQ) and the size test, then no blocks (n <= 63) or the loop.    *)
(* ------------------------------------------------------------------------- *)

let CC_ENTRY_TAC =
  ENSURES_INIT_TAC "s0" THEN CC_STATE_EXPAND_TAC THEN
  WG_STEPS_TAC CC_EXEC (1--17) THEN MEMSET_STEP_TAC CC_EXEC 18 THEN
  WG_STEPS_TAC CC_EXEC (19--20) THEN CC_ZX_TAC;;

let CC_ZX_FACT =
  `val(word_zx (word_zx (word_subword (len:int64) (0,32):int32):int64):int32)
   = n`;;

let CC_SHORT_TAC =
  CC_ENTRY_TAC THEN
  WG_RIP_REWRITE_CLEAN_TAC[cc_be63; ASSUME CC_ZX_FACT; ASSUME `n <= 63`] THEN
  WG_STEPS_TAC CC_EXEC (21--22) THEN
  SUBGOAL_THEN `n DIV 64 = 0 /\ n MOD 64 = n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_LT; MOD_LT; ARITH_RULE `n <= 63 ==> n < 64`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(len:int64) < 2 EXP 32` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MP (SPEC `len:int64` CC_LOW32)
                                 (ASSUME `val(len:int64) < 2 EXP 32`)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `val(len:int64) = n`]) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ADD_CLAUSES; ETA_AX] THEN
  REWRITE_TAC[wg_bytes; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN CC_STATE_POST_TAC;;

let CC_LOOP_ENTRY_TAC =
  CC_ENTRY_TAC THEN
  WG_RIP_REWRITE_CLEAN_TAC[cc_be63; ASSUME CC_ZX_FACT; ASSUME `~(n <= 63)`] THEN
  WG_STEPS_TAC CC_EXEC (21--28) THEN
  SUBGOAL_THEN `64 <= val(len:int64) /\ val len < 2 EXP 32` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN
    UNDISCH_TAC `~(n <= 63)` THEN UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `64 <= val(len:int64) /\ val len < 2 EXP 32` then
      RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[ASSUME `val(len:int64) = n`]
        (MP (SPEC `len:int64` CC_NBLOCKS_BYTES) th)])
    else failwith "CC_LOOP_ENTRY_TAC") THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; SUB_0; ADD_CLAUSES; ETA_AX] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [CC_STATE_POST_TAC;
    REWRITE_TAC[wg_bytes; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]];;

let CC_BODY_TAC aa =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  CC_STATE_EXPAND_TAC THEN
  SUBGOAL_THEN `64 * j + 64 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `j < n DIV 64` THEN ARITH_TAC; ALL_TAC] THEN
  WG_STEPS_TAC CC_EXEC (1--4) THEN
  SUBGOAL_THEN
   `!i. i < 16 ==> read (memory :> bytes32 (word_add st (word(4 * i)))) s4 =
                   chacha20_ctr xs j i`
  ASSUME_TAC THENL [CC_STATE_FORALL_TAC; ALL_TAC] THEN
  CC_BLOCK_TAC [`read RDI s`; `read RSI s`; `chacha20_ctr xs j`; `pc:num`;
                `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 5 THEN
  CC_BLOCK_POST_AT_TAC `s5:x86state` `j:num` THEN
  CC_CHUNKS_TAC aa `s5:x86state` THEN CC_DROP_TAC aa `s5:x86state` THEN
  WG_X86_STEPS_TAC CC_EXEC (6--57) THEN
  MAP_EVERY (CC_CHUNK_OUT_TAC `s57:x86state`) (0--7) THEN
  MAP_EVERY (CC_COMBINE_TAC `s57:x86state`) (0--7) THEN
  RULE_ASSUM_TAC(fun th ->
    if (try mem (lhand(concl th))
              [`read R14 s57`; `read R12 s57`; `read ZF s57`]
        with Failure _ -> false)
    then REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; CC_WORD_SUB_ADD] th
    else th) THEN
  CC_DF_NORM_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[ARITH_RULE `64 * (j + 1) = 64 * j + 64`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [CC_STATE_NEXT_TAC;
    REWRITE_TAC[GSYM ADD_ASSOC] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th ->
      if (try lhand(concl th) = `read ZF s57` with Failure _ -> false)
      then REWRITE_TAC[th] else failwith "CC_BODY_TAC") THEN
    W(MP_TAC o PART_MATCH (lhand o rand) WG_VAL_WORD_SUB_EQ_0 o
      lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `64 * j + 64 <= n` THEN UNDISCH_TAC `n < 2 EXP 32` THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC]];;

let CC_BACK_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  CC_STATE_EXPAND_TAC THEN WG_X86_STEPS_TAC CC_EXEC [1] THEN
  CC_DF_NORM_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN CC_STATE_FORALL_TAC;;

let CC_EXIT_TAC =
  ENSURES_INIT_TAC "s0" THEN CC_STATE_EXPAND_TAC THEN
  WG_STEPS_TAC CC_EXEC (1--4) THEN
  SUBGOAL_THEN `val(len:int64) < 2 EXP 32` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `val(len:int64) = n`] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th ->
    if (try lhand(concl th) =
            `read (memory :> bytes32 (word_add stackpointer (word 188))) s4`
        with Failure _ -> false)
    then REWRITE_RULE[ASSUME `val(len:int64) = n`]
          (REWRITE_RULE[MP (SPEC `len:int64` CC_TAIL_LENGTH32)
                           (ASSUME `val(len:int64) < 2 EXP 32`)] th)
    else REWRITE_RULE[ARITH_RULE `n - 64 * n DIV 64 = n MOD 64`] th) THEN
  CC_DF_NORM_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN CC_STATE_FORALL_TAC;;

let CC_LOOP_TAC aa =
  ENSURES_WHILE_PUP_TAC `n DIV 64` `pc + chacha_crypt_loop1`
    `pc + chacha_crypt_loop1_back` (cc_loop_tm aa) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[DIV_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;
    CC_LOOP_ENTRY_TAC;
    CC_BODY_TAC aa;
    CC_BACK_TAC;
    CC_EXIT_TAC];;

(* ------------------------------------------------------------------------- *)
(* From join1 to the return: no remaining bytes, or the last block and the   *)
(* call of __crypto_xor for the n MOD 64 remaining bytes (the inputs given   *)
(* as lists: the rest of the source and the start of the block).             *)
(* ------------------------------------------------------------------------- *)

let CC_RET_TAC =
  REWRITE_TAC[ASSUME `n MOD 64 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN CC_STATE_EXPAND_TAC THEN
  WG_STEPS_TAC CC_EXEC (1--11) THEN
  SUBGOAL_THEN `64 * n DIV 64 = n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `64`] DIVISION) THEN
    UNDISCH_TAC `n MOD 64 = 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `64 * n DIV 64 = n`]) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CC_CEIL_DIV; ASSUME `n MOD 64 = 0`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN CC_STATE_FORALL_TAC;;

let CC_R_THS =
  let lt = ARITH_RULE `n MOD 64 < 2 EXP 32` in
  [CONJUNCT1(CONJUNCT2(MP (SPEC `n MOD 64` WG_WORD_ZX_SMALL) lt));
   CONJUNCT1(MP (SPEC `n MOD 64` WG_WORD_ZX_SMALL) lt);
   prove(`val(word (n MOD 64):int32) = n MOD 64`,
         REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
         MP_TAC(SPECL [`n:num`; `64`] MOD_LT_EQ) THEN ARITH_TAC)];;

let cc_la = `list_of_seq (\i. (fs:num->byte) (64 * n DIV 64 + i)) (n MOD 64)`;;

let cc_lb =
  `list_of_seq (\i. EL i (chacha20_kblock xs (n DIV 64))) (n MOD 64)`;;

let CC_XOR_PRE_TAC aa s =
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(MP (SPEC `n MOD 64` WG_WORD_ZX_SMALL)
                               (ARITH_RULE `n MOD 64 < 2 EXP 32`))]) THEN
  SUBGOAL_THEN `val(word (n MOD 64):int64) = n MOD 64` ASSUME_TAC THENL
   [MATCH_MP_TAC WG_VAL_WORD_SMALL THEN ARITH_TAC; ALL_TAC] THEN
  ASSUME_TAC(ARITH_RULE `n MOD 64 < 2 EXP 32`) THEN
  ASSUME_TAC(ISPECL [`\i. (fs:num->byte) (64 * n DIV 64 + i)`; `n MOD 64`]
                    LENGTH_LIST_OF_SEQ) THEN
  ASSUME_TAC(ISPECL [`\i. EL i (chacha20_kblock xs (n DIV 64))`; `n MOD 64`]
                    LENGTH_LIST_OF_SEQ) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = vsubst [aa,`aa:int64`; s,`s:x86state`]
        `read (memory :> bytes(word_add aa (word(64 * n DIV 64)),n MOD 64)) s`
    then ASSUME_TAC(REWRITE_RULE[GSYM WG_NUM_OF_BYTELIST_SEQ] th)
    else failwith "CC_XOR_PRE_TAC") THEN
  MP_TAC(SPECL [`word_add stackpointer (word 208):int64`;
                `\i. EL i (chacha20_kblock xs (n DIV 64))`; `64`; `0`;
                `n MOD 64`; s] WG_READ_BYTES_FUN_SUB) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
    [WORD_ADD_0; ADD_CLAUSES; ETA_AX; GSYM WG_NUM_OF_BYTELIST_SEQ]);;

let CC_TAIL_OUT_TAC s =
  SUBGOAL_THEN
   (vsubst [s,`s:x86state`]
     `read (memory :> bytes(word_add dst (word(64 * n DIV 64)),n MOD 64)) s =
      wg_bytes (\i. (cf:num->byte)(64 * n DIV 64 + i)) (n MOD 64)`)
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
       lhand(concl th) = vsubst [s,`s:x86state`]
         `read (memory :> bytes(word_add dst (word(64 * n DIV 64)),n MOD 64)) s`
      then REWRITE_TAC[th] else failwith "CC_TAIL_OUT_TAC") THEN
    REWRITE_TAC[WG_NUM_OF_BYTELIST_SEQ] THEN
    MATCH_MP_TAC WG_BYTES_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
    SUBGOAL_THEN `i < 64` ASSUME_TAC THENL
     [TRANS_TAC LT_TRANS `n MOD 64` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
       can (find_term ((=) `cf:num->byte`)) (concl th)
       then REWRITE_TAC[th] else failwith "CC_TAIL_OUT_TAC") THEN
    ASM_SIMP_TAC[CC_MOD_DIV_64];
    ALL_TAC] THEN
  MP_TAC(SPECL [`dst:int64`; `cf:num->byte`; `64 * n DIV 64`; `n MOD 64`; s]
               WG_READ_BYTES_FUN_COMBINE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `64 * n DIV 64 + n MOD 64 = n` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `64`] DIVISION) THEN ARITH_TAC; DISCH_TAC];;

let CC_TAIL_TAC aa =
  ENSURES_INIT_TAC "s0" THEN CC_STATE_EXPAND_TAC THEN
  WG_STEPS_TAC CC_EXEC (1--3) THEN
  WG_RIP_REWRITE_CLEAN_TAC(CC_R_THS @ [ASSUME `~(n MOD 64 = 0)`]) THEN
  WG_STEPS_TAC CC_EXEC (4--7) THEN
  SUBGOAL_THEN
   `!i. i < 16 ==> read (memory :> bytes32 (word_add st (word(4 * i)))) s7 =
                   chacha20_ctr xs (n DIV 64) i`
  ASSUME_TAC THENL [CC_STATE_FORALL_TAC; ALL_TAC] THEN
  CC_BLOCK_TAC [`read RDI s`; `read RSI s`; `chacha20_ctr xs (n DIV 64)`;
                `pc:num`; `read RSP s`;
                `read (memory :> bytes64 (read RSP s)) s`] 8 THEN
  CC_BLOCK_POST_AT_TAC `s8:x86state` `n DIV 64` THEN
  WG_STEPS_TAC CC_EXEC (9--13) THEN
  CC_XOR_PRE_TAC aa `s13:x86state` THEN
  CC_XOR_TAC [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`; cc_la;
              cc_lb; `pc:num`; `read RSP s`;
              `read (memory :> bytes64 (read RSP s)) s`] 14 THEN
  WG_STEPS_TAC CC_EXEC (15--22) THEN CC_TAIL_OUT_TAC `s22:x86state` THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[CC_CEIL_DIV; ASSUME `~(n MOD 64 = 0)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN CC_STATE_NEXT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let CC_MAIN_TAC aa =
  ENSURES_SEQUENCE_TAC `pc + chacha_crypt_join1` (cc_join_tm aa) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `n <= 63` THENL [CC_SHORT_TAC; CC_LOOP_TAC aa];
    ASM_CASES_TAC `n MOD 64 = 0` THENL [CC_RET_TAC; CC_TAIL_TAC aa]];;

let WIREGUARD_CHACHA_CRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_CHACHA_CRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  CC_SETUP_TAC THEN ASM_CASES_TAC `dst:int64 = src` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                  check (fun th -> concl th = `dst:int64 = src`)) THEN
    CC_MAIN_TAC `dst:int64`;
    UNDISCH_TAC
     `dst:int64 = src \/
      nonoverlapping_modulo (2 EXP 64) (val dst,n) (val(src:int64),n)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CC_MAIN_TAC `src:int64`]);;
