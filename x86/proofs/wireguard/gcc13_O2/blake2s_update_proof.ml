(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of blake2s_update_spec.ml, as for AArch64, by cases  *)
(* on the length of the input: none, filling at most the buffer, filling it  *)
(* and then 1 to 64 more bytes, and filling it and then more, with the       *)
(* transitions of the state given by BLAKE2S_UPDATE_SMALL and                *)
(* BLAKE2S_UPDATE_LARGE in common/wireguard_kernel.ml.                       *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/blake2s_update_spec.ml";;

let WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc
  [layout_range "blake2s_update"; layout_range "plt_memcpy"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the lengths in the forms of the x86 code, the number of bytes     *)
(* that fill the buffer and the new buffer length.                           *)
(* ------------------------------------------------------------------------- *)

let WG_FILL_WORD_X86 = prove
 (`!b. b <= 64
       ==> word_zx (word_sub (word 64) (word b):int32):int64 = word(64 - b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WG_WORD_SUB_LE] THEN
  ASM_SIMP_TAC[WG_WORD_ZX_SMALL; ARITH_RULE `b <= 64 ==> 64 - b < 2 EXP 32`]);;

let WG_BUFLEN_ADD_X86 = prove
 (`!b (x:int64).
     b + val x <= 64
     ==> word_add (word b) (word_subword x (0,32)):int32 = word(b + val x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; VAL_WORD_SUBWORD;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EXP; DIV_1] THEN
  SUBGOAL_THEN `b < 4294967296 /\ val(x:int64) < 4294967296 /\
                b + val x < 4294967296`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `b + val(x:int64) <= 64` THEN ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

let WG_WORD_SUBWORD_WORD = prove
 (`!r. word_subword (word r:int64) (0,32):int32 = word r`,
  GEN_TAC THEN
  SUBGOAL_THEN `!x:int64. word_subword x (0,32):int32 = word_zx x`
  (fun th -> REWRITE_TAC[th]) THENL [GEN_TAC THEN BITBLAST_TAC; ALL_TAC] THEN
  REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The two calls of blake2s_compress_generic: one block of the buffer, and   *)
(* nb blocks of the input, both with the increment 64.                       *)
(* ------------------------------------------------------------------------- *)

let BLAKE2S_COMPRESS_ONE_BLOCK =
  let th = SPECL [`st:int64`; `blk:int64`; `word 1:int64`; `word 64:int64`]
     WIREGUARD_BLAKE2S_COMPRESS_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`st:int64`; `blk:int64`]
   (CONV_RULE (DEPTH_CONV VAL_WORD_NUMERAL_CONV THENC
               DEPTH_CONV WORD_RED_CONV THENC
               DEPTH_CONV VAL_WORD_NUMERAL_CONV THENC
               REWRITE_CONV[MULT_CLAUSES; LE_REFL]) th);;

let BLAKE2S_COMPRESS_BLOCKS64 =
  let th = SPECL [`st:int64`; `blk:int64`; `nb:int64`; `word 64:int64`]
     WIREGUARD_BLAKE2S_COMPRESS_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`st:int64`; `blk:int64`; `nb:int64`]
   (CONV_RULE (DEPTH_CONV WORD_RED_CONV THENC
               DEPTH_CONV VAL_WORD_NUMERAL_CONV) th);;

let BLAKE2S_COMPRESS_ONE_BLOCK_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,BLAKE2S_COMPRESS_ONE_BLOCK);;

let BLAKE2S_COMPRESS_BLOCKS64_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,BLAKE2S_COMPRESS_BLOCKS64);;

(* The 8 facts for the state words h in state s from the fact with a         *)
(* quantifier, and conversely the fact with a quantifier from the 8 facts,   *)
(* for the words h i.                                                        *)

let BLAKE2S_H_EXPAND_TAC s =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && can (find_term ((=) s)) (concl th))) THEN
  CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC;;

let BLAKE2S_H_COLLECT_TAC s h =
  SUBGOAL_THEN
   (subst [s,`s:x86state`; h,`h:num->int32`]
     `!i. i < 8 ==> read (memory :> bytes32 (word_add st (word(4 * i)))) s =
                    (h:num->int32) i`)
  ASSUME_TAC THENL
   [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[WORD_ADD_0];
    ALL_TAC];;

(* The buffer length b as a 64-bit word, from its 32-bit load.               *)

let BLAKE2S_BUFLEN_ZX_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[MP (SPEC `b:num` WG_WORD_ZX_SMALL)
    (MP (ARITH_RULE `b <= 64 ==> b < 2 EXP 32`) (ASSUME `b <= 64`))]);;

(* The final steps: the new state words agree with the specification, as     *)
(* given by the transition lemma, and the frame.                             *)

let BLAKE2S_UPDATE_FINAL_TAC =
  REWRITE_TAC[wg_agree] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[WORD_ADD_0];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_EXEC in
  let be64 = MP (SPECL [`inlen:int64`; `64`] WG_VAL_BE_COND)
                (ARITH_RULE `64 < 2 EXP 64`) in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `inp:int64`; `inlen:int64`; `h0:num->int32`;
    `d:byte list`; `m:byte list`; `outlen:num`; `mcpy:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 344 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "memcpy" o REWRITE_RULE[memcpy_contract])
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`); ("r14_init",`R14`)] THEN
  REWRITE_TAC[blake2s_state_at] THEN
  MP_TAC(ISPEC `d:byte list` BLAKE2S_BUFLEN) THEN
  ABBREV_TAC `n = blake2s_nblocks d` THEN ABBREV_TAC `b = blake2s_buflen d` THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN BLAKE2S_H_EXPAND_TAC `s0:x86state` THEN
  WG_STEPS_TAC EXEC (1--11) THEN
  ASM_CASES_TAC `val(inlen:int64) = 0` THENL

   [(*** An empty input: nothing to do ***)

    SUBGOAL_THEN `m:byte list = []` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
    WG_RIP_REWRITE_TAC[ASSUME `val(inlen:int64) = 0`] THEN
    WG_STEPS_TAC EXEC (12--17) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[APPEND_NIL] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0];
    ALL_TAC] THEN

  WG_RIP_REWRITE_TAC[ASSUME `~(val(inlen:int64) = 0)`] THEN
  WG_STEPS_TAC EXEC (12--16) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MP (SPEC `b:num` WG_FILL_WORD_X86)
                                 (ASSUME `b <= 64`)]) THEN
  WG_RIP_REWRITE_TAC[MP (SPEC `64 - b` WG_VAL_WORD_SMALL)
                        (ARITH_RULE `64 - b < 2 EXP 64`)] THEN
  ASM_CASES_TAC `64 - b < val(inlen:int64)` THENL
   [ALL_TAC;

    (*** The input fits in the buffer: copy it there ***)

    WG_RIP_REWRITE_TAC[ASSUME `~(64 - b < val(inlen:int64))`] THEN
    SUBGOAL_THEN `val(inlen:int64) <= 64` ASSUME_TAC THENL
     [UNDISCH_TAC `~(64 - b < val(inlen:int64))` THEN ARITH_TAC; ALL_TAC] THEN
    WG_STEPS_TAC EXEC (17--18) THEN
    WG_RIP_REWRITE_TAC[be64; ASSUME `val(inlen:int64) <= 64`] THEN
    WG_STEPS_TAC EXEC (19--23) THEN BLAKE2S_BUFLEN_ZX_TAC THEN
    WG_PLT_TAC EXEC 23 THEN
    WG_CALL_TAC "memcpy" EXEC
     [`read RDI s`; `read RSI s`; `read RDX s`; `num_of_bytelist m`;
      `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 25 THEN
    WG_STEPS_TAC EXEC (26--32) THEN
    MP_TAC(SPECL [`h0:num->int32`; `d:byte list`; `m:byte list`]
      BLAKE2S_UPDATE_SMALL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(64 - b < val(inlen:int64))` THEN
      UNDISCH_TAC `b <= 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[wg_agree] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
    ABBREV_TAC `l = val(inlen:int64)` THEN CONJ_TAC THENL
     [ALL_TAC; REPEAT CONJ_TAC THEN MONOTONE_MAYCHANGE_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `LENGTH(SUB_LIST(64 * n,b) (d:byte list)) = b`
      ASSUME_TAC THENL
       [REWRITE_TAC[LENGTH_SUB_LIST] THEN
        UNDISCH_TAC `LENGTH(d:byte list) = 64 * n + b` THEN ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`word_add st (word 48):int64`;
                     `SUB_LIST(64 * n,b) (d:byte list)`;
                     `m:byte list`; `l:num`; `s32:x86state`]
                    WG_READ_BYTES_APPEND) THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
      EXPAND_TAC "l" THEN MATCH_MP_TAC WG_BUFLEN_ADD_X86 THEN
      UNDISCH_TAC `~(64 - b < l)` THEN UNDISCH_TAC `val(inlen:int64) = l` THEN
      UNDISCH_TAC `b <= 64` THEN ARITH_TAC]] THEN

  (*** The input fills the buffer: copy the bytes that fill it ***)

  WG_RIP_REWRITE_TAC[ASSUME `64 - b < val(inlen:int64)`] THEN
  WG_STEPS_TAC EXEC (17--21) THEN BLAKE2S_BUFLEN_ZX_TAC THEN
  WG_PLT_TAC EXEC 21 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_add (word b) (word_add st (word 48)):int64 =
     word_add st (word(48 + b))`]) THEN
  ASSUME_TAC(MP (SPEC `64 - b` WG_VAL_WORD_SMALL)
                (ARITH_RULE `64 - b < 2 EXP 64`)) THEN
  MP_TAC(ISPECL [`inp:int64`; `m:byte list`; `val(inlen:int64)`; `0`; `64 - b`;
                 `s22:x86state`] WG_READ_BYTES_SUBLIST) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `64 - b < val(inlen:int64)` THEN ARITH_TAC; DISCH_TAC] THEN
  WG_CALL_TAC "memcpy" EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `num_of_bytelist(SUB_LIST(0,64 - b) m)`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 23 THEN

  (*** Compress the buffer ***)

  WG_STEPS_TAC EXEC (24--28) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add st (word 48),64)) s28 =
    num_of_bytelist(APPEND (SUB_LIST(64 * n,b) d)
                           (SUB_LIST(0,64 - b) (m:byte list)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(SUB_LIST(64 * n,b) (d:byte list)) = b`
    ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST] THEN
      UNDISCH_TAC `LENGTH(d:byte list) = 64 * n + b` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`word_add st (word 48):int64`;
                   `SUB_LIST(64 * n,b) (d:byte list)`;
                   `SUB_LIST(0,64 - b) (m:byte list)`; `64 - b`;
                   `s28:x86state`] WG_READ_BYTES_APPEND) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `b <= 64 ==> b + (64 - b) = 64`];
    ALL_TAC] THEN
  BLAKE2S_H_COLLECT_TAC `s28:x86state` `blake2s_chain h0 d` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WG_BYTES64_SPLIT o check (fun th ->
    concl th =
    `read (memory :> bytes64 (word_add st (word 40))) s28 = word 0`)) THEN
  CONV_TAC(LAND_CONV(WG_ADDR_CONV THENC WORD_REDUCE_CONV)) THEN STRIP_TAC THEN
  BLAKE2S_COMPRESS_ONE_BLOCK_TAC
   [`st:int64`; `read RSI s`; `word(64 * n):int64`; `blake2s_chain h0 d`;
    `APPEND (SUB_LIST(64 * n,b) d) (SUB_LIST(0,64 - b) (m:byte list))`;
    `F`; `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   29 THEN
  BLAKE2S_H_EXPAND_TAC `s29:x86state` THEN
  WG_STEPS_TAC EXEC (30--32) THEN

  (*** The rest r of the input, more than the bytes filling the buffer ***)

  SUBGOAL_THEN
   `word_sub inlen (word(64 - b)):int64 = word(val inlen - (64 - b))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC WG_WORD_SUB_VAL THEN
    UNDISCH_TAC `64 - b < val(inlen:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = val(inlen:int64) - (64 - b)` THEN
  SUBGOAL_THEN `r < 2 EXP 64` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MP_TAC(ISPEC `inlen:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(MP (SPEC `r:num` WG_VAL_WORD_SMALL) (ASSUME `r < 2 EXP 64`)) THEN
  WG_RIP_REWRITE_TAC[MP (SPECL [`word r:int64`; `64`] WG_VAL_BE_COND)
                        (ARITH_RULE `64 < 2 EXP 64`);
                     ASSUME `val(word r:int64) = r`] THEN
  ASM_CASES_TAC `r <= 64` THENL

   [(*** At most 64 bytes left: copy them to the buffer ***)

    WG_RIP_REWRITE_TAC[ASSUME `r <= 64`] THEN
    WG_STEPS_TAC EXEC (33--37) THEN
    WG_PLT_TAC EXEC 37 THEN
    MP_TAC(ISPECL [`inp:int64`; `m:byte list`; `val(inlen:int64)`; `64 - b`;
                   `r:num`; `s38:x86state`] WG_READ_BYTES_SUBLIST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `val(inlen:int64) - (64 - b) = r` THEN
      UNDISCH_TAC `64 - b < val(inlen:int64)` THEN ARITH_TAC;
      DISCH_TAC] THEN
    WG_CALL_TAC "memcpy" EXEC
     [`read RDI s`; `read RSI s`; `read RDX s`;
      `num_of_bytelist(SUB_LIST(64 - b,r) m)`;
      `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 39 THEN
    WG_STEPS_TAC EXEC (40--46) THEN
    MP_TAC(SPECL [`h0:num->int32`; `d:byte list`; `m:byte list`; `0`]
      BLAKE2S_UPDATE_LARGE) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN ANTS_TAC THENL
     [UNDISCH_TAC `val(inlen:int64) - (64 - b) = r` THEN
      UNDISCH_TAC `64 - b < val(inlen:int64)` THEN UNDISCH_TAC `r <= 64` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[blake2s_compress_blocks] THEN ASM_REWRITE_TAC[] THEN
    BLAKE2S_UPDATE_FINAL_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD; LEFT_ADD_DISTRIB; MULT_CLAUSES];
      MATCH_ACCEPT_TAC WG_WORD_SUBWORD_WORD];

    (*** More: compress all the complete blocks but the last, and copy the ***)
    (*** last 1 to 64 bytes to the buffer                                  ***)

    WG_RIP_REWRITE_TAC[ASSUME `~(r <= 64)`] THEN
    WG_STEPS_TAC EXEC (33--41) THEN
    SUBGOAL_THEN `r + 63 < 2 EXP 64` ASSUME_TAC THENL
     [UNDISCH_TAC `val(inlen:int64) - (64 - b) = r` THEN
      UNDISCH_TAC `LENGTH(d:byte list) + val(inlen:int64) < 2 EXP 64` THEN
      UNDISCH_TAC `LENGTH(d:byte list) = 64 * n + b` THEN
      UNDISCH_TAC `~(val(inlen:int64) = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MP (SPEC `r:num` WG_NBLOCKS_WORD)
      (CONJ (MP (ARITH_RULE `~(r <= 64) ==> 64 < r`) (ASSUME `~(r <= 64)`))
            (ASSUME `r + 63 < 2 EXP 64`))]) THEN
    ABBREV_TAC `k = (r + 63) DIV 64 - 1` THEN
    SUBGOAL_THEN `1 <= k /\ 64 * k < r /\ r <= 64 * k + 64 /\ 64 * k < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      MP_TAC(SPECL [`r + 63`; `64`] DIVISION) THEN
      UNDISCH_TAC `~(r <= 64)` THEN UNDISCH_TAC `r < 2 EXP 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASSUME_TAC(MP (SPEC `k:num` WG_VAL_WORD_SMALL)
      (MP (ARITH_RULE `64 * k < 2 EXP 64 ==> k < 2 EXP 64`)
          (ASSUME `64 * k < 2 EXP 64`))) THEN
    MP_TAC(ISPECL [`inp:int64`; `m:byte list`; `val(inlen:int64)`; `64 - b`;
                   `64 * k`; `s41:x86state`] WG_READ_BYTES_SUBLIST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `val(inlen:int64) - (64 - b) = r` THEN
      UNDISCH_TAC `64 - b < val(inlen:int64)` THEN
      UNDISCH_TAC `64 * k < r` THEN ARITH_TAC;
      DISCH_TAC] THEN
    BLAKE2S_H_COLLECT_TAC `s41:x86state`
     `blake2s_compress_blocks (blake2s_chain h0 d)
        (APPEND (SUB_LIST(64 * n,b) d) (SUB_LIST(0,64 - b) m))
        (word(64 * n)) 64 F 1` THEN
    BLAKE2S_COMPRESS_BLOCKS64_TAC
     [`st:int64`; `read RSI s`; `read RDX s`;
      `word_add (word(64 * n)) (word 64):int64`;
      `blake2s_compress_blocks (blake2s_chain h0 d)
         (APPEND (SUB_LIST(64 * n,b) d) (SUB_LIST(0,64 - b) m))
         (word(64 * n)) 64 F 1`;
      `SUB_LIST(64 - b,64 * k) (m:byte list)`;
      `F`; `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
     42 THEN
    BLAKE2S_H_EXPAND_TAC `s42:x86state` THEN
    WG_STEPS_TAC EXEC (43--50) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MP (SPEC `k:num` WG_WORD_SHL_6)
                                   (ASSUME `64 * k < 2 EXP 64`)]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MP (SPECL [`r:num`; `64 * k`] WG_WORD_SUB_LE)
      (MP (ARITH_RULE `64 * k < r ==> 64 * k <= r`)
          (ASSUME `64 * k < r`))]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
    ABBREV_TAC `r2 = r - 64 * k` THEN
    SUBGOAL_THEN `1 <= r2 /\ r2 <= 64 /\ r2 < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r2" THEN UNDISCH_TAC `64 * k < r` THEN
      UNDISCH_TAC `r <= 64 * k + 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    WG_PLT_TAC EXEC 50 THEN
    ASSUME_TAC(MP (SPEC `r2:num` WG_VAL_WORD_SMALL)
                  (ASSUME `r2 < 2 EXP 64`)) THEN
    MP_TAC(ISPECL [`inp:int64`; `m:byte list`; `val(inlen:int64)`;
                   `64 - b + 64 * k`; `r2:num`; `s51:x86state`]
                  WG_READ_BYTES_SUBLIST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `val(inlen:int64) - (64 - b) = r` THEN
      UNDISCH_TAC `64 - b < val(inlen:int64)` THEN
      UNDISCH_TAC `r - 64 * k = r2` THEN UNDISCH_TAC `64 * k < r` THEN
      ARITH_TAC;
      DISCH_TAC] THEN
    WG_CALL_TAC "memcpy" EXEC
     [`read RDI s`; `read RSI s`; `read RDX s`;
      `num_of_bytelist(SUB_LIST(64 - b + 64 * k,r2) m)`;
      `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 52 THEN
    WG_STEPS_TAC EXEC (53--59) THEN
    MP_TAC(SPECL [`h0:num->int32`; `d:byte list`; `m:byte list`; `k:num`]
      BLAKE2S_UPDATE_LARGE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `64 * (n + 1) = 64 * n + 64`] THEN
    BLAKE2S_UPDATE_FINAL_TAC THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN ARITH_TAC;
      MATCH_ACCEPT_TAC WG_WORD_SUBWORD_WORD]]);;
